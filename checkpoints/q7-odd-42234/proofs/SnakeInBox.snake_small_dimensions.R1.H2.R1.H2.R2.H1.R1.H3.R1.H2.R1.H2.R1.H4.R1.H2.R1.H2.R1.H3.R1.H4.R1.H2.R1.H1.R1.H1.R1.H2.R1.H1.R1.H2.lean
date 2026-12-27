import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 1044961022799544484)) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 5436465227) (lf 132507057823949)) (node (node (lf 119307280490633) (lf 12483354682) (lf 119307280490633) (lf 119307280490633)) (lf 16711622809) (lf 15101272279) (lf 1024085)) (node (node (lf 106113677893785) (lf 119858042454056) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 69825364418639) (lf 141303956250817))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 15637995717) (lf 1071984270166999206)) (node (node (lf 10268876947) (lf 3441023) (lf 10268876947) (lf 10268876947)) (lf 12416491669) (lf 1712209) (lf 62129856897103)) (node (node (lf 102814874558611) (lf 16912539772) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 122610379350227) (lf 17114816731)) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 140202699579599) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 1044953874094915720) (lf 15638257893)) (node (node (lf 87421443301523) (lf 12483338298) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841239) (lf 14698569875) (lf 1080995317645164718)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 53332555817037) (lf 1153060609606779068)) (node (node (lf 25841275035683) (lf 117660629778496) (lf 25841275035683) (lf 25841275035683)) (lf 141300197728441) (lf 141302345490653) (lf 3293455))) (node (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 7315497035) (lf 16712016041)) (node (node (lf 18143619768341) (lf 16107217008) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 999917878962176198) (lf 9445818464107210014896)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 1008927827197264028) (lf 1153061708313116862)) (node (node (lf 127005338427555) (lf 16912449620) (lf 127005338427555) (lf 127005338427555)) (lf 15235326147) (lf 15504007363) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13893165251) (lf 57731273252903)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 1466531) (lf 7449862223) (lf 139104127590605)) (node (node (lf 7969822190145161576596) (lf 14362001415) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 136903762043033) (lf 1693419987324829752)) (node (node (lf 8264866511433774596240) (lf 131952670539816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117039) (lf 140202833862875) (lf 9482770506746634698944))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (lf 15638143175) (lf 1908841)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (lf 101167016476820) (lf 14027448525) (lf 7449927759)) (node (node (lf 120409073868947) (lf 11275477032) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150619963546) (lf 121510733439131) (lf 2072701)) (node (node (lf 10773348923200854310916) (lf 105565599039546) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356260913) (lf 9371954918370892693662) (lf 3211529))) (node (node (node (lf 1679505) (lf 3473761) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 6107537483) (lf 16712016103)) (node (node (lf 118208171548823) (lf 1089620) (lf 118208171548823) (lf 118208171548823)) (lf 828762948696850582) (lf 6241820693) (lf 62129856716849)) (node (node (lf 14832345237) (lf 15435874321) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 51133398294557) (lf 210015244632158)) (node (node (lf 56628003282983) (lf 126456722931776) (lf 56628003282983) (lf 56628003282983)) (lf 7121298999747529801888) (lf 141302345490593) (lf 3195157))) (node (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 14027432139) (lf 199018987487274)) (node (node (lf 48932092846103) (lf 16912523388) (lf 48932092846103) (lf 48932092846103)) (lf 12416639129) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 1826911) (lf 141304359002337)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14161633475) (lf 130307766132963) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 131956697071716) (lf 3959775267) (lf 3959775267)) (lf 15503843527) (lf 13208364209916567142438)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 16040730831) (lf 1080994217999302828)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 16711884953) (lf 140754200363224)) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 123710025162911) (lf 3187075))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 15638077637) (lf 66528037642343)) (node (node (lf 30238650343447) (lf 1187973) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861798) (lf 16174948557) (lf 132507192058063)) (node (node (lf 1286173) (lf 12483436602) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 9224371956933029675210) (lf 141304224768189)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238511067168) (lf 53332555800657) (lf 3244301))) (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 120410416455883) (lf 16175145189)) (node (node (lf 118209782145171) (lf 14630821978) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558569) (lf 1540282755513507910) (lf 13577312605488510992464)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 16980123837) (lf 123709890977997) (lf 1720444884026638398)) (node (node (lf 56628540203047) (lf 139650862661696) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 8302034753247350751392) (lf 3424537))) (node (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 14027432133) (lf 7584194661)) (node (node (lf 84628054252200188107210760) (lf 1105937) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107875993) (lf 48934106603545) (lf 1859795)) (node (node (lf 35736342749209) (lf 136349643374616) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705591) (lf 53332690034719) (lf 141304358969537)) (node (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13758931139) (lf 130307497681061) (lf 3408183)))) (node (node (node (node (lf 73733) (lf 3211591) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685041829) (lf 14966972615) (lf 8523751535)) (node (node (lf 50031738707987) (lf 16107233392) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559979) (lf 1558297154291458122) (lf 1153058409375531192)) (node (node (lf 11476967587) (lf 119858981978166) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 14564335753) (lf 62129454227497)) (node (node (lf 47830836371475) (lf 11275378728) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957911) (lf 14698602707) (lf 140203773452495)) (node (node (lf 10805813403) (lf 1187924) (lf 10805813403) (lf 10805813403)) (lf 11658900736126696652828) (lf 9224362949183415074970) (lf 141304224522429)) (node (node (lf 15369314469) (lf 136351925076026) (lf 15369314469) (lf 15369314469)) (lf 106115691389089) (lf 12986944728738600517664) (lf 3162383))) (node (node (node (lf 9961593105864873607174) (lf 3506535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 119860593524939) (lf 15638241449)) (node (node (lf 7896026202252887867526) (lf 15301910628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136297) (lf 122610110881991) (lf 13577312604388730732592)) (node (node (lf 86441664369572614550798358) (lf 17046839422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980091037) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 100617059377319) (lf 15301640276) (lf 100617059377319) (lf 100617059377319)) (lf 1450199766641705027) (lf 9445746396616225063072) (lf 3440927))) (node (node (node (lf 1187977) (lf 3539313) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 15906480325) (lf 8389501029)) (node (node (lf 119307280507029) (lf 11275395112) (lf 119307280507029) (lf 119307280507029)) (lf 12953526425) (lf 66526963769429) (lf 1024121)) (node (node (lf 53330676293661) (lf 102265856147496) (lf 53330676293661) (lf 53330676293661)) (lf 96114251527134608856825886) (lf 69825364451415) (lf 141304224686305)) (node (node (lf 97318121824421) (lf 126458467762266) (lf 97318121824421) (lf 97318121824421)) (lf 1026932878448541828) (lf 128108474179749) (lf 3522871))))) (node (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 5436465223) (lf 132507057823917)) (node (node (lf 101715631349897) (lf 12886007872) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 136904298930391) (lf 827477)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 69825364418591) (lf 141303956119745))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 3288703019) (lf 138554572243056) (lf 3288703019) (lf 3288703019)) (lf 13356277897) (lf 1044962122311188646)) (node (node (lf 10537312403) (lf 3473791) (lf 10537312403) (lf 10537312403)) (lf 12684927125) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 120407060603027) (lf 17046683655) (lf 120407060603027) (lf 120407060603027)) (lf 7010609527555859234970) (lf 138003676373211) (lf 17114816699)) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (lf 9371810785588483047582) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3375457) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 1044953874766020744) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 12885426181) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 981902380672499858) (lf 1144046262788145326)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 68725987057755) (lf 1139548160517701820)) (node (node (lf 30239321546787) (lf 119859653066816) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728417) (lf 123710025179345) (lf 3326223))) (node (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 5436448837) (lf 9150666052579048063144)) (node (node (lf 13745439023113) (lf 16643981317) (lf 13745439023113) (lf 13745439023113)) (lf 66524279021593) (lf 999917878962176150) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 10201235480) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 1135030266232520860) (lf 1148555359906676926)) (node (node (lf 127005875298467) (lf 17046683732) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 15504007331) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 14430036163) (lf 1612349146718330950)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 1466515) (lf 14027448523) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 14362402902) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433495704) (lf 16711950553) (lf 141303956185305)) (node (node (lf 8265006124671624773776) (lf 136350717116456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117023) (lf 123710025195679) (lf 9482770504547611443392))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 14564253833) (lf 62129454243941)) (node (node (lf 17044108140563) (lf 1106053) (lf 17044108140563) (lf 17044108140563)) (lf 103366039732372) (lf 15101206735) (lf 7449927727)) (node (node (lf 837756402579759250) (lf 12214255633) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224218816401005428890) (lf 121510733373595) (lf 1711436585126035516)) (node (node (lf 11342749859) (lf 12482936890) (lf 11342749859) (lf 11342749859)) (lf 11806208975238779568176) (lf 9371950412022486253726) (lf 3227913))) (node (node (node (lf 1286277) (lf 3490145) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 6107553867) (lf 136904835915945)) (node (node (lf 118209782161559) (lf 14362001413) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 12544200349672429617172) (lf 62129722695761)) (node (node (lf 14832607389) (lf 15436226662) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 53332555767885) (lf 210015244632126)) (node (node (lf 56628540153895) (lf 131954281152576) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595545776) (lf 141302345474265) (lf 3211543))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 13758980293) (lf 1630363545496010794)) (node (node (lf 48930482233353) (lf 17046683653) (lf 48930482233353) (lf 48930482233353)) (lf 16711622839) (lf 1777753) (lf 2056419)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 53332690034775) (lf 141304359002305)) (node (node (lf 8486322024707362447494) (lf 126458199326806) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235375299) (lf 128108474425541) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 136354743648356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503909063) (lf 1612349146650951718)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 13893198023) (lf 1135039063399170220)) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881812010) (lf 1117015867454570648) (lf 140754200363192)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 140202833862863) (lf 3195139))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 15638143173) (lf 62129454243881)) (node (node (lf 47830836387863) (lf 10200743941) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861782) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 2214830107) (lf 12885426193) (lf 2214830107) (lf 2214830107)) (lf 35738222026781) (lf 8191345281055680184474) (lf 139105067180253)) (node (node (lf 15369281699) (lf 125356808634426) (lf 15369281699) (lf 15369281699)) (lf 11806208974138999439392) (lf 53332555735073) (lf 3260685))) (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 118209782210711) (lf 15033171973) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 1540282755513507862) (lf 13577312605488510992432)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 139103322218715) (lf 1720444884026638398)) (node (node (lf 96218610196643) (lf 14362001492) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 9445746397716005191840) (lf 3473689))) (node (node (node (lf 270353) (lf 3457393) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 14832771277) (lf 8389533805)) (node (node (lf 84628054252200188107194376) (lf 1187975) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297257) (lf 66526963769431) (lf 1859763)) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705583) (lf 53332690001999) (lf 141304224751857)) (node (node (lf 89464347826474012186542088) (lf 139652339056726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15369543875) (lf 125909316706469) (lf 3424567)))) (node (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 95669055742114) (lf 136354877866086) (lf 95669055742114) (lf 95669055742114)) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 12013838485) (lf 16040714439) (lf 7584211023)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559963) (lf 1558297154291458074) (lf 17114833147)) (node (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (lf 7084410014100092207262) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906349229) (lf 1044953874766020804) (lf 66528037642281)) (node (node (lf 47832446984211) (lf 12214255621) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 14430134467) (lf 140203773452463)) (node (node (lf 10537361557) (lf 14362001425) (lf 10537361557) (lf 10537361557)) (lf 12953559227) (lf 9224371956382669815962) (lf 139104127525053)) (node (node (lf 15369347237) (lf 138550948364346) (lf 15369347237) (lf 15369347237)) (lf 141300197744825) (lf 12986944728738332016672) (lf 3211535))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 119860459299010) (lf 16712081641)) (node (node (lf 7896026205551489900678) (lf 15435874309) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136281) (lf 122610110881943) (lf 141303419363565)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401632412) (lf 139103322218701) (lf 1153061709118554334)) (node (node (lf 127005338443943) (lf 15435874388) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 15504023779) (lf 3211553))) (node (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 15906611405) (lf 68727060930661)) (node (node (lf 101715094462601) (lf 12214255623) (lf 101715094462601) (lf 101715094462601)) (lf 16711688377) (lf 53332287332377) (lf 991333)) (node (node (lf 53330676293657) (lf 105564391079976) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 52232909938719) (lf 141304224686273)) (node (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 130307497435301) (lf 3391803))))) (node (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12027664488512300269574) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 1499315) (lf 6376005711) (lf 139104396091597)) (node (node (lf 6789122479188201341064) (lf 688135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 16711885015) (lf 2039929)) (node (node (lf 123708011454617) (lf 125355600674856) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372703) (lf 123710025195735) (lf 9482770506747171700928))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 4094009387) (lf 139654083887216) (lf 4094009387) (lf 4094009387)) (lf 14564335815) (lf 1071984270166769830)) (node (node (lf 10537345173) (lf 3506559) (lf 10537345173) (lf 10537345173)) (lf 103366442500260) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 17046757502) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029098) (lf 122610379350171) (lf 16846119099)) (node (node (lf 8338730055520019054755) (lf 138550679928886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371806279240076607646) (lf 8265145767599913156766) (lf 3383707))) (node (node (node (lf 1286289) (lf 3408225) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 1044953874766004360) (lf 136905372803303)) (node (node (lf 118207768879251) (lf 12885991488) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530086) (lf 5973385285) (lf 1144045712428351662)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 56627600613411) (lf 123158187999296) (lf 56627600613411) (lf 56627600613411)) (lf 106115288670369) (lf 141302345490649) (lf 3391763))) (node (node (node (lf 1695879) (lf 3506539) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 6241787981) (lf 7315480619)) (node (node (lf 31338296188951) (lf 16644087928) (lf 31338296188951) (lf 31338296188951)) (lf 12953526455) (lf 972895731106496662) (lf 9445818464107209818288)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 1135028616763637916) (lf 141304359002361)) (node (node (lf 127005875364007) (lf 119861129461846) (lf 127005875364007) (lf 127005875364007)) (lf 14161600707) (lf 1035953273856082082) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 139653010145376) (lf 3959791659) (lf 3959791659)) (lf 15503777987) (lf 1612349146718330918)) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 14027448519) (lf 1135039063399366860)) (node (node (lf 7969822190145161576584) (lf 14630838362) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 15101272217) (lf 141303956185273)) (node (node (lf 8265006124671624741008) (lf 138549740404776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309487) (lf 123710025162959) (lf 9482761497348356702400))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (lf 12684992683) (lf 15637995657) (lf 66527500755045)) (node (node (lf 30238247673875) (lf 1187845) (lf 30238247673875) (lf 30238247673875)) (lf 103366442385556) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 12215001142) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227823600260169882) (lf 122610245066907) (lf 141304224768237)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779568160) (lf 1843297) (lf 3178765))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 6107521091) (lf 15638257833)) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (lf 855784546461073558) (lf 1761367) (lf 62129722695729)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559213) (lf 68725987057749) (lf 210015244501054)) (node (node (lf 56628003266595) (lf 136352327729216) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545760) (lf 141302345474257) (lf 3375385))) (node (node (node (lf 927837191354318982) (lf 3375473) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 14832738507) (lf 199018987208746)) (node (node (lf 84628054252200188107210772) (lf 17046741118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719529) (lf 53332287348821) (lf 2056403)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 53332690034767) (lf 141304358969585)) (node (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8338874188302428700867) (lf 128108474425509) (lf 3522863)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 138553766936676) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 128108608643271)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14966972619) (lf 1957999)) (node (node (lf 32437673615379) (lf 15435874311) (lf 32437673615379) (lf 32437673615379)) (lf 1414164371881811994) (lf 1794139) (lf 140754200232120)) (node (node (lf 1306066984232058915) (lf 12214501430) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866527) (lf 140202833862815) (lf 3219847))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 14564237449) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 10201636888) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 16175079633) (lf 140203907735759)) (node (node (lf 4093878299) (lf 12886089792) (lf 4093878299) (lf 4093878299)) (lf 68723839311931) (lf 9224371956933029675162) (lf 141304224653533)) (node (node (lf 11611218085) (lf 126456320278586) (lf 11611218085) (lf 11611218085)) (lf 106115691421881) (lf 53332287299617) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3424615) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 120410416439491) (lf 16712016101)) (node (node (lf 6715326495144419672198) (lf 15033475168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023607) (lf 1540279456911376406) (lf 13577312605488510795824)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 123709890977949) (lf 141304358887647)) (node (node (lf 100616656707747) (lf 14630469716) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 15906513101) (lf 7584194637)) (node (node (lf 88520954929301) (lf 10200743943) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297241) (lf 53332287348761) (lf 1728691)) (node (node (lf 53330676293663) (lf 139648178307096) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705567) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 89464347826477860678582280) (lf 123159932829786) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 130307766132933) (lf 3473719)))) (node (node (node (node (lf 303109) (lf 3195211) (lf 303109) (lf 303109)) (node (lf 102266259734699) (lf 138553901154406) (lf 102266259734699) (lf 102266259734699)) (lf 14027382981) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 12685090981) (lf 16040845519) (lf 7584210991)) (node (node (lf 102815008792731) (lf 16644104312) (lf 102815008792731) (lf 102815008792731)) (lf 103916399648923) (lf 1558296054712582170) (lf 16980599003)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548590) (lf 140202699612367) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 3473755) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8707709976289488486564) (lf 972891882010476680) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 12214902838) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 14430134419) (lf 1144046262788341966)) (node (node (lf 12684861595) (lf 14362484822) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 1810525) (lf 1153060609606910172)) (node (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744817) (lf 12986944727638820388896) (lf 3244303))) (node (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 1679437) (lf 136905372803241)) (node (node (lf 7896026205551422750854) (lf 15436128358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953443865) (lf 118211661586583) (lf 141303419363537)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 139103322218653) (lf 1153061709118554302)) (node (node (lf 127005875314855) (lf 16107044948) (lf 127005875314855) (lf 127005875314855)) (lf 13624713411) (lf 15369789635) (lf 3277089))) (node (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 8707854109071898132676) (lf 110016824881924623227781164)) (node (node (lf 101715631349909) (lf 12214919222) (lf 101715631349909) (lf 101715631349909)) (lf 12416524441) (lf 66526426865689) (lf 991317)) (node (node (lf 87046200935750735069642768) (lf 11274977320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405487) (lf 69825364451407) (lf 141304224555201)) (node (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 47834057990211) (lf 1062977070778040516) (lf 3440955))))) (node (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12027736546106338197510) (lf 1892455)) (node (node (lf 1234000593027235859) (lf 3506553) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1532083) (lf 5302214727) (lf 139104396091565)) (node (node (lf 7969714099905612644488) (lf 1106004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 14564384921) (lf 8121032793)) (node (node (lf 7084274890716363292816) (lf 126455112319016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117047) (lf 123710025195727) (lf 9482770506747171569856))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 15638077639) (lf 1071983720075411622)) (node (node (lf 702645114753925252) (lf 3539327) (lf 702645114753925252) (lf 702645114753925252)) (lf 103366442500244) (lf 12396644407632502292496) (lf 8523735143)) (node (node (lf 120409073901723) (lf 10201735192) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029082) (lf 121510733439179) (lf 1144052860663316666)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 9371954918371161129118) (lf 3178761))) (node (node (node (lf 1417361) (lf 3440993) (lf 1417361) (lf 1417361)) (lf 91277957943850287122169894) (lf 1663051) (lf 16175145191)) (node (node (lf 100615985504407) (lf 688133) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530070) (lf 6241820741) (lf 1974385)) (node (node (lf 12684861589) (lf 15302008932) (lf 12684861589) (lf 12684861589)) (lf 16980091067) (lf 68725718605909) (lf 2089087)) (node (node (lf 30239724216359) (lf 125357211287616) (lf 30239724216359) (lf 30239724216359)) (lf 141300197630113) (lf 141302345490641) (lf 3424531))) (node (node (node (lf 1433759) (lf 3539307) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 7315529805) (lf 199018987487306)) (node (node (lf 48930482233367) (lf 16912449541) (lf 48930482233367) (lf 48930482233367)) (lf 12416639145) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 1135030266232406172) (lf 141304359002353)) (node (node (lf 6715398561535624495238) (lf 123159664394326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15235342531) (lf 1876069) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 126459138850916) (lf 3959808043) (lf 3959808043)) (lf 14430101703) (lf 1612345848116068390)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 14966989007) (lf 1135039063399366828)) (node (node (lf 7969822190145161560200) (lf 15033491552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399003) (lf 136904298930329) (lf 141303956054201)) (node (node (lf 8265006124671490523280) (lf 139649252048936) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309471) (lf 140202833862871) (lf 3162371))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (lf 15906218155) (lf 14564335813) (lf 57731273498665)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 15101206733) (lf 140203907735783)) (node (node (lf 981886983952629915) (lf 12482723857) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 138003676356763) (lf 141304224768221)) (node (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (lf 11806208975238779502624) (lf 53332689952801) (lf 3195149))) (node (node (node (lf 1417373) (lf 3539297) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 118208171532435) (lf 14630469637) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 52232775720983) (lf 62129454063665)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 12953559197) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 56628540137507) (lf 138551351017536) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3408153))) (node (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 15906480331) (lf 1941613)) (node (node (lf 84628054252196339615170568) (lf 1187847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184567) (lf 66526426882133) (lf 2056371)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 34638576148511) (lf 69825498701915) (lf 141304358969569)) (node (node (lf 89462576903014139050622984) (lf 136353804124246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1613893) (lf 130307497681093) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3391811) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 139653278580836) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 131407277777095)) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (lf 12416606373) (lf 16040714443) (lf 7584211047)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371814563866) (lf 51133398212635) (lf 136904768684216)) (node (node (lf 11208532131) (lf 117659958689846) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 122610245099727) (lf 3227907))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 15637979273) (lf 66528037642341)) (node (node (lf 30238650327059) (lf 11274616837) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 4093911069) (lf 688145) (lf 4093911069) (lf 4093911069)) (lf 11658900734477227884572) (lf 9224371956933029609626) (lf 141304224653501)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 12986944728738600517712) (lf 3326221))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 12819226791) (lf 113263389532354) (lf 136904835899561)) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772715033) (lf 12617996333166656798742) (lf 13577312605488242360368)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 16980091053) (lf 139103053766861) (lf 141304358887615)) (node (node (lf 127004935774371) (lf 15033172052) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 9445746397715736690848) (lf 3522841))) (node (node (node (lf 663569) (lf 3506545) (lf 663569) (lf 663569)) (lf 132504104607917) (lf 14832738501) (lf 7584194605)) (node (node (lf 84122774184073) (lf 10201653272) (lf 84122774184073) (lf 84122774184073)) (lf 12953526441) (lf 66526426882073) (lf 137454121795762)) (node (node (lf 53328528777241) (lf 100066832859176) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672799) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 89464347826477860678565896) (lf 125358956118106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369609413) (lf 130307766132901) (lf 3506487)))) (node (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 102266259726498) (lf 139653412798566) (lf 102266259726498) (lf 102266259726498)) (lf 14564253893) (lf 1071984270166999238)) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12685090965) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 120407194837147) (lf 16912449543) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276699) (lf 1558297154224209946) (lf 16980598971)) (node (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751548574) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 11342651529) (lf 3490139) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 1044949476048404616) (lf 136904835916005)) (node (node (lf 84022336846697872777953286) (lf 12482723845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107859607) (lf 14698569923) (lf 1144046262788341934)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 53332555817045) (lf 1153060609606910140)) (node (node (lf 1368103) (lf 12885590080) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 123710025212121) (lf 3260687))) (node (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 5436448843) (lf 16175145129)) (node (node (lf 1253401) (lf 16107044869) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 1135030266232520908) (lf 1153061709118423230)) (node (node (lf 100617059360931) (lf 16643981396) (lf 100617059360931) (lf 100617059360931)) (lf 14161584323) (lf 15369789603) (lf 3391779))) (node (node (node (lf 1712273) (lf 3408249) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 1695823) (lf 139104396091621)) (node (node (lf 119307817394325) (lf 12482723847) (lf 119307817394325) (lf 119307817394325)) (lf 16711622825) (lf 66526963769369) (lf 1024101)) (node (node (lf 106113677910169) (lf 117659019165736) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 69825364451359) (lf 141303956250849)) (node (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151012419) (lf 1062977070778040484) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec0e58b5681d32bd4073801f0036006407488eb0ede1d9446988e702f603cc3e7879d104e231c2a684ca81d303a41ae80a906d62c5445d40e981d22bd658288c281d3232c28280e70036006407488eb0ede1db446988df02f603cc3e8879f101a2d12074c8cb01ce02a446380e911a61dd438088e6899f0bac38b40e9803e006c00c817b01e61f343e787a50f3a226c41384cb0a7e233c25c8af509c5039e07384cf01d12cde094832c95e31a0402a47e986a21d02074c0e916a507ce3d187e881d313ac07488c316b22d7a074caf1117603a40f94afb8d5a1d223f2c8830fc907ce2758b2081d32bc445d88cb01d2039c0548b6f03e62bea58dc2f315fb198438b41f3850a2a6c17584eb0e2e18a40df88a9003a006400b8b85116e07cc3f187e50f4a1e7c44d880d0e9a0eb42b4832f09c60a940cb8a4495e3232c5788afd06ba0d7c1b588bf11d61c8c5a04afd81d2039c0548b3b166d2bc646580e901ce02a4578836b15f72d0c4754af189d62bf44758afb0eda236c46f8b39003a006457881cb16352bf62758b85116e2cfc469877f11be09ac1d888090f4a226c57e4b8589d62b9a5c1c68516b92dfe1c38ae096fb2df45bf88c297031a7c3054b7f859e2bfe06f828515362c541c187130cc22bfc32488da95ff22a400b860715fd2df616782dd15b622da5bdc5750e9a226c3d288430b7215344634b798d3e18ac3064b2386f62c8a5bbc1dd0c412c7654d82eb037e2c743894b31851a0e445984b758aea1d32267c0b5117602a427584f709ea133c07488e311a62c845b787830efe1dbc46188df11d61d3444d87a510122d165a283b096e71ae43ad4b718826187a5b7c35d16292db6562884296d715bc2dc4b6984ae01b25b3c50516412d9641485bd16c71e7c4234b618c8a1c4258ec01d003218a43308b1c96bf0bec38a4afb89d62bea5aec68700a92d6e5a68aa28fab21343ea4b058eee2c125acc8c709fa13ec5ac4aab95561d2a5acc8d30f06238a5a0c75f0b1e2d0257dc8c709f62bec4694b578e22196c3248b4d11be236c5aac69f0e952cde59b88e309d6007400c87110c52196c33088df116e2c6e0f9826b0fce2c6c1d84b53966e238a5a8c65b0e212bf657e874d11b615a457c4b4f8d4e184a5a6c8a10f3e1fcc1584b4b8fde2d2644e8808967713ac38881bf152e2cea5a3c79f11012d161358b3896872cdc471876f1683234c59fc4fb118d2cf6440888310192cee46d8661039622da59ccae7116d2cde27e88c6966b233c38e8740966714f429a4b318e460c9a597c36b05612cb61468341064d2cae353874896531e9444d874c964f0d4417283cc964b0d1c1934b23851a0b1a590c2eb0e292c7e3ba8b04963b07cc45b4b1b8f42203a58cc775162f0bac2858714962b0a1417582c696271e843f34b118caa1c42587c68b00a92c363258b0b860a1c4a448c89311212c262ed863f0c3d2c1e28187830e212c164738b038e02231a580c2ef1152005c1428a9b15c2095c57fc1e9001e065c15282a9069e029a213c5030ede163c2eb84e7084e1c4257ec77f0e961a7c46f4afb8b1e2be620984e695ef18fc38b4af58ad21d32579c77115712bc6314863311be1db4577c5050e212bb62828ace95d719845684ae98e3a14d2573c661159d2b96330871095c715bc3a64ae1850a0b941634adf8b3613a256ec27907a12b6e330871295b316643af4ad786a6015256ac28505ce0b22569c893104d2b462828716959f0bfc38b4acd85ee2b2e0dc820095931a7c384874b158f21f4562c89d11352b0e454801703720a94379828b051218041f98014958322044418870957f16642744abd85220a3c00a4abb85de1c4a55cc2fb0e252ade17282c8956b1ddc559c2ef0e292ac64428708955f18fc388448988061344244860a955b20c4555c88311412aa617d87810e252a9e2ed8aa58826188a551c6a70e952a864718a9f8dfa231a54ec35107a12a6e14282eb05912a663b583510e7d2a5e20986490a0a188c37884e4952b22744284a9388ee0152548c76f0a1e1c5253dc46d14f52a3e30085ff08f21a0c02a4a8789362a1a546c6bb093601b2545c6710cd12a260eb864b0c45217644e885c950f096c0364a858eda1d6a541c1bf03492a0610c832c94ff183453ec1f110a222743f14a7b88de1cf253cc215065129de2ef86f694eb1ad43b3875a94e702f405d8a6c94e30ac43068a6f8fea215e43a885694db073c0e88a6b94920002534c3950b461d8a533c1290a6929961fd849e94c702d41594a6183960ac252fc4c1097e005252ec55700a9296e28384e494b31d943af47af808605f43d7888d0fb51eee3dd879580861e543d74a578d2e18323c7c78f0001295600080430f1e222c3d64a53913a1fba528c3710e95293e20984e0949b1024525c45507d9292602c8793111a1eea523c7bb00b1291625d84bd002928fe51f8a438dfa26fa51fca3f13420b543848a418dfa28e251fca3f05aa1bf44ca4a3f8e1228f63188a378dfa276a51aca35146e06e44c98a3b85be25da51cc9db0c62277251bca3505b20b540dc897a946b0b3c152462d8c5a284c50d862b144118b63168a0f0c622842316c62d0c6e2862518ca31146728cc4e984f313ad28ce27c84ef13cd28c64ef89ef09da2822517c6fb0dfa2762516c023011604ec095805b00a9) (ReplayFast.packedGroup 6 0x2d7c17f892d126a24a40e5836b0c522f6434f8bf98e9e18345fbc8a117db220c42a4bdd8c921c425d9c6fd12712d8e1b887528b57011445880cb01a2029a1dac06f009201142b385850ac901be49c805f00b62fb4024804500de159c2c4856480df2d8c49c8bdd0ad201bc5ef8939076a1d945f18712876b14441678939127a250c2768927050a0a1c17d892d126224d45f38bf5176501be02d805f16c616942928939127a250c27685ab00de15a437b86fd0e0625444a387650bbe2fcc16782fb06020bac49a8927125a02d45f383b517eb20d442687f697e719543894bf1801e00442f24bef87ce0f8421f4b63927216fc5b145ab80be016c02480450a46159438d85aa97bb24e45b1cbdd17bd22065b1888097bb017c02d8049008a2f742e085a90eca159a5eecbdd0e292fb62d485ab0aa62fae380895497bb24e45ee85c117c61c425f4c26b03e92f8e32a8be18e06251a5eec939127a15a429e805f00b6012402289430b52159c276876516420c0417d892d124e24d4477c0b502f6134c41687a5115b210c2dc479d82f616e21dac05d008e0acc1ae836b06be2564498872317c901be02f805b0092011429085650b5615843b485bf00de0ed230cc80510f90ed6376873f0dea24e402288b10dfa1c0c4a889470e2222ec2fb82ab011a029a037c521009201142b085bf0aca016c02f85ab0ed22f7449f86f50dda24e449e85690a7a0ed45f0892717c601bc38a8bde80df1864417879d10761fec19788ef115a01bc1a88347126a24c45cb86fd062625441af8be88c3313c43ae807f00f2017447984d309a202d41fd892d059a0b9c0f4861908852fa6175892c97cf02d42694be584360cb25f1c05b11e6024c06b4be1927222ec5ef43b5876a24e25efc6fd12a10ed637e83b512a12f76009800f0a42012402285610b1e130a1dac715076a017402d834716420e6a5edc26b0da52f6632d894c97af066c37b4bd5898204aa5e9c32f0e852f4617f8712979f078c3134bcd83c6188a5e5c71d0aa61d025e4c4570a752b8e1b28ae2978f1c6c3b3873e978b1c6c3b3873c97871c6c39e4813914e0eb43d1c7a310252f06353860a977f15d43a44bbd8e461d725ddc6ff12a92ee6353860c976f0b941e84bb585c61c225d9c285125a2ec605a8baf86be0aca5d6c289051600525d5c6450ee61c4a3f7c7ef113a1f325d4c70312712e9e3b2873c974b0dac5d1c2b115561fca5d0c8a10e951e4e44687928f771eec02c4461816a0ad2227c66d0cd211842274b9f8d4e2bd25cec17506d20ec25cdc2ff04111eb63d68042973315a42b78531127d1e4628589508f1f1e443c74b97841a084428d851902260464226844914a9296e37680cb14b52e561b2874e97270f7423583f89723065c15f82a895af024406a435586aa2b5a5c7c47508e217f25c6c6b303c218825c4cb891717156c344873c97132c3c39e873f0aba2b5a5c3c75b0ebe0e2c5434b1d88322c725c2c47707f12df635986e696bb0d4c344868b16b92dee46e88d916df176c3004b6586a61a1c3428b5d94ba01545acc3550e810d4e39e873f06a629725abc71b0e3a28a42b789fc96a712e429d853109d2023c2ac812a94bb156452e4b45860606140864b4386a20a9a5a0c4110c3d2cfe32386209677051423d8b5c96730fcc3004b3583a6081258fc411163b1ac430f4b05807e0432581c56b0b712c061af81bf05612bfe11b805495eb0dac3a54add86021c4a3e9c7d311c52b6632a8718958719bc36a4aa18caa1c5a522c57511bf0dac3a648d38a2222ea467caad09a1230e441883091770c0438a47d3803e22cc288801f11661f4c45bc3010e2d209e2888718900b227441647e78a221c523e9c8c70e06195446b47c38f7e21ac40247a18372194c2ff470b86b20d5c385479b85ee2b72385c68500a91b26143833b0549007e00f8aa081cf01643cd87c281cb1d441d886c90b75007e054801f016a22ec3d080e701ca2df43e98b1515360d7438588c30f061ddc3b888d311ce2dec475470b837e0b3c16e88b703ba236c467835d0e162c0c47387730eca237c475869f0aea2dd444d88a10f4a1e7c404884310aa231c2dd860d0e061b3c46b83af065e2b0a3e9c2cf0e2e22a458a8a9b050a095c57388b705ba230c1db82a5032e19240f447a1803e02d445d80a901ce209c3d088c305de2bfa3d0c7a102f62c5c46947a18036006407987d30f421f9c58e4827904e233e58f88d2904f22ec413817b15e9209e00d801901e61f343d2889b104e230c3b888eb16de2dd2413c019003603cc3e8879f101a1f343d2889b162a0d741d68b7511d61d941c888e7066a22fa074c6990e91007e46580a9003e1414074442796ca132a074c0e911860b3c38b80df0c92198445b82d7160222ea074c8ad1152005c16982dd117622dc58a8a9b03b2075452284e509c612640b5806c803f232c28280e9003e2d7c461401f81d2232c07380a9003e006c00c88c7160a0d7459a88eb084e234c0bd80f30f9e1e7441384cb0a9a14fc47388cf0e362b6259ac0a901ce232c0748b0506d62c8445d4b05918e2c144758427166a234a213c8ad1152163c27184e70dda1d7c3ad8a8702ba109a59ac01f003600640bd80f30f9e1f443ce879f104e203426583ad0a7a153429f832f166a239a582c7110c92198459088db116e)) (q (ReplayFast.packedGroup 6 0x5941934b3b8e7e2cec3a047b98f72016265cc22f043532de2c7875e996b066419247b5808621043da4cb38af21342658c6f5064d32be2a189d4995b097c10447938f260002644cc890b7532ae35389e29953019c10d4ca786821cfa413c661104d041601f8104994b094410d4c958456086a642cc951909328e0cf819d0649328621a8600982f1bac37985df182d327e01f85110219327605a8962993715d40744c99955a2f9a64bc00f052a023c10d8322992b1bec37f89df0eee27823e1c1cf0c190de635086a300b21f0c1bc4c9387e617f2629c29518a5324620584e0991f16643b14c8d89721bda645c15b02720622607c6570e2520c6441883109a521466078850991312842214c878df632164ec8c8383721b22640c89110dd31fe1fb85fc95e301643dc87a68d1f1a0c578468d8d1a014c34743b5812e0ed263ec6ff13c131ee0ee82c490ab220c42a860c8c7318e45ed4c7994a21d2c63bc365132531d60f182cc979b01440278690969314c411d813d14f601521cfc4110c450e761cf8067073920b6169817b17ce0eb45a4882c9557178c5e646118c222aac42a4c738ab6157402a4c718ae616ec24184d098d305ac1d04c638eda1c4262dc2a9054a051c0534c55804e1802628c76d0f49311e1a88c46989b0b445efc35f05612eb632e8bd08f3f072c3cf860a96d300d45b44b558d6e0e4c3ae4a5f8c9e1812445c91d00d90fa629a853707d2115a3dcc88b0f71226e1ee84568e17236438545ab8ec61d6c1c0878c8acb0e44166409192722f842b280910b56133403f807911e6017c52f479f94de0ac22b2c53d00de02442d58c6b0aca154c4a189390f3e2534276894b00ba017c3608697157a25642ba87491136227442185b90a22249c0bd8935153b1ddc54e4abd8eca30ca3cfcc6b0f3e24e252fc655088a110c1f9841a945b22c44798bac9053220c41445ab8c9216aa3fcc28d0ded16ae49c85ab17d602442b2807f00f2154c4a189390e2213b43b2877312b2253434c857517bd16ae2d585db189916ae02485ab008a142c2b345ab927216ac3cfcc2b17c1185641a884d114a1d222d5c0910aca24e42d58553128613ac02e805f129a18543b289590d8615d434c861f0e920fec46746158aca24e42d5871d008a22c447987130e06251c18086150c0217fc1f9873b18aa1bd426080a70555185614b81b314be1bda2d5c63f17c1024649e8bb312a2141402e8c6b1766254404887650aca1c7449e806f0972017c3ad84e10e22185c32d86c081232ecc4a88091164224f403785650972138c04880d118d61c74270879f0dee16ac39c8615057a0a9a3e8c8830fa11e7e62d8b551579185602d804500be0124379879f18d20c94095409192b201bc2b2893d1766254463584b909c20fec271871d00f601e402d8047116223cc024892d18a224d41b58c710ee625343fc87170c52024437b86150f221a644a58c63114502460488ad7021e0a1c1448a2d002a2d561f1853a8ff325344ac892d01520b3c15987f9102a229c6018b55129531c6496806f0aca24f425c8bb312a231ac27184e118a224d41b587150e22300c167892d129618a41fd80a90cb625341598a6f1701314638e805b11e6017c02487770e2a0c1c6284c6f8ee21c52634cc690ded31b6380893898d72fac49c4c6987ce2f223cfc05d008e1e7a633c7f30565319640a87f898c7215c3054c61837207fa62fc05b008a317604a812a957b22c44798abc98b7016c022828d052204aa62cc5db18af0a1437b4c55916223cc5d686f698a7023c1934c5181aa313e008808f179115962b28c4d9752251a625c7670d5e30ca5efc7491142220c4188bdf09a13126268860b10ae20ca623c3470735203e439880e988b2e5c3344c438c562e045fb874c988315bc0744c3f97ee1d2261ec6490e2d30ee5a38708987318fc31047918d321d2a2b2c791009201142b24c378bda1bda3c8c791186b2ecc4a846198c321c223c8c6550f2130ce38d875a90e721d443947918f22011402487110eea1582618c05d00be176c3604c2f8c8217f2616c28b0ded30ae33f807f00fa1dcc32786e89853176c0dc86430c01307e1b2874a8f23307c5d98790984f02d41698be706d62fd41594a9d80fa01ec17d8a9c984b003c00984c298470acc53982b08f7b1ef402c4c218c7a17f2524c001038e292260fc0450092158260ecb6d0b7122060bd85b911021c22425c84d1095306e14386f6983300440948bc8982f086c1924c158ce61b4a609c6d11823226c607c89d10d93036143832698170a4c10d4c098d2e182a5fdc32f0cde1cfa5efc3fb08851e7e0d1821a876b2fc437b406f8092011403783b50b1e16642b043b5876a01bc49c879f17be25325f1c50911752f7e37e89510ee61e9632d8aee8f3f2fec0378943127214f43d2892d17be256449c85690a0a300c4a5869f0e9222843cf885517c601fc03c84430e2e0fec1798c078c1618cc49447a592b224e42b487a4980b2a5441247a597be1e944a58c0380fe01e4600c4130c92141422147a58d3e1d24450879f10aa1e9437e895118022b423d2c69f0e92226c3d2884317be0c0417d8927126a13ec3ce4c018c5219844948bff839618325fdc9590ad216fc2e08bb312a21c543888bdd17f6252a5a6c36b169a237a5fec8a10fe7220c3f94bfb9642) (ReplayFast.packedGroup 6 0x32be2a68cae9ab7002c40a4afb801620ea077c84b0b71020e04184d2803f193c55d401b8ca22dba00cc01b0032007c07748cf8972142469045818b02233c57d4d598e3a1d0439f868b14b9355e3238b709aab15d42694d538d32281a6a8c50509c5353e01481ee9a9b14445884d4b93a20d7c4d34d498a1233fa122c4b9048a078c27485971a6909160f184191a690906120824503e1351e25c80cb1a8b141c2714d4387de180a1a9c71d06a535062828bdc9a7f1a7c4e44d3d8d3228425acc71d0ab22d62695c3071a5534ee2888bdc9a73141422242638da61b441318cee9a6f05d41d64d35801a002401a4d338bb618f42ff4b498e3a1d0439e8b490a6934c624a889a9a5f072c5a64d2d8c822dba695c5090e2934a62a7854b0f29349e2828b109a4b252448a87ba9a4707043dc4d218196138a68fc1c9038a29aa68ec26b0755346e06582c69a3309ac4784d1783962ee268ac74901d2344e3538a189a23195455d4d0f972e0c4a686c14b0ac1342e3d188a69a130dc41594d0797ce2682682c67f0bf9340e1ba83730f753406322871299ff0bd438a4a558232295267ec07700e616ea3f3c2f50fcd24fe50189e90ad627da3fdc93f001a002400587fa915b09ac474481b900a05ec45644078f8e21746224001805e121c2038001103533ee2b589d299ef33dc67c89f50af2279a67cc56f0aea279267bca0d13e615ac5004b5796ae282267ac5a10b460032679c48f0932110a678ccdd07ce1392677c4a509461eea26bc0b509ad33b6676897705c62572676c2db05b2256a675c165025933a60af818899cf095412c81a499cb07843134ce38ca217f2670c6470c3d337e24c849507d9337601b803309c9336e0b480da990f126420d4b2598aa2c9263bc36506e2264a62ac74d151a31da60cca8d01d226825c4c6970ccd2e060b2812a96cb017c02d85a8964b26a446f89908cf319cc33c8a109593009462a4a8d86e21d32492c0670b51248601280230551247614486f69233019403085a8922f05a406b491397ea0ad2487c5e10c3d243614486f703360a92485c2a7055a0a240de4907920e25dc169895a920f0b74168895c9207259c05a89989203034416348fd80a204aa47cc037006a189a47bc2a9054e08dc0de48f386be0b441d548f182f60b741d948e986be0b440e582b111a32d2c1d548c185a2072c0fa802909ea2f9a457c77b190d22ae3be8b88915318c4564489d8e4a3062449c71d16c922363158b80802b238400a4883919a224a43dc8c9111921ae4628882909b22f443d484191d221aa41fc8d5109920ee4728840907323b441f4835916a20ea40ec8dd1071205e46c8834902b22e440e48079182205a3fdc8d110291fb638f8b2480e30dec546406d916201b2020c8b1100d00c645787fa804300840184017802e1fb201ec021008100a60388028807701c401e4029805200ea01ec029007901b6455806c801b0034036400b801601b2004c00900d9005648c80149127242c00a488d920e0052441c903002921ee47e801490d7248400a484d921e0052420c91d002920fe4928014907723dc00a4839922e005241ac9130029207647c8014902f240400a4815921a0052403c8f300291fee478801480c7018c00a406180c2005201bc037002900d601a8014806300c400a47ed91520052032c065002900ce01980148087201c0214001900e000202cc84100b11ece43587b28f3321ac3cc479790f61e5a3f0c87b0fc11eae43d87aa8fbf223440e47c9911a1f223dbc8830f6d0f6644983d8832b224c0ca40879126021a3ecc89310751f5e44987fa8f8f227441c4247902a091a3e2c8150fad1f06426883e8f7f213441a43d9902e0f62123c7ed048d06563ef819482b31f640ac40878f8a021a3dbc7c7010d01663e080588f671efc02c40438f6e010a3d8c7b100851e663d9804280031e6400047978f2e00021bcc69f06f12d4e38e8b5294e700ac5394a6d805a29b266cc71b0ded2cee03d8b3a876b02541da4c4f8982313a60cc4c118312e1e01b8b8696cb1dec5b2470b8cfe1c2a5c8c28f1721327e38f8740904f0c244134c75851e31d25c6c309193d2c961438b24965b178c5c64a8d8e3e2cb20d4c037151905f6039817c803b00740d440bf805602fa202c02f0809101e0178406894f01dc2534a758e3629d2544c5e3151100ee00c803a807b006401e409f8036027a66bc65515a1329e3bb8ca699ab0bec3644c8385ee320a5c2c02717092b5e0198ad6883700dc20d4a698e4629a225bc07f096d029e01180a684fb01f413e427b80fa09ea140c07d05010a0e03e8282830f01ec0c3418d80f60632020c0310081063e03d818e831301ec0c44a87806e2a1a06ac03301a9035e01980d681b700cc06d40d9806603620f5c03503d5079e01a81e681bb00cc06e427f80fa09fa0c5c07b031507b601a81ec83d300d40f443f9804e0fe20dec0250379322e03d8c8a913711ac44d4b93804e2e4a669c6570e2d33460d581b504352e8634c8ba0999f30443a54c878e3e0d0459d83d0990b32144ef82f7190d3216642830515b5329e38f8ca6999b188c0df8ba299972f9c4b14cc98df6277a663c4e913a533163578bbc90eb0f6c311486390ea218a661c03f021d321617b8c8490bf224c42f4cc18df2278265fc4ff12c532f61fb86049977))) (q (q (ReplayFast.packedGroup 6 0x22c6324843e8e1702a41ae82c68c6f15e43a645938e361d9c3af404d8ad6134a025c7770e25009e24b8456804b093413f402384ae07a2001c8c911ca000c5648023004a0bac154401b9122202a003c6510c09001617382c480072b244588023000e00140018025009620ec2c988e10c6e2364155801b117237fc3858de48037001c00180050036207431b88d9009a22f4025883b11ba13ac4908dfb0e1221f45298a60803718dc46c859311c2009c012801a916b2fd426a4637800e0014001804b1bf1164e2c988d5000e0014001804b10762dec462804d117a237427589211592008c012863705520aac384832f10fa222452987a305660eac13588b905fa20d405a85011105164e00380050006012c41d8b7b118a013446e84eb12422b2401180250c6e0aa41558709065e22243d183ab075a09ac0bd88b51171013600380050006012c41d8b7b118a22f41af88071c1a3792025c8dd09d624845bd88c5117a2b240118007000a000c01282a905560bfc180870f065e205441a804d002a09ac2c9835d06be0dac025880711da2354706872302f621043af83b31bc215a407788108b27001c002800311ba36ec5bd88c5000e00140018ac90046009415482ff102a013400a826b060220d4155832f124222f405a88d10565013602688ed000e000c00288dd1b76164c46e85751c21164e5bd88c5117a0dac0038003000a2b24011802505520c0441a82ab065e2374275892111be228445388c30f460eb40bd88d50a062f9c466404d91ba2b24011802505521c3c5bd88c5117a01340038005000633141ae835f100e1c8c5de8b550ebe164c6ee4cc5800e000c00288dd1b762374708800700060014662881d117a2b24011802505520bfc40a81cb12420c0441a80b5056e1fcc6ae4cc591ba3314708c50b11a9331645e892111ba2b240118025055238444668007000600141808835016a1c3c6628c671abb2034155832f16f635744624cc596f6231445e8007000a000c1ae835f198a201a708c50511b9383e45080b50fe60ada706cac9004600946e0c347055523765bd88c5117a2b240118007000a000c01288dd06be201c15583471b822102025c003000e001445e8b7b118a0d7c403836b11da1c8c3b7804a91bb248446e4de789e22f9a46ecb7b118a2b240118007000a000c01288dd0fe6203446488e505520aac17f8301065e205441a83ad075609ac0bd88e111aa2f963bf8b5091bb001c00280031bce22f415881bf056602a45648023000e0014001802505520bfc1808815106a072c05a88dd152e220a522c77316c116564508a448b2705945f2406d87260c92025cb7b118a22f4564804b000e0014001835d06be1d7c3ae88070b2616542c4806c9c17086c1954de19bc22352036cceb00da382612a832c9c0f1e0432d87189c0b1e0c28587189c07079c3134dfb804e009431486351bf50dde1bb8e0181620aca6ffc027004a194c3024dfd8f3220026fbc6ed0eb537d605e84d296f7001c00280031bea37dc41d46378c52009c01286370c622dea6fdcb6f11b937d65648023004a37d22e9c5010ba5371e0338dc69bef001c00280030df237dc4204df98df620ea6fbcac9004600941a882aa92432b2416789209beb0bec1544df386760c926f8c24f04f92e1e3b58b86826f0ec409b83aa97a719bc5e94def8ed61cfa45ac2fd116937b62c4875e859707641c182ca9bd720ec6f4c6fd10f52b26003800500062b246f3c83b11931bf44644de58df221026f1c6fd1075378600380050006153443d4ddf8f5200a26eec6b70d6a01b26edc5031bb31e0c5af4dd7837e02a454b4dd58c461acc0f34dd38cb6373a6e8c7831b9f142c38848f384d623ca6e6c7830a162d7a6e5c4f1184d2b264648ac90caa372a564c6f31592372e38188d89b9319243104dc780d21b026e2c3810ee21d7a6e1c67b0029370638088c89b7f1c044204dbd8fee1efc5f34dbb8a0a220a6dcc15f031536de2ba8b249b6b0d5c3a087450dde08e41524db38cb61112246c3e5091a106a6d8c401080629aa6d7c35706b20152549c73f0e7a0d5c1ac8a9295ff1cfc39e85ff02962bfa6d6c4b5088536ae1ed841a9b530c9c116832c84870cd445642138486064c1094da7981a0cac1298cb89b4b06e42ff4c1184d618ec36b4b95972a304431c4da382be061a6d0c72307220c926cfc9430016002441f4d9d85d60b126cdc2f90d9136660b080d482af055c523401f8f02007a6cbc00b001a00ca6cac7831565364e2ae87409b232ee450c4d8f8f062c3e2858b108d4b01dc03a86d686e70dcc352874a80f71a24587406f9b1e01ec03f806f0bb1363e03d807f0bad3636466893d13ca362e38e8b5c9047129c02188229b13227c0744d878c8a1c5a6b0c2dd1ac1361616e817b0761360e1b888a8838b0714306426784ce360633b86d29aff0d946ae47b38f6605f26bec511154135ee32a85fe9af3196c38b4cef80ee33ba6bbc10b021a05040c54d0f8fae1f646874c3d8a2230f2527c505149d35d61b2874c97032e0429c4d738cea1e523eec7dd0a6135c620b883a9adf13046b6c2910ded35ae2a281130a3535962ed8d649ad31a9c50e4d6782ca02623eec1650a711ece3d987dc88cb16ec23285b89acb19045b84d638d3227721bac37506e6291a6b0c3651abf0cd46aec17b0759) (ReplayFast.packedGroup 6 0x17c62f85b90a9a14fc4aa87fb0e3a393a62fc06f128615d462f89589d030a4c37b4e4d96da23b262fc06f1286017402d805f0ad215ac3fd87211c9a317a73fc28d07220b12556caad16e939f614280cb05d20b2273dcba9128e19fc6354e79850a2ef4618800f1c5939de3278aa882af1e540ab4e75866a23ca739c2f51af901f65d489470cae01f403c8b9b83722e6a738c1b905ee0a92737c7230ded39b6320862095fb0c2457e4e6b833206f26fec3470e850cde6fe83369cd301bc4a184f91271399e0548abf89722afa732c1d50589398e16f870895b70bfc56d4e618e361dac3f44c0787f601bc4a1805d00b6017c49e841b09a20f941f18c06808312f425d8040967f1abc59f4e5f8d4e294272ecbf70ea108a6324804a844f089c11483b295a30bac5684e5b850a367272cc71f0ff135562768d549caf065c0de4e5585a218bc0e5860d10b631945974e5399321d42728c8311141393e72686f6999f1a6466786389c9b130425f80409c9715bc46f40e586d620dc46187a3108e228407245959186165226bc57509ea298c5fa84d680df01bc49c4a9384ca2a4a724c0a91629391e25f86f69c8b142c38b45838166160c2694e43898204a4392853480df01bc5f54c5f8d8a14d437b828718bd0ee637a84bd077101be0378775186939061b58a6280df30d4285806e9c7f0f7c37b4c31855202245de4ba78ed21d025ccc2cd03f60b1a362c6c518692d96094832a8d8b01fc03c805f01222e645d489470bb61774282850b0caa24e420d843f0bde1b145b28beb0dd62e9a362ce3f1752251c2ed894b0caa01fc03c85dd00be2e64282841b087e17bc362894d0d2e30c42f980911272142c4a18511124e1bac03e870112aa2af439e874312b21c3c3bb832f0e92082449a88a712521e8c68c4e3f9732142c4a18505127a012402f8ba9128e177422b80910de21bac02e805b180f15a42b58e3e8d8b01fc03e805d00be1b8c374876d0d892e665cc893897c305ec60e4b9997322f825ddc3e107f12e665dd809100be01242ee84570e02255461587750eca25344a18959173203a44508bed0bb6252c34b807f00f219542218ae707f6301a5ccc6f10dd62e6271fc5310ff52f66094853897771c445ec87110caa251c5dd86c70e220244375804700921cf42f486909c7b328c0f34e3b854217fa71cc10f021a022406e4e37888636ac2224e3585e61c4a719c3471c630a1c1924e2f8ce2199a716c2c900460b1a712c2a9054a051c7124e2b850e0a94714c343068a0152713c2890bbe0aa415285ff0c02051c23c8e2584760152711c293052a2132710c2ff060200f270fc03d087d38763e088a49c37096c1d280690d852b0656086d29c33130425f884c9c2f11ec0a580549c2b0d2439f4e138e3e1d0439e834b1705384633a84490ccd38361c5875e9bff1dac38d8dfb8d760e243ae4df9925a002c004800d109937962ee85df1099378e3bd82790dd137763108ddd0c3d378620680369bbb10340f180369b771bbc37a876309d2059c06a4db5924e002c0068009106936be252854b11d905e60bc854f0b71365e37a82c50592059c06b448d888a12342204d8b94c227aa6aec2a9011a2ef2549c2690f75000e0018a929ab3000c6d74d358006365a03dc00300f52bfe0018afe9693000c5a44cf1800635621a9c00306a533760018d34848b000c12240638006018a48cc0031231018600180608067000c01940658006019201ac003006931ce0018cdc806f000c01b48f9800623e2630c00319e11a3e001868e98b7000c6394bc38006362a5dec00318b52e0e0018b8296bb000c5ae48ab800622aa1aac00306a9224e001889294bb000c52e4a8f80062a3a02ac00300a92dee0a5813f06512cee2bc8748961708cc13f4ab7827a04aa457c7790e7903fe07f87771bd507f60a480a681ff000c457835100c603fc0fe82f705f209f4027823504621cfc37783b9814e0aaa0fec00301fe22bc1a8806300820ee40fe86ef0e7e08d423d827d00aa1a440a481b9055907f6001803700c6008402082a5054e08c40a4827d00aa07f40dc8b8508e610fa1dcc00301fe22bc1a880630e8236d4377827d054a07f458581b916f620ea07fc00306a2018401a803300c6318407f87410dde2adc5e140ff800600d40198b3b01fe0a1416440ff80060d4459d83d100820ee463088af00c2018c5e1873f00f611ec3488239055a029c07f8b5f1bd52cee001835100820ee4630806100c60bec172883b17862ef439f43b998c20d441dc8b3b07a12f0e38d8bc287730d441dc814502821d04662c6ef054d31861a88b3b07952f0e38f83a4831305140c448af915e2cee17d8dea921704fc09648af800601043bd835100c200d40198063115e09e413b890b0e8a1cfc38f86ef178621ec15383cd0292029c07f8b5f1bc5242e0018b830cfe06f448582a502921bbc3a048af80061dec1a888af07960f445e18b3b17061bbc0a082a697872f1c39f86ef05920e92242c2f718c1055e2428156977b01ec5bdc6fb102d2b2615382ab05fe06f2490c3bb0fd923b62ba85b691cb1da45e142418392090430648e1816a03b246ec50b17b9236632e871891ab058406b48d18af203a22a4ca470a921e522bdc0b30af6134a466c6a7183d232606982cc918b215c52b48bd894210fa45cc57909a5)) (q (ReplayFast.packedGroup 6 0x6f276fc23104f93b760d982a89db707941cb82c49db31ae435d89f499eb33d425d84e89daf103c2734c8b967a1c22605c3910e461d8a399c47b0e661ddc60583cf079605141838055045e0ca41928c8b02b60a542a9812c981711ec399823500aa04fc5bd83270492302a76ac0a5054d0d3e0ee82c8869b0d3c1a680549da712fc260881c9da30bd4179803c974f1c6c5d34da385ce0a1471245d98bb2368c2e74ecf8e3e1bda116c1a5054a08b410e4c3f835a18025dcc6a7187e2ee2766c26b1b093b2e0d582a49d931d0439e86858d0a3562763c03d08793b1637a81af06ae0aaa761c6bb0eb93b06195816302590cfe19f833d00a93afe32080789d7b1d0c75dc34b0692015275cc7671c253ade16881c3165d3ad63ae875f04aa12740044eb3859e0aa270bca090a7e27f2020c0411c2d38860208e209c4b01047124e2b808238aa70fc0411c3d384e0208e129c4f01047134b8780822e1a001c041000535660208d589a6b010469a407b808201ea57fc04115fd2d260208b4899e30104678435380820d4a122c0410489002e020800a80130104004400d8082003267ac04119e91a3e020868e98b7010462d4bc380822f0a5c1c04117052d760208b5c91570104455435580820d52449c041112529760208a5c835301040d44a8f80822a3a01ec04100792a1e0208a8680ab010402a4eb186560c94757c16312153ab6020805b0012003400580370c493aae17084f70e113aa638d871d14013a9e2ee85df10753a960208d590e7e3a8e11c82aa95f701040068afa911701042ce859f11153a8602081b91b4a180423c8e249d3f28941b589ca9d3b266c0e58a049d370dac1594e99897a035274bc77f0f4938a60208e289d2b052c1ad4e93847608e41564e918082192421f843b0a2200f2747c4e109d2141c06a4d5b808200346ad4e8d8082356433f8c7e92870104164862312861882745c4971d1312e429d8abf0a623a1609f8ba89cf71bf44d14e698112035272ec72307260c9412a8762997705ac65d4e4186d60dc44e78cd5137538ce3798623121e36de12c81e69b671c0c4f04db18522003c54d82eb011223da5bcc69f1cba2de2403c36b0ea11f2e06c816c8f9301040058009001a201a05fc35f05aa308a04fc0bf013e1f243e54da182920a9a46cc3050f0223626b3c6f30de205a46b34aa58c9a2a926ccc0d10599349635d8762975305845d44ce582d6339268fc63d0c4133960b18ae899bb04941954c6d958a0d745514c6b8d6a1d6a077c17b01dd31860ba8cee98bf082c3344c4783ae081261ac50309c130ae3538e54980f010432d84b50a16381c2e78307060a00f46d9844307b62e12601c4ed0ad616da5f5c53b0a6204fc0954bb3809e159a5d4c08f02552da6020875f12861d6a4fac041001234d2317c60b0c5e18ac4c44547995e275c2a389f496ab11b422b4b4188d214ec298813f08e6159a234c48b08d212da54ecb930a7614c409f84770acd28b60ec82c492b32e3401f818b0282042a4aac25b0d812546285866108752536020800b001a0024420494b8882110c23883f8928f1414270494382ce2a1a49ec03f041124e601f8206926b096402dc04100b524c61d38db692030b4c720488189fe220235fc29112011af6020813b00a9158e35e806b0d7d157e2af80510ac524b60178db0925300b468f492791b63492440c2e1110115ee278857a80030f5c00048f98de2318246ac5e319c920b63918b548e171c7c71942cb85da0b2a362c28d1b4103960478d98812301040058009001a207203fc4990c92187a03ec04100160024006886a80f32d0402f406f811e235202fc0410012003400588f880bb01045b4405b80163372024c9e1145635544f840478682327a020cc35008e01f449480411cd21c2c168892c808330d40208047926a2a74635404586e20ac2020cc3500821bbc734805f11422d1c0728bed11862ea44a380910e160174416892d129601142828511127a01bc4938e8318be2f9a022ce690e1624b403e8929039601fc03c844307f6183a020ce6900be22845a380e511862ea44a386c5008e01140248bb312a2017449883f3145a016c66b85050dee0c043888041036617fc73d83b880b72ecc4a8805d1cd21c2c048805f11422d1c07288c300fe01e449e8c0718da110c4aa851100b6249a498c09100fe01e4222843f0a0a301a416c05d129601f4416892880bb39a43858ba9128e300c02e482d9752251c49c8633129a30ac5f540e59752251c31486550e12254202fcc351d0a2ea44a3805f00bb24f40378d7d00b901be49e830100bb249c635805b9752251c49c8091125a39a4037894300ba016c615894d01ca256438d87650e820cbc1a38c4712621d7c1af85691059039605a817b0aea03946aa405f9752251c32a8e85125a01bc4a186c500fe01e402e805b00be1414388844507e628b46358e4f0eca1fec72589589cd32ea44a3806f128639a44a8893909da13ec49e89270602335a742cba9128e3a142758e6912a20bac5504e878e8a1c6c3c54e858e1630d2727c71d19191c2e1428ba9128e01bc4a180910caa01f417589390e2624a466b8d7d127a249c0bd8e831c9e211c42788c30f4631b44aa8c2b0eca25344ac826b1aaa1c2c6c24e7b9cf61cdc3494e83801e06cc5de4e4f80de250c362805d00b6) (q (ReplayFast.packedGroup 6 0xe6a7cdc5350a62058c44d8f9980d60e6a7cbc72111fa17e42f581fb07323e5c37a84c11f2a14cc7a6cf4f1e9a04aa7cbc6f70a6a14c404a8f9591360f740324f93850a0aa27c8cbfd0ea53e3e2cb800d001231ca33cc6791ae93dbe0348f6e9f1b023c06b4db385fa0a9a47ecdb311f93e2e63989189f13192c7014f87801200527c2c0331c593df678c88409e5f072c52b48fd97263d8c0fd8f7d1e5e3ca447e83a119921ddc39e4f79850a2d0a47ecb931ec63e0c47e8f790a653e0e2ce8f818a623dfe25f84c100c923f6006800911fa0fe27becf2f172607ec7bb85391e52019c6648649076a2adc3a14cc999923dee38186fd14253de63ac873c9e9f022c7a74f77897e1304031435b80a2014c1ad4f6f82d6058c7bb4f6d84d6271a7afc6eb1ebd19e66858d608cc719e47b68a1483f707ec3318f6f0bbe17e47ba800b024e05ac7bbc89b0a653dd614982571ee708640d24f7187260e540054f6f9b66198a7b6c67114453dae4c28a0f133a2a8c7b3cbf71a2d2e064ca89bf13b227744ed897d11ab1a6472a46638026003c33186eb0de217ac1fc8b9300a22e04298466383f6198c2fc8655113623527abc74d0e963d0c34f8f4491ab3d5c46a816b0016017412981a50dea1bbc29c813d0e863cf246ac533023e002c02e8253034a1bd437785308cc707ec210843300260fe45c98f6300a23d5c007800b0256096c2998f671e5e14e425c88d50b52198c6ec839d16421dd47944f6994561bfc50b46639e521cf43bc81ab0cc53c5e78b89e29ecf003c09585330e421d6439e8f289ecb25dc766895c9eaf3d5c7b1c16b02c614ce29986ed0a6d3d5e005805d1eae094c7afc6ef03493d5e007800b00ba04ac12985390dea06927a7c13b02552f5e027821c83f707ec035806917ae177c2fc8f4f08a235ec7af8f5707413d863808a269ebf1c8479e8f5d9ab21d0a74ece9d13053d6e25c84e09e9f2f5c2fc85df1af63d3a7accbb913b53d3e0fd8bd700d201ac7a783a107ee3d5e79e8f558e3a0d543a14f53869a3d4617282a49e9f2f5c2fc81fb00d2003c390859d1b3614c409586f502763d3609e82aa97af07ec03580690026003c1fc8b9300a210cc0958d9b074a0e845eb8ab30eee3ca2797c71d1e512f5e0fd806b00d22e4c007801307f201440958d9b07422f5c79e8f218e860edc39e4d9b8e42167429b4bd78e3a3c7a18cc6a7141d07ee0fd865b03f6194418c47878dfa278a18cc1fb05261c9403580130c520fe45c9805100a611c4323865f17ae1bc47908f2f0b0e12742968319033237f4195833b0f0d0c66149800f1b3615a41498319034a06fc7a68a2f1772286a790c59d0d6a3c825ebc7250a7214c418d859d17ad3d3651486fb142d2f5e149800f17ae366a3c3c27b0f0e1b926cdc06b00d20a9415580a71b360ba41d14f4b83962ee2765c2ff1d953d2617f82a497f3072c5fc4f47945627c42ba8a0a9e5b3cb44f44f45940a15d44f54f43944a27b42ba8a0683f707ec32a8db29e83287c4e48a0513d6261c4b68c9b1e7f342c7664f27944a2ee450c4db38e4a3c9c6fe8db2864328344f184ed13e507ee0fd87250642161c7988f3c86430c8479ecf231e771be438089de9e73277437e8a209e6f27bc2ba8a089e6b228c43986990da53cce2f186f69e631d0c39e83410f153cbe1908f1e9e5b15d45014f2b854a0aac17e80a69e3f3c9c78f4cc9999227620fdc59d064207ec32a859d06423ca67938db39b662852793c6ff0e022762792cf251e4e258c27a89d69e4f13b427889689e4b279c4e984fb12c93af638089d286431c9419084511d790c86392853706361d0a0fdc1fb0bf2177c2ce839105261c940358f2516e619640f581a5064214dc29a84971bed3c962fc85df0b3a0e041c8829300d61e3421984310c8219641fb85d103d6069418c821700aa05041554f23944e1bf44f041fb8b3a1c940fd831b172614da0fdc59d0e4a3c8c5b98663086210cc2e781fa9e3f3c7c51341fb83560a4c3928b93153a14dc3788321054a07ec0d24f238b3a004c3ab8b931e430fe42388421093d3c7e37d8a149e3b1bfc5134f1b94da0ac278cc6ff102d33767148cdc9e2f13e42778a0d0b0a27ca533c4c114cd3c560dc82f70559364e42f885291571df46c988aa8b230724355860c8b1b16442c68ef380163bca789c3570d0e1cfa6e0c2871b813b5602a834d1da9311e0d58c4689e715ac27984d09e231bdc144828b006d3c3e37982a89deb176c0eb8ef49e1b12f406784e89e1706d41564f098ec21d8c38d878c9e0f267433889a09e0b176c321862094ab044c52a4d1d85be3472781cb93087d3afe2ed8ebe9e0309441664eff83b20b3277ec3970732003277dc26f03fd16861c285a30b413be61cc80cd05993bde20b80369db3034c76c45a1870a168400448c98732232277ac6430c450bb6176834e88b30fb466f84589de700240068838870b034425e84e887070e1402e828505ca0e0c4fa82c89de31b9c36f823504f533d62d180d30732019c63a861d19ea13a425e80609ddf02746774c5f98be0c92776c28505ce31ea0b8c1710f753bae20b8419001200da441c00d0012002c4414ee9850a0b9c1a7403b8f721e9c01d4c8f8e42323a773c4ff0c76322c7664231840e0814118827e9dcb0a141738a2c9dc72ef4770c0a7009e) (ReplayFast.packedGroup 6 0x29c04484e71b0615a478b8c1911422fb437e8cbf1165360e7d98708948713bc5188ec50dfa278c4ed89dd12fa360c4ca43bd9992402479e86510cb219042a9855914ba17e42f583ef0c523e841de8a311486246c4a789b9143628844c58a09139a27bc80789a3202f0d5c806500f84d6072c168835f189a1fd43fb87f31626215c3df880d03ea2e746c28029091218343d3c7a70d461ee2521cfa10ab2297429e8a431d8a398c1ab900d201e026c80b4e639cc6402a80bc87f10fa2b4c52984cb13b625f46268994a01f403c15550159f760af2809c6f51f7531360e58c4ca0230a2c41d500f85120a2c6f4500d8e420a1462b84c11f6d402e37e897ca013332479e871d1a3334643a1500789721614298500586ca3472801cd751a7e1d22466ca05136223344e25001850a346c73c4fbf8e9a1a9c7fe4c1998323efa7e7cc3b11411e164dc8fcf0f09352e6a589bc95bf12e456f4fff937626c42a689aa9ffb26d41b289c89ff70dac4d44ff99e6e28a27fbc58b1fee14ca7dfc0e9136d2efe5df8c1f1f7e26c27fbc15b0ba909b6136823c9b070b646c14d3f9a7e272a7fac28505ce0a927f9c13d18b93fc64f58be712d934661fb8d5889ef258c4be8d19137d062e0c589ef13be13c44b8418b8316274c27b89629fdf26b44cb89c106be33027f6ca5714093fae37a8ce71eed3fa605182bc928333f44a04fe793ce15344e94fe19fc226527b6cf6d13093f967bd89de9fc702240194fe186be26fa7c6c54d140934d669a869f13422a344db4d35936a2a344cf42f19a6a076416282cd05e23e327efc49711353f764d4836b13213f6e272808918e52efe4e889c1177e27127e9c5311fa614e27eccf4f05553f5e1af89a49fab0dc44ca4fd382ca3d3a69ac0091a6a016c1664fd1941225c427d89de9f9f0dc44d14e5f9376287472f89a49f9b26cc1b289c69a2726ec1b289ce947f002409541078d32344a04ac107012a0f8425f8fc0812b28fc32a8b85012928fe51f8fcb87e633227e4c253049a08f2705c38d051a382a7e3c3a3156b05ac55a4fc58b323d6a7cec2871f3928fe04a8107170a17e43288a3f1f8a154c79e4fc58e4a3f123c2ca291316286c510878513453f1623b82871f6238ac2b3800307761e2a51fc095170a194432c86410bf217ac0838629077a0e4c1c082810e4a11dc51f855500aa306c2608e29047a37ae10b8dea947f0e441c087251f8213042948a3e9f87085c41d4a3f8dea28c423b8e291f620cac02a8217147e20ea7e0c72518350ef62cc83bc9f7f2efc4d64fbd96963b327dcc2a5055a2d7614580a6877b10cc2108f5a874b1ddc5ae439d8aaa0152083c10702d60254291839d0bf217ac23b8d7b0ca23ee479e8a5d0aa63564001878b09de0ef41d2825304793eee144828b18e53ee6291875900063cf2083c39d07e6041a7dacfb513c53ede15582a505d2029a7dacaa313b53ec60a4814b05553eae0348faa9ea70b9c7c94c05869a3c52083c39d0bf217ac04a84770c5210cc6bd84370842190432c8651020e3cf438e8a5d0aa630145ae8355077a0eec11e82a504a60a2410f4ec58dfa26aa602c78b000513be1428f52831713f42778964820f11dc6bd853d07de1c847ad8fb114ba154c51881071f42062c04d8a3f13be262c50d89a31442132c6028f2e831728c40c584c11d8a28fe51f8fb38dfa22144ee89db12fa265442b8f2e9f431c843b58b5c83172ad41cd8253049a356411e41078aa6156452e872108ee0e641c3839703163e8437a84c1020e029c6ac82e90549041e1ae81071f663b16762883a9f671bf44ee89d712fa258c4df8ee785c23b9a7d8cd7b1e793ebe1748f929f433e847d386f69f5b1e245904fab80d60e927d4c00d001225340058f189f4f0a3c14880649f432ad444d80091f4214ea55ac06902c6226c29d439d812a11dc5c98421170a2eec00884bf08663e84794871d0aa614ec0b58fa719920e742d4806b07422ad41d2439d89ca1bdc1608ad7073a1ddc6954fa78e3a1d646ac873e9f4304fc0b1812a9f3b38a41554f8f89723e3a59ecb3d1a393e6e0b18061098214d27b7cac5151935b63a18349069623f61fb8054812b23f432a80948f0b3cbc0fdcbf7154502560fd88fd0bf202543c28f6f1ada362c1f98dea9e431c945338f950a611e16392806b04a609347bb889b17b214e4031831b024a0fd43c24d8b801212545ecc72509822f626b6c72514ce3e5429884bf1bd5025604a8f9d0e3a3c8202fc6c300bd33064cb8d8b12fd22ce5038a0513363cbc4c142bd869a0aaa04acf6f11fa17ac0fd8095073a0e840358f7711360af438e87430a7204f46b6812a8f0b08f402a42bd91fa195404a88b303f63dbc1d08f7704ae0e7447e85f91f420af41748f9301423e6a297c6fd19810af62f58f6f0742095c03585a91eee0e7462b852f050a17e47d182bd086610c432883f30f0a018c2ec8fa5814602627d0c39d1cfa3e847d1c28518620b227d0c39d057a10cc21084e491673dbc04a83a100d6226c0fd8f770a621c747ce4019803222ca7cfc6731449025647e865501293e5e380887a812b3e5c47e85eb1ede167444d872103f63e7c37b8539012a17ac62b8f9b07353e7e25f84c11bd53e7647e86551e793e6e1f98062820f041c15e810e9f2f07ec3908f971f3612fc2608f7700c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf43148e7b1142229c5a387a3200a17a434485f71c9e389416782e903161c22802c6510cd63cf47ba832f0dfa25f44ee89ab200a26fa81cd03910fd39ee3358651020e1bf44d58c1f137d1e16328866b0c5239ec32c87849cf7196473d4f758e8633c42a9878a9cf71944083866b0c521bf44d5899512fa276c73d8bf717fd33b6167904919d939ee0838a511cf62652364c9b714a22682335c6511e7a1b2433785e900f61a242fb81250ab20d2c67882871c561fb46d3832b07763dd4105878b1962002c2c38533088e19aa658c0690b160fa2335c1071962227c42f866a996340ec6588d14a097218c4514cb18ad20d746588ae8919b3efc60f88cd0aea2702457c67f0aa622ba810c2850c060aa42ee85df2041412605282aca08f13a4214c42909c53b4e25c8c56985b3b4c616881c812b17d404a4e9f8e9a1d2474f869f203540ee083874aa073217c3335033a06628a27c1cfb71f0531ae2ce8c6aa0630c7c22a853a9e630d2452e46c9a06217b42ef85dd0de6194479e90391e6229741a48cf10f1603fc3648129077636a281cc5531bf940de1c7838d001540c679e831d1cae180a12ec293065a0974093800a96cb0a545b24e579bfa06ec52e4a67850e04a472b8a66a01f12fc29a8531024a114c02a4fcb8252299c6d483270a760e740a5846d0acd293652680649dab0be476a4afb80122bea5bdcb7b0acd388e1468e22873b15441ce4a49838629227dbc45500c93d6622a800c9767014c5d94f179f623eda72bc53b08da38a4615cc0d0656094c10d4a599d4e1bdc30184bf036620ea3eec5dd0bbe00ca18ec0950c921f7210bcf2d142d043e25f800d024e14ea04ac10f012a3c5c38e8f5914b23c5c7ac8353021e0c7423b821707f212fc3308b930e3a14ec2ac80950c523f2c5d48b151cae1c0c61589e29caf395c50b4fcb863a11dc10b83f9097e3c5c38e8bbb18353d6610b8cc89e2f085c7944a7994f207a210bc21707e63c5a6f4cd591f6d336663b8d4a886f25fc4f58bff132d085e32a8095063a3cf452e84310e4a043c21b852b042d10c639286f50a5236a210bc21707e63cf43288725021e025429d812908620a4c3b180650a4f018c36044318bd6336210bc655042d09b67148287197d085e32887250bf2043c18e8477012a3cf452e85590aa60d24678878b04da108421885630a4e0fcc392889d042d149e24f85270a5610da10bcde9024e085c0304de995f6002c6f44f2792fa072c4ca45239f3a0a1c11590368a4300dc01984e6886f14ec10b8da9052a3e52087c7dd063a149429185210ad211dc04a86291f96043c2cc85970b3610cc21086550cc219242728bbb13ea3c9c79483531c9e0a1421b8f591b713c9e7948a4314b936e650f898f13a2269c4de8f2f14de313221bc989143226840e58f2686530cfc194410f8fba0c74291810f20761d9400143bd93ba0a6e3818a10821f3f2c3ee831d0a4a148c290856908ee0254314903b14ba15642a983bd124a004c1f09039086610dc33086490fda087c1a98db90502000c6ac870d0dee08f414d8285021e3c947a090311eb228944ab892313e627444c789bd201e269a1a9c77706a540ee18e8477207240ec1fc43bd863a14942918095077940e632a87dc877b0ef410b8da9052a24627e5c65b0fb929e6128903894870d2453c47dd9f96290a1eec2851f6d085e149821706590c765218011097e0f741f0903b0e3a1d0c29c87dd0dee0c7455b50458c7226326f8c3cf1be21d72821c49d0d8541064cd854d132940fe143833b05f60c9412483ca84db0cfc1368054a07b05046744461932a11844b14fbf9f7e1d2281dc3f31e5140e6125823ca06f38a419250358e9a03a474f426d842a09b2819c9a306d62732416c76d105940c65068e9d177140be093832c9e6b3cd4074502d852640aa7a0ca1f1432406c7a0502b80c60194030805e9d3f3a7c4d0501b93920dac4cf4ebd9d7a27c27b5c85f0cd137ae4ce89c706d63daa6bdc2870bc606ac0eb8d7a94870ef41438725012a290c23b8b851c5217e432a8325181a0aac0948deb0d79290e1de87251bfa290c7944c2b93b625f44df8c2b13294006093858b0a65290e32a8a429fdb1c044ed4fb3932a1c044d24f7394561c044f14d7b9ee6002a521c3bd0e4a37f479e43bd9f661c7478b8b85077a1d0c1ac8d5908d60d5c197873d0eee1dd43b9870d1af6025431486610c92290c3248661203618a47accb810e06395e7e68f6a9487290c58a8d9d01522ea40df8e570a6640042b48f272052041c7ac80e91142230c5f6860d1fda35544f55029942e409e38189e2924b01ac4925025943a2854511898d139e23544d25019a03228aa811c1e5058940867f18e2ca03f26741b88f6aa03b395c1ad82a4a03726f450f8a25131e274445689a6a03326f450f8a25131e274412189a69af73ecc39083bd0eca1cf439f8b8514ba08dc2f58d7aa02b0bec6375009850a0bac7c986f7033623da7f3c6ff13653ece78b8f289f1b26cc38189aa9e2f19541de4ded9fce27c26c1cf8d143932fe15582a50602029a521c6f50a721f7462e48b38e421dbc6f643bd8c5233242fc900908663cf421086410cb219441de88b31452154c38e847700061e2c27787849167154c2ac8a5d0e3a11dc00183570f1613bc52184b91f76405415282cf05f2) (ReplayFast.packedGroup 6 0x38b210fc22d131629648398cc902123e844e6909d1372025451087210c52313c7f99093043e28cc29a853108aa3e9c7a7848b09261bdc76385ed1f5d2966839822d144233240848fa1139a42744dc80950e4218a437886f5098212fc41d8ced1ea63c247f99097043a06cc52c81a50d120aec7124ff39436268c8378a6f1e5d3d4e66480950de212fc11684c1107633b452e86f520e6371c7a686c10366339a70ac85d10d928ce849909715f5149e1c4838b15f508b68398f3d1992025451986f1045a371c2938ced14ba3d340d98feb0d8133b634581b10c0508b651984b90dea1bc479e810920e642746648fa1012a1c846fb8763147e08b4676807b0bee1a2439b8a9f055614cc1f480a508d2124c7634ced898212fc37a86f10e86180c0d9829d1f363ddc0198e2d073508b63788df7147e1c843b184c1097e1bd47d0822d03723e6430186890e6e2a7c1f44a3f94ba1cd40dd860294673cf40849073213a33247d087210c5228cc34a8dc720ce28fc5a48ae90a621d5c2238497126a33945188e150e862a7c337807b0bee0a1467690390e1138567a781111fe604f45d482cd1d8a385437e8fe099cb1c842988ae920ae426c1428a9e947f41cc08487211e7a332404a8a331b8e29742ab868b03760d5c30186f30bba0aac0138f4f0a7528ce79e810920e633246278a3f20ce42245194a9f8e8601ec2fb8f5294671c845748111213a28cc7d086290ec60d74672839b1e9e3854144828b1fe63174031874307a617dc6768709110a21f442b8a531d8a2a7c7ddca191d67272c4d08c4d13112a7e54f86fd1f75385631486f70bda3854759832f0e1221fc44487d70f460c5483f50899e7a28fc574810920e6427466487210a623e8484990971eb2422437b85e90e862adc00484511ab1422662e8fa700a2115a83fc9b712f234744d450678cb233227a9c13b055530de0dc8f52947f41cc79e8109213a33247d080950e4229743458659043e0d5c0dd86030de617742ef907f0ec60aac18590890142018210fca5d0d1615642ab8fa10e42424c84b8c33147e0a0439c9091043e3e9c61b4c4f82123e8484e8721191e419c6278ae90a62411c84f8f992135313e0849067191e3e8484e87210aae15648238ba90a76427c7cc8c4ea13f323c7d08721212e03441608f5914ee00ca84ec7210ed2154c8468dc7213e13045e5875f156e42744aa509f8aa61da45a4509d892e14ca293c4c1097e3dfc293422da12e08b4019803515a908b617386f50de206ac0ea822ca137411c5d4808f00a23a3c2058456a13327a44f68e2f212b27ac34b89eca11f276484789da9f77276c4e9909513b6241449b89d3184626527ccc0691f31313e39090471f76141c62780d4a12f0e5c784509588063022833d067191d424e1cc8f08a12301a40088455025614ea847c6971c5d08de11b813d00a942362a987691bee2d22845c07d06be37e2844cfc90735421e52e8739036a3fd2842c2e901ad3d3626086f5092e3dfc29981b31e99420e24d849707da0192745c72109363a2a840c08f189e14ec23685349d8f144c763507f8de617b4152421f8c06087c11e507b8e4241ec3af50698ebe096c834507d880229ca83dc25b0e4212e48339047150e3a2c4fa4dc38012002c6e18816a0f30bdc0d582ac9f771c848238fbb1f8941de13983c8a0eb014423d8536a0e71944664506fa0de286a838c721072a0184735c4c11cd53f66236853a9d733c9c15889949c2b1bc42f68fd90a69087e2ef821e8d0f1d9c3908eb914ba1a1c70a506f989a268a836c72107320e5c6358afaa0cb002c00688169793273c50589a513e241944b94a3f947e00345e4506b872e1d72834c3991299419e2cc8167208d41960bd88e0a0c7294c15b50619c4a417e15580a5061541761ca8f71001a002443d505b96620c2a82cc8a10fe62402409c813154513fe241882289fb13fc27e89d6a0af12e429a9047011e2ada0ffc2f706a2155c52e81b504e607fc27782a5051207b412b825107961cd411e4fb985ee0d4452e8559036a3ee282ac45108a6106a829c35d0e15348625c82851a4239f468d85970b36017277dc4a10dad074e0e98efa9f772ea42058bc8828705040a182a6992332447dd45518aa212bc2e750518dfe27c2827c77b0e8a0f440c08b8284a7094c1934bd5888e14ca29bc53117aa14da826c2150649367e0068d9e83ff0bdc0da81fe80ef2fc414a86f680e701dc03985bc9ccb0a3c7324fcb80ca115a66ec28719ba01527bac2dd1afd39ae14a8fca8d5b1ab4201860a9ab70e3c1c68afa80eb01cc03a83b09a8f00246ad4d378ad227144c989610aea351c4e0442981a210a41c24b998f2a0cdc69b8a4684bb08ac735415b8e4a0972084c109199104e60ad8139030d0426084871d1e791e1620580368cd7368c1ad8ff4821304243c38a2882133cf43c2904d173219ac4dc86510f0a041c4e68365183e228c45388730f4619644e68a211e7a0254314898b04d61b4c36b866f09423dd41978d5907560ebc2ab847d059e0b740b7873d08a640844b8878b03660a8c2868109018620ea73dc65913152e663c2866b1e7a0254142904d1cf60b9c0dc82a91fea0d646ac807b0aae180c37885dd0bbe3f4c7f1845117322b54672805ca09b0a141728351054a17dc802c1bb14ba1d0a73dc785050a)) (q (ReplayFast.packedGroup 6 0xbac722429780460a5c38089db1f0e373e2858ae684e306e417f8e270412081413881ec9847143c180871897f30404599c76f1b9d0a5e08081eb8efe373a011cf29052e26ec50e89e1141627c44e784ed03d628ac7a38d131aea22843f988c309a21004201802316662692011c297141607ac51589cf13763d1c6ba88a1118601240548f2902020bac1428e73162a2a6c4668e83046e008c5fc86eb1d412cce4a9891f11ce372c6118973059e35f20f5c2971e5204040f58b329b2f1fd458981f09667288c50589e113e213b44e789bb1b2e26945998b9b86be05ec05a82d317621fdc3f987d5101a03c476683b10072263412f8b9a966736844b941eb8e422a143b686b70d6a41a40f5894c852f3fb40808f29052e1c045994bf997f214d2599cb33116f144445b4b3393c6274c4eb89ab137e0d945ba88a5109615d47928bd712c604ac1758285119a05ec11b8ea10b721bac5994297852e1c044d54da1860235f214bc2971e5204046d08d978e420bac1428d7d1d0608dc4668d969d2b33bc2de4e938e422d043788b8f096e1244742cf990ec5368679482970e02090a6cbc5350a762ecc23685671d2a1a4c0a482a70de60a2c7ca85fc9b2317742fe4d6192c20d7c4ae4d5f976225a2121c24317ae0c246be4bd79fc226544df896305a6357a14bc7211e5204045428c630eda1adc35a85110ebe0a5c3e4839903d50a5e3b6810118fa1c843b6875f06ba040438982cf0e02357a0f5c7210eda1d7c0808713150a1ad435b8bad03d60a5c37886f5098212fc03081b3151e2f5c0d2429782c62ad429a853b08da115c2ee86f7052e18026afc9d713a626fc4ca89631abe2d2e5a58bb09a6f12e428184e3186a1c843b78b6898fb0bac3894bb185a62ec25fcc53b176611b474a8da10acd2e5650586ff1405235663e89d886b7141407284e286a70d4c4d542378a6e0a9c154835b046d233614284c1097e365c7a78bbc8a6f022c09d80a686a727844f18fe112fa258c4df8eb916963582095c9e113c625f44e989631ea626fa080c12b0caa0402013c0110982009c29d410186a6419438e812b0eca1d7c55e909f12aa125c29b85571062356446681011fea41ea466d06502560d4c3b2909f157a1c743af8955092e14dc41888d316b241ec1758e788a6f1c743b2875f0e7a2f3429b48318e3a155c52e8d5904721cfa1a9c12b0caa0d4a364c0d11c59154638e8cf11902356204ac657012a1c7417582852136130425f8f85050a06cc7418edd2042029403d4353825619843648353025641942a889b5143e283c4cf898706e22d643388ccf13911b260959065213e1b2450c4353825619844668a0f143e04ac832909f143226d45fc89c903fe261c4188f45020e19c45ca41ff8e3a1dd42a98bcb0e7a356423784751fee41d2080c2ff0e3a0d4c3bb87e91f7207fc52e88bb02023a4a466c12b0d9319842a845379ec614da2a8c12b20ca427c38e8629119a1b245ac855111aa12e48238505045a13841f1849308ae01442ab8ba915d115463ba850b179615446ac4b598e3a0d4c3bb82fb16b20d443f48a5d11a62d7611c8e9316ba0a92364ca25020e1b22466c12b20ca2c64418847d1b2120c6142812b05d6419438e84b91c9e3a14823822d03360fac7d3447d8d2e2fe431490271e7e037c4189029213e234c288828505d618a460f88a1113e228c4618bed10be21cc305860d07f606fc54d80a908fa25f44c18d5512fd11f6054862904d62f6c36b866f09420c7421e80f7054e1ce46ac847d088e19c484790991aaa280a418c2af13a227044df89c51a6e23342769039114202a44184f3f9e7e409e4d689bd136625e44d889a90aea09ac3388f349e7f36748539027142e3f34501896b1e7e307a813d02706ca36c63388cce9b3b271c38189be9b2304ac8328bf9050a427c31489b7144a27744e58107183e22844618bed1b222f040df83fb153636c46ce8167214a12e44a350a5815227b406b8d5511a61dd45034bf9850a0bac38e83530eee1fa423d8e250472297246acbf9137a26cc4bc899111aa26a25fcd0a30c522fe485290a792fa1c0c4c250a5a1421c0c4f188d51329428e5018a0d1306266c46a89c4a143285c796899d039634fe1688b4c97f327444e0899312f634fc63b857517f1427e38e87731e26297476446858d0a1d0284dc65705d617a462b4e499fda2872660c35d1c9110de21b8a6f1981425e0048816a12720a4265509184ae07b2844ca230d3e28aa83fc85f171124762ef891ca0f71d7c3ad8f9912a917a62f685e92041419609590578caa3ca262ec13f18b93e1e12189aa9ecf002c7c346c9931226847b386c8a0732a6c58a81bf06ba07ec52b4fd585123a0a742c2eb1d093e9e7f188f69ec30024832424393ba25f44ca8243137d3d4e2ba8678856f2ff415b4cff8a1e33fa7a7c19700693a164678e7899cb3f544d543198632285a52cc7210eb629643af4c818d12155c39e4c4f94ea2bea52cce8b12a908b62988e850a75087e19a8bdb19021caa095c22d02563d844ef412b999219641168cc9021241cc04a87210c52262c52c821f1b8e04ac83d8e8b208e42047538a3f19c904ae3908dc713163e844e6909d137228847f9812b12aa24d462b82851d4e4204166412b8936125c24885310a763b1c2ac8ba902563174007848b85d2) (ReplayFast.packedGroup 6 0x13c80b4f1780d23d32765c74720692efe3a38bbe8b571c8c2d5458188061602364c2910d9117a62ed85e89d4b0a1478b4c2b8de640b239dc28718551cce39d8732980f1e046034e8980a63a926d7c4ed1b5d369e1438da69b8700346e14a3f947e15421bec37d207d29367bf8a4c821f1c94087452380a6148a736c0511fd138ce0b58f9a9bfb004c7194c038a7e300a6dcc5991d1124c61868930848b07941224c918dea3242690c2e91a4133763928cdc98d71c846354d8b8e423e0a521c71f148535fe6c58e429abf0a247654bcf8bc62f3a6a8c5db1cd92e1e38d8b8699b30c3466c4ced8bbe33b267ec5892119320638e8c80915f1c744574b658e4a2d921d2c71d07492bbe3788fea927b0b947bc458d8b1e1632493c71f1bf9010611d80408d471e543d68a470d461e3a45bc30312791aae2bb81750b711a8e35181cd0c19074635581d10c1922363b3906d0b2518467928cd907fa3d5c7a2899f1142230c7f843fd8d3e3c9463c88a10fe634dc810869f18f2229442588a111861fcc1fe896120d2264a1fec7f31abe230c5f687f30d3e15d46aa8cfd09a21f4c201901917621c0c4ce43ad8f62249c1fe879686b719bc63f8f5c8047040445b80228573287c6dc8633131d0aa63818a168047223401182a9075a12e4574835b1aa2023c3ee8e4f0572335a1d6c2a9111a008c57787750c2204041d6871d05d60a144668ae90a62315c29b84691f260a9c0dc85f31ab2415470f4b07837238b21d6c02315de1dd43088b07075a3e144de43ad960e0aa4446802315de1dd43bb861119b20eb47ab88a1114e230c3d188eb205227044f389651afe3b34197897f03720bfc7fb5029960e18440118aef0eea1ddc66c83ad1eae228446188eb0fe634dc45387a30552223408090650eea1ddc4c9899b12ba3b348148976a0cb230c3f987750eee41a4832896ca0d32ec405a8d55138941963bb8961189a256c814c1b905fe3fdc813c737197a35627fbc2a5055a1bd4683c53715d123ae79289ed12de3d0c68343ad9e4a27cc4f188eb124625d44e88a0d144a269c04ec17b17620b4c3fb87f30faa1efc425880d11c22f9c1d683b1099202742bb833104ca3a52154c88d00461c7415484b915d214c429b835b05d60a148048f931c9e06ac1f585e486b712e41ad42a9911a008c38e8ff705d60a144668ae90a621bdc29b83eb0bca066c1544ff780462bbc3ba8b070eee184481481071f0a31e445087f31a6e1c0c4e3899d12d62ec44f44f859e4a26c44d689b712be26442ba8c99193535fe4e089e7132e25941698d7e9a6f274c4df896317622652568c46f0d21223608088b71119251e38189b2911b2bbc01187350e7229743ba86110e3a040444681bb0bfe181437886f31e920a94155803d0e1e14dc29d8469113623b62498442911b2bbc01187750eee1844583810111da12e45688d37020e22344da89b31352264472a8aed12f1223669b810719b231e445387a3077a3e144468a05139225b47668aed130d223663c88a117da3fdc4a3888d138d251e63c88a70f4622845f689471fd93fde4468a02928f3b344468aed1309223644683fb128d3fb6381896a9f0b2bb45c04d37943e28945768f8491db1ce42ac853d0eea1ddc38e87052052409c69b81071e4a3fb44768ff6a04f0bac14288cd0dee0a9c5f880a691db23b4810c70313d123b663c88a5109622845f688c30fe623b44e28d5f9abe266a476c5751aaa23b467e85b909a21f4c251901902f62f9c4c9501992da25744b5862b20fa18327fbcf2513ae274c4df89630aea2f8464d4fed940e272c4b78f4317c2307a7dcc5090e2d2bbe011810103fe31f4011855102022b740118611160e04045e88b5915de3a4c7a08f958e06271c85089849f0b285c3158db89d272e044f14e5f885e1ba269bc9ab136226b44d489bd12be264464ec5751b952c1e011871d02021d94389861105f60bac83d4611a13e008a138cc9d13a5008e0808023097209c461a85031a6e2c1c1fd87110e2e138c3bf82cf01520bac17f9019020e184463c88a10fe634247d94611936a26a44db899112f20dac0e586330c2109c67c282fb1f0a008c25c8f2902020bac7108f950e1e138c27082710f121c84749822d1a72103c44d42719f0a3e5471082eb1e5204043b68fb91376273c5158e5f17fa09c27dccf851f2a1db417f830105d60b3c7f683538e020d4c4eb4f95804604045774f858046335c7944e459c4e06e4104820504de07b2138ca1d04e238164d28c4d131932b64cd8c4d1305204e4d589db13ae26fc4b189e319560cd41b28c1f02f6204c45382dd0f4625f41d781b91959008e080802305f638147224f5388de17f2722c1011e52008c17d8e27086e39147c28a1d141627c45158f4721121d2445088c3009202a47ca89a515760a147a98b149f2b278450584ed17ce35f44b94f8582023ca40118e450e02332e17d84371c4e276c4eb89d313c627742ba869f0e9222844618ccb1f662aec1428e731e4a134c0548ae11ea738b479fc3b71dbb06e47fa4ccb9afa274c7928cca9c4f06cc7134e4582022aa40114bf988ee17f221bc7710e250a5e4f589ed12fe18cc21b40238202008c14b89bb143a27c44e78bf9145607ac8448c1f11421fcc7418e4513493a0e5d88c4d12e626342878ace852f008c08082971c8b))) (q (q (ReplayFast.packedGroup 6 0x1c843b38f1314ba0ff63428bc482573cec024c0490255051e660874c809301244ed8b59028d01265ac83fd1026008c2b4892f122a282c5158a2321121d2445088c317da01240548b1515360d740df8b790c1a285431982431e7e2632497cb5907fa204c0118569125e27c44f08a0b11ce254c5158a232112269427687490b0222844618bed00922f9c26880bd017625cc2008a6d171a1834319898c925f204c48acb591e521c045ac86551995236e7f889aa90272d6473b8f2887fb2d6417d9057086d0eb638089f08487195463e412b804615a40958915140a276c46d894913d626d44e484ed048628644098925143e31a41b28d751142229445387f31186212c3d18d5509a236bc0bc80a9162a267c05e80bb0e06283c1fe898705a23adc47982b10662071c1d6481393b628144e489b5004615a4390859d0b3e024440983971cb609643ae8765028d204e4f584ed133e2154380896d143a0a6e3b288d28487276c84f81478e022872095c0230ad204ac4d689ab1362090c0a389b7053624944de8c690d3e2c5405486151aa90a6e4d580230e4216742cf87c9072e396c12c875d0eca3fc2121c9ad135626c427689a9125e22fc01185691322051c4db8243137a1a7c1b587511142230c5f68d5517ce13444af840308022e3453989790c661832121c147136e26444d489ad004615a414d897908fa26cc1218fff0eca1542121c9b1135613b4121447d8d2e19c47bc429b935226c44d689ab09da0bfc7c68c0f0eca3ffc121c8ef1b42257a0a3c9ab213e3fc2095c0230ad204ac1218147124a31a414d847d13e627044f682eb1cb62c541b28d750d3e06fc0b489f511422de45f689e90c1a18a43198c7d1c4e25fc3c48f7f15e111f60118147124a31a412188131a7e0bac72d8b1503d2003c5c8891701f22c8438b8789012a11f269fc243028e008c4928c69102615a41798e651cb62c540df80a902d227d47bf8d3f141a27141b28d7516f2228450188c319a613ac2694d3f815215a427684d311862284801870114562bc638e8169124a27d424a8adb171a421c03785389027272c5038a25162a0d945ba80a90c2322844618d54853704ac1218147004615a414d89f3138227b44cb8e9f11421fcc626897f07fa184214dc12b028e008c2b4829b102628344e2899b13063a7469f48138536008c0958243028e33642b484ed10262bc415c8e9f0b02228445288a70fe6230c5f6884b0f46355426889410fa6100471a8da11b7938d64bd8db9132536f64838f1b1ec92bc65128eb317fa3a7a409c29b0256051c7ca429b8256090c0a383fd053518465c6861087fb0bfc01189250caa06e471381ed04022c2c13f82a5046a1bcc6d2429b804604ac121814705362e341fe82a8828f090c01188130ad21c843b28af11c6a154414282eb11a639e436488310dee40243a08bf1028e029a6bec0af12512bc657889c113da265c2a889e90d2e19c47bc8adb12fd2bc657885511a271c0c5014af18aa2234c5788b9b8e06271a578c4ed155b1c0c460c96b133a21565f38bf51761204e011859f0b3a090c2b488130e0227c4505894d144613b41cb8ee51cb62c544c681bf015218cc26988c51065204e38089f11416254c48f89cf129a288c4d284ed047e12244c68a0b13e213b4511866115ce14447948b9b12e51226319826b189a0b443fa87f70fe62c4c42b87bf101a12244608b9d15e1090e0118243213e24946348813162a02a438089f1141628ac6898aad0091204e2b48813171a1c0451589cf134a263462a8bfd1899204e792870113e228ac4e789a5184e25ca121d09f0e42008c2ce859f04861db45d685691f0a3c9438089f1139e26344d289731b7a3132121c2430cd727d402d8a9a84870e5c7f4412b804615a44df8243124a278c6ba88a10256427c634866b13b2195440982eb050a39cc72d8b151c4e07a40dc8c3090271fcc6d08d368cd7249463489dd137e278c1b2856916f219ac0df8e5a8cd726fc4f1836513ba15a45bc85e70c222e34793412b93c204ac3c488d50caa31f46d08bd68257008c42a89d90c9e27844eb900f05d61c5c6be812b102606e421a866b14bd403e4f089bf13c615a46ba88a10fe62f5c4ca8c4d171a25f242ac5e71e51090e4eb80230e4216742cf8f8f0486278484f876513ba15444ec86970ce221541cb8e5b04b21d7242ac9bf132a21547bc866112f93de6315863910a22ffa42acfe1137e2b7438989631a6e0bfc3f9897d101a3b32121c0230b3e16747c78721201e1bfc4ec89dd137e0cd44eb8f7904861a5c1cb8ee51cb625f427b81bf0c662154406500f9fd20e5c7c28bd69fef0c14330871891b3142c25a88d9007a38da7f8c70113750ed629c83b5156d381e18385111c0d3e3e004800d1f1d3fae223907e9fd31db435b875c971b144401f866119e616a40b4815f17193e6e1848c0e9f1f002c43d4e358cc238d27c2c65b0a22318a7c1c475096d3de673982429eaf1c741aa4de98e8e3d5a466c2851bd11b2625c88cc8bd7003c36445e98bd617a2615c29518553cbe2cd8f8e8e671ccc6534e8d8ca23a3277cc725201d3b263928e6a9cdb0a2c7364db98c663cba6ccc7211b710a461488ef897170a446cc48ab8ef23c4c62d8ec886ab1df44558b8b06a93c6e15980bd01763c6a5ccc0751731098e35282629e9b) (ReplayFast.packedGroup 6 0x4a4533873b0b3e0a8c04c8da101b520e62588705009233fc14387251cae1bdc26086830366195441a480780a2201a41ac5ff0c0211e41368807809e1a4a341c4c1097e005470c8841102a30b443585238d2e19cc42844b18e0a012403782870e4a0bac1c88e7f162a12c42ee85df0fba3f8c0948523194a0cb2258c70500920bac39287f91ce61b22037c705009233fc1438725100e193c0378da11e4a12c478986f10bba177c41a812919b636a434181bb17660d0c7198fc91afd20d62ef85dd1bca20e441a8841107e21ac2ba887b1e6315344774cdb850e1c94533812919b61cec14f80989e270a1c3928ecb1e26004c0d98a8f00a23ec41a2812519ba303410c83a300d2115c7b14f139d9634fc6c94ecb809e06ec5474d939c521c9402a81250e7512c66d088070c9e1c1402487251c4e364c0298d3f0de2177476583f7096206e470f8c8714ce00da6c9c2871c5238ac15381bb0a6e1cea69fc68118fd01be327870500920a1c39282eb1c4e34fc37885dd1b263b2c0dc81bb0be600f4716806f0fba1cec5338e29190e12c421f4ecb9c56297e34083f714bd364e32782eb1c4e34fc2ee86f1050e3b2c0dc8d931c593b2e78986810c9e0bac7138faf14be028423b89191e4134fe17582870e4a395c3fc8d6f1c5a12fc01948078e0a012467f878904863cc47118f411c1e201c4eb89bf13ba25f44f085750ce618cc69f4e0f93a228ac51289a7131e3e7c34b88518c6636e44288bda900f1e247988e23100e27144cd836b120e383a711c2ff17e5201e2ba8ecb1142230c79885751e4a3ecc4038be71c462582798c7891a99383e5068e9d12d2383c6f44f138602360a72bc65705fe3a82711c4ed0aea23bc38089729b070a1c7148e2b054e06ec0528054900f1e246c1854d139e42247a388071142230c6f38d4d12e533fe14387250aa20d1c67f8e231d3e1cd42ab855914ba395c65f8e2b098204a45b2870d0fda0854759cfc70c093a7e1a38725124e01ec344868b024a33743f68da704320e8c0b5806907d1388e1a382870e4a0bac04a8e27054a395c03d81251b4d2b0e7398f248b6714f41d583b1065e16cc56187428acb016c00689f51bf2388c2b24e839b52086a732c36704ca0ec2724c28d0589391e73989a4900f28ac7a388069b9739cc4d34dbd8802182a6c9c0c30fb907260e48a469af3167c1ca875e9a7f09ac79a4d158da6203c1d94cff8eca332e6788c8999023aea5c8c725105a1db463589511f1e167c3af4b0f95261e8c1d8454f8a9e05de0bb85b8960f228464d4afd8e4a1cf4798873e95e30e4c7b88395001a425a56cc393072a01f2519c51115f925461c9905c929339fc48ac1bf14ad23b62888d789027142c56c43b596b23ca2095c12b135626a41da87df1fe117661688b2e876b008c2c489bd136a15a44d985d90e3a427c2a98775076a1cf44db8741132219bc34f8d5906d63de423c8475188625e41fd89508bb33f9c4dd412b82561f7c2ec8e488fbf1dd42a845d989161f7c01185690bb2400c45087f310260eb480188a10fe61c047d989cf0caa3a0a409c9e11a6e3e1c2878657159d1f7e01185870c9e1dfc28584b50e32388471b45d9804616247b9448b85d612262858aa082573ca438e909f0aa61dd439e8741179a356423a812a876b1c743ba85530e82356453d80230b160bac67f86c9076904ae28588bb0bb102763ba8b0e809301240958a2913de286c4ef89b9146202742c08ff9021228246648f3d11260d445108d1511421fcc4618bed1aaa02a4244828505ca0a947138b068913286c2688401129e238c4d1837117ce36e453982b112e2262c167803f1c8904ae04e80490255119e0dc86590c02389c75083f3202104ae66481159f423cf204ec049137202744f789cd145204247fc8a1b13be28c42c08d7511421fcc46184d10802045414283fb1412355405488a510961c045138cc90aa21e2c33f812b02b2177c2458a31141225c4289803d02f632220acc67f0e3a17fc74690048257154438e90870372409c3a1411586ca277c50d894f11c6268c8378dcb1e36262c4b882cf007e3324059c1b91c4e245204ec049139a28c450489b91436246c4a788e313de277c28a812b144e1a1451088130aa20274244898b02b215a44458759047e119c17489710c661a5c08a8c49016602bc2018401148e24b43ef8211038a364c2274467850a246c4a788e3058e02a408a41598092277c518812b144e1a1440989cd013a12244c5872102020564174803d05d2144c14289cd0d0a28843908a1b08ce23b414e87430be217ec24686f691db1a5c3198551204e1d0c155866f0a6e2f6c2998feb10dd119e14285510d0a1c842ab855914ba1ce40dd900d07ba0aac378808b004e14ec519846911d905661428e271c5a056406187dd1c8e20ea0acce790d9201bc0dd8a5d0a69045634b826b0c66312426984011066230c4398857108e2f6c36b8591038a05e423386770f5a33bc3c7817506c604540ac44898aa206e47fa8d590e6e1224445892f8eb23b92244c101197902765048a2113de26e450d891b129e268c04e81010ad2222c11f84891cf502764dc89a306be27bc48d88e31292262c497809d12e1252650d86331fe524be0dc82fd1c4e00fc48ac209040a092c0f647ef82f60b4c5d887ef11c1204e0248cc88d0b)) (q (ReplayFast.packedGroup 6 0x3544de8d4b143e274451289a7131e25d47de8c4c81ab11f404a8227085a01bc0ad80230b3615a425c82f51142229c3f987a311aa142434f875118ee22fc37f8c4304920fec28284e501aa2b5c5f88e4e844f11f404a815b057211f4216803d012a01bc0ad80230b36165c2b482f51142228c45288a70fe62fb4439884b0f462354284850519ae1954167822718ee3ae471a88ff07f607ec5a7863312b63a744acc4fb02f616ec36783b091ff110c2208471096d089e34f89ab0f9226c44d4823f044d142650289c91ffa261c766896c885b11f404a815b085a0ae615c8a24885b01bc284847d012a056c011856905ea22843f98da106021c5c21688d59f7626da216c2f5114e1e8c45087f3097210b434f875111aa1c0c45f48d599ca27647938b78885b27247fe8987133e26d4168826b1a120ec4054816f09ca10b408648bf938e267462689848ea326a44bc89b31caa2642317c3011f7111f6037850515cd0f9e1598d091ff50bd669a8c551fba1d42119c9bf12c60b4c4ca409580de02543c48b66812b01bc25c871d0466141417a828505d639e404a8e4f0bd640240cd8ee0844f22fc47f897912be18cc1358bdb1d9a05ec27d854f0dae089c1b6c36d19dd0bd62828d20846308c454d409585d6025438b423380de141458d423180ba2c520d7c05b0461056e037850502b506861798c0e82b7056c0d0823311aa0bd438081ae87c303941c6c53b16aa14d217ac15b0f122b92119c15b0f122c420d0cfad02b71c9403784b919fe01dc2828cff0e4a01bc25c82f502b606842b4859b01aa13941fd8ae7185a11f40838a151142228c5f688730c5e2fcc4e441a18972138c48680e501aa14ec574806916a9056e17a8cff0ac601bc25c828d1cb22c6c0ad8959071a068426f806f12b2165c01e84b91cb208cc141870d15fa3e0c21e84791775068647c81a105990a0e22083e1129508ce1c68e4904a21c2a0d1c66f0e6e317a0adc4b91cb20a343928f5b07ce31cc0d081a3081e40dc0ad832504660a0a4acc5970b36002c79748cf851a0e3451641fb83f62f0217accff00de2e344f182f516da2e0217ac86b119e032c17a859b12b12e3667f806f171a329223eca1f13a228944d3847d131d32964358ca497e728644c386710c712e360378b6d861219847dc4a678b762db45954a1597222cac80d41b78ab2297403d81b70bfd243625c84e109c60f8c072853a90d70a3446780cb05ea346c2cb90371c590eb60198035059101be1d6886b13d201bc5ac905090d70eb403783a51d790eb61d683b500dd20e61c087710e671ccc02343ad80de39dc03782fb075a1dc45f943ad80de0bec3828049050e0cec1538cd5037606cc64187250e7614dc1d689db13ae27744be89e30c6639cc2ba8f2717710eb603783a50e0a01246418cd5036606ec17d828706760a9c392873b025214dc3808a1d13c2282c4738a2b1e8e254c511898d108213b42c083ad0c660f4c7238a7317710eb67288b2a80df01bc4e98839075921460dc8f48907301bc4e98705009233fc81048318dfe3d82331c7251af106be5158d69107101be03781af213e3ca210bc76d175906be0378705009206bc79481bd850e1c941a387650e7e1d045e68a5d106208bc5b28cbe835f01bc0d78b9511aa085c7b48663020e15d43a488a310e61c044e78a15208a288a0d7c06f037a1c1402483471abe36fc0de870500920d1c6af856300de0a1c39282eb121a0a9415386c9035e06640cb8a5d19ba1c2c1958a9b124e11bc1ae90370a5a02a407c8475171a1c5c24f8de50c520fec26a88331186215c4508851143e30245124851820e2e44796862f1e8906f603781bd1e5117967078a1e87d70a8c19542178f122b6a0dec06f0e0a01241438725068e21445f8886b14ce049465f825d0e160d745c68ca500de21ac3828049050e21445f883470e4a299c0928cbf04ba1c2c1ae8b8d037a08e449385250a7a049c2f283e707d6158c1758e2d071a02a44fa849f0942085a5c6c9bf13b227744f18db112f9085e6f28b8d0e06085a6f2c4ed064227145018a071b62260a5c6c4d31186211c2db8d1290d701bc42885e50e0a01241a382870e4a0bfc7a482a7036a297439d8ef9171a14da428c705009201bc428886b1b7f3a4c652c7031859321e50290a3140d30b65078a11142e26143198dea9723041c3a84a67850e1cec1958053009e0974136486b850e1c9417587f91c5a12fc7d348518e0a01241a382870e4a0bfc7a482a7036a1cec5198536907f0e3c0668b14907328744e78a151456263472a89a4903b0284060809889630bfc330823084934094515406f8e0a012467f806f0492193c5c8882d0eda31ac25885dd0bbe20e4004881c9073167c838481d8bbe17746df44b1850e1c9437b8ecb097e34fc6c9805508ae06cc0058fb1024a167c299424980de12c441c881d0caa177c2ee86f10e0a012467f883f049221441808cdb00a62ecc5ec8e43092a115a428c5df0bba1bc43828049050e1c9478782a51c5602841a18a6707ee321c30284751c3d092609482870e4a3d2417f8c0f0686299c2ce859f0eb20024196824904a2080241fc5df0bba008401a852305fe081240ec8390bbe1bc42588705009201bc67f81b9107e148e2ef85dd1bca0054420881510d6148c40e483f83761c1402482870e4a) (q (ReplayFast.packedGroup 6 0x86c5bd48b180461bc42f085e30bb622c2526c33d064a0d4c764802306a61c945d986e91e5218fc2ff85fd0cf60f6c23b8c2b006e0cfc65a452b8eee2c3219ec3250e4a008c7218a4d12720cf4295902b1e521c942958e43004618fc1cf8f4f194618041fb833e9273008c37885e10bc624e43258682867b0c94721872500460cf437a84bf2056192441a86c304aa37ca19ec3251c861c940118535024e017c19e8c2b1e6640aa19ec2150e4a3be419e8e30949b1ddc02349c985263cca1fcc00d001619e21dac5e10bc619e2192c72500460c941da86f30bc2178c03281291cd6390c6d48a5c876b0c940358069076a1c940118649082201e424883f913923b24526801315122e147484a4d9efe2a7452649c987f21c9452e843118350fe6192802300d601a43248079092210441da87251c8614ac0328a891d220fe423c89271e5114ae0358069097e3d642984325876a1c94011852b1d920c9437885e10bc622c654e8b41006e008445843258a563b243928023064a192433d840d185640ac37b88350a52382436143258a563b243c4872500461924389867b081a30ac81586f7106a1b0c5778215053a0c9233dc6230c3e0964361452b876a008c295867b0bc2178c49c8557170a12dc44e80371d2124e601185e30bc21bc43928e430a623c8401b84691d2119ee2958725004619ec52e84310ff21bdc6158649121b10346fe48d98d863e22467cd53141919ee0118e430c9219ec37a84bf205620d436182150e1520d6392862103c206748178eac8a570ed4011864b0a561bc42f085e30d061a362ab8b85096e227401b8021087d1a0e3928e430a623c8401b802108d210fa295c0230c961c943418a5d08621bdc615840d0a56188c0ed810e8d07008c3258e430cf612fc81581d70c421b0c0338d7a88571c5c21582068cf71c9437b853115d219ec615452b94ba0f8c295861f14861b0a33dc3e3024e179631189350c3d0ed601183b51d92176c39282870dee12fc291c63f0bb620d40d9902a876b008c31f85db0e4a0ed4034806b073e15542088ebf092217942918e911c860fdc5768ebb194517962ed81b703ae3e022aac4970926187a291c7250aae297475d84310ff238f21dac0230c7e176c1be8a5d136a10c41f98c2b1d9d0df6392806f024a01ec6b685fc80df14cc1f4846b1ea5008e095806f0b12008c45983950e421dbc3ad8a870d2a37141a5850b0e221c5432a86610cb60df425585cf0bae1a342aa831d030e040c21e437d872a0e4c7b88ad90aca00347b08009012225346a380150cf63de219dc30115210c2629d8129063e2bd437b426d8cc20c2449c419b85e6233a095c06f0256161428180230e4a066c3c18d2b1b2a089a0cdc06f0256161401184b90a06138c61a834b1d2e0a1c2078ae70336179439286f72102148a095c06f04da04ac3c182fb10260ed2136c06f04da0cec703865b11b2161c6c78c06867701bc13687830a163fdc392828719aa0cec17d837d1dbe204c1e882a704ba061429b832a895f1c9456b426d80de142c5f2806f166e2d3c13684af0bcb243437f8c2c895f1c943ba8553068e1d02136cb4f0d062cdc03789c916b2201c2578e290d2609b41178b64895f01bc59b8b4f0d0627242f2890d0caa0d7428584af07ee10ec1fd8a6896b3272432a82870e4a2d6437885df0a463684244812919b60d0c0dd82531d6529a6083903b11422fb438089db1e4e184a341cb370d0629a41a38f288d072d3c59b868296b317fc2fe81b303760fdc6c94b558c662f6a341c655050e1c940378da109121a0c00784c1025236a466d468380de272414387250a461bdc34181b31069243650e8a2b1446273c4c689a5121a2fdc6dc4b4f80de142c58c82eb15423ca259bcdcf00dd2c462ee85df00c52bf64e089931bce258257ac5dd0bbe0192576ca4d07e6019256bc295166d27262a989c8878b072c34f8ba284ef1dfc13b839d0baa0f143894a69850e1c946068325024a04a412e8cbe842b390c10c82151df2018a52fc94d145b1c047c749c98e4a1dd4644874088df26d42fe846f00a909b60dd826c936b180411c85fc921b041c57a434b8e4a1dd42a98bcb15fa011c1a58ebb08ea29ec2ea85cf2002143c0c3406f80de12e448685990e42008c2828fc509c6103c2058b690eca1db44da89f507263b2433c85091e5126d66e38a68930f00fc1fd88fe921b24347948b590129243604a875100dd22fe80f89b28ea30bec66b47338782094a374c47b0d2519e601b803309d111f60f6820686531c940348067024e0184087821b08da0ca21a9c7770e6509260ec8206812b1ba40118569012a01bc84f847d04923ca4327862f06a628144e48a1f130e25b44da867914390d4e66b82cf06a628ac3a88bfd164921ae4d88cad13891d464dd8e05139d1ba604a865b00de141439284b907c21c5c23e82870dee3ca418082870a0a1c9425c891d0bba089c7c585970b3604a400482531c520a7452f45098bbe3a02129c253065511f60378505012a196c26743eb8dd21b7c127827a833712e439282870dee21ac17585eb1cf2066c1d685dd2012097429b83ea885b17742ef887a87c31dcc57e8e1305eb15645c1424980de025432e8aec844f12e427084e3121a103c1f0415b93ae1c0450540d58a9a273a04ac15b012a11f42168227190e) (ReplayFast.packedGroup 6 0xd2c00784c10252390c004853b0d72114455e88d886970e4c692430580460c142f1810300161ae403c433d93ae13dc4ee4305821e040c3928023052a1bc42f085db006e00840328683170a10fc23984b6852b0d4c14a85951a4a003214ac6b9082a187a087c0230c92040c4598725004616243b78b7307260d2c4a68f71001a00241a985db0dfe2bc2081c7250046040c02f85e10bc6043c093816b0529043e08783e1004604e402f425589be136404c829f0e2d03ee2ed86f10826141414184e50e2e03ec01e41398bb63ca2087c02300be178c2f086f30e4a04e4087837b05de408c1d68129077d043e01186490272008c02f85e30bc21bcc0818725021e165c12a803709b23bac09487110e661c5a087c33d0272008c02f85e30bc21bcc08187250b52249448c8499093a04a46bf8625077e079c1828b0d00960edc5d9810e867b008c3248dd10273008c3248023020604e419e849908d90cf6011805f0bb6178c2f086f302061c9412a806b091e127403281291afe0efc5c287f90745095612a805d076a189212ac2551d5a18940318251095d09568218255095e018a09cc0230206017c19e81390bb6178c2f0850b0e2e10ec01b8bd91a623884222443b888610ec0108b9317b10a560338061052a0efa256cb2d001511b620985a8873b0974195405f82061c94011805f0c8a0f8403f839d05262cb40058cbb1c5234fc794433f88da0cfa255c4d1132d0e76392802300be191410cc68d183501fe24c849d0c3d017e03f81030e4a008c7e086f50a5a017c10c806702d60cb40ce86c31b9108660058219065a19242ca405f804619241ce807f0206008c33d805f00ce249413b8595095e3bda02fc0230e4a01fc081805f024e05ac2068c2b077f3a0c196439d804601fc081858b0b2a179402f8277095e3782125c24f0496188219ec5c30b8e1c4213bc25104aa188209cc5bf0b821c4203fc0230206127403f410f84362d92081c023021e07ac08780230206176c2f185e10de204e43c18b0d04ee0c9415dc06300c21b0c3248eac84ef008c0328e43170a1f2a09cc0230206176c087834b0bc617843788139064a3df209cc10f0696008c08185e30bc21bc4392806900d601940948e6b1c8614ec1d184970926192431282bb0e26172c38b4103821e008c19e81030c8a1dfc35884ad0aaa1b9c36f8235073a17542e785330a1e09dc09c41038046043c1df80230c9222742b382930026003c011810f067a01ac034834b0e4a0e7c0eb81e3033a0e8c19685290a46142c20884ab0e2e252c2e881030079227601187251392159a3e5c4ab1521159e392833d1efe306a230c46113a50cf60878023067a07ae32281ea877f1e0c46e433d821e0cf41a58f29021e004c007834b0a46008a19ec0230c92008c346867b064a37820c7cd3d142d043e3928023031e0f8408786f10bc60cf40a5c1291c860c9429d8bb300d611440a543258e4a04a444e8e42821f008c0c78645064a2cb40878069077d043e011818f0c8a0c941f0810f0b2a049c79487251a7e01bc0d9856702923e72236c9e1141613b44f843258046063c32287ca831f1c94011818f00d60c9437885e10bc601940948e430a7611b445888d99766052e2b3821b02962d92458c18f0e4a0c9437880230bc6178403281290a76124c24b84690bb6390c5c2846d00d601a40878ebb16ca32e465383a30c921fe631281dd1d210c960c78023064a1fe43248023073e065c66a4307860e30f23fcc10f064a008c0c7806b00d20e8c0f18a9c86ff125c2498bce864b063c035810f00460dfc1bd8325092e15542498f88864b043c0c78f7f00460c9439285310a762ecc092812900aa019452583f5082a0fb21bfc10f031e1c947bf806b00d21fe41d143259efe1c941928ecf206201920c7c725031e0dfc37888b1127204a444ecfd911390dfe0118649021e23640c780230b2a0dfc3c48711076a19ec310841f032e2dbc79448d98046192401187cb9f821a3625f84c106a516562f2805d150e18820c7c0230c92008c0c785db0bc617843468938831f008c324810f00460ed4310805d024e063a1dac25b0d85063e011810f031e0a4c392819d068e0caa18fc66720961d2a0c7c325031e12fc815418f864a063c3928ecf0ff20c7c29d902b07c6236412d82570c4d0c9626082951d9d063e3928353097e3b3c18f853b07c619ea087c72500460c9432283e11d92063c25c83b5163a2724087418f864a0f8476480230c8a0cf458f818e877f1ac403c433f9e8e282c4f889cf134a1654268433d8bc2178c2ed8f7c831f0f8476480230c8a1c940c78781067a0a4c596800b024e0c9c55d8713060e0efc3e5433d87c23b24011864506a612fc19f8bb3065210342f2418f87c23b2401186450e4a043c1498b2d0016049c193832d033206740c7805102960fa20c7ce5b067a0c0406cc0d9031e05b219ec8ed1779043e1f08ec9004619143928353097e0cfc19e83e3021e14ec35981250c42159c125847b08e61b8a1a9c035006e188a19fc7250a6214d409385e507c600da19ec0230c8a1c943118035097e306a192c72500460c941a98ec911620cf45268a6914960cfc54ec649073d0cfe0098b851946075c19f8473152310447484a4b9162008c7bf902b153a10545254a6980d62ecc31f839f0dd217fc2fe819708ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c0358721045a10ec1cb86bb126a04045c58beb03be11a444d83e3157e032c21f8ee5007908b62ce806d137227344d1835f03c208fc510811513de12e4033806b0e423f94296810114361a5c236822d071a2afc27183fb083e141c4b882d31e223a9c091807b0c0a06e44c586330f3d11b6008846c8a5b12e4033806b0a5916762ce8f3c8c4f176c68f41df80d61c8411681df00c516760f0823f0b39167e52e8f5c8b3b01ac03381e10e42167c2ce8397087624d45c58721145e2c44769459d91b20784035859d0b3e1d843138a590ed61bf44ed89ab137e3f8451c899505aa1b84384476189721c842758fc509c6102c11646e1910a21f442b8a5318120acc1fd8e668c4f167c25c859d00ce01ac0f0852d8e42349435d82570a5a178e1168413157d167e08a88e08b3b01b479e452594ba3be2236c40b1d1d045608a8f3c882b15dc6fa42f585aa28ea11fc6b720e608fa08ac115099a105403686fd00910bc614282c5210a0b32126ca6f1b7104564ef8115137e3e845174115882a07840368101022a1adc11fc7670b3a37dc12686e105ea2d2208ac06d135610544eb81150ae6276c4828937118e277c2668a311472277411f8697072e02fc4ca423f93ba277c51c89ab03c204044ed8905126e231c2668a3100ce01ac3908697017e265421d82851dca24d416682c505d2144c06b803d08da123484040bf85aa1c24442887d10ae294c6de80be842b11a4781406d83c21c84143834700da085452e411593be0454178841513b6277c2668a31047e078439083a70d0a28e44ee852508760e5c34a8c491dca100c20085e31cc50bc64ef82f1022b04544df42f1882a276c2668a3113be07841c9859d1472277434b8c490802100c033806b0e420e9c66485e3050e0d1c60687091cc60bc451a459d8d6e1d9c3b0441583c21c8469286bb04ae105203ac07515261e5419883aa8a5b00442f08627097e0f8c5f544159aa233220f0c59d0b3e07847c784150012002c01b852d0046222c3818f60911718fc2ed85e48a5b078429645998dfa3e3a296c59f0b3a3e3c37e888a8a4b274c51c89ab039f26fc49b88c7132a3f8416a870910fa294c40282b10566073c05d80bd125a13421a0c33119dd078639081e10682008c3b88dfa868307842cc852d0a4a01241a08f3c8a4b04540f043418ed60e241a08525193d045608a8a2e8a5b07846ff8f3c83c31c840f086b70a5a008c7f4876d0c8a095c1268b610c4a10945be452d9e7a1a140f044af93562f5c4f043bd92b621544bb41e1895e07841de84af0046166445984af0046166406c852d116215a41a5894720422ab45cd452d895e036401185990a5a26aa459c34b1e49078601186bb03c114b629688b185d60a1476d452d937e275c4ca8fe10696258c138823317ae319c4f0880d0eca3b3456d897c895f1c844588599116601241c9852d0b3e332414387210dee12bc75348b38b3222cc470c6fd13a522ce4588a411166236637e89dc91671bf445944af825212bc3f6878d1d6922ce5178599116228c42b489bf13b61a5c62484030802178c73187091e7a0b542a8892f1329178e49b88c71462221443e8857100a295c0df84d3015229cc4ca82850bc507862cf859d0e420782458c6bb0b3e16743908cc903c3176c6a8864103c217947bb840d1e21149652e8525148514b637a852d15023dda07ec3cf01fa0f2a3e4c7c90a7522760ed828f807e080a0efc39703be0a3c16648399422280c4b589851eda23c44e3483580823a8a416c7211add201e32c8c3e8ff30e5c77f47cb8c82176c4da47c989260f8c1c647339b8e058c3b1472586062c1210ac393209901b6390821500d91bfe0bd82d311c11b9e2ed8e6e82e705cc67746838846080a2f1c397059917567ae8d591d450f0e37d8f6087830f041e18e388ba319bc6d245c381860b1e17482c68b7f09d40da82088363177c0d885fe8acf0bf4750423b84762b421bfc5990e4201ac20c84d9070a0dfa237c5db0aaa226c2fe880708dd15962fa831c8a531c84034816307320e3429d80130bc20f8c70144f7941626944f8898d137613dc4b945239ac2257a116c22d08ae0e340288ba886870a1c7ce834304560caa27bcb4b1d99136635c8e8489331db4680448f8d5e2a121bfcbeb1eb20dfc7e5446d9b5623fa21dc3970ec510ae1478a76882b16742cf800c87c300240068020877f422c3e443b58e4216745b943818ebe40f41e6437b8ee21c842cf8e0c865b0774179894318f50c9e3ba8710860b3ecc69b8701139e27c45d8897285273b8c47b4277935a26ac4c88de712bd043e57e89be81b3008c3928103021e167c1ca81270cc6371445987651cd606f41498f33064e0cb425c819d068a396c1a580d8837b049c1ca80670e4a0a1c1df410f8206008c08786450eda20b463586af1d59043e08781030e4a008c3b8838110723714761859d14bd04e6380894c821f008c3248103060a16743928023037a043c00483931d8612bc3b2813904ed0d2e1808c3c84330bfc21541bd8bc60a4c0058f710d7620d2087c7250046043c2ed8218821f040c182859d0b3215a4087802306f606f41a5437b8d76018c206890e8697220c00685651b3e3e3c03e894d09da3cc41a98037004236d42888282860b043c081872500460d2c1bd864906090dee01187250206) (ReplayFast.packedGroup 6 0xd066648fa102c200740f0834106cf3a2c7cc8c8e868333240b0801d03c201a425c87210a120ca455f84e108da141c7478fe301ca390c52e855706850ca625c87210936124c1848c8e80ef01dc74742f18972106428384e0858f0fbc265429589fa258c27c8968850303246a241bd90d628120b0c1e1003a01b425c81bd047a058479e423d89721c840b381630f922afa0b0c1e100da007425c81bd191e164c36081611db233d455f8c7517163bda0b0c6fd00da007464781e10b261b04390875f0ed605d425c81bd135626544df8fe113ba0b542f186950e42105c6cc8adf088e3f7c22980a902c20fa41598a5d0fe21f2c42f8e2f13b106f600483f882eb007425c806d03c21c8419283f9024e06f4009838c80b300740f0806d09720c9411e8c8f0e4201640ba8127071a14d40098bb3065108f61ca8f71001a19e2100c1270fd905d64fa81a9157d007600e8f3c80b31d8c3af86af0f19015e1cc8efd00120eb2013c0a10859007600e8fa119910076013806d00ae007402481e1181622346e3839100b1009e02b802703c201b437e817483bf0b9c8438d8b035607547fa8b0b0401074660583910b261b020bac9dd0b2629d41cc8f8e804f238437e8a31003a015c0e88a370e4207840368101047a0a044df8cc90aa2009c3b1835d02ea0b7c109897c82eb154434b8905118e18c4384888510fa22244398857100a1e8c1348a57037e05d4109897d04d630442c8813719dd05d62bb817509a60ec4054826b15aa25f2013c551050a1c840ef8a5d0ab2155c39c81bb119a0aac045802685031bf44eb423d8d8e1b043b183990b31084e0dc90271fe9077e24b8f170a61074603680570722007436381e11816371c02c41cf8dee073c29d4059868e1c2c3f6812502520bc41ee819d1929015e00e8057009201643438a208363198c6274059803a015c02489a3139a01b40f086c7017e016416782d305a225c44c58287068e36cc05082a5036a06ac52e8d8a80b30784036801d00ae012436380bf08fe27bc50d89a3139a28244a7891b11c628c402c87cf0fe220bc429886f082a36e44c58287068e06c41a382870d2e30240e887c31b7a039c496813101023cac78d8cd120a5073e0948af481cf1a5c13481d119de291c6b986d080b311fc3638049143627344f78a091462217c143834701ce20cc41b88c310ae1f143d188471b72262c02c81b18c5a06e46e082a501360bf437f897080b30c344e689df1412246c471872900b207442bb817506d205e411e40e7868e0a1c3638a1b139a282420a80590c6618b44c581b91b820a9404d82fd12e214dc05a86ff0fda13543e6835d0c12418a02cc697061a27344a7891b0a2a06c43fa887310ae09a452b81d11b7a039c02c881f0fd6084c22741b1868e0a1c34b89cd13be1c847bd8ccb0362298c15889710396262c0dc82fd054906c6143894f123614541ae83670e161fb40d180e7041604a4493881f089e29741e98fc2817f1b040d88afa80af015c37e868513b9015e00e8a3103be238437e86c7118e24dc48289d713b626ac4df899514721a5c05f80570ae6073a0efc1df11c109a61348d8083bf1b1c00e8a41068e0a1c00e8a31199228d43848885110e215c3ea86fd03bd08f623283b104d22e620efc347050e275c4ed89bf132a295c79381b906f906c639083950ec5007603681e10e4200743b5875f16e60e2c2cc8526832333bc36b402f850a00ba05cc0b90f6d0076664801d0bb620b40ef81e100da1c8462c84bf03223dfc030829483230a142ed81e3036606947a6821c805f031c163402b805e00ac26a890882db0ec409b869d18c100760f08c4b1e721c840f0806d03be13646648295036227344d1801d05a20d044c5401d8362077c4dc89cd13460d7c4ef8a09129e246c39081e100da312c26c8cc9052a28c42a883410502262c135801d032221c443788790fe61f5c3d18bdf05660eac1d881bf01520cbc0b78d510eae05b4088811f062e01ec105874314ba06ec11e41919372176c0c886410c46103478886f50d1a06cc0d285ff0d160872218c6d70daa18a433785fd0bfe0fdc0dd859e8323262c13589a306be06fc0f3819f032e0ac43f887f315a620341d58ecd0b660cbc4b882ab0136029421884ca803b09ac1af872103c201b414a814f0bce1a5434e869b1aa21ef40df81e70f561f8415881910fea1fcc589880d07563b34198801d1a9d06c637e81b0852b176c004800b0c820a52218c07b1a850d062ed8643036e36941a0806e836333242ed872103be078426c8a3100da3e3c4d589bf1fc2265416a81b10e1218a431d897d185206dc6d2889b0a660d0608f807a836326fc16a89ab0bb60784625806d110a21f4444887314a61e8c15881bf06821bd425f84c110f606cc0d2821d0d1606c42b28cec868306fc4df82d5029e275c48288c70bb61c8437b891d051621ec2188695087625f41358d1d038e304409b83408877176c3218875185110c603681e11e123c1429441df80da077c1ca8cc919961d5c75f43e395260ec21becdc1054a026c17e822d8dfe258a0efc1e10e421d8c35c81df0de23324320837d086229720efc7211992176c60d406d80da008c35d81e10e42349412b8d51157a3ca208ac701139d01b679e81e10e4201b41c4876b0ebd01b62ce806d03c208fc08a89ef0972)) (q (ReplayFast.packedGroup 6 0x286c50a88a111862fb46dc898b035a16142c389ef13be379c4b8850d007e38dc2e385508193236466480bd1e7a28f42b481ad0b0a1bf40648107142a228445187f317da21cc35288c7137e26544ed89d306d60b546de86ad1e35032600e89e2817b3ce47918cc90bb615a400e871d019204a40d8891b129e277c51489a32066273434c8c191142227c45188a70fe6230c42f88730f4615443c585c90b8a16b42c2858b13de379c4b8816117460acc05e81cf131609ac09b843102021b2c2408666839f176c0ba41b1825218a400e85690c7606b42c285870b161bf438389e3137e26544e98c2712c63e3c4be81db007e06e417e8204835b00743c585508353165c209867a825300742ed871d0ad204a451489a3139a26e434c8c191142228c45387f310e61e8c2a8878b0b8216144f7890112e205d44c58bdb17a623ca0bac2fd08cd058e2ed86430bc905864e689a3059e0b4471c803f131504a62ed871d0ad200742a8878b0b8216142c3858b0252306445088a30fe621cc37e89bf1f1e26ac69b864106b6190434c8f3517b6097c80581b9113904a600e87868193332400e8ccb0f16170474f401d8192008c00e876f0252007406480d90b1207fc79441298a162aba093c1bb0bfd04560068f668197190c6d240c98192032c08a812718d62882093c0cb01921b1c79e83b5003a1624094909c819704540658afb0192049c79e414b87e63f8a08ac0c91e7a00742c48115029642744578cc88297049c0658ccb078604a600e85890e421d7c2a98cfd092e366c18d8bca822b049c00e85530196162439083b5022a00245e58ab70a6629ec1f44127803a1624390875f0aa6058c7b18a7b1961045600e8589076a1c843af86fd12a1040613581c70f660ec206ac1bf1aa1032e0658f3d003a162467e823f0d764272065c0c9003a162439083930ebd032600e87691e7901de35b906a80db13ac5ee40418e0212ba00ec72103c20074011848f00820364065863f0bb611bc03684b90dee14c429d811518b901b600e8023019618fc39081e1091e176c0368077105a377435c8127022a0e6434681e31cb501de00e80230196176c31f80d900821c840f0848f00da0404093837b022a1bd4346812900ee03244df80d51389032606487011b4212ba03bc01d00461c840f0848f019618fc0368101024e04542ed868d00ee19bc0d985fe80ef078400e802300da032c080812706f6010403b801d0046010439081e1091e032c31f806d0202049c08a86f50bb61a3409480d900361c04064ca230696032200dc9e1135626544ee897d066a39d400d872a8253176c0eb81ad100e17fc0d28479045e1a4a093c5db0c7e01e40d4888a822b00740118041019618fc23785db03c21c84298853b17661ba408f8bf900a9040606c80230e420ed43b884d881cb12e452740d38c962f42065c0411e5103264dd8fd709ed01de08a89be80df3ec465f4041803a008c0f087210eca1d7c5b980c902c601dc31f85db19e23204037804115fd01de0648077003a008c0f087210eca2dcc3af8c4b019612fc26080611512034c2ab8b85096e3a42065c1e10e4200743b2875f0192058c03b802318962ad429d846915b63a42064c077003a008c0f087210eca2dcc62580d900da002402d800b07c2222c32482150c461bc45f54077803a008c0f08abd0e421d945b9875f0c3606a430b81630e22107c03b87cb14ba01ba03bc01d01b20fec0f08b870e421d943af8023157a06a411e83990c2e1c442758d3b00ee0d7434a8c4b1a26032c06440d38e7a1d0411d8f628193264c4d0899d1e0e257456d80c912ed032e38982cf0e062b6c50889e912d6271c4c28fbd14c5032631c880f1d9901de4e989ab132a09c445a8d3680b31efc26a401d9e7a058402c801d097201b40f0872100ee01a453a8e8b191e1d6c3b5836706d204042078abf16a6168416080cb08aa20ec53b821503be00f203bc161003a01b40f08afb047a323c2c986c100ee034c67a8abf18ea0a446b8407782c2078400e872100da2bec11e875f0ed6273464785930d82288434a8059141212e403b8a1308262afc6cc80c901ca226c29a80bf8f96297203bc9a3029e277c48d88e309721c84140841312e22afc6cc84fb05a605ec05480e5088e14d4717853d14ba2184432886704421f4442587a301da16f47328eee80b3058400e806d03c2016479e8077039e332203bc28d18162bec0e88cf51191016605f8077003a01640ba86b50296323a02cc077003a12e40f087210b56016403484970936049a02cc1e10b5601b402c86c0817f058450981611e3a01de0b0801d097201b40f08721036201dc28480bf06522afc100845108aa3aec7e58fe316ca04a41a1821a840312e4390832900d2049e29d81291d1d02fe00e84b90e4214240f0806d02c206c457d8325017e049c41d853b0a4a226c3e541b18ece06c203bc4b90e420c2455f820100ee2bec25c872105e20394734853b0a6a11441a18a5c84030e5410043098e420c2420780be861312e420c841715f6049c1c6416182c23cf20a5c4b903c21c84184850908aa052a1a0c5db0c7a187a0a5c1e10e42052c032416183c200740b08cc90682073c39084b9085601a4036837d16a616847db437d803a103c0b0436980d212e420c837f08a22d4a0e7c4b90e42302c1468497039d) (ReplayFast.packedGroup 6 0x9ce3228aa684db0a2c08d8fa4849f1d2c45088a51052212c26589bf13aa258c0bd8b6a819f033c30e81e7049e3c32130c5db0c8a324a127c16b162909264f3824913360bac5d5815a84930d043578a0d0c8a176c12489831552271431181bf0d661a54157836b05a2079c713830112d202d415b874a84932eb436d8da4847f1c443bf84cf13361c5c180896913ce318c50682fb138a0dac16786950e9622843f98a62847b1884371824b03cd088e4cd856f1331081e63c8fdd0e95076e05a84f5009905de3c08b50817315140bb4083890616c446185450a822a2c5c4819304460f5c28b87950f6233bc40c8797080a020c05c41d99c2e277a0e9c9d913ee14fc50141ab8a8e27fc505853f13c105fe38f87750e7e1cf41a48c5a82c7155422b410582d2031207ec82f113e134c5468b751aea02a44d1835d15c22732060c4770ac1017620683f3087d00d602a807b18fd00ce01a851120ce06ac0e9805d006a1444181803f03b609cc13780550066028406080ff03b20fc421f80fd199100ce1a88033060600fc5a1810520f20a2c0bf816301fd076e01a8511047e22da0ecc3510a1a10bc212846908e611d43a186eb0dda33141f680a101fd074e1a8805d006a143418182790cbe224c5c1904f1bc611cc2b041ab806a144479e418193c227c44ff853f1605058e1f8800d0812093a085c9d309e6275207ec1b91c4e18045f7803680bb00cc18180a50302041201ac033060600fc0858b45040e1c94050817f00ba00d407e81ab03a608f40ec823d01fa00cc392817f007e0c0c326816303b600344a541d983b238dc22088ff08e216fc02a423d80ba07640198725007e0c0c08580a100ba03f40bf81ab006e103400682cb1c8a3ca20e9c4e70816148207ec03500663b5c07e8207007e19342088443095201540da8273116d03f603580330e4a05fc181803f01fa198458d882707820f1c6af847c81fb017479e4035807e00d406e8cf2806b00cc392817f007e0c0c08580a1168a03140d58785007e0c0c019872502fe06ac5a280c501fa00d20d5c1ab03a6002a01ac05d007e0c0c019810b014223e401a8841154a39f411e86591e3108f6722894a81fb031425d84e4818b169400e85a880bb0314019803f0606042c0508207018203fc392817f0812003413780fd00ba12141368cc881fb00cc392803f0606042c0508207018203fc0bf8409001a09bc1a880fd0eee08f411fc1b9199108f601f83030066042c0508207018203fc392817f08120034137835101fa1ddc83388b6818b00fc18180330216028410380c101fe0d445a280c500aa06d413980dd116d03161f88441087a197c25484691f0611cc062423b88f61582103c303014a060466141ed9442295c50d41d98cc2196478f41d5803a0422019c03301bb198483340c58e861bac37683ec818306ac14483511e5500ce019823d060600fc06080c71c8a2b9c6644033818208f4181803f01ba08ec11f8ae7018a27d4207840900660a2c5a18f1e818b08f411d80c1060600fc13788b7040e06ac0ec81d5018a102c26e84df0cf10376060823d060600fc05080a501ea09847f181ed0882102420589f501ba09bc1244261802606ac7138b35001600cc207894a83db3f8c1f8834d00aa09cc0f640c1847a0c0c01f864d188e076c06089f5082208ec221844101423f8c24883f305062ddc5b880dc81831934181803f188e08f4060816702fe0184661840d014a110c2208471069a41dc02a41db83b609bc103424f895210fa11ec30301f2144411e82ad06a23cf211fcc370cb2391211ec1b90a2233220f6c23d040e0f2416181ec847b01ac033826f040e01741e4423b860600fc6618443088206042388205869a3c2c02a41d583da01ac033823a806700cc06e81ab03aa081211dc41b0022037210ac6ef0dd631ec0ee8942840309841b08d8483ff176c61741e183be17f4127842f0dbd077e72f85fc83a31dcc00141cf85a2072c53e8bfe836f0d443bb873e81e3104c2f2403b934e27444ba82d302f602d44ab8923213e28940db8103137a2ec442a87f70fe615cc2bb87d5101a03c47328ecd007506de0818d4a836316b42668a0119ee150c47741a993a216b426680d913c6280467b81618a7e23ba094c5db0ded040608088a10f0e041c5288ec4820328dc5f686fd1b7225f205ec569003a02f466481291452268c5138a210d3203a47ab88a114122fb44ef81a90c52058451884fb0b36165c4b88afb0202286c6dc898b04de06c20b0c16113bd06c6283803f060623fc10383fb037e184a0d4c9df003a28a4510856901d222845f68f571412268c0b084eb146213ec2cb89710202042450d8db91782261c4c54161803a28a4510856901d222845f688c31eae268c1a88161143636e44c581b905ee0a94379846682c3268c2b4801d0bb61904080892513de410c2688de707f625c431282f902ea389c0f3412991b2332405e81291eae3cf2094cf3d199202f437e81610c5218ec51c897d05ee04a20b0c01d017a332437e89e30ad203a44508b4702c21c24518859b0b2e04047c7810913b62ee40df8f2704de2b320b0c995059e0b6c16c896312fa00fc32c80b30253176c1a8871d1852320c78a81b71d4234c437a8fd28203176c32080c9803a06a205ec569003a02f40848cc9019228a44d18a271442))) (q (q (ReplayFast.packedGroup 6 0x5414f810d02de061411884b1069601f46fc80230676351c13587fb1de60b442bc836b11be342c1d8429f80160024006828d10f6045444184f1056d0a4632d8dac822b0a3414881151d2e0034275800900160a3463984b90a4231442d34291851a0a4414f8d9f09f60ade1808db4853f13ac146829f1bb201f214fc291001a13ac004800b051a14842c686990ad227d401b802100b62a5c0488749114621cc14987110caa198440b8d470ce22d52149c70d0b8e110a148c4eb051a1c54148877502710a4600684eb0012002c1468c730972148401089f51b3e169c27d8c6f1aee36d2146c59915f5056e50581ab02b50a0e2808af884f31bf451c867f0a5d09ce47f84910885004600887891a8109861428ea084971c6c73081b7179a08ea124c5db161236dc3114245837217ec01e8444847f0d4433f877b0e7d08de23b8fb10ac108b611b822d047e13c44be8d2f13b508fe4b68d2f12b508de4bf8d2f13d508b661383bd1a5e25b210ac9a713e6278c4ba89d1137a13c442a41879c6e01a467985cf0bae05140c3420799ae388469c41eb85e6334a0d4c44b0d52199a0b1c04117563ca2082c10512e504764e2899b12d22ec44d84105939e06a44d24011869607ac08e82eb175606ac06c8499050a1914267853d00822aa411b86c9020a00440d884db0b36091416440118c8a07ac29e811d099e0bac1428bab0356036455482370d92041402085350a661bac2aa82070592078c149801102c6014c80e4207850a0bac020864503ca12b40f181671cb5079647b8089052506c614282eb124a31a472d8b1503c63e9c0088916820b08541a785350a72136c24a8104823b191408e8acf0a0a0d2c08e82ff175607ac0d89041134906c60f5811d05fe2eac0d880d9035506a65158f47035106c63228aa9008207ac08e821705fe2eac5ca8acf09d637b42578fff0a9a25cc4e78f4710a906a682c88de831b187c36e8442823b07ac08e853d003a1db40d5871b07f9047608e811b0a0a29120adc973139e26944f08a2b13fe05ec27d856f183a392a08ec041023a046c14387730e3e384c1a3873f17063ec409f839c823b07ac020864515520d2c792811b213e33dc08e815b13ce27144cd88551361056e08e8cf71e4a056c0b0813d1b3905864f4870313a5056e4d689ab132226a40b089ae827b21544ca817b10aa269c4cc89310a7e307208ecfed12c5046e0208f288127352c66c8fdc80bf0a7c05381490e8901063228093036634cc02f83410db61c44285805f06821abc32280931c4e0bac2ed8013036634cc36d87a50e2213ac33f86950d02058c5478301059e0a247d88e5715520924020811b013614dc08e813d0ad214cc67c413d8e9222843e888c3021e1c044ca822d13a504764d28e411e8e2f2459487cc82370aac7ce832f095e081c45387a30e0204f202fc3fb02361dfc02f411b8bb6191404981b30c02107c388405f812606cc69986810cfe1914713830105d6176c5478289165a2aa43b686db0c4e06746b285db0c020fbc75f804102b63c9408d805f1f3a04740d58cf7013609e41ae874d1142229441487d11186212c26584ab021e08b406d411b895e236c18287f311421c047a38b2480833c945158a0d134e27cc4ba81a90081024e2ed8645012600440c68ddd0236024c36d8260831b024c32283f3081a30a4066411b8126191463e8bd1081a033206dc96513ce1e744e040cf99b20ac2049c5db0c8a0d4c1458e57012631f438880cd0a16107c68286450bb60d4c1458e57012631f406683fb0e260b3c38884eb15ba033c7658aa91a7e015420f8411084a2dbc14e80db0012079c778811b167e1a540c6826d0152059c64b8f731f662efc45087f31a12236a0c6c6ed09821cec0d840db84962df2066c5db1baa0d02049c5db0c8a3b2c139877f0ee619142ed8353019a0a2c37b84c10356033c3b68cf70126023472b8aa901b60d04311824901e21a5435981e705d620fc58a8ac3054e0d746d0832f1ee61d3c45288a710961e8c2dc813d0e0226fc0bd8962827b25cc4c689cf1eea26ea06dc77f0ee619142ed8353019a0a2c37b84c10abe033c3b68097011a2aa41fd80db027a18741a5818d029a0d142ed8f2500f207940d8c4af047e28ac4e88a0d134e27cc0d88974847f1c0419f40db87f61dfc3b986450bb60d4c066828b0dee13040d580cf0eda33dc04b8093011a395c0338da11e4a036c0f384cf05d62c5420f82a706ba07fc197866f1ee61d34450889f11862244268872b13e1036e3bf8da11e4a1dcc0d5855f0eda33dc2ed86451552188454d86db1a6617f420f823f1b0e0a740a6816f1f6616e4423884311862b1408788df1ee503363bf876d0ee6033c2ed864506a60a2c72b8ecb15521bb406d80670506046c136881d0152059c06681e70c42188c34a86db043617f413c841f095e08fc6c382cf1f663dcc5df88a10fe6230c6848d5513590a0e2ed86451d9609ca06dc5db0c8a0d4c76580f1027a036c139c68f18fe015209ec621073e1acc00440f186821ac444540db8c8a176c1a980a30dda1db43b980cf051603c4175830101b6026409081230e4d03c630e80a30dda176c1458645054e04f404c8da100f2036c12b9022819f19142ed8353163a09cc06780f085030cd43954279868a0c8a067c5db0516395c03380cf1ac9) (ReplayFast.packedGroup 6 0x195c21b412d8a060c9a081c69713b9031e4f489c7118226ca037cf990eba12743af4009820601bc004800f025a1dd408a806f025a1dd40638347050e214401e80090242022c03d82a7124e1c34387856108e611dc2224115850e0d1c38f832b0e76013c08a4103850e0024037800f025a1dd406383470e3e040c29b80a306561cec08ac053045e1584493410380de0024007812d0eea0a1c1a3871f1592014c02785610ba901be09687650205004e6d88ecd12d500260968773018e0a1c1a3806f124e002400982a7179a029a009c12d0012036403789270ee60a1c1a382ff00262f3465f401384ba2f3408a4009825a0a1c1a38013054e1c3c004401380de249c3458347050e214406c866f025a1dcc3b287770eea031c38f809b0a6e0cac1298c0d0e76082c1ae80130bbe3f540d9819d05d61c3430083a314ee0fbc0b384c3152e06140cc89d1144a263c34b86691c2a00820ccc1070e9606267b5889e830b25b450f89f913b6281408384fb0a7e093a004c0c7068e0a1c428803d00de249c096871f054e370438681b30bf617c400486f707ca1102037c12d0eca031c14383470e3e1cd40818eb100de06641158009031205240c282a70bba1c3471f85fc831300240538055054e2b2423b870d1b2104b60c480d9025906261a3871f0e7e1d0423d80f1050e003c0c280551b4e022c7444185809e0524564412d868e1c7c39f874108f603c41438eb1045e0154037814903322b22063c287068e1c7c18082a5054e036405280a1022a08ac02a80c70e7e11ec3a040c7850e0d1c18082a701420a9406c80a5022a0664115871f0eee1d940638ca9050e04b412983a318190026032806300c2002208ac287068e1c7c08a40c7850e0d1c18082a7014a0a9406c80a1030a08ac0cc80c704ba066c10d4185850e0d1c38f870b06560e3c09640c7850e0d1c18082a70142029406c82a50e3e360c42881b3037601ec1d685dd07ea17f431f8e2d018e04b47058c0c822b3b04385410d84361c2a07fccf311fd03c614383470e3e1cfc3a0807b0d1604fc7d8809183661cea03ec7650e360bec0db8351202a398414d850b00b7016c1e6875f028a33a202dc38b071206241e8823504f901161ab873e806f19c44ec403185b2072c02240218d2e2d5200bc6351a3a1a5c5fd8bda802b190c2ed8622801b0024146400b98b61d12004c00b00120034078801513ea005c6cf803100fa043477982311bf20dac01b88410eea03fc40b802101a636c46a34021801a002c00480ff102e27d41188df9021a3bcc018807d01e20054010805b01221a7c72a84b1102903fe00b8d9f00160034004803710821dd40868ef3006201f44fa82311bf20dac07f88830fbe1fec31b88a10fe624046a68db4806f0434779803100fa27d41188df906d6002c004800d01e2005401b8729022a351c1688185035e09241e28090835f19540c2c729022a351c0868ef3006201f44fa82311bf20dac0058009001a03c400a88171b86333a08ac03101e20034005800900420bfc0d786571ef9043600b8d9f0a16005c6cf876f001a002c004810d15ca2052086c00b001200344fa805b022a03fc44180171b3e1dbc08680b5117636d2086c10d0122072c018807d05a2002c004800d01e2005431982b5118a1fd2086c0171b3e1dbc5ee40318062005c6cf8783021a1c4209cc8b90af21852086c00b0012003432a81848063005c2858d9e802f03c4005800d001200dc01085ad002e00c40488649021900c600b85ad01e2002c0068009006e0084018810d91fe0434579807c821b005c00e87fb00160034004887b0a7e14446da80ff110615ac08689f500b623bc08a4031801a002c00486550c0e005c07f85ad018a03c441888410d822af200bc00b0012003407880151de60aec048869f01fe16b477980090016003407882bb0122220c2ba810d006e008400b87490c52228447f88c30a2219ac6da8be71bf1005e07f88831de615d43a488a117da03fc4418dbd0aea002c004800d021a00c400b89f500b61d242c088a11186134c3068a73022903fe282800b001a00244fa805b01fe0a4408a40ff8016003400480ff10f61c543b281388523002c0068009006e27d427380ff0b1e03c401082910e1a23fa148c2ff059e0abc005800d0012351c5168841052201f40058009001a03c400a826b006e27d427380ff0b1e367c63984b90ff621ec29f85690dda04345f18db502f616e442787a31d9a0ecc1ae83bf065e1fb448587408523405407fc00d0012002c63984b9006e27d427385a701fe376c03e40ff801a002400589f500b604540058009001a03c400a8ef30d3200dc4fa84e718e612e42d3802100b62a5c04880ff102e252c72a8661102903fe244865505261c42078c2c10cd637e4441800b001a002401b8021052203fc03e8d9f021a21ec07885111b6a3274779801d0ff614fc15b40f180160034004887b006e00841488d9f0cb603fc03e866b1bf204344a5844301e212840118c630ff63bcc29f8e4d1c950b0632d800b001a002401b8021052227d402d8a970a0a008c2738c630b4d0ade2b588ee853f17f430286eb0e260a7439f40ff801a002c00480ff1f2e2532148c50b0521061607f8fa8822b2a6c426410d851a13ac005800d001200dc01089f500b621ec08a888309da13c46cf8db50522)) (q (ReplayFast.packedGroup 6 0xd7463e87e70caa258c4ec80371b0a203c31c41a1810a24b20c8c71b0eca1d7c11c875c82ff1dbc58b4177807e25f406789dd137e09ac4ed86330206008c4ea89e302ee21c44508021182a03a460f866f13c215bc0bf4177819e27744df89e3007e25f413589db0c66008c4ea88c7120a2fb42c88177164213ac28589d70ade03a479a88a5114e19dc42587a303221f9c4b141918ade05ec53380b906da3b320bfc9d702fe26aa0bbc03f12fa033c4ee89bf04d6278c4ed863317da295c0df81a118120fec0bb81908343276c01f897d019e2774319810313c2396c60a835d10da2b147da4191819e020c4ed803f12fa27743198103004627541468aa10caa03a476888a3088621cc77d417793b600fc4be80cf13ba18cc5f68591118626fc4f1826b0206008c4ea88c7120a13ac28589d70ade03a479a85110a0a228c452867712c6274c439884b0172160c0c840cf807e008c4ea89db019e1dcc3b687810efe3ca44f18cab137e275c0d5864f0ade2cac45088a50fe6212c07784cf05d60a142758e270b7238b40bd80a912c604e431789d281df25f44ca8f270bb1033e01f89db01de2c844ca8f27019e3ca4327871918c60b3c17d89e319562e944df40cf81de2c840bb89bf007e25f44ca82d113b63c9c06789d301de008c4ea800913563f845ef87f31142068438d88bb115602cc4eb41a193c632ac2bc8752819f03bc01f897d13b61c5438882cf0c52193c7948c5105d6002417d89e3132a3c9c4d58d1714de033a077c03f004627544ed850b0a22141432d89d718fa02ce4b182c112f900fe01f8f29016619743b98bd0816700fc56d808393b627644ee862b006e040c79480091356008c4ea88c7126e24143b287770eea0a344f189bf2006275c5dc8f3506ca0a54450889f04ca07ec3ec885f1516020c5cb403f804627544ed88c7126e241432b803f034207ac05989dd0206142c4eb80ef190a1ddc11889ab13c206ac4f181b90ce615bc7fa8407065e223c39540ef937e00fc07782618342195c10940ef93ae02cc4ee803f03d613ac179865713b6008c4f081ab037230dc13086731fea10b419780a101121cac4b18fa3162a225444b889902f606fc1ae8bed10961e8c52b85bd0d9e0eba059c03f03d613ac0d082f30cae008c4ea89db0ee61db43c0877f0356278c4df89d7186e09842b7842d1656028445280ef12c500fe17f8cd30372195c059899500462bac21a89d3003618143798e2510a21a2419789e1007e258c0dc82ff0cae27546698489086a275c0d5860503b619bc41788910e550b2e4b189bf13ae05ec19e87891022007442589d503562c0a161c76f0e210b06793899505ae26544b189d308c22fd40ed42bb80ba103425b84911611006e32b80b31942334a008c2eb05f627844df8335132a0c344ee89d705fe0c044be801b17ae22b465789db003a0042058c0b115250aa64eb86491a8201b469d8c7d1572274c4b18995137e15ac42a429b93c626fc4d583650696258c766897d05fe059c5758d36852b304c60f41f5937e25f413588c7126e26547938fe1189a0b4445687f50fe60cc41998b13101a1e540fa8ecd1bbd0a4e32a803485231ddc32a8ab884e707740944219850e0caa0f2ca6f17fd077625e84bb00c106c626884d50ad6240a04ac5ad0076025417586c918b2002480481b11a0d03ee4c78009137a25d427d85ad01f600ec1758285036a1c7436486f718b23ccc80485e10362079429b838d162a01a403583a0836b2744135817b09f616b45008cf70b72211442787d90f46146c478830f1d9900ee4f980090b5a00ea07dc6c70b5a0254324834b0a0a104c01e80fb04e6187a01dc215007633da04ac66105fe1c4c4f18775141a1ddc17f8aeb13e6002427681b519ee025461e8167007506d617f8aeb0eee00243308a33042a084c154416782c60d2c33082851dd23bb40ee8c3102ce06d41d0802504b60864312428d8eea1d944eb856f13c509f62ad828c84df22847254239893a371c06241e9979a1cfa06bc2eb1c4e06e40f482851c5a133c28280d683d30a141758e2d00ce059c0f48e5a82d3389c1428f93028638b407c8c308287176c5b785ff08f2389203fc18b028607e403f84bd0976018437a86ed199219047ea8ef515560c2c0b48f3c840b1cfc2e6874282d30d443be87e90e7e07f441a8c5a80ff062c0a184eb09ca13840b4807f199107e614a8fd080ff176c320807f0bc9057637a8d5c8287104c0c54141942e280c2b789f6806700cc1a882f704fa05041458b43054a028c044823917060154176847b1cc21fa402386eb0c9a050c0ae83cb04de07e4310839f0d8505760ae8fab0b29050e1e883cd03f2386c310414184fa0d4417b81411e2a33143f4847b040a05143cd8bcc828309f41a880a703fa05040a1879b0c862f320a1c35105ee1fa437586ef198a3a840538bcd02861e6a13ec64d04fa1dec3b5835105ee0a3414885db1d410a4661483f300c90a365e68b5d0d2109f62958689199101963798289051640aa031c77715710186030806500c6003212eca2912e227f44d189b913de15e464c8a8c84a71acc358800c849f177c3ee88f8846b031c4b584f113d108c63b88aba845f0bac17d80c684570ba468d41e78dd6355c20986470d2a33320d7c67f0f41065e0cb81e6833b345c53780308337) (q (ReplayFast.packedGroup 6 0xdc1d3806513c614bc2ed864301d600540df80cb0d1206e46d1899505aa01ec098866f003a275405989d713ba231c49b890517be1fc43fb885f0f7e04e401f861e82731a5435c861d0cd2199c70885e5041e0834225814f0f7500560dc8c290c86005478286bb04fe1a0a032c3a7006e277400880b313ae1c14664852f0e8e1e2c0788551135627541b28ae31142228c4538b4710e61e8c6b1812712fa190c03241278c760b7c1358c110e1216d41d840b380221c1466486410165046e008852f0efa1d2c59d835d19ca274c59382e5127a08ac0c186bf014d042e39f87410d16316a059c0110e0a33242ed852f01d6316c059897d01961a246ac8ba700cb004429787051992176c0658033137e1a240dc8da3132a0b5401b89dd1ab201ec33789e31ac60dac5d18791037e228444f87f310be3a6c334820b0216046c21d8064823706e42ed8567034a09cc138410b83721bbc7af82ab0876028c03040b3802214bc3828cc90bb603ac62d803713ba231c49b89050c7602cc4df83511eae0d543be8e61008e2754377874513c626ac337868900f6358c76a813100fe258c171870910fe221443e885f10e62b1470882670da21d2c074837302ad03ae3458126816700dc0088705199214bc05986891ab202e45d389e281730044297866f13ba18ec6b18bdb10de21b442f8ac50cd2307c3a5820b20a626aa059c03713ba09ac00882df0c761c1466485db0a5e231c49b85ff11ca249c0d389e313560d9405787431ac61c743c889d51142227c45188a70fca2d1c42f88730f4607dc3848e1104ce04dc1d8879501d6377a057c36513ba00441978d1d10122b146b18c1e806f00443828cc90bb614bc31e867f035e3b2c01b877918b61d141a88d59171e0faa01bc011015e0a144eb8037137e1c1466485db0c7a14bc33f85ff036617f476581af02b20fcc01a8e8d13aa01840518bc7054e278c174856f00fe258c01e817b016600fc4618847114216e4571853d124e26aa059c28501460a9c1748ce10c46094c15f826d03ba1bb4289818d0e7d00fe1fd8413007d02be00889d7006e26fc3828cc90bb618f4297867f0bfe06cc0d785fd1d96265406683fb083a0fac11e87670d2a278c1b5874b1142230c0ac8413021500fe27989d2806f275c00887051992176c31e852f0cfe17fc0d981af12fa17f4765877b112608fc1a880f10dde1c6c3a289e308ee158476a814912c624f41718995019a33941fd81e709ae274a008c9df007e00444ee811b13be00fc00889dd006e1dcc46e403793be00fc00889dd001226ac3b9909f05522752008c9df016600dc4f18b33007e277c1a589df002226ac0048f29050e00fc2ed8e57006e278c00e81ab13ae02cc4ea80af137e1b1c4b1803d01b2274c79280b90ad623bc63e899481b314146b284130d7223fa05cc963003a00240d5828713ae27544df89d31e4a15ac47782cb132a0cbc1758b310a6e0a9a008c9d7006e278c00e89d5015e26fc363803f13be02e44b1817b05521d944f08f29035619cc1408011112e335c42589d31e4a2c0a05cc9df069600fa059c03f0c92277a01bc0af137e00fc4ef86990166228c43980b90c7e192c4ec80370c7225f205cc0b90166229c3d188a10fe602bc4ef8747007e036409689d700120a6a06cc9d3017202cc45387a311421fcc05789bf13be1d1c01f800901b21dd414d89d6817302cc45087f3015e26fc4ef86c7007e3ca431f80b913a604e40bb89631202122c4ca41778602143c57b413993a61d1c4df878901b32b7463e89631202265205cc9df0a0a277c01f8f290c7e18bc05988a10fe602bc4df84cf132a08cc1b582b31bae2cba059c0af137e277c34c803f183e03a43a589ab06d603644ca89d50af215bc4e989d70a060024794863f099d02be36389df007e02cc4f180b913a604e431f80af193637444eb40af93be00fc1838963113e217c45088c313be00fc09c863f0172274c36380b313c61a6430388c705f62ae457b804b0f0613ac4f089d70ce615d4334866709a22f9c2698fb3015202bc5918001042226aa09cc9df007e3ca4067c2fb045102e64ef803f019e02e479440cf8ea2277a05cc7771a8102ce4ef803f0ee2020c31f8ab881070074794871b04960cec17d83511cc209f40db403f93be008c4ed89d5007e033c0bb8dcd13ae020c4f190150a0a14440598231070e19540c88f28810737344eb89db007e25f406789dd0c66008c4ea856f17723c9c17780b919ae14140418b208173276c0678103007e25f44ee8dcd13ae18cc01189d50ade03a4451887304ce2ee479381bf13a602e40418ac3153602a409c40b98ade03a44508bed0d5a36f444f885f1c22229442588c3118e24dc4828ab30fce13ac4b181390172160c05786a282ef277c06789dd007e25f44ed89bf02ee26547938db905a2216c5f68c6510e203bc1588c4d13c60d744d5872302fe1dbc65b833b08c105fe4ee89bf04d6276c3198103182a27843b28239032105de4ef803f12fa033c4ee89bf04d6276c3198103004605dc0bf81eb13c206ac1758673182a087c43889ab17da25220f5c9df019e26fc0bb817f13ae276c01f897d13ba18cc3b281eb1a92258c11c887110f22fb43d18a571d9a06fc1ae8e5a847327740108d27006d07ae3b2817f13ae00fc4be80cf13ba09ac4ed81030322) (ReplayFast.packedGroup 6 0x6e44ca897d04d6073a00bc03700ba032c4f1801d13aa00444df852f002e04e41978d5908ba03cc1a389aa81e70c54189820d01e504e60088705199200544ed81031472277401b805d0196278c00e842d0dd626fc297873f0e861da44eb8139046e181209cc01513b600443828cc9034e06e44be826b1dce073c4b189950247028408dc2e9054d005e01b89bf002227743828cc9002a276c081805d0196278c375852f0ffa1ffc3eb8b4710e6202c08d81b912fa049c00b876913ad046e00e860500061da48138101846e1d0a079c20f0422004400a8a3913ba276c3828cc9118e24dc482811702260c4452a87ad089a1ee41ff8c0910a6216c1ec87a307de347430280ef837225f2065c0110e0a332437589bf002a276c29786a7019622ac62d89dd124e1d0c39e89ab065e0d9460f88a70f4634744be81b9204d032e00a89db00221c1466486a7137e1d1c2ef842d0de21bac29786f90df6231c49b89050166249c7ae87430e7a26ac22e832f0f160d9460f86c71142227c3f987d706260c54108820d0222010c4ea8ae90a721254698860503720a8c14e80ef1ace17ac062404382262954021844d10d219f418f40b393ae00544ed86a7137e00443a3852f0df21bec38288c7126e241429e8a5d13aa15bc3a4889f0fae1f6442f85190a361124088811513560d946b58b97062619a419783310e7e010c3c588690d8e19f202ec0110e0a332421686f10dd600dc4df801513b614bc029804f03760d5c0228f5d054a0aac167809b0142022c044896300ba278c65580470e0e18d451c897d0ef23fd413a89d7132a05ec1b58b9f174622840df87d1040600e4079405d803a1da42b04047808e275c45585530b82172c4ee89d509c6274c7558ac711a1011e29e85ad110215842b485750f92331a01bc01513b600443828cc90a5e0d4401b803f13ae011c11f873f0e86277451c876b13c6017421685df010202cc02981bb09de0af4152899501160bdc1dd8da9020102ce00a89db0d3e14f4008852f118e24dc4828a5d13aa15bc3a488a1113e2fb43ec885f1782146428d8e1107ae121c088873b135635ac5cb811700cb19a433b86a280bb00443828cc90a5e00544ed8037008e08fc4ee83510e7e1dac4f1869f14721d0c01f89d701d636942fe8a5d12fa11dc4ea8ed50ade258c0fc874905c63f3a023c03f13ae1bac38d871d0e3e36942fe85ff13c627544d5897d036615bc31a819d177226540df82e5127a052c164403f86a20d543be86eb0e8a03ac62d4037802214bc1a8801513b61c14664866f0cfe01ec13c89dd020600dc7ab83550efa060c4ea871b0e3e278c08d88a111462fb44398a570da606fc12f8acd176e3c9a01bc0110a5e1c14664868b0d123b544b1801513b619fc08189dd04f201ec33781f9006606e42fd897d05c61c24442887d152a00f460483fb10e622f4368403393ba0d4427782bd054a3ec44ca813b05ee39840808921008d00560088705199214bc37c803713ba02cc00a89bf06a20194019868900f61a2c4be863b019604e443e8ac502ae3b5401e864100ba00fc03081b31c4e13bc15e8fb102761d0473083bb13c61fb46728790807f176c4ee89d7006625f431d83510d1201ec34581390e0a00f443e88051cda028c2fd893d02ee00fc20889d5147e048c05e83e882ef05dc21f405d8bb60fcc206805d02ef11047c1851309222dc20abc0110e0a332400a89bf0a5e01940198289050a0a2c030815702b319046fe415780221c1466480b3002a26fc297835100ca00cc03d815700fe0a144ca828b051200dc4ee86890d1625f431d813910fa20141fd8ef713a609c426a415785120a2c030828505f2029415685f7121904e64be870502720be476a80a505120a1414582ad132a01842fb82d91bfa1c2477b8a30819700dc4ee80110a5e00544df8065006625f431d870519921a2c34480b313ae1bbc0658ed511422d1c09c406580221c14664806503fd032e38d871d13c631044ea4065806e277400887051992176c065897d0c7614bc00a89bf06a202cc4eb80650dde1c6c38e89e313aa15bc07488a1168e04e417c8b43054a029405081bb036601541fa806082731c1403f8bb512c501962ed80cb12fa18ec1a889d70e0a1cfc3a1876b08ee278c32083f301d617fc02a8a5d0366052409f89d500c224f42b7828b132a3b545a182d900fe0eec38487ed10fa3dbc4d5401580221c146648641002200544be82df006e277431d806513c600744ea852f0e3602cc4eb87051992176c09c86230c420fec34a81430366055c33785fd07b63c440ee89d31462186427941578c762f6c43888c3007d050e38d801d0bb617fc5b7868900f60f6c6ac8f11029e104c2614139806e277400a897d04d6004416f863b00ca278c1d380b30e0a33242ed852f037e04e44d581430bfe2dbc344807b1ab20fcc0a780610512389c0f1905e829f0a2c05182aa828700dc4ee801512fa09ac00882df0c7614bc03289e30e3602cc3828cc90bb6069c0d981f10fc62c4c529888517be1c244ca8a3103ba315a09cc705050e1b9c09c81a7036607c40ee8b1314622ac209cc287068e176c2ff8dc1028601ec052813b20b5005603289e3003a0e9c059803700221c1466485db0a5e190c0dc80eb002a075c09c89ab050e04546e085670a6d04e600887051992))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc344807b0bee00ca02ec01500222774023852f0e3600dc4ed810300ba26fc172893d070e1dac5bf838101ea0f3202ec97d006e004402380050c521c14664852f05be09ac02e866f00f61b4c08d887103f230ea02ec97d008e0044297871b006e275c00a8705000a07544ea862919921d0c29e805d00be0a941ee82e912c604e41ae8ee680bf25f400882df006e275c297871b002a1c1400281d513aa18a44ed8cc9118e24dc0d385ed0366315c0ee89d31462398c2b5887f110a21f44438c490fb22c4c42b88051096146c0e28241009a1aac0d0405d8a7a18a47d8811b0bda06cc4b18c5703ba33ec4404047802214bc002801513b61c14664832f068e0d441ab83591ab226ac03d80470d2a040c4df871b0ca62f143b3897d08e61b9412f827b11d201dc4ca4047802200dc4eb852f06a226fc6ac845d0e0a33241ac807b068e26ac19780050c5200544ed86590ca20fdc4be89dd05be09ac0fa804705d217a430181a700ba06fc53f405d85d20b7c3828e7d058a28c41ae8b3d0e11011e4df897d05be1c140fc8c8b067900de0088705199214bc01b803980ba0d5c1ac807b029500de00a80110e0a00144ed8cc90a5e278c6558037065e0d1c1a889ab137e0d943a588a70f461964328897d1a3a277201bc9e3000a00443828cc90a5e00dc07389bf00723fd44be80470cfe02e2023c0370022001429787051992039c4df8039054a0ba44b182ab13c600544ed8cab0c52011c078873f00be26ac37586ed0112307c3018433114210845a384e51d56274a023c011000a14bc3828cc9006e039c4df803905560a94174853712c63fd44be82cf002a276c65589e30c521de44ee80ef0ab6157439781fd011a022402340ef84d6004400a870503aa275431489db0a5e231c49b8905124e26ac1b28c1f03f6228444f88a3114e2fb442f88730f4616447088c1104d204dc1d8848302e100e64f180110a5e00544ed8cab0c521c1466481a7037217dc0dd85f912fa316c16f89270e8a26ac3bc8365183e27740fd88a1114622a413583fb0fca21cc27586d703ee128401c843c81cf1df417282a5001717dc0dd800a806f0044297801513b632ac4f180050c521c146648995001a0d5438f89ab033a39c44be400d932a26fc1b580110e0a332451a8005002a276c5d186591e4d001600a89db00221c14664852f118e24dc01b89bf001a19bc33f868904f2040c6ac800500ba278c05c897d0372368c7128995146a0bf44b18b9f06d62e8c45081fb063e1fcc1eb848705660ddc0568a6c80bb1c6c3b4810a800b00443828cc90a5e003433f801513b6040c13c8037137e017400289ab01de0d741c880e7132a0bd47938a7081df00442978705199200144d580f100ba1c6c01b89bf001a19fc4ee86891ab200544ed81030d1619bc0d18c0d10be1af44378dc116aa03ba002c037137e00443828cc90a5e003433f89dd0d12356400a89db020609e403d866f01e60d747f081270236258c00282e107522b04384411b814a046a093c1f9045628c2079c9d7006e26fc0088705199214bc006867f13ba1a246ac807b0cde00544ed80e712fa0b7c0108ee710e2258c3f980a502363ae2073c05d003a27544eb8037137e00443828cc90a5e003433f89dd00f604c43448d59002a09e433789db118e24dc48281b91b4638944ca8a3505fa258c0fc870910fe221443e885f10e6215c52981a91c02039a02ec0110a5e1c14664800d0d12356433f89dd006e26fc00a89db13c61e2c05c80f112fa26ac0dc8da306ca389451a88a905fa07e2006c037001a0174059c0110a5e00544ed89bf0e0a33246d2897d01d605fc05780cb0bfe06cc2fe801113c61c14664852f01663462065c9e305be18d4382871f195626ac1b28c1f033a07ec450899507f62d1c38481f914b628c2057c77918b60fac3a284b31ab10176008801513b61c14664800d1b4a25f431a85fd0a5e03ac01b89bf118e24dc4ee805d13c61a7c057871d0e3e27544d58365183e07ec450889f1146229c01a8b4710be21cc3d181311c2209a4608812709fd02be4f189bf002214bc38280030f16316c4938743015e26aa02ec037137e00443828cc9001a36944be89dd04d60b7c00a89db0c6a17fc0d981a70bfa14bc075871b0296275c02e8ee712c6032c4ca8f271b2e2982065c01d18ae0ba40ee83df1c5a030c261405d802214bc3828cc9001a03ac0a5871b003a00544ed8da512fa18d42ff81b3034e17f401b835d00ba315c0ee83df02ae130a02ec9bf13ba09ac008801513b618d44ca80178206073a006c037002a00443828cc90a5e017406589e302fe28e4008852f0e0a332401b805d0196278c0bf801706ba00544ed810313ba26fc0068fe101e626aa0bfcbc7178a1d9c6ac847708e618140dc83ea801b0044297805d006e032c4f1814b0e0a332421686eb02ae0d741cc8397002e00345e38bc50ece1ad46ac84730dbd055e4eb89bf002214bc2e1896302ae2f142c9853d0ad222020abc0110b8626fc00a89db13ba001419781388297316c4724005937e2774382896303f20b8438488851112215c3d18a57067a06fc0024139802200744ea801513b614bc382873f0e861da429e89d70246258c0fc82e111021c242b5888513a6215c48a8b8a81e710b437583470e1630346298c17011609446e082cd034e) (ReplayFast.packedGroup 6 0x1040118da102b50046002870114161bf45138041004627fc327801f099e31f473989cf09d614143b6897313e23d1c7b9817b0302211c42188c3158a051c45c400d8e7a343439f40078ca2001437e80070e3e1bac00689b90e3a27f438d8a29035e262c48d88e3129e19fc2ff81a700221de43bd8b57141207644e68d7506ca227c3eb87d90a32146c5cb8d6b08921134225811706260cc400aca550f5a348c0ca40118cfe001c37585ff0366069c2fe8ecb000a1bf438f800d13721c6c51481af13161bbc0088351007e1d145ab8a0908ee3b5402a8971029224f466289a3059e0dc400a8a1b0d4e3e445304015934603341fd84d7082627ba008c0050dfa1c7c4dc871b1452262c38e86ef139a02bc00883eb06ca2d5c50481d91436128423880270e9a356402a89a3114a046c425807f0b6d00360d7867f1cee1dcc32787111d96077c0f0827a800f19fc00387730c9e074414f40078cfe001437e800d000e286c2ed8c20800f001437e8007036606e44c5823f139a06ec0d388ab0cfe181c00a85ed1d4e05fc51480110d4e29743a18927053a26e40248c1f0bd622843f9906e802b003433f8ce28023001437e89cd002228a2006c007000a1bf40068a1b000a1bf433f823f037617e40bf8a290be606e44c589cd036622ac00a89a32066009c52e87431eba0a641fa8061098204a2013c2d1000a1bf4504891b11c6253c4fe81d90ade392c450889f0fe61f6475b8b2f0566146428d81c702a60214226844b14d5005600286fd14520fbc50482af18b21a341ef81dd13fa076403089ef1ff228c40408097022a26e457180fd1142229456987d91186212c2658d6b11721aac2dc80e1013d003600286fd0cfe08fc00381bb0bf205fc51485f30372262c4e688ab0366069c303800d050a004452e8e4f124e0122008c0050dfa1a9c504891b11c6253c381870113fa07642b78b2b113e1f5c3ec85190a361124226844b022204544dc8365172e046408b831312520cc40ca8042801b28a44e689a32066072c1688b5a800f08fc455867f000a1bf4699800707de07440018a1b0ece28a400889a3206600343a1853d0d4e2a8c450882917da00542ff86f31d4e0aac04d80a103f2132a00ac6290ca62ffc4c5400d847e001437e867f000e000c3b381d1002240cc5148d3314360cbc1a38d590e7226e422e83f508d6005400682890516018200ac6fd1236238c4a787030e0217fc37886a71546227c3eb831506260444108820d0a72010c4fe4011800a1bf400382850cfe07440018767145234cc50d83ef1156194481383f30bfe084c15282ab0e8604042ef82e901363f8c29e8a5d03f2132c53c882518da0b32006c0050dfa19fc00381d100061d9c5148d33143608fc4e688ab1412246c471894f03aa27f40ec81010ade0cbc1a38b2b1372227c1b28d0e800f19fc003400580221c142978cc9000a1bcc377800d13c600544ee867f0ece2f1c00182990c050056008870519920014144828b00c21bcc00a81b9002f196459c4015802200141428995002e26fc16a828713563f842978705199200344f1803913ae00544ed8631126e24144be8f271d7209ac77387f50fe62c4c42b880d17d22ffc5ce80290d421e9a00bc0110a5e1c14664800d13c600e44eb801513b618c43638005050a265414389ab0dde231c48283510ed6398439f81030cde01ec09881491e2a25f416c8db910a6216c5f6885f18ca21c402e8eb906de098a006c011000a0a241458061050a265414389ab0de600544ed87051992339400689dd0d3e1d2c45087f3006225f40dc8b39002a276c0088005050a265400689dd0d3e0a1c672874b114226ac3f9803112fa1c14833400d802200141428995050e26ac37786f3002a276c3828cc90a5e19fc45581af047e02cc4eb897d137e075401889d50fe609ba002c0110e0a3324002800d0ca22772006c01500221c1400281d513aa14bc00683471356005c4f18351137e0d94197803713ae15bc6ba88a70f46332468e865912f9003601b89d70022005c4f180150e0a00140ea89d50ade18a44ed8cc90a5e009c4ee869f0e92228444f8bed0fb21834006805f0f1602344d58c831e4e01c40888a9f0a7a146a046c0110e0a009c00b80370a5e3324002800d00be1e2c1d3801513b618a44f189dd0d3e275c0ea89d50ade1d244508bed0c1a182c44f885f0fb21f5c37c88c7126e24146b5869f1c2201740328076801b00544ed80050c52005c4f1802713ba1a7c01b89d700221c140ea89d50ade1d244508bed0c1a182c44f885f0fb21f5c664852f0df2231c49b89050e3e26ac7088d6b00ba019403b83a70196003476e897c80ef1e541ba87b510060ce418a8117008d019622583ff0cda147c0c98a5480bb19dc1068668808f1eb43da8d030f72200c1078339062500ce708860b0a3614645cb81170232121c2268064804f004438290730009005e00280110e0a3324297871b008e017c3b380110e0a00146648659002214bc3828cc9002a001401b8047006626fc4ee871b03aa276c4be805d132a3c9c13580770e8602342b083f7002e0a941558603004e0c2a00bc9dd04d618a40d38016811b004416c80050c5200544ed852f1f6204fc0d381f10fc6294c6268a6113560d743f640778d1201ec2fb906080bf1cfc3a0807b0bee3ec2019c71b0ed6)) (q (ReplayFast.packedGroup 6 0x57c02086eb049e359c12a826d054201ec0808604808319540758f1105261cc4397872d1c76053201dc093000e1b1c00282b9020e40ec45088a5114e1fcc5f6884b0f4606f41f3895d0446267c4c989590c1500de04980070d8e1bc40ee81b3204e17fc30082ab057219bc1f7809b020e40ec0c288a103322fb41058a830c2500c607f88ff09c2139c0348e988057141432a8c010826359424888fe804f335c17585051b421954095871d0bb60324113401b9a4e003200cc5b9108e21145f687d910be35ac01940118a7e15bc7df8e1d0a31003632a801105d6006c7ea809d00320a1400680070d8e31f4267821302d200f40dd8027052601441ac82a70146018415d80d6804f1d1c00386c7158600142ed8023020e38b467b87490152228445288c31096134c06d89e70a7e279200dce73002100663bb8d10802336840068747013a002400386c7000a1bf47928019004e024c018857516ea228445288a71186212c3d1802b1aaa043c2688daf02f225043e983fb0022176c31f8b090c4603ac0df825904fe006c5a6895d0b0605ec63883e2803718fc167890715ee06e46148435041100460068019000e002404e8f25004e00c42ba874701262dd445088c304ee043c011813d12ba004432a82ff03722b6c813801b0de62142018c74701261b1c4e2811d136200dc3f983fb114237a460f802d8d2a2c22013c019013a3c9400687470012001c36382fb06a21ddc1d28cf7004e233c4b4899b13620dc472940278e8e33dc1d38f25000e1b1c00287010dfa3064450889f114a230c3eb87d910be212c0158d55036209dc6d789410fa6240c1fd853f1ad6300c2dc84a302de0f3470d8b09020e017403b4019801a1d1c04e8009000e001438089091276232c4f389ad132e00641d38777074a363467b853f01d21a6400fc89f0fae1f6442f8d6b0a320174708844b00ed006600489ad001a0dc4003809d13ce259479287470d8e00144e08019004637a467b89e5114a14fc42580da803300244d683710c7e0b4c0bd86990f222e8c45381bf0f463b341d8897f04be0bfc565400d813a002400386c7000a003448488cb13e6279c4d6801d0eca2794711853f12fe00644cb801f15ba2ae438989651e4a2704167817b06be09ac1d8880d101620443f9885f10963fbc5d78bdf01b616f42ed8155037e071c0758c3905261a54098805d19dd007e4cb87651c4625fc31f807d032242544e0835d05a20a5a00cc00d13e61d94121400d813a001c002801f0bb618fc00682eb050a0cb45618c7d00961d945068e7301f614f429f8a011d520252006c09d004e007c31f809d0012154456e8ab9001a33dc10a400d8bb618fc075809d15ba0a4c1ac80510e260b3c55c80d300da154400480070e3600343a0866f0a7a00ec12483fb028600dc00c86950c421d7412b8196803306c441b87c500323194417885f0fb200c41ae875f0ad201040168522808323ec4958991188a2662016c0b5056a00b44778933135231144e1403792d204744cd87f7016a0162018c031006e06c201dcc25123900de4178833106e230c3ec885f10e61f1463287a3108e0064039803712c2298c4c9403784d63b3436a83b111ea257c4b385af188900c64bc897b130215ac1de401f813a002400386c7003e009c018871b0322388c03e806f12aa2af40b580c480630024506832105220ae47cd803a804f1ddc3b28a0d0642368401d401f84c20a441578023013a0024003800504861d944de8a0d131e280429f8dcb036a25d2008c9070459001e00287030e021bf40038a211422288c00489b70022281c3ef8775007227ec512801f13da15e432a8c2318fa25bc4d084f110aa018c4e5401f807228943ba8009025a376c28186290c7e195c5908a1911aa041c4c481e5134100460028701000e288c3818a110dfa28842d68011004e27ec2b7856b003e28944f6876517c5009e2b4801d025603947a1401f804e15a42d680090ade15ac51289ed0e361d9455e8e230ebe096c01e801f05d601bc360863f01b1007e12d8fd50e26077431f8dc7003e0e6a013c5ad05f60d443bb83a513f615bc512871b1cc2066c02d81b68023001c00286fd14421c0c50886550021007e2f48c5680230014003801112de13ec2d6870114461bf45108009136e1c0c5088031144a009c06789cb003e35d40bd853f114222944fd88c310961c742dd84a1006e38841758c0111d500de2ed8fd519ae1a3462b88ea804f001c00286fd14421c04511801112de13ec0188a25001226dc3818a11004627ec29f8027003e230c3bb88a118fa2e441b889a0806300244db87650e2231f455c85051342272c42a89ec804f25bc2d68009136e289400f82fb0eee335c63e88ea803f272c5f08d748023001c00286fd14421c0c6d08a10800f001438186fd000e284c794909f0ee60044501865b0f4a058449f801f15ba25aa00fc4ed0e061bf4509877318fa267400489b3213e27dc06f81db046a08bc461843702c6228450b831916c5004600287031e521bf450987731ba5001e00287010dfa001c51380410c9e00443bf8e97102612d42858c2305f638840c34011800a1c0437e8a270c9e2aa40088fb3000a1c0450586fd144e010401189ff143a273c00f876d1f0a085c3d28973120e26344f881cb016a244c0ed401f800a1c0400886fd144e) (ReplayFast.packedGroup 6 0x273404d80a506ca307c44f87d710be004c02e8665062e045c08c85170d46132c03f8a1a8047002400286fd0896113400680071e7a332401c8a290d32246c471894f0cde1a2403d85fb1ab2004c44f8c1f139a0d5427786ef13460a9476a8371059e0bdc4b88d090562262c1bb80ad1491004e0988009000a1bf4224844b089a001c79e8cc9007228a434c891b11c6253c3ec885f00ba19a43d68211041e1e3c52a87b90afe146c2648087015602dc4b889a3014a3eba008c0091e7a003462d8007000a1bf4664803914521a642d688e3129e1c742a88f57139a307c450889f11461fcc42f887300ba0044337807b0e6e17ec3338131088e004c4c5826b0862006e22f84811045004e00286fd00123cf438e900713de33247ab89cd007228a47fa89a3120205d44b8401180123cf4664871d001a316c68c400d87de001437e80091e7a3324345800f01d6003418e89fc801f001437e80091e7a0d5c66481bb0d16014c003803914521a6437586f10de6177c2ee8ea706aa3d7402282ab1fc602844e6853d0b96170404d8c1f09c622840c59092801b001437e80091e7a0d5c664868b000e03ac00687450efa2734007826b1cf5003e00480050dfa001c79e8cc9007228a434c83570d1600343a2877d139a307c44f885f1c22229c3d188a310e61f644508bed03761d0c37782a5059e0d940758629044216b448d88e3129e1b1c36b81370f2a208432084a7143607b42be806503f5003600286fd00123cf466480eb0c520d5c0dd822107de001c01c8a290d3214f400686ef0e5e0aac152809b059e19644c5800f05f2273460f826b11420044849400f800a1bf40048cc903763cf41ab86ef055619644c5809b0dda14f4345804f07de00e45148971014e19041f984210866003c0448a791fb627bc0c58579004e132c4d18825059a2b141ae8636802313ac00480050dfa001c79e8cc9007228a434c8c1f113e217c70888a70f46228c43987d911422fb41b285ad1236238c4a786d7076204dc250816f0f2a175c3ed85690066146c50d811700fe037c0be400d8a7a001437e80091e7a3324075835703761a2c1f78007007228a434c8355008a27342e08c1f114220a43f9865913161904210906f050a3a941558123070a026c0c584ca8013003400287030036271c79480091366001c363802b142e063c7e68c1f114e1e8c0168775140600441a5896b002613ec4c282ff15d6059c011402d800e00340028703003600ac79486c7005a2c6428588dd15ca30b2016c00d000a1c0c0158a1700363ca400480110c920d2c5ee8d4118fa13ac011cf2d018d004600680050e06280c00386c70056063c79480091366006c4e38a17183e227c42f805d0fb222845f688a71f9a251448888d7141e008c4fb814103a638440088d6b172e146c3d6844d089600cc334811714aa1ee436681cd048d00ae00680050e06006c4e38f29001226cc00386c7003a1c6c3b28adb005600b40e9803700620cbc3a0823b0e7d00de324834b17ba350463e84eb127e031a018c9c7140626143638a0f11a622b44b58839133a13ec0bd88111642212c282893f0b7100b63b28adb130a00244d98b1911ba2674507824d189900ae1ac81e880370014381800d000e1b1c0418a17001a00143818f29019e283c3bb8009000e2b6c0318b5f0c52142c2828a0302c2006c45f80a92071009e05a82d717ce2fd4684401b8c22326a006cda1000a1c040068027131a1954003802d19ae0b3c17d82eb139e3ecc015801b1ee60dac01880a91d361fcc450874b0d2a1a7c6b28a1c80630dac00380050e0200c43f988a10e9a1d2c2b4869f05062872018c36b165e29840df8a97143900ae32a802d0a0a003466b82eb1f66001438082fb139e0b3c013803d12e6263400386c7141600ac01884fb02f6287401183fb0c66072c0d5860f10a6216442d8ad3109607cc63285bd17d20ad425080e3058e081a016c00d000a1c044b98027131a195400386c713e213c401b89cf005a282c0bd803b18fa1e2400e89ff030215ac423884f11861e8c2698cc11d9900ee00287011416273c4b989f109e23ecc082801d13fe06ac15b402d800a1c0400689cf09e2195428584cf05863ecc7b980b506d6240461387f70fe615e43df88a113fe13543a5812b07f600b201bc00d000a1c044b982fb1faa00dc3c18812806f003432a82fb086e001438089f114163d1c006865505f610dc7b983a7000a13c43808027131a247c4a988e7000e00dc7d982850076228444f88a511861f5c42f884b09a2134c2c1854f1b5e0fec0548e2d162a2c8c584838313761a5423f805d008d00ee64d8006806f00142788701123e254c00380b517ce0b5c41b88c318ca2284684837714c60ad43a48379037e1a546a88a1c804f19540068007000a1c0417f81b915b628cc669848919ae3f544b984eb141627c401384371ee63d1c01b84d311862c1a01bc0a9016a3ecc7fa83b71629009e002870113e2282c2758a3312e62b6c17f80070d8e273c3c4817b003a06044ff81ab108e21142b588c30fb223bc268804d0a323ecc1fd80a9088e0a147fa8b150ff22c2c3ab875900ae082421c849e8037140c161400d801a002400386c70caa368466b8505025a0b3c17d8e2105d60bfc00d8765004e00ac01883fb081e102c8098037007602a427185a702ca))) (q (q (ReplayFast.packedGroup 6 0xa1c1a387550eae3974086401180123cf466481bb068e1c7c048400f800a1bf40048cc91e7a03c40dd83470e3e06cc3b58a290e76002400286fd0016282479e892714ba27f42b7853d000e044428d87d91b1100360dd892714ba27f414383470e3e06e44c581b3034e28242ed8ea70be6286c39d8011011e022c006876b127a28a44d1856f1e95003634b86c7139a1e2c13581cf13461b141c88f010435002e00286fd00123cf4664800b1372003400781bb0be2316c493400f800e1b1c00286fd00123cf46648039001a176c2b18ea70bba177c378800b137203c43be89cd050e0d1c38f8a29029e0aac03d8fe30142022c493820512e21fb42a9855b0b96170400989fd08b6138c3c889ef031622842bc8c271186268c6598a651ab5003600480050dfa3cf4664800b137203c43be89cd050e0d1c003803914521a64471894f0e020034493855318b627f411081bb01d60a941678659131609ac007889f114e217c3d18e1100260eac09b833680270a1c1a382ab06ba40cc3f6808b1d49003e00286fd00123cf400589b9068e0a1c664800d124e316c0dd82a50aa627f42ae80f10efa00e451480070f22234481989ef05d20ee472c400d80123cf400286fd1992002c4dc8287068e1c7c003803914521a6433786890d1600342fd82ab0d7a1fb410c835d041606243c8400d80123cf400286fd1992002c4dc80f10e6a01ec3be8287068e1c7c01c8a29000e003443188a30f220d7481987ed024a2a7c4fe860111a206cc4f781dd1cb100360048f3d199201ec09880050dfa002c4dc80f10e6a1a2c344866f0efa273414383470e3e001c01c8a290d32238c4a78701034619a41ae820b0f22337410c88a713fa2a7c35e87a31c22180415381b9059e262c13583ab044a0cda005c007000a1bf40048f3d199200e45148699001a003c3fe88611142017460f89cd06a21df41aa86eb001619bc03d86670262008a005c5fd0016180a007c00d000e001437e80091e7a332401c8a290d3216b448d88e3129e003c00985fd0c0618a401581a7037206ec4c58c5b0f22227c45188a70fae217c43987a300ba006c4e68bdb0cea00b419783330e861e5438e89fd004e1994226844b062e045c52a8a4703820652013c009000a1bf479e80131992003400786030376316c2d685fd005606e44c58007007228a43c8889f0fae229c3d1869910be017400d89cd114621cc3148bdb0cea00b419787430e3a27f43ec866d004e0c44263851c805b001c13580050dfa0024471894f062a0eac1d782dd026605443d7401b86a21df43a240138012001437e8f3d199200e4514866f00f604c400981b91316006c1ae836506e227344d1877d03062c9a00dc007000a1bf40048f3d199200e451486990b5a238c4a78791063e227c45187d710be21cc02e802304d6006c36a40238012001437e8f3d199200e4514891b11c6253c38089cd0efa2f0c4fe844b089201da009c0091e7a332403d866f001e003400380050dfa00e451486990c0218a401580231852262c3c8831f113e228c009887313fa2f6c7ab89cc8047001437e800919923cf40158039143604244fe80091e7a332403d866f000e001437e803914521a64551831f0026227a007c0050dfa002479e8cc91d4e003c344807b0be235640a7400f800a1bf40048f3d199200e451486eb06aa27341b280071d4e02042ed8a1b0bba177c37986f117da230c3f9800d061a238c4a786c7002207ec0f683fb0046154c62d89fd03760d5c007804505560a9426283d50b9602847ed897113de09742bd840305ce24a44c54023800a1bf40048f3d199200e451486eb06aa27341b280070bb6286c006801103f61a6460f889f10be017445387a30fae3a9c37986f11236238c4a78f5d0e861174197831506260444108820f0046181408489fd022e044c52a87ad07fe1ee2011c32f03720a8c4c5809904d641bc06183ab05ba25c2008c6290c6618140dc898a801b002479e8cc9001a316c00886eb0bde3462008c0050dfa00246648f3d0046001c01c8a2900222e82011c03914520d941b8802b139a268c01f8351050a0b942fd82a48023008c3f98009000a1bf400889fd1e7a003462d83ef000e332401c8a290d32009c4e683510efa0d543a286ef0cde1a2403d85fb054a3b5433384ef03060b3c4b888631346228c531875313de15a42e94027800e001437e80091e7a332401c8a290d32246c471894f183e0c7c44f86770cea1f6442f866d041e009c28f851d0afe15f42a440278012001437e80071e7a332401c8a290d32217c336820f0422246c471894f0d8e045c0898a550f5a0f643dc83fb08fe0ffc50d86410cf5008e3f98009000a1bf400889fd000e3cf4664803914521a6448d88e3129e113422584490046009c0d381b90bf2262c01f89cd06ca307c44f87d710be01740168313062e04d400ac117002900b600380050dfa002479e8cc9007228a434c8c1f113e217c02e88a310e61f5c13583650892112c22685ad1236238c4a782110cca295436a83150666208a013c009000a1bf400889fd0fe6008c0068cc90bfe18a401388fc805700e4514836506e227344d18351050a039a013c7f30046002400286fd0892112c2268bed10523cf40068c5b07de001c664803914521a6448d88e3129e014409883591eba1d14377877d0556) (ReplayFast.packedGroup 6 0x26e400a835f10123612008c0091e7a003434a80050dfa268c4e6898b05a2001c1358cc900020d640a78ea700161b1c0d689fd1412246c47180a51b8226e41af8015108620244798331002227bc0b68c02802b002400286fd134627341688cc914a641bc06a8bde801b002400286fd1e7a002c00386c7199206b40ec89fd0012001437e89cd000e262c1358cc900023cf41ac814f1d4e01444d1800b1412145400689ef002225c41858fd502ba2ef415680610dde0524715840b07e61d0c4dc83ed0cde0d7c2238d850cce217440440138012001437e800b1412246c471894f0b72101c421401186b2014428380a505561bd4648901308160fcc22c400d8012001437e8cc900023cf41ac814f1d4e273400580071412246c471894f09da15ac4778971014a370415589b9051201841f986030c0219bc314840710da2f6a000c009000a1bf40058a091236238c4a78f3d1992001c36381a7037206ec4c5800d1372004400e89fd03b200544f78a310ad6004c30385db0036268c00f89cd11de0d7c1688641006a04c40118a53100a1f1c5ef82b309a214640e180bb0001008e168835f04d6210c3f1880918061aac25184a500ea1ea45238029038e07ba00fc5db0e3606e41a8876b1bfe398439f8edf032e01ec2fb839f028a149c1e7401b80123cf4008871b00362a6400286fd00120a1466480130bb6002c5048011003a27f400a89ef0ad628c40ec800d137206e44c581bb1e7a001c4e6826b0c8200d41ac811b12e205ec2dc8845109e1f643d1851b11e20c3c6c2401b80120a14009800b002a3cf466480070d8e1a2403d8d590236144c0dc803d0bf617dc2ed8177048a10447c140138012002c00880151e7a1c6c66481b900360a14009801f00f617c42fb85fb0236315c01e85130919004e00286fd001200544f78a1b00162824008801d13fa15ac0098cc90372262c003863314623124200840300360a140ec800d137206cc48d88e3129e3cf41a8829d139a38b4054804d105e20cc46187d910ae211c28d81c50c1a1aac08c87930391007e00480050dfa002c00a8a31002627bc66481b91316001c50d86331412004400e89fd0ad63124200840307f6006c14281d91e7a1c6c0d981a711c6253c39f87430ed62734135801f0ac2046c4b8817b05ba16e442387e5118607c4269857b1af9007e142847708e63b1c17482a71c5a03dc07c843c802b002479e80110e3600740068cc9000a1bf40d981b9000e1b1c0ee801500360a1462b8ea70be217ac068829d05421d0c04c813f025e168c399401b800a1bf40048cc90372262c0038a1b0c66004c0058011003a07644fe8f3d0e3600344dc8a091236238c4a789a317fe214c42d87d910be319483789cd06a21dac39f866f00f6017470881a90cd204c43ca820f172e15c45234015801233240d981dd1e7a004438d81b90252316414580611dee0562009c00500121bf434a8cc9000e1a5c50d8013037200540cb8d50802b004c0088009000a1bf400386950d2e286c664801507323afa00ac009000a1bf40058a09002200744fe8cc903663cf438d80070d2a1a5c50d85db18ae07744f7856b1462004c0ec875d0ed6273432080790c3e00bc1fd897110361342009c0050dfa002466480070d2e286c033806b0bb6004c32085948027001437e800919923cf400386950d2e286c0088dff0d8e002c033806b1e12359406240118012001437e800714521a640038009000a1bf40058a09145200344dc8cc90372262c0d3891b11c6253c79e80110e3a2d5c4fe81d90e92227c3ec885f1ad614645cb851b00ba3844226844b002900460038009000a1bf4514800d137233240dd8f3d0d8e1c0400983a706a2004400786f5050a27f44d180bd14ba0dc42988743088e19bc18f4013800a1bf40048a290016282448d88e3129e3cf466480070d8e27343c58365183e154444f89fd03b21f5c3ec885f0ade2e5c3348bfb0625004600480050dfa002c0068cc903763cf41d38351001e27f452e87430be200447278f368023002400580050dfa33240dd8f3d06a200341d3800f13fa29743a186891daa07e44b8807b026219bc0038a091372246c471894f0e0203a4450889f114a230c3eb885f109601743338669088e083c008854b1a521e64400833900260dd402383150b0604444f784b90a71004e004800b03f233242f880050dfa121c2688c8d13dd00462dc81730b6d003e0038009000a1bf40058a091372246c471894f0e0214fc2b7801f0e9100360048cc9000a1bf40d981bb0016282479e80070d8e03c438f8347050e00343448da71b261af408889fd03b20a9c007878b14520eec2b786990346146c3e08864801f002400286fd1e7a332400685f1050e1c7c07881b91316069c003876b139a09ac00786e718ae286c4d186970c66073a007c009000a1bf479e8cc901e21dac4e681bb03660034009871f068e369c03d812100c2002c3448d9303b227f408885f70cde06e44c58a09000e07741f289ef121e15ac50d851b0d2e2d54439883c801b002479e8cc901e206cc0dd800b000e1b1c4938a5d001e1e2c008813f0026003404b8eaf19d63c22006c009000a1bf40d38cc9037206ec79e80f10e3e0a1c003800b001a003c4e686c70f16262c1358011124e04fc02a84770bfa18a43738c571436268c34b81ce8027)) (q (ReplayFast.packedGroup 5 0xc000828505560a941748537002a26e40fc809b035a0764406882909960fbc0068d2d143500560788b310f1500360048cc90002001437e8f3d002601ec0a78ea70c0218a4098866f139a002c5048003050a0a94174897102f607e40038ff5131609ac16786c7035a07644fe891b11c61a5c010800d1a2a21c443b857106622fb442585911d29004e00480050dfa332479e800100060a1415582a505d214dc00580070d8e06b44fe8a090c06181437885db0bbe17743148a1b1fc604544dc800d0ad215ac82389ee801b001c34b8009000a1bf44e6800b141225c40bd81f90d8e332479e81ad03b227f448d88e3129e0062001c0070d8e00246648f3d000a1bf400581ad0002003403d800300260aac15280150c06181475380a101ba0c2a00ac101046e3a1a009c07b0de61bbc30180c10e85000e00180091e7a3564664800d00f6000437580108007001437e80091e7a0d1c4dc832f1992003403d89a3139a001c00080150bb6004c50d8003115a181406e898a802b002479e8d5919920004006807b0021004e00480050dfa273479e834713720cbc0038cc90002176c50d88ad13160374813401187ee180a006c009000a1bf46648f3d00020d640a78ea7000e002c50489cd0d8e06b44fe81d91346003400a897103f20adc4f782d302f604c448d88e3129e0044078871f050e370460d878b1f62026c09d81dd0036249c3f682191ee219bc1ae820b08fe19a4430886510ce20a43e8884b0f46132c07685bd0762118c0584011800a1bf4003800919923cf40008359029e3a9c00680110e3626e44e689a3002a25c4169800b03f2013c36381ad03b2282400b86f70556026c3f789ef03ba0374300801307de339c265821d104a06945298b00802f001437e800900023cf41ac814f051201846648ea7002e003200ac2fd2091004e00480050dfa332479e800106b2053c753800d0022005450d800700361c6c4d189cd13720d7c027813100161b1c0d681d913fa28246d286010cde0fbc00985690ada15ac2b8876313de009400f8971003a0b4c1fd8423040606fc3098a6f17bd007e1478567033e424200ec9a31412246c471894f12e207e46dd817b05a60aac04d84cb084e20ac2528b0e8027001437e800b0012001c3638cc91e7a06b40ec89fd139a28240ba897103f205ec009401b8d2a1a5c50d80158c86050c30f4011800a1bf400489b9001a33240008f3d06b2053c75389a30016001c36381ad03b227f44e68a091236238c4a78a291c9615bc44f87d910be1a645cb86590ba219a2006c011001a1a5400480050dfa2734003898b04d6000402889a3001628244b8830b1c56) (q (ReplayFast.packedGroup 4 0x3a008c0091e7a000c1a8800119920af415282f90a6e0044001800900020af479e8351054a0be429b8cc9002a19bc03d8fb1001900560048f3d00060d4400a871b1bdd00560098003074e001437e80091e7a33240038a290d32003c4fe8f55063a02fc084401380123cf400286fd00060d44000800b1992001c3638701002617fc30286eb0de21bcc2ed8ea707ee1cfc08082bd054a022c04484ef077602f43f687c909d20122009c0050dfa00246648f3d0002000c1a8866f0d1201ec34584ef029e3a9c30083f300c20a2471382bd1f623b5429b800d00232484078400d800e002400286fd1e7a000c7308a290d32268c1d386c70e0226e4007837113fa0c7c05e8bd4800700040048f3d199200341ac8d5900f632f400480050dfa332479e8003000e002c00086c7035a0764006835900f635640088a09139a27f41978971002639ea008cfaf01423a9c008401384d613ec0bd88f11022212c2dc85690ad60fdc4f786030c0a1bc42148ea6801b001437e800900060a1400580070d8e332479e81ad03b227340008a091236238c7fa82ab054a262c04d82cf05d209ac4b881f90a6e05ec00a89b9002e3b341d9820106c60cc41998cef084e16f41f7884900260034439866f14361b643148b6e802f001437e8009000e1b1c6648f3d0016) (ReplayFast.packedGroup 3 0x2479e800100060d4400282851ea1001600980091e7a001437e800306a20e9c000800b1992001c00686890022180c37586f30bb6177c753805f0556286c0ea808b0ed61a5c4fe8115001e28a2008c00919920fdc006c0050dfa0024008828713720a2c14486ef0dea1bcc4d18f3d0006332400386c70e020054337807b003239840068a290d320dc400b831f13fa111c05e811f17d500660098009199200542fa8f3d0d1601ec00286fd00060d4400386c70e6a29740a2814913fa301400b8a290032149c6f8401980c2337c8418c32802f000c1d380070d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095575 : (runProg 6 (evenMask 217) (s1095575,get4 s1095575 0) p1095575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h53 h58 h64 h90 h100 h106 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z999,Z4139,Z999,Z999⟩,Z1760,(R Z2591 u122 122)⟩,⟨⟨Z368,Z3860,Z368,Z368⟩,Z1214,(R u7 Z1962 7),Z2791⟩,⟨⟨Z568,Z3952,Z568,Z568⟩,(R u90 Z1417 90),(R u100 Z2254 100),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z777,Z4039,Z777,Z777⟩,Z1564,Z2399,Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1057,Z4162,Z1057,Z1057⟩,(R u100 Z1828 100),(R Z2642 u123 123)⟩,⟨⟨(R u90 Z450 90),Z3883,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1309 90),Z2011,Z2812⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,Z1468,Z2303,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z834 65),Z4073,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1584,Z2425,Z3335⟩⟩,⟨⟨⟨Z188,Z3756,Z188,Z188⟩,(R u7 Z1120 7),(R u100 Z1849 100),(R u100 Z2676 100)⟩,⟨⟨Z501,Z3912,Z501,Z501⟩,Z1360,(R u121 Z2109 121),(R Z2855 u117 117)⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,Z2331,(R Z3207 u122 122)⟩,⟨⟨Z899,Z4092,Z899,Z899⟩,Z1626,Z2464,Z3388⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3805,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,(R u6 Z1915 6),(R u100 Z2693 100)⟩,⟨⟨Z528,Z3932,Z528,Z528⟩,Z1394,(R Z2217 u123 123),Z2907⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1536,(R Z2377 u106 106),(R Z3262 u123 123)⟩,⟨⟨Z937,(R Z4121 u106 106),Z937,Z937⟩,(R u65 Z1676 65),(R u121 Z2528 121),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4144,Z1003,Z1003⟩,(R u100 Z1773 100),Z2604⟩,⟨⟨(R u65 Z396 65),Z3864,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u90 Z1251 90) 121),(R u7 Z1978 7),Z2796⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,Z1421,Z2259,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z787,Z4044,Z787,Z787⟩,Z1569,Z2411,Z3314⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4166,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1833 100),Z2647⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,(R (R u90 Z1319 90) u122 122),(R u100 Z2038 100),(R u53 Z2818 53)⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,Z1478,Z2309,Z3158⟩,⟨⟨(R Z870 u26 26),Z4077,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1589,Z2433,Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3761,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R u53 Z1860 53),(R u100 Z2681 100)⟩,⟨⟨Z507,(R Z3918 u106 106),Z507,Z507⟩,(R Z1372 u123 123),(R u58 Z2136 58),Z2869⟩,⟨⟨(R u70 Z677 70),Z4003,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,Z2336,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z905,Z4096,Z905,Z905⟩,Z1634,Z2471,Z3413⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1178,(R u70 Z1935 70),(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨Z537,Z3936,Z537,Z537⟩,(R u90 Z1404 90),(R Z2222 u123 123),Z2911⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2382,Z3293⟩,⟨⟨Z947,Z4125,Z947,Z947⟩,(R u65 Z1684 65),Z2568,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1022 53),Z4149,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1778 100),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z408 65),Z3874,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),(R u71 Z1994 71),(R Z2802 u117 117)⟩,⟨⟨Z580,Z3965,Z580,Z580⟩,Z1436,(R u100 Z2269 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z792,Z4063,Z792,Z792⟩,Z1573,Z2415,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),(R u100 Z1837 100),Z2652⟩,⟨⟨Z480,Z3902,Z480,Z480⟩,(R (R Z1344 u25 25) u59 59),(R u100 Z2049 100),Z2838⟩,⟨⟨Z633,Z3988,Z633,Z633⟩,Z1483,Z2323,Z3188⟩,⟨⟨Z878,Z4082,Z878,Z878⟩,(R Z1612 u64 64),Z2446,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z1880,(R u100 Z2685 100)⟩,⟨⟨Z516,Z3922,Z516,Z516⟩,Z1380,(R (R Z2191 u41 41) u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1520 90),Z2357,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z916,Z4101,Z916,Z916⟩,Z1639,Z2483,Z3434⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3828,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R u70 Z1944 70),(R u53 Z2754 53)⟩,⟨⟨Z552,Z3941,Z552,Z552⟩,Z1409,Z2227,(R u121 Z2942 121)⟩,⟨⟨Z745,Z4029,Z745,Z745⟩,Z1547,Z2386,Z3297⟩,⟨⟨Z973,Z4130,Z973,Z973⟩,(R u100 Z1720 100),Z2574,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3644,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z4154,Z1041,Z1041⟩,Z1789,Z2627⟩,⟨⟨Z417,Z3879,Z417,Z417⟩,(R u90 Z1300 90),(R u71 Z2002 71),(R u53 Z2808 53)⟩,⟨⟨Z599,Z3972,Z599,Z599⟩,Z1456,(R (R Z2297 u41 41) u61 61),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z824 65),Z4068,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2420,Z3327⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,(R u70 Z1102 70),(R u100 Z1843 100),Z2660⟩,⟨⟨Z487,Z3906,Z487,Z487⟩,Z1351,(R u121 Z2102 121),Z2849⟩,⟨⟨(R u70 Z661 70),(R Z3994 u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1507 u26 26),Z2327,Z3200⟩,⟨⟨(R u90 Z886 90),Z4087,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1619,(R Z2458 u64 64),Z3382⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3791,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R (R Z1902 u69 69) u117 117),(R u100 Z2689 100)⟩,⟨⟨Z524,Z3926,Z524,Z524⟩,Z1384,Z2201,(R Z2885 u64 64)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,(R u90 Z1526 90),Z2365,Z3247⟩,⟨⟨Z929,(R Z4116 u106 106),Z929,Z929⟩,(R (R Z1661 u41 41) u49 49),Z2487,Z3463⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3832,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,(R u70 Z1950 70),(R u53 Z2758 53)⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,(R u90 Z1413 90),Z2235,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z755,Z4034,Z755,Z755⟩,Z1558,Z2394,Z3304⟩,⟨⟨Z978,Z4134,Z978,Z978⟩,(R Z1744 u106 106),Z2583,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z4140,Z1000,Z1000⟩,Z1763,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1215,(R u7 Z1965 7),Z2792⟩,⟨⟨Z570,Z3954,Z570,Z570⟩,Z1418,Z2255,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z781,Z4040,Z781,Z781⟩,Z1565,Z2401,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1060 6),Z4163,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1829 100),(R Z2644 u123 123)⟩,⟨⟨(R u90 Z453 90),Z3884,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1312 90),Z2019,Z2813⟩,⟨⟨Z613,Z3977,Z613,Z613⟩,Z1475,Z2305,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z837 65),Z4074,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1585,Z2427,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3758,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),(R u100 Z1850 100),Z2677⟩,⟨⟨Z503,Z3913,Z503,Z503⟩,Z1365,(R Z2112 u106 106),(R Z2856 u117 117)⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1512 90),Z2332,(R Z3209 u122 122)⟩,⟨⟨Z900,Z4093,Z900,Z900⟩,Z1629,Z2466,Z3390⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3806,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R u6 Z1918 6),Z2695⟩,⟨⟨Z529,Z3933,Z529,Z529⟩,Z1395,(R Z2219 u123 123),Z2908⟩,⟨⟨(R u71 Z726 71),(R Z4021 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1537,(R Z2378 u106 106),(R Z3263 u123 123)⟩,⟨⟨Z939,(R Z4122 u106 106),Z939,Z939⟩,(R u65 Z1679 65),(R u121 Z2529 121),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4145,Z1004,Z1004⟩,(R u100 Z1774 100),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u90 Z1252 90) 121),(R u71 Z1988 71),Z2797⟩,⟨⟨Z577,Z3960,Z577,Z577⟩,Z1426,(R u100 Z2266 100),Z3095⟩,⟨⟨Z789,Z4045,Z789,Z789⟩,Z1570,Z2412,Z3315⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1834 100),Z2648⟩,⟨⟨Z475,Z3898,Z475,Z475⟩,(R (R u90 Z1320 90) u122 122),(R u100 Z2042 100),(R u53 Z2819 53)⟩,⟨⟨(R Z627 u69 69),Z3985,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1479,Z2311,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u90 Z873 90),(R Z4079 u106 106),(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1609 u64 64),Z2434,Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3762,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),(R u53 Z1866 53),Z2682⟩,⟨⟨Z510,Z3919,Z510,Z510⟩,(R Z1373 u123 123),(R Z2139 u41 41),Z2871⟩,⟨⟨(R u70 Z679 70),Z4004,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,Z2340,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z907,Z4098,Z907,Z907⟩,Z1635,Z2473,Z3424⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,(R u70 Z1938 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z545,Z3937,Z545,Z545⟩,(R u90 Z1405 90),Z2223,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2383,Z3294⟩,⟨⟨Z949,Z4126,Z949,Z949⟩,(R u65 Z1685 65),Z2570,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4150,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1780 100),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z409 65),Z3875,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),(R u71 Z1997 71),(R Z2803 u117 117)⟩,⟨⟨Z590,Z3966,Z590,Z590⟩,(R (R Z1450 u25 25) u61 61),(R Z2272 u106 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4064,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2416,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),(R u100 Z1839 100),Z2654⟩,⟨⟨Z481,Z3903,Z481,Z481⟩,(R (R Z1345 u25 25) u59 59),Z2051,Z2839⟩,⟨⟨(R u6 Z635 6),Z3989,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1484,Z2324,Z3192⟩,⟨⟨(R u90 Z880 90),Z4083,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1613 u64 64),Z2450,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z1883,Z2686⟩,⟨⟨Z519,Z3923,Z519,Z519⟩,Z1381,(R (R Z2193 u41 41) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1522,Z2358,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z925,(R Z4113 u106 106),Z925,Z925⟩,Z1640,Z2484,Z3436⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3829,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,(R u70 Z1946 70),(R u53 Z2755 53)⟩,⟨⟨Z553,Z3942,Z553,Z553⟩,Z1410,Z2229,(R u121 Z2943 121)⟩,⟨⟨Z746,Z4030,Z746,Z746⟩,Z1549,Z2387,Z3301⟩,⟨⟨Z975,Z4131,Z975,Z975⟩,(R u100 Z1722 100),Z2577,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3651,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4155,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1798,Z2632⟩,⟨⟨Z421,Z3880,Z421,Z421⟩,(R u90 Z1303 90),(R u71 Z2003 71),(R u53 Z2809 53)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,Z1457,(R (R Z2299 u41 41) u61 61),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z828 65),Z4069,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1581,Z2421,Z3328⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3735,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1103 70),(R u100 Z1846 100),Z2665⟩,⟨⟨Z490,Z3909,Z490,Z490⟩,Z1353,(R u121 Z2104 121),Z2850⟩,⟨⟨(R u70 Z664 70),Z3995,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1508 90),Z2328,Z3204⟩,⟨⟨(R u90 Z889 90),Z4088,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1620,(R Z2460 u64 64),Z3384⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3792,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R (R Z1903 u69 69) u117 117),(R u100 Z2690 100)⟩,⟨⟨Z525,Z3927,Z525,Z525⟩,Z1385,Z2203,Z2887⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1531,Z2369,(R Z3258 u123 123)⟩,⟨⟨Z931,(R Z4117 u106 106),Z931,Z931⟩,(R u65 Z1670 65),(R u121 Z2516 121),Z3470⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u70 Z1951 70),Z2764⟩,⟨⟨Z561,Z3949,Z561,Z561⟩,(R u90 Z1414 90),Z2236,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z758,Z4035,Z758,Z758⟩,Z1561,Z2395,Z3305⟩,⟨⟨Z986,Z4136,Z986,Z986⟩,Z1746,Z2586,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,Z4141,Z1001,Z1001⟩,(R Z1768 u36 36),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u90 Z1246 90) 121),(R u7 Z1967 7),Z2793⟩,⟨⟨Z574,(R Z3957 u106 106),Z574,Z574⟩,Z1419,(R u100 Z2257 100),Z3052⟩,⟨⟨Z784,Z4041,Z784,Z784⟩,Z1566,Z2409,Z3312⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1065 6),Z4164,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1830 100),(R Z2645 u123 123)⟩,⟨⟨(R u90 Z459 90),Z3885,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 Z1317 90) u122 122),Z2025,Z2815⟩,⟨⟨Z616,Z3978,Z616,Z616⟩,Z1476,Z2306,(R u121 Z3150 121)⟩,⟨⟨Z840,Z4075,Z840,Z840⟩,Z1586,Z2430,Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3759,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),(R u100 Z1851 100),Z2678⟩,⟨⟨Z504,Z3914,Z504,Z504⟩,(R Z1370 u123 123),(R u58 Z2131 58),(R Z2858 u117 117)⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1513 90),Z2333,(R Z3210 u122 122)⟩,⟨⟨Z902,Z4094,Z902,Z902⟩,Z1630,Z2467,Z3403⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3808,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u6 Z1920 6),(R u53 Z2710 53)⟩,⟨⟨Z533,Z3934,Z533,Z533⟩,(R u90 Z1402 90),(R Z2220 u123 123),Z2909⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1538,(R Z2380 u106 106),Z3291⟩,⟨⟨Z942,Z4123,Z942,Z942⟩,(R u65 Z1681 65),(R Z2537 u117 117),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1013 53),Z4146,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1775 100),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z403 65),Z3868,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1255 121),(R u71 Z1991 71),(R Z2800 u117 117)⟩,⟨⟨Z578,Z3962,Z578,Z578⟩,Z1428,(R u100 Z2267 100),Z3096⟩,⟨⟨Z790,Z4046,Z790,Z790⟩,Z1571,Z2413,Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u100 Z1835 100),Z2649⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R (R u90 Z1321 90) u122 122),Z2045,Z2823⟩,⟨⟨(R Z628 u69 69),Z3986,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1480,Z2315,Z3186⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R Z1610 u64 64),Z2435,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3763,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R u53 Z1869 53),(R u100 Z2683 100)⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,(R Z1374 u123 123),Z2170,Z2872⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R u90 Z1518 90),Z2341,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z911,Z4099,Z911,Z911⟩,Z1636,Z2475,Z3432⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3826,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1191,(R u70 Z1940 70),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨Z550,Z3938,Z550,Z550⟩,Z1406,Z2224,(R u121 Z2940 121)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,Z1544,Z2384,Z3295⟩,⟨⟨Z950,Z4128,Z950,Z950⟩,Z1687,Z2571,Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4151,Z1032,Z1032⟩,Z1784,Z2623⟩,⟨⟨(R u65 Z411 65),Z3876,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u71 Z1999 71),Z2806⟩,⟨⟨Z592,Z3967,Z592,Z592⟩,(R (R Z1451 u25 25) u61 61),Z2276,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4066 u106 106),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1576,Z2418,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R u100 Z1840 100),Z2656⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,(R (R Z1346 u25 25) u59 59),(R u100 Z2054 100),Z2840⟩,⟨⟨(R u6 Z641 6),Z3990,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1485,Z2325,Z3198⟩,⟨⟨(R u90 Z882 90),Z4084,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1614,Z2453,Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3787,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),Z1889,(R u100 Z2687 100)⟩,⟨⟨Z521,Z3924,Z521,Z521⟩,Z1382,(R (R Z2194 u41 41) u59 59),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2359,Z3245⟩,⟨⟨Z926,(R Z4114 u106 106),Z926,Z926⟩,(R u1 Z1644 1),Z2485,Z3437⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3830,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u70 Z1947 70),(R u53 Z2756 53)⟩,⟨⟨Z554,Z3943,Z554,Z554⟩,Z1411,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z749,Z4031,Z749,Z749⟩,Z1550,Z2388,Z3302⟩,⟨⟨Z976,Z4132,Z976,Z976⟩,Z1725,Z2579,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3663,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4156,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1826 100),Z2639⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,(R u90 Z1306 90),(R u71 Z2004 71),(R u53 Z2810 53)⟩,⟨⟨Z609,Z3974,Z609,Z609⟩,Z1460,(R (R Z2301 u41 41) u61 61),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z830 65),Z4070,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1582,Z2422,Z3331⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3738,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1105,(R u100 Z1847 100),Z2674⟩,⟨⟨Z493,Z3910,Z493,Z493⟩,Z1354,(R u121 Z2106 121),(R Z2853 u117 117)⟩,⟨⟨(R u70 Z667 70),Z3996,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2329,(R Z3205 u122 122)⟩,⟨⟨Z894,Z4089,Z894,Z894⟩,Z1622,(R Z2461 u64 64),Z3385⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3801,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,Z1905,Z2691⟩,⟨⟨Z526,Z3928,Z526,Z526⟩,Z1392,Z2211,Z2893⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2371,(R Z3259 u123 123)⟩,⟨⟨Z933,(R Z4119 u106 106),Z933,Z933⟩,(R u65 Z1673 65),(R u121 Z2522 121),Z3472⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3858,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,Z1952,Z2779⟩,⟨⟨Z565,Z3950,Z565,Z565⟩,(R u90 Z1415 90),Z2239,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z761,(R Z4037 u106 106),Z761,Z761⟩,Z1562,Z2396,Z3306⟩,⟨⟨Z990,Z4137,Z990,Z990⟩,Z1757,(R Z2588 u122 122),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z4143,Z1002,Z1002⟩,(R Z1769 u36 36),Z2594⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3863,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 (R u90 Z1249 90) 121),(R u7 Z1971 7),Z2794⟩,⟨⟨Z575,(R Z3958 u106 106),Z575,Z575⟩,Z1420,(R u100 Z2258 100),(R u58 Z3066 58)⟩,⟨⟨Z786,Z4042,Z786,Z786⟩,Z1567,Z2410,Z3313⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1831 100),(R Z2646 u123 123)⟩,⟨⟨(R Z469 u106 106),Z3886,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R u90 Z1318 90) u122 122),(R Z2033 u36 36),(R u53 Z2817 53)⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,Z1477,Z2307,(R Z3155 u117 117)⟩,⟨⟨Z845,Z4076,Z845,Z845⟩,Z1587,Z2432,Z3351⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3760,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1132,Z1852,(R u100 Z2679 100)⟩,⟨⟨Z506,(R Z3917 u106 106),Z506,Z506⟩,(R Z1371 u123 123),(R u58 Z2134 58),Z2859⟩,⟨⟨(R u70 Z676 70),Z4002,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1514 90),Z2335,Z3211⟩,⟨⟨Z903,Z4095,Z903,Z903⟩,Z1633,Z2469,Z3405⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3809,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u6 Z1921 6),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z534,Z3935,Z534,Z534⟩,(R u90 Z1403 90),(R Z2221 u123 123),Z2910⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1539,(R Z2381 u106 106),Z3292⟩,⟨⟨Z945,Z4124,Z945,Z945⟩,(R u65 Z1682 65),Z2541,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1019 53),Z4147,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1777 100),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),(R u71 Z1993 71),(R Z2801 u117 117)⟩,⟨⟨Z579,Z3964,Z579,Z579⟩,Z1431,Z2268,Z3097⟩,⟨⟨Z791,Z4047,Z791,Z791⟩,Z1572,Z2414,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u100 Z1836 100),Z2651⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,Z1322,(R u100 Z2048 100),Z2837⟩,⟨⟨(R Z630 u69 69),Z3987,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,Z2318,Z3187⟩,⟨⟨(R u90 Z876 90),Z4081,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1611 u64 64),Z2444,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3764,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2684⟩,⟨⟨Z513,Z3921,Z513,Z513⟩,Z1375,Z2177,Z2878⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R u90 Z1519 90),Z2342,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z913,Z4100,Z913,Z913⟩,Z1637,Z2482,Z3433⟩⟩,⟨⟨⟨Z315,Z3827,Z315,Z315⟩,Z1194,(R u70 Z1941 70),Z2753⟩,⟨⟨Z551,Z3940,Z551,Z551⟩,Z1408,Z2226,(R u121 Z2941 121)⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,Z1546,Z2385,Z3296⟩,⟨⟨Z972,Z4129,Z972,Z972⟩,Z1693,Z2573,Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3623,Z35,Z35⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,Z1786,Z2626⟩,⟨⟨(R u65 Z412 65),Z3878,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u90 Z1297 90),(R u71 Z2000 71),(R u53 Z2807 53)⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,(R (R Z1454 u25 25) u61 61),Z2285,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4067,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2419,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R u100 Z1841 100),Z2658⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,(R Z1347 u59 59),Z2061,Z2841⟩,⟨⟨(R u6 Z647 6),(R Z3993 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1506 u26 26),Z2326,Z3199⟩,⟨⟨Z884,Z4086,Z884,Z884⟩,Z1617,(R Z2456 u64 64),Z3380⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R (R Z1901 u69 69) u117 117),Z2688⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,Z1383,(R Z2195 u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1525 90),Z2363,Z3246⟩,⟨⟨Z928,(R Z4115 u106 106),Z928,Z928⟩,(R u1 Z1653 1),Z2486,Z3439⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3831,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1204,(R u70 Z1949 70),(R u53 Z2757 53)⟩,⟨⟨Z555,Z3944,Z555,Z555⟩,(R u90 Z1412 90),Z2233,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z752,Z4033,Z752,Z752⟩,Z1553,Z2389,Z3303⟩,⟨⟨Z977,Z4133,Z977,Z977⟩,(R u100 Z1731 100),Z2580,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4157,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1827 100),(R Z2641 u123 123)⟩,⟨⟨(R Z442 u26 26),Z3882,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u90 Z1307 90),Z2005,Z2811⟩,⟨⟨Z610,Z3975,Z610,Z610⟩,Z1466,(R (R Z2302 u41 41) u61 61),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z832 65),Z4071,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1583,Z2424,Z3333⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3739,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1110,(R u100 Z1848 100),Z2675⟩,⟨⟨Z495,Z3911,Z495,Z495⟩,Z1356,(R u121 Z2107 121),(R Z2854 u117 117)⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,Z2330,(R Z3206 u122 122)⟩,⟨⟨Z898,(R Z4091 u106 106),Z898,Z898⟩,Z1625,Z2462,Z3386⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3803,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u6 Z1909 6),(R u100 Z2692 100)⟩,⟨⟨Z527,Z3931,Z527,Z527⟩,Z1393,Z2214,Z2906⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1535,(R Z2376 u106 106),(R Z3260 u123 123)⟩,⟨⟨Z935,(R Z4120 u106 106),Z935,Z935⟩,(R u65 Z1675 65),(R u121 Z2523 121),Z3479⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,Z1958,Z2790⟩,⟨⟨Z566,Z3951,Z566,Z566⟩,(R u90 Z1416 90),Z2242,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,Z1563,Z2398,Z3307⟩,⟨⟨Z998,Z4138,Z998,Z998⟩,Z1758,(R Z2589 u122 122),Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
