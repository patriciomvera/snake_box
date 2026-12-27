import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104396091621) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 3490115) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 17047437402) (lf 35738356211743) (lf 35738356211743)) (lf 52232641372183)) (node (node (lf 1812111379) (lf 958547) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 3506539) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 101715094462601) (lf 141304358904001) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 12215001142) (lf 3691405347) (lf 3691405347)) (lf 128107132035269) (lf 141302345490649)) (node (node (lf 86441664369572614550798358) (lf 3375389) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280873) (lf 119858981978166) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519) (lf 62129453998121))) (node (node (node (lf 1220741) (lf 62129856929839) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 3260747) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833775) (lf 16644882534) (lf 140200551833775) (lf 140200551833775)) (lf 53332287332425)) (node (node (lf 29139004497941) (lf 2089191) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 3506547) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 139103322218701)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 109961363914776) (lf 103915996881045) (lf 103915996881045)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 53330676293657) (lf 3424553) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665770) (lf 131953878499386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 62128917192777) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 9372026984762366017710) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 3490135) (lf 128105521160329) (lf 128105521160329)) (lf 35738222010401) (lf 136904298930377)) (node (node (lf 7822122132367603810436) (lf 1153058409375531192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 12885991488) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 52232909938719)) (node (node (lf 981886983952629915) (lf 3326217) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437233557518980268054) (lf 109962437656616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053962173398221003) (lf 130307766132933)) (node (node (lf 2886000675) (lf 3391797) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026781) (lf 116561655005256) (lf 35738222026781) (lf 35738222026781)) (lf 6107603027) (lf 109412288176133265261609034))) (node (node (node (lf 1433735) (lf 141303419347177) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 3391845) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 104576584816600607743361050)) (node (node (lf 87421443301523) (lf 17249067199) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 12214919222) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 53332690051105)) (node (node (lf 12684894365) (lf 3195157) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 116560312827956) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 88253503491431971867082756) (lf 3506491) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 16644735060) (lf 106115557138605) (lf 106115557138605)) (lf 102762974726248130400632900) (lf 62129722712141)))) (node (node (node (node (lf 1204359) (lf 139104396091565) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 3342661) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405495) (lf 131956428636256) (lf 106115691405495) (lf 106115691405495)) (lf 12617969311018801217558)) (node (node (lf 3422773267) (lf 1007667) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 3285391) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 119309428007061) (lf 141304224751809) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 128107668971721) (lf 123709890896033)) (node (node (lf 14966595743) (lf 3178785) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 131953610063926) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 128108608659657))) (node (node (node (lf 188423) (lf 61030076833839) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 3211601) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9371810785588751548574) (lf 16644915306) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509781)) (node (node (lf 83418980732527781374738436) (lf 1892535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 3162491) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 87421711769747) (lf 3293443) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366241058964) (lf 123155503644696) (lf 103366241058964) (lf 103366241058964)) (lf 113813212455107) (lf 7181459491)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 109964048269376) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529) (lf 136904835670185))) (node (node (node (lf 630801) (lf 1974385) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 3440987) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241712) (lf 9150593986187843240136)) (node (node (lf 17044108140563) (lf 1702428286225432634) (lf 17044108140563) (lf 17044108140563)) (node (lf 8781505959783715651750) (lf 15301640197) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 123156577386536) (lf 105015642742935) (lf 105015642742935)) (lf 6241755211) (lf 129757943210180)) (node (node (lf 11476983971) (lf 3522869) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977629) (lf 125357748158536) (lf 35738221977629) (lf 35738221977629)) (lf 5839151171) (lf 109412288167125515646877738))) (node (node (node (lf 1695919) (lf 132507057660081) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 3539301) (lf 129204361715875) (lf 129204361715875)) (lf 141300197630113) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 17114718399) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 14362001415) (lf 132504104607917) (lf 132504104607917)) (lf 1646665) (lf 53332689952801)) (node (node (lf 14832607389) (lf 3211543) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974313) (lf 125356405981236) (lf 101717107974313) (lf 101717107974313)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 125905424130211) (lf 3309887) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472861) (lf 123159664394326) (lf 139101174472861) (lf 139101174472861)) (lf 102762974726248130400518164) (lf 62129722662989)))) (node (node (node (node (lf 1597587) (lf 9298240007368016167084) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 3375433) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691372719) (lf 126459138850916) (lf 106115691372719) (lf 106115691372719)) (lf 999917878962077846)) (node (node (lf 10403111059) (lf 13651140117477859147826) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 3457393) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 7969822186296669536392) (lf 141303956250849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 2064529) (lf 33538661720085) (lf 33538661720085)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 3457315) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594008) (lf 109963645616186) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040845519) (lf 136904835915977))) (node (node (node (lf 1237127) (lf 132507192058063) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 3424597) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1581121) (lf 16913399920) (lf 1581121) (lf 1581121)) (lf 119311441666201)) (node (node (lf 99516339626131) (lf 17249018073) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 3416479) (lf 7449600047) (lf 7449600047)) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930791) (lf 131951596797976) (lf 34638441930791) (lf 34638441930791)) (lf 129206375243971) (lf 59930430971941)) (node (node (lf 123708011454617) (lf 3309867) (lf 123708011454617) (lf 123708011454617)) (node (lf 104466222637226) (lf 123158187999296) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353741) (lf 9150634525732254580904))) (node (node (node (lf 1679517) (lf 62129722499121) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 3375457) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228420168508112928) (lf 9150593986187843141784)) (node (node (lf 47830836387863) (lf 139104127525053) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 2031749) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 6241361941) (lf 3211535) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 3473719) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187757) (lf 16913072200) (lf 106115557187757) (lf 106115557187757)) (lf 1744981) (lf 130307900137643))) (node (node (node (lf 401425) (lf 9445818464107210014928) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 3457383) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 122060556427418)) (node (node (lf 1253401) (lf 2105473) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 2031751) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57729259986953) (lf 106390194929471084095537232)) (node (node (lf 2214846487) (lf 3408153) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719513) (lf 16644472884) (lf 106115288719513) (lf 106115288719513)) (lf 5436465227) (lf 57731273498697)) (node (node (lf 99517413531813) (lf 3440961) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 16644751446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 118761551593620) (lf 139104396091627)))) (node (node (node (node (lf 172037) (lf 9298240007367613317292) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 3490121) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117023) (lf 16913301604) (lf 140200686117023) (lf 140200686117023)) (lf 48934106603545)) (node (node (lf 46730922074131) (lf 2089209) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 3359091) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 32437539397651) (lf 9482770504547611443392) (lf 32437539397651) (lf 32437539397651)) (node (lf 93091568025198314593337364) (lf 98966247473176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1663051) (lf 6913040483)) (node (node (lf 35736342749209) (lf 3326245) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 123157785346106) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192783) (lf 132506789388489))) (node (node (node (lf 40134926082057) (lf 131407411994831) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3359063) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356162593) (lf 2081020) (lf 35738356162593) (lf 35738356162593)) (lf 123709622493337)) (node (node (lf 117108525703317) (lf 16711884985) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 11275378728) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 98967321215016) (lf 34638307581975) (lf 34638307581975)) (lf 129207314800843) (lf 107598678076773038304280612)) (node (node (lf 8265006124671624741008) (lf 3457327) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 104466155389082) (lf 131954281152576) (lf 104466155389082) (lf 104466155389082)) (lf 8855446076609906966672) (lf 61030211084363))) (node (node (node (lf 9961593105864873607174) (lf 111225898279995991730552880) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 3490145) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 52232909840411)) (node (node (lf 47832446984211) (lf 139104060407996) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494582086001678942224) (lf 1187975) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 29140078370853) (lf 3359035) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 123159530176596) (lf 103916399665309) (lf 103916399665309)) (lf 51133264076821) (lf 129758144315562))) (node (node (node (lf 1450129) (lf 9445818464106941382832) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 3359083) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 1810525)) (node (node (lf 84628054252200188107210760) (lf 141304359002353) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959857203) (lf 10200743953) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485861384) (lf 106390194929471083827036192)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703145) (lf 105565330604086) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 57731273269289)) (node (node (lf 6641602578041397330052) (lf 3547567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244535) (lf 125358956118106) (lf 35738356244535) (lf 35738356244535)) (lf 52232775721031) (lf 130307900350669))))) (node (node (node (node (node (lf 548883) (lf 132507057823949) (lf 548883) (lf 548883)) (node (lf 25841275035683) (lf 3178821) (lf 25841275035683) (lf 25841275035683)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (lf 12617996333166656897094)) (node (node (lf 3422724115) (lf 958515) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 3539307) (lf 4094009381) (lf 4094009381)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 101715631349909) (lf 141304358772929) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405331) (lf 13422362641) (lf 3691405331) (lf 3691405331)) (lf 128107668906181) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3391773) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280857) (lf 123157516910646) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 13282128667113555558440))) (node (node (node (lf 1351813) (lf 62129856897103) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 3293515) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833759) (lf 16913317990) (lf 140200551833759) (lf 140200551833759)) (lf 53332287332377)) (node (node (lf 46731190542357) (lf 2089175) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 3539315) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 139103322218653)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524836) (lf 116558433779736) (lf 103366442524836) (lf 103366442524836)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 87045020344130017658339344) (lf 3457321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178124558541550665754) (lf 16644522042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 101553901283135817486237712) (lf 136905372803273))) (node (node (node (lf 6198790635083801870468) (lf 8855513644349823500462) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 3539287) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 123709622395033)) (node (node (lf 7822230218758660702340) (lf 8255266907) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 13422362629) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 123710025195727)) (node (node (lf 1286173) (lf 3178765) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 116559507521576) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 130307766132901)) (node (node (lf 87650737709102135901454371) (lf 3424565) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 117661166649416) (lf 33539064504365) (lf 33539064504365)) (lf 5704933443) (lf 109412288176133265261609002))) (node (node (node (lf 1695879) (lf 132507057856721) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 3424613) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 104576584825607806998102042)) (node (node (lf 100615582834835) (lf 141304358887647) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 12483354682) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 53332690018385)) (node (node (lf 14832378013) (lf 3227925) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 117659824472116) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 16040927463)) (node (node (lf 88255274378863047984037892) (lf 3522875) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138589) (lf 16913170516) (lf 106115557138589) (lf 106115557138589)) (lf 102762089264516544363790356) (lf 62129722712109)))) (node (node (node (node (lf 1335431) (lf 139104127590605) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 3162439) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691405487) (lf 16644833376) (lf 106115691405487) (lf 106115691405487)) (lf 12617996333166656798742)) (node (node (lf 82814444134824463330082835) (lf 811091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 3375473) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 141304224686305) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 15435874321) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013001) (lf 141302345441489)) (node (node (lf 10671579287) (lf 3211553) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 16644489270) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 128108608659625))) (node (node (node (lf 319495) (lf 140203907735787) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 3342673) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751483038) (lf 16913350762) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 119311441764553)) (node (node (lf 86321931657363) (lf 1761463) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 3187075) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 102815008792731) (lf 3326211) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 125354526933016) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 1876069)) (node (node (lf 106113677893785) (lf 3195179) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 116561118134336) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353743) (lf 9150666052579048063176))) (node (node (node (lf 630829) (lf 70926084202605) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 3490139) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268288241696) (lf 8265118743802991411352)) (node (node (lf 30238247673875) (lf 141304224653533) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 15435874309) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 12819292311) (lf 125355600674856) (lf 12819292311) (lf 12819292311)) (lf 7315497035) (lf 129757943210148)) (node (node (lf 93469629776035) (lf 3359031) (lf 93469629776035) (lf 93469629776035)) (node (lf 11658630518499585654812) (lf 126457259802696) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 5839151123) (lf 109412288176132714901618730))) (node (node (node (lf 927837191354318982) (lf 141303419314385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 3359079) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 122610245001371)) (node (node (lf 118209782161559) (lf 17114587327) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 15301640199) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453701) (lf 70925010313305)) (node (node (lf 8117414157133615939732) (lf 3227927) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 99517413499043) (lf 3350935) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 125358687682646) (lf 139100905971885) (lf 139100905971885)) (lf 121510330671253) (lf 62129722662957)))) (node (node (node (node (lf 1597603) (lf 8855504637150434525356) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 3408201) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691372703) (lf 128658162139236) (lf 106115691372703) (lf 106115691372703)) (lf 1777753)) (node (node (lf 84672462880915) (lf 7852564565) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 3482023) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 139103053766869)) (node (node (lf 7969822190145161576584) (lf 141303956250817) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 64325524299813) (lf 2080785) (lf 64325524299813) (lf 64325524299813)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 3178789) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433495704) (lf 116560715481146) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8781650092566125297862) (lf 136904835915945))) (node (node (node (lf 1368199) (lf 140203907735759) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 3473749) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356260913) (lf 17047617648) (lf 35738356260913) (lf 35738356260913)) (lf 136903762043033)) (node (node (lf 117108525670547) (lf 17249018041) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 3383707) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840344261) (lf 1826911)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 16644243480) (lf 34638441930775) (lf 34638441930775)) (lf 129207314784459) (lf 64328745918501)) (node (node (lf 7084274890716363292816) (lf 3457325) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 104466222637210) (lf 125357211287616) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353737) (lf 9150666052579047833768))) (node (node (node (lf 1679533) (lf 70926084153425) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 3408225) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 1794139)) (node (node (lf 47832447000599) (lf 140754468831452) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 2064517) (lf 62126769446957) (lf 62126769446957)) (lf 98530627489893313900199942) (lf 140202699612319)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 16644374568) (lf 31339772813353) (lf 31339772813353)) (lf 6241755205) (lf 1892455)) (node (node (lf 29140078338083) (lf 3506487) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557187741) (lf 17047289928) (lf 106115557187741) (lf 106115557187741)) (lf 51132995624981) (lf 130857723322570))) (node (node (node (lf 663569) (lf 9445818464107210014896) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 3506535) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 999920078253801626)) (node (node (lf 18143619768341) (lf 70926084087873) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497287824) (lf 2064519) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754527527676485877828) (lf 106389051217826615441096736)) (node (node (lf 6375612447) (lf 3424537) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 16912908340) (lf 136902151184567) (lf 136902151184567)) (lf 5436465223) (lf 57731273498665)) (node (node (lf 125905692598437) (lf 3473729) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 16913186902) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 120960574849172) (lf 132507057873101)))) (node (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 3539273) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200551866551) (lf 17047519332) (lf 140200551866551) (lf 140200551866551)) (lf 53332287348809)) (node (node (lf 29139004465171) (lf 2040039) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 3391859) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 50029725442067) (lf 9482761497348356702400) (lf 50029725442067) (lf 50029725442067)) (node (lf 93091568007182266614972436) (lf 100065759117336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 58829040083011) (lf 7181475939)) (node (node (lf 53330676293663) (lf 3211559) (lf 53330676293663) (lf 53330676293663)) (node (lf 67624059232299) (lf 125356808634426) (lf 67624059232299) (lf 67624059232299)) (lf 53331750395977) (lf 132506789388457))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485263) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 3408215) (lf 128104984289445) (lf 128104984289445)) (lf 70922862583857) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 141303956185305) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 12214255621) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 120409073868947) (lf 3178761) (lf 120409073868947) (lf 120409073868947)) (node (lf 93694038668630720082395158) (lf 100066832859176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 129207314768067) (lf 107598382910851810972958756)) (node (node (lf 1335331) (lf 3211569) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 16644571200) (lf 1548349) (lf 1548349)) (lf 8855446076609906933904) (lf 61030211084331))) (node (node (node (lf 1302673) (lf 111225898279994892218925104) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 3514795) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744825) (lf 104576584825608357357961290)) (node (node (lf 47832447049751) (lf 1153060608667254972) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 10200743943) (lf 97318524526761) (lf 97318524526761)) (lf 127007083520195) (lf 1843297)) (node (node (lf 12684861595) (lf 3391763) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 55528357437477) (lf 3391803) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 125358553464916) (lf 139100906021045) (lf 139100906021045)) (lf 48933972254741) (lf 130857655943338))) (node (node (node (lf 1712273) (lf 9445818463007429755056) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 3391851) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 53332555817045)) (node (node (lf 84628054252200188107194376) (lf 141304359002337) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3557187619) (lf 11274616849) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 106390194929469984315408416)) (node (node (lf 4228112407) (lf 3195163) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 109963377180726) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 62129454227529)) (node (node (lf 8412490009117514285188) (lf 3391811) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 126458467762266) (lf 35738356244527) (lf 35738356244527)) (lf 52232775720983) (lf 130307900350637))))) (node (node (node (node (node (lf 548899) (lf 132507057823917) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 3195205) (lf 30239321546787) (lf 30239321546787)) (node (lf 34638576148511) (lf 126458870415456) (lf 34638576148511) (lf 34638576148511)) (lf 103366625961301253300994070)) (node (node (lf 1812127763) (lf 1007715) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 3309933) (lf 7315234853) (lf 7315234853)) (lf 97322144410151951708749891) (lf 53332555767885)) (node (node (lf 119307817394325) (lf 141304224751857) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 14228267092) (lf 3959840803) (lf 3959840803)) (lf 119310502109321) (lf 123710025113761)) (node (node (lf 10805829783) (lf 3522845) (lf 10805829783) (lf 10805829783)) (node (lf 106115288604825) (lf 125356540198966) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 132506789404901))) (node (node (node (lf 1613957) (lf 62129856897071) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 3342667) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7084410014100092207262) (lf 17047535718) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 48933972287513)) (node (node (lf 46732801155093) (lf 2089143) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 3252619) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524820) (lf 117657945423896) (lf 103366442524820) (lf 103366442524820)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 87046200935750735069642768) (lf 3506473) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178115550791936065562) (lf 16912957498) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 114912858317001) (lf 136905372803241))) (node (node (node (lf 7379382255801213173892) (lf 9372026984762097385646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 3359067) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35737953509409) (lf 136904298930329)) (node (node (lf 7822230220957683957892) (lf 8255266875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 14228168788) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3195149) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 117659019165736) (lf 105015777091751) (lf 105015777091751)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 11208532131) (lf 3473717) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 119860189937736) (lf 33539064504349) (lf 33539064504349)) (lf 5704933395) (lf 109411845445267746617638954))) (node (node (node (lf 1433759) (lf 132507057856689) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 3457381) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 141304358887615) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 12886007872) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489772093574) (lf 70925010329689)) (node (node (lf 12684861589) (lf 3277077) (lf 12684861589) (lf 12684861589)) (node (lf 11511025036863824265240) (lf 119858847760436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15906513101) (lf 15638257863)) (node (node (lf 95119098552483) (lf 3178813) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472885) (lf 17047388244) (lf 139101174472885) (lf 139101174472885)) (lf 102762974726248130400632852) (lf 59930565189709)))) (node (node (node (node (lf 1597575) (lf 139104127590573) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 3211591) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405471) (lf 16913268832) (lf 106115691405471) (lf 106115691405471)) (lf 12617996332616565440534)) (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 3408241) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 139103322218715)) (node (node (lf 7969714099905612644488) (lf 141304224686273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 2031633) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 3277089) (lf 12819095707) (lf 12819095707)) (node (lf 7084382990303170461848) (lf 16912924726) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966972615) (lf 136905372803303))) (node (node (node (lf 581639) (lf 132507192090799) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3375445) (lf 1384489) (lf 1384489)) (node (lf 9371810785588483047582) (lf 17047568490) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903762043093)) (node (node (lf 99516071190675) (lf 1144050660230742198) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 3195259) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 3244331) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911211163) (lf 117660629778496) (lf 105015911211163) (lf 105015911211163)) (lf 123709085556937) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 62129856946257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 3539291) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228421268288176160) (lf 9150593986187843240088)) (node (node (lf 47830433718291) (lf 141304224653501) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 15436128358) (lf 35737416622121) (lf 35737416622121)) (lf 56630151012419) (lf 122610245099727)) (node (node (lf 6241394717) (lf 3326221) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 126455112319016) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 11658617006051033448476) (lf 131954818023496) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6107586627) (lf 131407546245323))) (node (node (node (lf 139273) (lf 141303419314353) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 3408231) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545776) (lf 122060556427466)) (node (node (lf 7896026205551489900678) (lf 140203773386943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 15436144742) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259987013) (lf 53332555735073)) (node (node (lf 1302559) (lf 3277079) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 128654940913716) (lf 136901614297269) (lf 136901614297269)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 125905692565667) (lf 3375425) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971869) (lf 126458199326806) (lf 139100905971869) (lf 139100905971869)) (lf 120960776315076) (lf 13429734148749316948012)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007368015970476) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 3424585) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200686117047) (lf 131956697071716) (lf 140200686117047) (lf 140200686117047)) (lf 53332287348821)) (node (node (lf 1220629) (lf 7852564533) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 3506545) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 7969822190145161560200) (lf 141303956119745) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93089501971846011145191444) (lf 2080913) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 3227941) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (lf 1712209) (lf 128108608430249))) (node (node (node (lf 1630343) (lf 140203907735727) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 3490133) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356260897) (lf 2064632) (lf 35738356260897) (lf 35738356260897)) (lf 123709622493385)) (node (node (lf 117110136283283) (lf 16712016089) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 3211649) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 53332690034775)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 16912678936) (lf 31339772698647) (lf 31339772698647)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 8264866511433774596240) (lf 3522861) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844155546) (lf 126456722931776) (lf 855787295844155546) (lf 855787295844155546)) (lf 8265082710607389065360) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 111225898279995991999184976) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 3440993) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 52233044189259)) (node (node (lf 30238650327059) (lf 140754468831420) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446953) (lf 2080773) (lf 62126769446953) (lf 62126769446953)) (lf 98531217785703672605851654) (lf 8265145767599913156766)) (node (node (lf 85837127663781805736280084) (lf 3260687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 16912810024) (lf 31339772813337) (lf 31339772813337)) (lf 7315497029) (lf 57731273252903)) (node (node (lf 55528357404707) (lf 3522871) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472891) (lf 117661971955796) (lf 139101174472891) (lf 139101174472891)) (lf 46734814781461) (lf 130857723322538))) (node (node (node (lf 1187977) (lf 8892402629997261095088) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 3539303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 120960977551514)) (node (node (lf 84628054252200188107210772) (lf 211114890494016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827363070096) (lf 2080775) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 99135754527523827993837576) (lf 106390194929471084095537184)) (node (node (lf 2080595991) (lf 3490073) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 17047126068) (lf 101717107875993) (lf 101717107875993)) (lf 5302214727) (lf 62129454243913)) (node (node (lf 125906229469349) (lf 3506497) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 17047404630) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 990910679573102740) (lf 132507057873069)))) (node (node (node (node (lf 565253) (lf 62129856929895) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 3162443) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551866543) (lf 128658296356966) (lf 140200551866543) (lf 140200551866543)) (lf 53332287348761)) (node (node (lf 46731190509587) (lf 2040023) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 3424627) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 139103322218709)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025196665124454420) (lf 102264782405656) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 35736342732825) (lf 3375401) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115739) (lf 126456320278586) (lf 34638576115739) (lf 34638576115739)) (lf 62127843418185) (lf 136904835899593))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 3424599) (lf 128105521225897) (lf 128105521225897)) (lf 70922862583841) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 141303956185273) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 12214902838) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 102265856147496) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 981897982156300482) (lf 107598678058756990325784612)) (node (node (lf 2617548835) (lf 3309873) (lf 2617548835) (lf 2617548835)) (node (lf 35738222026805) (lf 16913006656) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609772716176) (lf 59930565173291))) (node (node (node (lf 1695889) (lf 141303419363561) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 3539297) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 104575551798932480008470554)) (node (node (lf 84022336846697872777953286) (lf 17249067247) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 11275395112) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3424531) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 55528894308389) (lf 3440955) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 126458065109076) (lf 139100906021037) (lf 139100906021037)) (lf 51132995510293) (lf 1941613))) (node (node (node (lf 1204243) (lf 1007733) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 3441003) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 141304359002305) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 12080021521) (lf 3557187603) (lf 3557187603)) (lf 128107132035271) (lf 123710025212113)) (node (node (lf 6375596055) (lf 3244315) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184565) (lf 116560447045686) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 62129454227497)) (node (node (lf 8412526040113556504708) (lf 3424579) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244511) (lf 128657491050586) (lf 35738356244511) (lf 35738356244511)) (lf 52232641470535) (lf 139104127639757))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3227973) (lf 56627600613411) (lf 56627600613411)) (node (lf 11732417495893667069982) (lf 128657893703776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12617996333166656897046)) (node (node (lf 3422740499) (lf 1007699) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 3342701) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 141304224751841) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 14362001425) (lf 3959840787) (lf 3959840787)) (lf 128106595131529) (lf 123709890961617)) (node (node (lf 12819112095) (lf 3408159) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 126456051843126) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 136904835916005))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 3178833) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588751548590) (lf 131957099724906) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 53332287234073)) (node (node (lf 46732801187861) (lf 1892567) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 3449251) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 10404369013426501156891) (lf 3260675) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101167217803412) (lf 119856968712216) (lf 101167217803412) (lf 101167217803412)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 106113677910169) (lf 3522857) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 17047175226) (lf 105016045559979) (lf 105016045559979)) (lf 123709085573321) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 9372022478413690945710) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 3391835) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96716463925156082222497824) (lf 136903761928345)) (node (node (lf 1237015) (lf 8255135803) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 14362001413) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3244301) (lf 1946378261) (lf 1946378261)) (node (lf 12819308727) (lf 119858042454056) (lf 12819308727) (lf 12819308727)) (lf 5167996997) (lf 130307497435301)) (node (node (lf 11476967587) (lf 3506485) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 123158724870216) (lf 35738221977645) (lf 35738221977645)) (lf 6107619411) (lf 109412288176133265261412394))) (node (node (node (lf 1695903) (lf 141303419347153) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 3506533) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 122610379350171)) (node (node (lf 100615985504407) (lf 141304358756543) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 13422362631) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489704943750) (lf 53332690018337)) (node (node (lf 14832345237) (lf 3162391) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (lf 14832738501) (lf 15638257831)) (node (node (lf 99517145063587) (lf 3277117) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472877) (lf 119861129461846) (lf 139101174472877) (lf 139101174472877)) (lf 102762974708232082422267924) (lf 59930565189677)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167116) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 3342663) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200686117051) (lf 17047486560) (lf 140200686117051) (lf 140200686117051)) (lf 14967054551)) (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 3441009) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 123709890977949)) (node (node (lf 7969822190145161576596) (lf 141304224555201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 2031761) (lf 31339638464533) (lf 31339638464533)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3391779) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594024) (lf 17047142454) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714439) (lf 132506789404841))) (node (node (node (lf 1122439) (lf 140203907735783) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 3391829) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9371806279240076607646) (lf 16644964464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441764505)) (node (node (lf 117108257235091) (lf 17249018089) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 3219847) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 9298154428528259072156)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772796951) (lf 128653061865496) (lf 31339772796951) (lf 31339772796951)) (lf 120410282221763) (lf 59930430971973)) (node (node (lf 123708011454621) (lf 3260715) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 119859653066816) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178579145) (lf 8855486620552901755048))) (node (node (node (lf 1417373) (lf 62129856946225) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3318163) (lf 1400875) (lf 1400875)) (lf 96718788228421268019740704) (lf 9150562459341049888920)) (node (node (lf 30238650343447) (lf 141304224522429) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 2031621) (lf 62126769446959) (lf 62126769446959)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 4093878293) (lf 3162383) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 128654135607336) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 129757741613220)) (node (node (lf 29139809902627) (lf 3424567) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187765) (lf 16644636744) (lf 106115557187765) (lf 106115557187765)) (lf 6107586579) (lf 131407546245291))) (node (node (node (lf 270353) (lf 132506789224625) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 3424615) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 999920078253801626)) (node (node (lf 7896026205551422750854) (lf 1153061708313116862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 2031623) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 53332287299617)) (node (node (lf 2214846491) (lf 3375385) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 131953475846196) (lf 106115288719529) (lf 106115288719529)) (lf 1695823) (lf 62129454243941)) (node (node (lf 125906229436579) (lf 3408193) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 131955757547606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 120960776315028) (lf 13429720636300764741676)))) (node (node (node (node (lf 73733) (lf 9298226494919463764140) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 3457353) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117039) (lf 16644866148) (lf 140200686117039) (lf 140200686117039)) (lf 48934106603593)) (node (node (lf 29138736029715) (lf 7852433461) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 3539313) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 1269787) (lf 141303419248833) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 92369177608216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 1318945) (lf 3309861) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 119859250413626) (lf 34638710399019) (lf 34638710399019)) (lf 53331750412361) (lf 136905372803301))) (node (node (node (lf 1122313) (lf 140203773485287) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 3539285) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228145) (lf 2081016) (lf 35738356228145) (lf 35738356228145)) (lf 136904298930389)) (node (node (lf 99516339658901) (lf 16712016057) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 53332690034767)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 17046896664) (lf 30239992635415) (lf 30239992635415)) (lf 129206509461699) (lf 107598678076773038304280644)) (node (node (lf 8265006124671624773776) (lf 3440943) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103366643761306) (lf 128655746220096) (lf 103366643761306) (lf 103366643761306)) (lf 8855378520966094717072) (lf 67627415085163))) (node (node (node (lf 385055) (lf 111225898279995991999184944) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 3473761) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 51133398212635)) (node (node (lf 47830836371475) (lf 140754468700348) (lf 47830836371475) (lf 47830836371475)) (node (lf 91880723694654925561987088) (lf 2080901) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 17047027752) (lf 35737953558569) (lf 35737953558569)) (lf 7315628109) (lf 61029808136231)) (node (node (lf 55528894275619) (lf 3211577) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (lf 51133264076869) (lf 1071986469458493610))) (node (node (node (lf 1319057) (lf 9445818464107209818288) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 3211625) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 122060489179290)) (node (node (lf 84628054252196339615170568) (lf 141304359002361) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3691421747) (lf 2080903) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877768) (lf 106390194929471084095471648)) (node (node (lf 4228112411) (lf 3522841) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297241) (lf 102266795671606) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 62129454243881)) (node (node (lf 125906229502117) (lf 3522881) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (lf 1761367) (lf 139104127639781)))) (node (node (node (node (lf 1122437) (lf 62129856929871) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 3195211) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866527) (lf 131956831289446) (lf 140200551866527) (lf 140200551866527)) (lf 48934106505241)) (node (node (lf 46732801122323) (lf 2039991) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 3473779) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593222676) (lf 105563317338136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 53330676293661) (lf 3408169) (lf 53330676293661) (lf 53330676293661)) (node (lf 94902964506261946789871642) (lf 128655343566906) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 62128917192781) (lf 136904835899561))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762366017742) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 3473751) (lf 128104984289417) (lf 128104984289417)) (lf 35738222010417) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 141303956054201) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 12483338298) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 52232909938767)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 105564391079976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053955576194228418) (lf 107598678076773038304034852)) (node (node (lf 2885984291) (lf 3375413) (lf 2885984291) (lf 2885984291)) (node (lf 35738222026797) (lf 17047224384) (lf 35738222026797) (lf 35738222026797)) (lf 5839167571) (lf 59930564976683))) (node (node (node (lf 1302663) (lf 132507192074417) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 3375461) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171377) (lf 104576584825608357357961242)) (node (node (lf 84023517438318590189256710) (lf 17249067231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 12214255623) (lf 132503030849709) (lf 132503030849709)) (lf 127007486189767) (lf 70925010329693)) (node (node (lf 10805813397) (lf 3522835) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 55528894341157) (lf 3473723) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 64327672045589) (lf 62129722712165))) (node (node (node (lf 1543675923) (lf 958563) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 3457387) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 119307280507029) (lf 141304358969537) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959873587) (lf 12214255633) (lf 3959873587) (lf 3959873587)) (lf 119311039013061) (lf 123710025212065)) (node (node (lf 6375858207) (lf 3277083) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 117659958689846) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 57731139051561)) (node (node (lf 8412526040113757855876) (lf 3457347) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356211759) (lf 16644784218) (lf 35738356211759) (lf 35738356211759)) (lf 47834326425623) (lf 139104127639725))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c6e5c5a109e5372645788d49b8f226c4224cb38f161d3251aca3519660c626e2c7df1b79370e6c4833e9b831e6443d4dbf877623526dec71b0e7136ee3c587489b730cfc640833c92a7254c02c4db78f0a1d226dacb0f11322c526d9c8011ad536c637d8a5994b629626b6c011027635b26d7c1a11afe1bd46d6cd0f14a136ae444833c991322441188c89153136a65598a8a9b4f21143e94da5817604526d1c9a70469368640e8d9f8e421d626cec2f7062d365604a8d949b37268452a4d99816a0ca26cbc38f01760e4a6cac48f0be1344e44a81dd1935272e68989ca9b27077439e4d91994228b26c7c62303421bd26c6c0a50635362e106875a9ae31884537c5a10de1016e02d889d161d24be10688910eb624bc54d49cf954e273a36ccaa714dd017644981dd062e276464e405b80ba016c6b886d89b1329046c3ca5b13a5361651d8ab115352c462df84cb093a180c63485e08db31b5c36c868d162134466888d729b070b541194d81912e353a6bfc0d30c0d35d66ba83189afb0b5442b4d7b893a17826bcc67911a535de2df85e09aeb343c4df4d738b7e17926b8c899161d35be34688d69adb14fc33b4d6b91f223524fbc8f911a524de49b89f69ad30bfc19f4d678b4221526b2c8f30b42216a6b1c4cb0eb935861b384749abf0fe419f4d5d841a1d726adc5c30b8a31626acc71b0fca127c39b4d5793962acc4b7419d918a0bfc44840a1833a028407a4921955e24824a2c94500b10a0e141827d08a1314e26585a110aa2a2c5598c529aab1f2c3e1854b0a45354e0cd8401089d268e05289a29aa30ef42254943928601326a7c5bf1a9b02942f24d4b893a1cda6a4c2fd1239247e65c8736923b247c48e4d478996180a6a2c0a50631350e24e873714ca17826a0c25104aa197c32d811d0242148428e8c58943b2aac50e43f38912156c25f43f187e6013c1f84cc5921a34fc65d8807198934fe46b88d50d4e33a2676c5b119d932ee1f48cba9a7b15942b087489a7334e469dc6a11016234a69cccc711a623543518cba9a6f321429e48178ad6015435188169a6b159c25c4d338ace12fa698c89d17e934b6694880b101a34b2697cd291012201c696cc6500aa34ae1f488d69a53234c46a83e718c9349e1b0803901f534965fa862d17c9348e6918bcb0efe2d32691c7710ee62d02632c69918c934861c281b10225347e32187149a2b0f9419249c19a2a270266fc1630ad6337a68ec29b00a9346e10c8248942f2a4c50b4d198fba1d2268bc29900a92b2e3b6879d0f222b2a686cd0d159d3456558899e9a272acc52f4a3d954e28f2688cc690c05343e5598a389a1b226456a4d0b85320c9a684c2d50469341e6508a5e9a0b1db43c6879715972b2c18f8ac89a071e6c3a54d0189961d6267fc9671556262267ec5eb065132f61bc8cbc92b30f3c191492d80b224b44ac4cfb8b421be267cca6b15662842563c5c70d6a197a498c9310bc528be5178ab114a52aee55d8ac699ef04ec1dc4ac7958e2b3a67ac80300a933ce1f288d6934f24dc4d34ac7913a2b1a4d0caa713410c7e00e801b063d33c625a874899df201c43d4ced900621ea675c80111a933a64038cde99cf1c643ac473f8e321d7239dc73b10fe1cfa672c41b07652aee0698abb113e2b3a671c2c300d524c651886fb126229524f2cce113dd0f2e4f283ca99c32ac44e04a619562298266fc80900a9337662a899c92eb296c4ba4cdb896217b266cc9cb12f32acc4f645e9955625e22f1c5e3110217a24bdcaaf12f5335e1ea83b299ab0bac2394cd387b60eca668c01d0032268a667c4b700a9268e2df85e6926724cc4d14ccd912226fc5598a9899971b3429c86769993235c46a86a50d4e331e4068054998b1a944694ca5803a00646524cc398aa26fa660c40f189532fe530875b125f24bc5364cbd85d611d24e4c937139132ee1f38054926b24d451a4cb98bce29965328a93146532de18d8cb5946a32ce52d89c69963284c657cab1145d276663a89c4863f1c6439e4315862a220c18f493992722762656c8fd11a532ae49a8a1899531fdc46a457d89a2180c2be8758994f171c35f84d10c0532962e085e6994723f41f288d4935f25fc54489ae99432acc5354c9f8ace015264ec893093a1cf264dc7190e71326646185c1112132162ae8c84992f0a8c12b4c9584da1f6a649c71b0fbe1f0a53ccab314f132462af829100a9323e2af8674991b0d443b7888505aa08340ee875b191708bc5358c8995662672643c66d190b157c4694c8384ba0ed2640c0db01b231f263fc9d114e32a4c5384c7d84260854623cc47000d31ee04a85e498f306543384c77827619c263ac93314c931ce069833e98e3221c43e849d0c2e1782637c20d067931a66348a3898db237446a4c6b981e22646054c69927228b2633c74f0e921e7c0fc4c57800e077c62b4c658d2e0152631c3df18a131861ef83dd00a925463ea87db053a157c02a494592a2248e02689231289317e40e875a98bb247c04f891d923a001a62dc53b0fb131660038c57809a2474555894298ab2acc4e54c5394d61d62628c7ff0ffa0152627c539189b1b443364c4b879e0eca624c4d70a6a1232623c05912422abc4a84c4592a20162621c4890fa5310605d85f0987f07d43a64c3d982e30843b78c2e98772f845f886151815) (ReplayFast.packedGroup 6 0x52520cadd0029288e571801493d72b6400a406180c2005202fc05f002900d601a8014806700cc00a402f805e0052031c063002900c60188014809b27ac026400793d6001a4ccc9eb133125064f5894080b3293c02c4929949e24a2510ca4f14452526544894892572a2449549279512249a50fca89144124965528924932b2a944ca496b954a25aa4b1caa512c524fe552893e91932abc4644a01955e287a4d5caaf135525865578960936f2aac4db49a9955626a24b3caab12cd26ce55389b2930b2a9c4c24955954e25524ffcab11535261e558898692bb2ac44ae495b9562256a045cab1011527f65588a4693b72ac44ed4991956626424fccab314890a264fc828892af27e44ab494d93f225324f1c9f913c525de4fc89769307296c4c149fb94b6292a4dcca5b14811216549848485672a4c159495f9526257a0e1ca930385232655688c8936f2aa44644891954622424dacaa1112126ce54e889093232a64448498f953e2242242c9ff0909261e4fd8484930b27f4242498394021212159c9b9056526064db82b2851326d4144495f93660a220e1c991038525764c781c28303261c0c04155930205524adc98302a9255e4c281548117256c045495592ba022a4a6c95f011501664ab80589293255402c404d929a01324a3c947009924ae4a4804c800f24ac00349299252001a493c927000d249649280069c6f15ac02a4e35910639aa6a0c8c51a8132c64498cb099331c6c64c405d8efe01726f5c8951bd537764498ddc9bd31c646f44d438ee2350a640c029190131f60158c7c8feb01dc3fa4b1191262c42697c90d1a5d02861af80a09c5f0e2c71a4e2b871638aa689c7731a2535664498d5881bf00a406f42d980e20b620d1c06f0345069603781a48153006405442d780e20b5a0f0c01b03c1078e00d81e281bb00a406e42178056085a269c02d09a5135601684d48947007425144a1803a128201ec017007900ee00b803a8b4701cc2d1403f802e00fa710c28d1c5d37fe4848e3692b30df44ac407980f239a269ac3791c4134ce03d8dfe804b009469a45bd804a34ca2ddc07b0b75139e01a84e689cb00d427244bd804a12f2023c02f008d16e603d85bc8b6b01ec2da45b780f616e205fc07b0b6d008601080be8187008406140c180420302062c02101890bbe03c82ee85db01e417642f380f20bca17ac07905e906ce03b81b2837301dc0dc4043805e010a022c02f0089325e13c8c96836b01dc0da40ed806203b2114c03304510896019822481df00c407744b9804a12e2178c07905e107fe01181fe836f01dc0db42278066089a115c033045512fe01284be8977009425d44c1804a13020fec02303f907ee01181fa83f3008c0fc4e31804238c229fc55b0a7d0fce01283f29cdb079c0f882709cd7223418081e10e7139a614582f09ccf06841af844a9ccb01040894e638a7219b2730c5a50a1d2b16562840f17c9397e1ea8d6e9cbb1c4c38681b10c9d396e1ea87f508e9396629c87d29caf06ac23a4e5590e6161443d48398a7220e43e94e5386aa31ca53fca9314fd394602081149c9f1f4433a49c3954e270a53dcab114f539360ab846e9c9712cc3a84e498ff21f4c2ad87489c8f063c1d94ac5958a2f8266fc5b10e251fd646a8cdf11ad1fce3f987f500a9391613283b0929f253c02c4e43852209c26cfc4cb1b3d0ac615882af0679252e0268a4f129539062e386029c2b222c39b4b0585960932548ca911526295a562c3871c2a2b145828be307aa235446b846d08de0a5c2b5816300a938fe0d78470924324840034a07954a281a71ec2a7054a0cf271dc3bb012a0c6271cca29140b2abc5024e3787aa235271ac7a91c67191c4604e31811e05640624e2f838e07f2716c041021507260e483b09c57010432381129c53034c5914e27851a0ec2712c2130e4a1d6a711c26d076138860fa89589c3f065c37c4e1b9c361d626d4c85514d736a45354e1d8b8e2f5a70dc88b0c11386648b85b310f1385e259874899eb0ee41d8815b12a1204602c894f127520164028cf4901f203c029881094172aac5054e1592122f8a709c77d1af93846028804f1025370e34988d7147319c4336829d02b6321402a4429910622040698dc31c1d109e2148065084d25e61ac81a11afe112c4bc8a389c1f034c30f86089c1b1a9c35280549c171a8435180549c131aec37c85730c05381e028805307dd381630a8d769c070c9c191816501813806012874c9bff15942da4d438e32350a6fec35705fe0fe419e4a9b953622426fdc1e90e95338e0198ce29bf3008401285f09af718842e08d7a9bef0be417b8b769beb225c44a8bda9be718b42f74c99893a326439b8c75153d37ae0ee8deb1a2537c6578806a9bdf22646f6c8a317e1307638c871b183936160ad8674833b06746c28d7e929f2aac4a74deb93b20c5a29fc4890a7d37a63ac8d070e6d379e010816519d137964488d850c05378e01080250be5378602c80dd12aa2a244b64ddf85f20c5a6eec5e114ca1cf2658c76f093a13cc65885e09bb71fac39c4dd985aa216a6c3c76f0e6d28c65538a3094c72a9c5314973954e25ca50ccd871431364e38c87731b2528565538a1493ab27e44ea4dd7870a11aa6eac6030eb2374e5388a3e93e737444f94a6f8c3629ba6e8ca931521373e3ba861b1b9b)) (q (ReplayFast.packedGroup 6 0x1e7468ec74d0e922b4c4058d1c9d1f0b541ae84489d131e1c3ce8bca9d0b0e244604df9895e1232275c7e31245068e60d839509d6068c61b4b0f95a22c3c67f8c28834739ec0d18bf48387227c5bf41a39802068c61c8b750c26171c607861b0c3a2d5c17c8e8717a6070c5df8ab1137e264438c895f913630920e1cb370862070c1c48e91113e263c460889b171e29c43b687a3184a083462f8c3288ff226c5da41c39b6a226c6fc8e8e83473a1c60781a31872070c5ba420383b60efc168825112bd070e2e382f91d0a26444da898f1bca297c52889bf137227ec0168e890c0e343456b8b1516ae07745588e911d2619e4706865b0dea197c6a082770a3e11fc28e8171023a04844918947124a311410181c29d27226c4698c250fba344a742ce850e361c7c38e82f907ee2b5457a8e9115620d741de89bf19c224e44f783a30742112409082cd05a224944d6825892c7227c21341a383462dd22a2c12118b1068e5ab8e870346258c61c82f90b8e3a4c4c889b513fe26cc6f28a51137e26e44fd89cd13ba00b474486f10dea2ac4303865f0cb615cc2a2819702e22efc686811d024211fc7488d4107420eec1e1846f08e2250c1a783730596253c48e8b8f0562080c4c04e938b8e1c6c74a86a71b6a2b5c7488c2d1c1a2ac462889bf11aa27e4147865b0a321f624b1c2f90b8e17447498991136a29444df89b91d12258c3034e938cf21c647498e958e363a446168ab106ba0ef467088d313de1fc42248e8d85aa30ca0d1c2f90b8e17447438e8d132226d44ff898f1bca29444df89b913f600b47448ab10c0e34345df896315623a240ee82f90b8e197c32d86f507320c746ef80f3069e0d4c0d149639a1a077417c85c70cfe19f444f8b8f06a635fc06c8ddf063602a41e18963128d3a3638c8e8d1d27226c6114e8d8e363a346708ab11d232b5c58a8c2d19fe2efa747ccff18393a3638d871f0e3a171c7438a3b14a6180c303802d1a1a05ec7448e8d0de215cc56b8b15185a33fc5df8ab107f626fc62289f91242021432f4e8d8e3619e444f8ad7162a30b45c78ca51d170fe45df4e8980e601bc37c4cff994a1a9c352860598a232ec46a44eb8c0a13ac505c899174513ae275889917fe302c35a8bf089d713ac463898d91322ffa275c899182e30ec5f08bf118162dc45ff898d16a5135616a8aa6800f128c0038a08890312042b985e50bc2027c275854d09a9262e4fc8a791a821f0a302ca0b174d068e08e811f1476294c37886f5032e15142b881a319fe26244c5860508de11cc50e894f124611fc1dd82cb0a4a094c4afc7e712bd282e7438a0b16e93a1e4638c009417282c5f24ca591a6235c1f48c509417329460d44d58946280c505891d0e4a1352652cc01194a2d5a742c71911362d32740c89f167532966528bf50c2a303a652ce7b17ea26346074a1f913e2e0a4c6c5c105f219ec50f8a3b14a6180c30386f10dea15cc6868171131a0d4c1ae836119fe197c5248a31194a26ca67fc171023a04840d18cff01b926360398573005a07742e0898d0e3a1c7c6528a2d146e27e44e4865f0cb6377c08e81210a8a3a02652c71f0e3a1c6401685e11ae6127404f8e84931b01cc0ee85c105f226cc4da8891149224d44e4865f0cb635cc5588ddf023a151405283c3034624ac4c64a1f8cf6170417c8caf19c227f44ff8ca50bc235cc558865f0cb61c6438e871f0e36127424f80a7014a027c08f8e870c06343c52886f10dea15c40d18525143e2632743c02d0aea3a1626a8007141d3a0e342849f0bc13a061e18c589cff25ec6224e7d8b8e181a558c3bd156139ee6078bf50d6a300273cc2ff067939de12f87d69ceb160c2c6851499eb09b467a4e738b3e16644a24e71817a0f8c1924e6f81a6182a735c189036939a616082c503951fce3f987d29cb701a42c487db155609ba71ac58d0b121232710c19301d938062c185ba9bd720743e04d5d831e04f26a1cc2d183634e638d87368047008c7004cd78b4200e427b4c9998362d5c6128b8f0e323572588c591108a2bde03286d695e7018c02f86d695e3217443087d295db221c444860715cb36241a04ae398162ccc3138bce95c312c428740758efa305a022c07500892b7656e8b3b06b22c5a56ec36306ae2c6a56cc0b90bdd2b4e2f881670bd92ae602d869115712ade0078ab69583302c5f8861d16652afe028813c8bff17fc1a04abd8fa62aac40c41f9838e07e255cc6650d2a2aac02a4ab7816a2ace1938325053207ea558c2f906ba077418b4aaf87f20d5c2244aad8a761232555c7d305221f6a554c1a106c611420fcc28d03f12a9e17f83f906ae083419e8cd908912a961ab820d0466009c30e8d7e9547076c64d4aa18dee2a46548885a953f0bdc71a4a9d921a396a54dc89319312a663b98dea9527224c6a14a89921e34e252dc617162100565608014949f2af452d4a4b95a6293a523cad11495291656b8a4694832b345224a23957229024f5cabf144501e62048cd6805f2adc4f5401f803e00ba035c0231c41011e15a8078808b007c0234043803e010a01fc01f0089009e0368026807701b401d403d80da00fa013c027007900ee013803a807f009c01f400d801a01aa005c00b00d50026004806a802b2b9400a4a5b95c20052527caf30029292e5788014948f2bdc00a4a4595da) (q (ReplayFast.packedGroup 6 0x1db454886f09ecf0d741de8ddf039e0be418c82d50b9e173478489270b3e259437880a914ba24dc5544f659e8a13ca7b1c909177e0ef417c8b5706ba0c6404a89051866232c762c2d50be617bc25a863f17a62cdc554878113e2285476241738de205cc37d4f618b3e155442a4f5b8ba63d6c39489909ebf310c25c4f5d9eb61bc42cf89431d5e247439389909eb71a142e9894713223d6639389249eaf13147a34f55833e054437a4f538c5617b203fc07f01bd3b1624784b51d8a2f4a7a8c62f0bdd3d3e34985ee9e9b156c33a4f4b8e961d3c3ce84b89e930d846a24f478b92180a739c0731ce53d166878a109deb0d7c77a4f438b7e180a7a0c0eb0c66044a79fc7d3119619b2747c3bd1d1d3cf644e8e7a9d8b16847624f3b8c763c2a794cf290cd93ce63a78f3783f21f6279ac59f0de13cce3c288010e953cae33f8f2a9e6330a438d8c169e5f0ef47334f2d8b3a1f8442a4f2b823a197a794c18f0ce93c9e37c854f0de93c960ac808f00413c8e4ed89ee9e4319ec5ff4f1f8fee236278eceb518893c6e3fb874e9deb0be477a4f19807613da78bc24f0fa93c560b181149e2705d4042812482ff05fc35d8c449e231c643b9873c9447002c5114f0f8016291a2cbc5970df12aee00c8017157603da786c4b50ea13c2e25a85ec9e13377c76f81cf18b13c1e2e580850c0d3c1625785ec9e07171404f85e49e0329c44c74495929e125462240f381e62dd275cc69311a6235c75c8a389dff19e41dd88d69ddb235c46a880d18c912564a18495124103ce60780f31871170e75a8d4d0b8617144904ebd929e31144a9892512863ad424a4e8d81b22472566c99f045d03ce75e82f901e62b3444388c515ae2c545ab8c2d1dda2cdc1b080a51dfe271c670893513de353433c860511ae234c5df83bb0fe23a345544eff86320c6c1dd81dd1952306a776c8c5185a2d5c58a8ad7110e221461b8605177e0d7456b8b150c0a2efc1de80f116262bd456a82f9072a3bb4274889b184a3bdc60d81dd15621dcc54c89c5138e1f7463a8933126a234c39e867918ca127c24b82771dfa3bc42f24efd814e027c4a18947123a3bee49f8207004e08c277bcca90fee1e74469874b05323192776cad7162a18142e88bd300ba306c65487f71c0e234c632828f0532316c25c874e959b0be45ab8c371dda0d745668bbe9deb0ef476d4eed9dda2d5c61b8b1315ea2b5417c8653159a2efc1de889d17ea18542df889f171e3bdc7678edf1bbe0c640e681cf013e3bd477d8ab118353bee5c78ef90e961fdc616872112bd3be63cb8787186613546124ef5877a0be44d9899113ba27c451683a31daa3bd277bc615077a0be44df89c719c2315449c893513de0cfc19e83a31daa112c22480d9040a05141688ef59dce0492566c89d159a3bce2df8bf49de318546984eef977e0fe45c74eed986e22745fa85bf05f22b345df83f91dd7227c5c74ee1946a35ca566cb57162a2b5c6968ee11a52306c3ee8c5103ba2b34616871b1dd3264452f87389dcf25f44bf892512561a1424a4ee580da01c411a42a985520abc1174ee3929e31144a18eb5093e178a24ac5c3092a17824d7c125135e0962770c6991a553b7e1e181d91bbd2b363be87731dbe34bc44d8acc9dbf226c60f4edd8b861c9c4d94edb814a399c4f283189db3098c3ea4ed78b7e181a76ac3bd1da7066c2254ed18b7e26ca767c2f9078a3b3605383189d7b3af461b4ecb831211c2764c00d001200ca3e5c7c30a961f2a763c7fb0e9d3b1601c84f89d871e143a54ec18fd2167c42a4ebf83ba1cea75cc3e9197632142b486751d7217ca75ec0f318720e5458a8d8517c9378e44e8bd49473235c51c88d28c0b329434b86990c09370e62888d49b0b1a4c46b88d3053a378c6e18d850fee202c02a815b02ca19d42f98ebb8b1214fa6c2c69311ae234c14e8de31b8636140b28055190a19d475cc08f1ab9361614e86931bc617bc2f9863b0ad212ec02a84891b093ade3c4874c9d6b1a1c34289228bab0c6c44585d50e79356e0e781d91ab53ace4ec831a996f029465b8d4c9d63123c3c3874c9d5f170c2e2891c9a9b188c6a64a878b9e24923f6c7ed009a2a1a756c89d18693aae44e8c369d532aa45578b3706ee2e3a6caca6119c21cf46ca831a9d4f082c1038c4681e703cc61b4ea59a7a16d2079c89d01e53a4616a8aa89a6f1fdc69b8e0d11a534de40688d505320a3c3a787d50fb212bc2c58d368347006400d831a81e7068c74880f318713a8e44f8c3481e703cc61b4d79945e1782079ce7b1d0e303c5fa8be518022dd430a867b0b7e0be46bc8e9f185a257c3908de513fe264426184cb1476294c5168bd30c0e1bc437a85e50bc21654079848f0a1a191c59b4ea193ba29246a083a09d3f1fdc46988d50e92159c74ec1690d553a6e44f8b869d3336b45374e939d262f6430b8bc69d27185430d8bc09d23068c61b8c391cf63a1c56b8c0f162a2d5c5fa8c0116ea3a44309861b1d262f4a748c2f90b8e2c5456b8d791d222efc1de835d1136309474b8c2d0e4237944c884cb137e2f4c18c863b096a02542f84e978fee1d2c46988d505323832748c5c70862227c7488b8f11363094390819d166e18fc7424d798f2e1e1c3ce8c33184a2f4c26586031bca343c3908a51185a29bc3fb8d789d2b132c6ea4e93896a) (ReplayFast.packedGroup 6 0x1dcc4e2893314e208c47cb8c9898e3130c2658f9286ef22dc6e28b571f22226c612889f171e083445c8d1d05ee0c2444e8bf511660d3c58a8b1315ea2b5c56a837711aa234c6ff874907760f741ef8679177e0e3460d831718ca382c706805501e21dcc4e289c7181e39ec5f28543126624d430a8e0514b608bc6b9849705a23bf21bbcdc516ae227c5c782f7113630941a78b1515ae1f741bb83bb07be2a646638c1a86ef371445c88b71a3a0c2444d8c25113a2fd4459889f069e2c5456b88d718e23e6c5f28c1b15a634fc7cf8dc318660ddc6164dc59136309444f8b8f113a2fd445b88b311720d3c1c3838b1b8a2efa638c6790fba16fc5c782f70612309458a8ad716ae08347c88f9b18361c643b98d1314be299c5348ca1132224d44d38c9918e208c42618f949f371d3466381f91f3305741db4f91839a07747cd4dc59a3a0bdc1848b1515ae2cdc0698dc51f3a2e9c7d08971139a0cfc1fb8f9117ca18647cc80f5086a0c627d0cb371b8a0c2458a8ad7195e338418c83bb11aa235c33c8f9f17ca18646a74f9f8be238347928291076d347658a8ad7112a225c60d8d1d17c93e7617b83f9077a0cfc4e68ce106320c5444a81cd1f371d3460d4f998c3216fc4df89c71a1e25d430480f71f2f130c2658f95806e3e4e2898bd29f2317c42f68f251c1a3e3e1d9828f0771371604a80a50be22f921bbc81d0ede1c6c1c1838b06ee2dd45ab8b8f1b8a32fe1068cbe8557060c38741c18556070412b4e4387660edc15f8e429f1b07d43a54f8b9c2629845464f89912a1c6c7728dc49f0f0cfc7bb8401129d3e160c481b29f07106c1d84f818a8e12827bfc893093a17047becee50e6d3dee38f82fb1365315e0eb8c569ef31c7c17d89fe996b0c6465a85e49eef0cfc15683409eeb17242628608999f17bc2f88169199d3dce3d080410a253dc66168c2518bf1c8462f4f6f801600340184f6d8b82197a7b5c1bf04f609627b4c97714853c4e2f48f129ecf24d44da4f63859e11226a2c35f1a893d7604a8ee69eb70a741f74f5589f6121c25d4f418d1217ba784c77d1b893be635188d69b8b07746e2405b996a179a011c9150c82016c3ce802315121a8c6954ef1913e2e2276fcca50d463b7a772cc75131d3b76039807110b1331e4058cc680f73b940ee8b0880ef1264279405b9dba01dc03d805b0e2d3b9e34e85ee9dbf32946e183e71c153b7603b807b0e29356e31a8d5a9d8b00b401486089d63253c49d80269d531c844ff4a2b809a28aa744c49f0fd23afa70fc71b0fbe1cda6f9c6810bc137361ae8bba9ab71a747854aaf814a179a550c7591116180a079c0f316e92a461b181a1089d25961068e78840f1c94103875a8a971224241c55b0975073e79285f281e72d5c5898af515aa303c0798c39186e24244828bbf18660ef41ae82d50906073c60d81dd15621df44e28ce11ba224cc4f78235045e2abc55484511d52112401b82ad171e2cdc0cb819f0dd23d0442d8bf50fd21fac491817e839f2d5c4848bbf120a30cc16a83bd1ec6303c2418b5712122efc1ae83bd05f20c6404a81cf0c26152c7788be48a973d3c79e41cf96ae24245df835d077a377c0e781cd05f20c6404a8edf181e120c4828c3316262bd456a896517ca3b3c7a4809f166e152c4f889ef13da28c450a89db15222a846ad8c2d0fee1d2c45e8ef90f3a2e3c02280eb0c6604426adca3105f20c6404f8ecf1bbe073476f88c51dba3d6c4c88f090bc21c8424784991d121d32550cc0f15aa2c4c57a8ee71cf62fd432986bd0d7604945508c2d0fee1d2c3a7876d0f3a1e1c2478bd31b9a3092550c8c51eb60e8c1fd8494952316fc698454b96ae0b542a5496596ae303c76286931e79120e5ab8909177e241461982d5077a120c60d8f631561174e49f894689072d5c4848bbf120a30cc16a83bd1ec6120c5f28ef116ae24245df835d077a377c0e682f9063202542418be51e922cdc4828c3305aa174c61687f70e9622ec45e879d0a9601145e989f5022a168452c8e1e8ba72d5c1ae8ecf077a0be418c8ddf0ba6073c0e6809f1dbe0b544628a9112ca2c4c57a8ad51eba264452a87211462309475885e0952323145ab835d077a0be418c809f1d9e3b7c5898af515aa3d6c4b2c9ed0a95174e5ab82d5077a2c4c57a8ad50ba6356c2cf86f11ece152a241cb5712122efc4828c3305aa0ef47b18a910c262d5c4848bbf120a30cc16a835d077a2c4c57a8ad505f20c646ef8095039e3d3c7438c011be619e4465854b13de27b44fa89db13fa2964241819f023a026c79586f7074617342cc83fb07fa311a241c35d077a377c0e782f9063217445898af515aa3da4241454b9eaa2d5a241c35d077a377c0e781cd05f20c6416a89f91322197c32d812109061d2c78489270eda167c2a58965154206840544f69812a184c2e88af515aa173c2e685f1124e12d44b28bd30c4e02a26f9c6131be617d45fa84b50c362f4a548cb5712122efc4828c3305aa0ef45488f6399c227bc7aacaaf1dd52a462e88b5712122efc4828c3305aa0d741de8b1315ea2b5417c8319012a3d8c76286790d263a1c6008a91033e3d542288f67926e2972548c35d1dbe0b541de8f67152229444f686f10dea11242cc859f03360fec4a24a919bbe073417c89f90cb6264432f848302423c243a5859f0a96)))) (q (q (ReplayFast.packedGroup 6 0xbe806900907ca33cc568802f06460c9414981671c1a38dc060500987ca235c56883e5201a00bc8098dc320122354663856b10260a6c191501387ca40448068474a0230f940b188d6a01f058c0da5009a01240361be8a46a017057409f5009921a0f9480482eb05d2235440081fb06454026568890d07ca1fd423a5007948e2b440178c5107da1fdc3ff8a4511ee235c802c16720070c94194838103f5400646b8fff82ce0c9276fcad11dbd3ff647d88d298af127c24b8c5695471c647fe8aa305523ffa7fdc6090af2181a551cc9b15463fea7ffcea7188a08bc14089228553082c154875a9dbf243c76f4ffd83b63fee0e88c5882a716fc2f381dd1ff2125c18d8315111a0bf40a98739124a0a1c4a34ff983ae0bec18d4ff786de0d327fac0d301e932e6052805a8eff1e94460405b912a1dfc24e8cb900b53fce1e381df06293fc62e386b50c050b4616881db045d1c761de82f91531016e0ee805b111a3272249c4930e3a1cf27f7c1a101e93fb62e386b50c0d3fae2df86089fd319b47f3c5910fa53f962248937146d0ab615682a508913f8e37d885190a211427f0c3db06513f7e30c8d7e9fbb0b547edc5a110b13f661e381d9062d3f5e20e83b09fab0f1c18b827d08913f4e04f894c9fa318bc2f84fcf8ba600ea7e6c99503c53f2e135841d07713b3617b83510802036c19f4d51912e0f247664d4f86a20fe46a84ad7830a03ba2cbc6bb0b2d28d60528619146a353a568cad115ad3f2648987a31181016e0ee877f00b53f1e04081229f8b1a4c2f949e79256279a7e1c7191bc93f0619f8fbf99860c627dec47b0a453eee4ea83409f73036c3034f898efa3e22568c89915a124be40e8721125d3ede15d82ee9dab0ff476a4a6f8d6a29ba0a5c44f029611222a7c54d0a9e35da0a6c153089605340a48d7282a7054c0a78d729cd70e147354fb591fa23527d9c2cf0562215a77bc6b51ded3ec648788d69f5f087c208834c9f5b0abc14289448e5b32bc4ff872d0bc1016e24e8897193a0c6c445805a9f5728d42f14fa985aa08ba7d3c71d0e3e31627d2c4cb1b4135d644b85bf0c3202946ba8d7e9f4704540888185036d35c62df8d471b5a35c27d0c7f10fa53e7e30a81a11a9e3e7651786f49f3712740ee8ddc9f27127c24b8c589ee318542df8d7f18d235327afc5890ce93bf60c481b69c6f0c9419188d511ae02dc14d8e369def23cc5374ee58c5217ba6dec1df1b793a5e3fd87f900a939261068723068203644924d438706347605d832499f31824664cdd30eb9327e67c84f68873083406984cb0ef200e47078a3f148624cc4bb89d5046603e421c8342962b1e8c28b4a19899e134462344f587d60fb402a437791aa234c1f583ed193d008e44d8c25113e2e3c44e8bf5116e22cc45c834f162a2b5c17b8377091e30e40118b3707160e245ab8bbf041a13d45f285bf112e347460d8a1917a612cc6648c2d0e42345c663880118661ddc7b88a6d13fe230c6008eed118a0f7c5d34d1791aa234c3a581691a2d332677b87f719523a7c469874b0532382a50ccbe5091e13a4265877914321d743af8721103630b472487f71ebd286630b85bf14da29cc6578cab137235dc27986030cf2165436e8a1889eb30945c78b57041a123c17b8b1515ae318460085c709ea347460d8e97096a30b45e987211186132c3bc89ff14da1d7227ac20d05ee2c5456b887f112a3e4c60d8bd309961de43ae8a7513aa332419e402398720ddc44d8c25113e2e3c44e8bf5116e22cc45c834f162a2b5c0118bbf09ea225444b8f9318362f945e984cb085233261fc8ba71c76332227ac0d3091e0bdc27a8d4317ca16fc30c80a51dfa179c5168a3718aa25dc19f843501e9350e60d8719091e2c5456b8c611802171c7cd8ba71c76235446b8d3f0fba383461987ff0ede30b46a188c31dc938ee1ee83df1c753e6e1fc8e87067e3e5e4ea88909c77383402a856911a531866c2869311ae234c1ee83df0ad2015227ac0d3091e0bdc58a8ad709ea2f9474b84b5096e30b45e987210996187c71d85c7180236146308eec9c772c5456b8609147633844ff88c318023bb471d8f4e89eb034c17b8b1515ae16fc30c80a51dfa179c1dd83bd145a235446b8ba718aa331c0ae833f07ee0eca011c89d17ea227c5c780d318720ddc24782f711363094459834f162a2b5c1c384f516ae2f4c1068341139a32bc7c98d1d183634b401184b51802303c5f285c10cf635327c9c895112e306c25a8be49f2316fc30c8aae94331acc3868c0e89eb22745fa889b184a132c1bb848f113e2e3c17b834f07120e1c59b8b5701a6187c106877900720d0450c84f49dfb16fc30c80a5146a179a758c48709cd3a2e2d987169b8b187435d8e6e9a3b309438c872b171e0bdc5898af516ae08340ee87731e22297c5348ca118aa269c64c875b068208c426584d10562036c0698eb086ef30e444f8b8f05ee226c612889d17ea22dc45988b9069e34746e28b57041a3e441bb8ba71dfa1f7474588d71f26306c54c8d13077a297c5df8c5507120d047cac0d3166d3e4e58a8ad7101a32a477688011c1a30b46008e8718662f9439085c113fe1ddc40e8a6d0eb53a2e3ee820d05ee2c5456b83bb062e2a644df8c1b18aa331c19e83e91d153bf65ab8f91184a2e3c10682f711aa1d241dd8c1b062e) (ReplayFast.packedGroup 6 0x1524a6c20d0ef21d723bfc38712261dfa29bc4cb0c3e3e946e9860a8233004c29b8270813b248c490809d0232253285bc18b216d43760ca90db831a19c286cc133076d3f1e3d390449f6715f46dc459d841a084c0f0449b8b3a126c2794a9f9286251c4a78995153e3eca0bcc6610cb605e47e350d78f4e21ea16fc2df10ed43561748474a1a7065438950d19b6a21cc43882e90b62382c65d88daa19f1f742ca8870a19b0e2c72850cb833639ca864c24f0f85431e10e8248a18b36d43d185b30c823f243868389070e010c58a8515090e16f2861c49d09961dc46f450c18b7e185c5494b5b96b60bfc5ac50bf8c2a1ad43784d5f86a2357a85ec35106ba2cea85dc191084942e602786b0a16f024409e50b58ef612743108dca9edf36d40048f6ea1671c646c350b18afe15642db50af87e619dc336815d0ace1ac2856c4971b7142ae46190a99e0236827cec62303423e746a64fef814a0d7c7f750a7836e06e40af8041022142962df86151bca224426884cf13aa36e2851c6150b7e1dbc265849d0b423d946a350a186a2185417b80d3014a06846398d5701e93efe7df8c72a13f36d4005800d0012292a84ec4e72137144c28a8561097d421e0ee8cb6a0bf123c289504f80820932822c04104953c261628ec99b6a3b22240c88b090124be3bb892e8873187c21c4d7585ee35d26dec7e71b79210644a8f08907f36d40ac80548d5b20fc03488408d531aa402886ac890321fc2404d95912a3652428c8f310a1212e425905e8e5b224c39649798c3a25e262bc895210d006e00d8c5688730d5c21c4f9f912e3e7a50cc02d143132de44b8cb69d4f00ac7535035903a40d2294c529209d38564498e14946b225c51a4f71912e3dc26bac3551ae93bd644b8ef49fb31c6c8224d8d912e363238ec35d0e39165e30d85969f5f0d747ec4f7b912a3dea744c77d1d1136f644a8dbc9ef322547bc4d4d912e3532795c8c71e553d2644b8f489cb7164472d4fa58eea3e926a5c71b1a953c0e44b8f029d9f225c7674ab1912a2ac21b7c36f1f5d42663148ee69f0311ec7c040239132008a71bc1c71c6d29066da800b0012003452040159b6a002c004800d0029338e6da8ce29d93002c764509781ea25dc51b509587aa235a849c4b50be536761a88d9ca1232424469508f83f20ec2846c4af0be5422e05d837f064d42261bc83228bff17fc6bf4fbb9f7629d2843c35303ba3afc842c9d91bbd420e0e381fa93cf0f6c46c43cd93ce0f3201dc8110075420631e85eea0ff09b43ea507d81760ca270accaf14c238526b4c3f91ad141ee1bf863d01763942153c44b08a20a9c16c507991fa33ca70ace150bc141de17b83408e3f1c7c0de873899bb0d0466e82309ca70bdc729455785020a1c22845518aae154437d5075927a009a839c7190eb507fe0ff81caa0e32254079506f8fd6250a836c7f111a541ae1158242855f0abc62250698996386a568c2cf15a1419e44f842c9a131e0401c83631a1134662478d18a0cb14ec33650358eea1c8481a4445888a3592428c8510df1418e1408448a0c323ec46b505f8fba213c46c83bb089128ae09d83b68293052451585a2945328a42d14d4b91261dec6a5505d827619d282dc775206941664ff89cd18e5415e08a8113011a03ba82ac0bb0bdd414e28a8eb10a2d4146273848b0fa5413e3fc84ad0fa6163c2464c4b881241340ac8c4aa09b0d9c192504b85d621ca824c3e918a1411e1ed83b0a08b1f7c3e045ff911e17fa241cc430905410e00880c0a08309b43ec503b864e0c8c0b2903aa07f0c8c1ecc3d707b2015281ec32706461d2c3a681650ad240ee14e8054a0730ecc1dc8169051e0152550cca11a1e2a8281bc3810706010a6c0c6191b0140d630f8e949a971f7c6a54a878ad605a402a45cd8b9a2a1a819c157027d40c681686a31c1633a4817c3dd11a940b646b88d307be33a2815cc5107da235a814c87f10fa1f8428e87c0960317cc3a383289317230c4c54a4f9602002c004800d149d409e48682eb10f540964f18a82a04716cc48b8716a04302d405e813e9ebf3d7c338501f8c2a225c0538ff9145e35ca7e1c2f7112a3f0a80ec2f706a20cf27fcc19f0d0e1bd2010c16500412a9e59c8b6b16b22dbc5ae8b5b16ce0b544798aa69e8f140c0124ad185a6251223cc4791e8d0dde568837698c32b446304e3b95a238ea27acad109e93dbe5688f6e998f2b446634e9795a23a5a6e1cad11b8533fe5688cfe9a2f2b4468b4ccf95a2333a51ccad114713bb65688eec8c0b2b443024d2995a234a2764cad11d913ae65688eb8994b2b446524d3795a234da67acad119e90186568806095e72b4457947f395a21fca55ccad11571017e568805e80632b44018406395a2018a019cad1006500d656880348feb2b443fa4a9d95a22a72706cad11c19201656888049c172b447054e0395a2380a69fcad11a7d205e568881699d32b446744cc595a23312696cad11a592a265688a8899772b4465d4d2f95a234ba632cad118c932465688c9098cf2b44633405595a201524a8cad112a131465688c5098c72b4463145c3814a06847fc8ff301f6170c49e803c876b05a40ae83b4a03715a425d50198c7a008280bc63d021940562ad853ca0270a54178500d82b604f2804c69d1216234a017c02f1212291a71bc28d04dd)) (q (ReplayFast.packedGroup 6 0x1c843ad4b3197422ee45b78c091dea2cc28bdcbdf0b7e2fba111d17300d2019c8ca842b0446424461c4223a2e646440338069232a10bc2158745231645ec2c887d3044612cc8cbcc3504e732ec46c4223802612e41118272a2f7019c0078673027a056c8bd42738396014c139518b80ce45cc0349195231610aa8cad1910e8a45cc0338013001e463409e805102b623648c9cf4b186946468b9806900ce004c00784bf07e6014409e918d085e227c8b9806900ce0fcc0078013097e014409e918d085630d48c7c8d908aa234a8c6c6d10ce5462e6978c34a3130ea446c8c38a30f0dec68e51858e7a305a8b9cf5f075223648b98c38a21f0e04887518387020c8a0bdc2f702f540d65fa8bd3186630b46129035166d460644f82290395307660e8c130e4230428bfcc0f17ca18545fa517d9aea2cd28bdc8d9186945e6191832906fe03028b9c6d122e645de44c8c34a2eb45d48bb8b230c3a2f628bbc6150c322ca28bacbe917aa188c5925173a2e614ac88051738ce60ea446c5171939a2e2c5998e5317e145be0998165076d45b663e833ca2d7002478751698ad61f4a86cc3d921b102460c5809101dd459e3ef871b1ef9459626585bf09e632ac4da43f580a2014c1fa440583ba0d741184403880610146224ef983ea0de41954a89921e3be45445163841620a43ad51438016450a854c72121514586175878f049501e663283e70d321a3403c8409027211b423883710369457e1f5880911a9247e449891e8bff28ec4e685fea2bb3d7c29f8674a2b71a4c77688d30fee331c0ad816522b33d7c33a853f0be5455e6bb85e10b822f9a863c1e7218d45562b383e09a3f16cc68f4307860e264268ccdd1142e215468c84f2a2a718bc82a51518c5e3f4405d85ef0ace383427a8fcf83e20caa4f4c19f03423f3a203c05913d2101a7e8c0bb1fa1432e865844e8a8b04742a2514f91f2447a8a6c8410fbe3e2a8a4ccad11ae0fa4663437586ea45228a5c2e10485452621180e70699138e2718034a28f0ae443b51458a32196a8a1c009001a2912864d0c9076145060b081b2a27f253c89ec93b00790bc60b380c08527092c124829305e144ee02a84b70bd944e680d85f2a26f0a4c17751358c721a7c2f75133808a044a898c4dd0c2144be2df8de4a25715ac484912b08e2058c02a912d85220ec2895c56b052e01540ae83b2a2530e1c236846f05ca058c02a40778a9e01da892c8d12249449e05b8324a24b0c9405b8ce890db21b4430829e87c30f8c1f08054a24719c433681330a6601524f2c44913ca0c5a722c3dd1c89418634e906092f32fc45998bff185e2eec5d18b8b18160fe435a88f312f13e1638b8f850e19448646288c3172d447e69f910b223b235446986a509e935e633d849d1af242fa88dc28f04e544661f2832311aa33cc14d856b1025445e6a98e72a22323cc888511583d21d32889c90919fd44161279104a2230b54548510f83ce0c8a886c8d711a6442e40384f4999b2ac444a871919994426021850e84d309a400551078d3a3ff2882c9dd0741088e111821b0f65440e1db818d027d0f4e1e983d100a9440646c90ff87be43f61ee8054a1f7235c46983df198d251628e8944a1f30f74706506391f240b2818c90b20610a1e14390629b9712746e55049815e4202790cf21181536d66da9048950f36d454350379b6a40da81ccdb5207140ee6da903aa07f36d481f502b9b6a40aa818cdb5206140b66da902ca07b36d481e4edf9b6a3b7a1bbcdb506ed31866da8c609c7736d471d44f59b6a13d2663cdb5198d3a5e6da8e969b8736d46e14cff9b6a33fa68bcdb51a2d333e6da8cce947336d451c4eed9b6a3bb26c2cdb51b0918166da86049a5336d46944eb99b6a3ae2652cdb5194934de6da8d3699eb36d467a47f39b6a1fca005cdb5001500266da8008801b36d40064a9d9b6a2a72706cdb51c1920166da88049c1736d47054de79b6a379a69fcdb51a7d205e6da881699d336d46744cc59b6a3312696cdb51a592a266da8a88997736d465d4d2f9b6a34ba632cdb518c932466da8c90808736d4021403f9b6a00fa02acdb500a925466da895098a336d46284c639b6a318a805c3b70762063480550f78fe21f5a348cdb50d2a1a4402a50f58b8e1ad46a350f382c23472878cdb509ea2354877c29b06513c3e6da800d1e1d37c66da86d10da637c2876c6b51bdd3e366da81f51f1a1d342b4903a87b336d41ec50e9853a0a6c1954e47816e0dec1924a239b6a31443ea44339b6a0154632852f0cd90f2e6da800d144509fe0ca8e4682f70d4c10687730e3222540ee873d14be29a46508c55134e2724839875d067a0d04154822f062e0c6c2bd817b04fe10cc0a7894f07953d967b286088d3f36d434d869f00a9400630d8d46931b36d487190e90fee234462887ff02ba059c4c6900107660edc194834f04da07340fd900306d20dfc61b83f70fe21fdc3ee90ed114230f2876c88510fa228c8768739182d43b652f8c5511122e2c5f88c73166526364c690e6a1d71f643e982c104dd43a64c688d507b6439e5058ba693d736d40058009001a27aa4c6c8c721c643944c68e86a1cb36d434b869909ea370a871cdb52056234a800cdb507b640046e150e19b6a242430250df9b6a200470b8d169ba736d425a8f0b0e921d34569856b0536) (q (ReplayFast.packedGroup 6 0x451e1f08324957f0b1c8a343a9957e07fc1d491918d2630e28c7c6931869446e034842ea1b7184485b86769e9b004424484829d4711540ff4e6380ce063429f8676957f07fc1d484558d2645da1d4c1ff07e616f400883a908aa1a3433b819511d6217c44e86d700d2227c217485f91d630da3b1c2e9236d12f6533893517c235dc5f8445583fe16f41f984551871120e1d4867688ab00441d488eb0ced0ea60ae818d027907fe0ff84bd08aa120c3a291a11cc62afc25790dd075222d452543a99d46468463b91230ce2018c13283a90faa0a7c42f876310893a8e475912304ca23a43ea4e639e3e0f741ef83a700aa156c3ec4abf897a120c8d0845503fe398c0ca88b5157e12a45254abf9cc6065425e91a1239e2afa731c455097a07fc8328c771495239e1ec832889071154751848321ba1154473918f116a12f40ff91d321ba152c55fc7d30b22427a473d0dd08aa12f40ff906518ee19c403080630752236484f448388aa12f40ff83f32322417433684830fa616440068a4b0fb20e9c46c4483858e310c0304455897a07fc22a91a1090612bc86e84b7157e239c22a8483095e07fc86e84bd23422afc72d800914952afe8d08671157e04f40ad88d91495120e25e8455234207fc73181951cb6003424184b3213e239e469827311cd398e25e8455234207fc83284830f3a436c5238abf9cc60022241d1cf1e9a12e222ac4bd03fe2afc86e918f0906236446991bb08aa239e473842a8907463c0ff84bd157e43748dd91c100123d7c2c891952236120a8e0c1ff097a2afc86e91c123a7129c52551c18a9619d409e804f21d5120e24187d2a37719b4338854b232a446a8c7d1a109793ab648a91ba957f0fcc8c88ead157e396c3364abf87e62afc33a4f4d80a643aa756c2c70fa512f675684bc9d4723641d483dd07be3d3402a496398ee1c0433648b58012162482e4537a0ba291a25ec963231e45dc8e084bd1d4610bc034853f186a1e5c3c3879f0f3a011445b88b5113a19b433a86b3232a02440888536a3572e9c6168be518662d5c5ba8c2517ea2e3c17c91aaa3a32f8c44b8b72a397472c5f251cf8ab6122425c51739ece35da4b1d17312c6234c4578c36a39b2e8c5b882f90745258e8b98962a3972f4c30b8bf4a39330b45e98c3317ea309426585bf0e4220746ea51c78162024a8b9c8eb22e547165d68ba9176a3e945dc51c180ce14fc8c851b585f20ef41d151ad912e03ca8b9c8a50ce219b40c6853f00d2109225ec4bd1d5b07fc8ae813b0e020ea446c90dd187210748da47018a7e122403144bd897a437475688d922ba234c8ca84551e9e140c2a5866d11ce1c0421591ad084d3ab625e90dd22e63a8c21791c11d5a30d431b91c49d5b4374751842f00d23ab436b51c5a2ba46542f751c38d86427a8d6c0692359470603491bf8a7e19b28b9c8eb22e546e61bf8324a33f14048c4c5610b6945ce25e915d031a4654336855b091245ca25ec4bd07e6467c8c491b9187146f63108be8a3730fcc8c891b5989a427a8d4c20d18bd462625e83f3083a462433a518d97160d445dd4add95ba2eea25ec3f3232212f48c691a90856424461b51a987e646446268abf235219ba8c6c3f3232230e41f98c4d157e463484f4abf801a002455f84bea25f132c89744bd897a46d48dc8d28a377114c38b51b988aa23628dbc90d10ed46d61f9866d097a46a4213889f2369403680688d8a36b0fcc25e866d235230da8d9c893182d46c65d388c5185946b645586d6a353239c46944bd87e619d433691a9097a30e28cac08f2329258e4b18c34897b46bc03284bd08421b3c61a87910f5246b28d7cba5118a30aa8d6d19b174a30ac5f18c2318622e345aa8bf305fe46ae2df892ea353019425e87a3186912f625e84c100222afa111c5010ac213020ffc22321ba002c8d081ff04464374005841d231245720ffc22321ba002c15f8ce303fe1d140e5453797a230ac6118bf318622cd45c680d30a6d469e44a873ca34b469c60c41ffa34201940ff8013001e457409e919500a245ce88d84ba83ff088c009917303fe1d148d291a9001604e40ca866f0a7e14cc13684b90faa1e243cc8844a3530b0c13381caa34b107420f800a83ff45cc1118013097e0fcc25e80530cda06540058ce304ce10748d287a91872279c0ff51a798561f7c61851a5832a002c20e8c36a33f23641d48674a2e7088c8cf874522e614fc8d0800b032a468486d800aa347234c61a4aaf955e225c5f04aaf987645c46578be1155e2cca8d0c2c7057e1f528b9d173234606548d051a38cde04b48d0c00b19c60afc0e5519f802612fc1f9805122e546763d48c34a33730644498be2a2e745cc8c8c195031a19ba8b9c00f027a19d2111d173044646442818067001e3d7c8ca85eea0e32e9460c907116e546560ac813ca323019c8b98069232210ac1119195096e09cc61c5197979e2fc430d8c0aa32b019c8b98013001e12ec028813d1ebd358e5fa8c251ac62f4a8c8d17300ce003c7af813d02b623648bb511b8a0617ba1a2c1cb114a08a2111d17300d2019c00991910e8a088c29585391e9612e42818507068a465c2154345868a3ff461a4345801e0fdc61a88d911a613d465688f1084a446c0e58349068a46648ca8be0a3330444089815f018946565d18bbb18162ccc77a8b70a317) (ReplayFast.packedGroup 6 0xe0c0604269986e09a43878c350d2600943cc87a10f1213a43468679091e1db48ec88a3187647545778b0d174630846178b5318162f845dd8bf1241a483e4528b8aa41b16fc16a820d06ae0fe46fe89cd13a2274c4e78caf126629c44dc89f11aee08cc6a98a9110fe009c2be875b127620944a74dfd841a37f2387c70f186d48065d38c2d184a2d5c5c78ef305fe08343909201131d482e4378472a4130f8484452079dde2e9a900ca711ac546fe0c9818b0cdd3bce7798be49fd314e47f44fe785ba0a7a557c5391fcd0da61b483228e1f09a461a91d911a623644fb8ffd11e248048df88a5154e228c46f866d0ab613d445081170776123c3b6870f185e30a4610881d155d1c3e24785030a0e12d43d0870e954f19c433a86d10a7d1c3e1dd8aa716b6045c0ad9195012206dc3875201986a234c46f8c3511b2234c338866d02b6156c02a828f11ba288a557d19717462f3c6058c2117e230bc5dd8b8b0b42132c1fc84f3142628444ed8ca124024732387c10d17462abc3878b5318422eec26a8b8aa40b21641408854a4072fc45f08619166548064428d00a37f1b4c03391bea3ff002409891f100a939360ad8e4ca3f3132c4a64e8f96f6351c5c34b3185fe379241ccbdd17aa2f648008bc08e1f2ee41fc8b8885570bfc5c54269986a2394598826900ce3ca429f85330a96236465d85030a02234c38789190d8e0aac338470f986a23941348f2907e6152c2818f4f11a6019c29f85330da62374747438f842a036450c426984d21c3c61b4269871e30d44728b3104d21eac41c84b111a646ec13988df123102360468030907323941f991f90cd909a61c78c3511ca20e413491bb114e228436b438f986a23941c78c3723fb237c46951fb914230da160c7d305821f62387c3a90d8a372433686710a0614041f9870f030646ea8fcc5bd097e0fcc02880530cea357400790eaa3ef20f473b51f59e9a01824d1cbf317c62dcc4d18b34a3e707940e551f1907a097c3ea51ef826e017a8f6ced900a909a641c85bd097e0fcc02987d91e5209a487551eb83e20c8a8f0d18d16e146de1f791a1851e288a85dcc17112a2dc27a6c2690fa937de09681371bee01527a3c66d031e19d2747c671237620fc0478df79db2017a5adcdf716b5063e0c791949cc7133c3014b31966230da1c7c66d071e0fca56bcc0b1666188c5f04ab7822a2adc56b81109cb7140c280870c9b93152c25d85670cd92cc661a89f711cb1a4c2de46cd801204f21d4c6890b790e3e33691bb00ce14fa0ffc38f075207fc241c89909061b3461c485f8d86164a366c3dd1b91120e6328c38875b226461c43a9871e07fc2b383a90912121c1d684830d9a1d142548c3518ca1a341ee8eed10be003472d85b9186e2cc447285929cb70e3c0ff8c3518ca0f7470fcd6b186d217e15f82b9053d1b361c783a9075a07fc8c786cc875b12243ec91a118860eb433b8195236d1b360ff822310be0ea42438489071e19e4247876d090630d43468e5b1cc61ab470f8e8f0816003436685929d1f31941ee868d12322352731c8a31c3d396e3b688a71c3f30ec615cbe1236612f460b8c291c3e30ba598c41d0da2003242fc1ff231e217a56ec2650fb1217e1c782230752121c244885f186d25962c9800c90bf107420f800d0da220cc2c9468f885a120e0ca8e62875307fc8c783a9186d10ae8d082650faa1f6429c8844884f31941ee8eec875307fc1c783a90b790fc61308a46875330d463283dd11c23bb21c7c1ff0ace0ea43a283f123420e3c213842b23223d2a213c013084e396c0ca800c88b719943e98591108910ae61b838f87e207fc2158899071d10ae33288ed0fa50e3e0ff838f0d1a30d21c7c1ff07e2109c8c783f107521d140ff8567004a3d1c28387890f421e6421591a10ace22941c7841923b21ac40ae86770a7245aa1c7c3f7071e109485d81870226475456e896513e2116c5c98b4317be2eac7478b6088b72b744b289f116622e8c22d8b528857238488d90e50d61109e008853b09050fc61d4874503fe159c615819510be12bc7a691b123c21e5c3c3879f113a10ac361868f0d1a003402a82bf05720a7c21391d107e210448d54427913e0f84213442b832a1b5c034842b23d330e48f3c9091a5947966078c3311e62efa8d6cba717ca46b45ba51e3981e2f945ba8bbf1f3a2cda8f0cf4d186d477e69691d4a3bb1a3c02a485f83fe217c3498c391e9b23ac615485f985607fc1d487450ace3d2c42f4c2b83fe3d3461551d786520c8c1b580c0a3272f845d18c2917e230845b885bf1aee1c8417c8f669f572f845d18b5316662dc4052836105f23eaa88dc16702d20ca2615c1ff23261a4c6158c389d47019c88d4c3186d20c9a615cea323252f466158bd117e6308c7d28c30a3270ea43a281ff0ace1db40128f471e96141c3c487a10f32464c61b445b97763a3c5b8445988b2116c38a51938ace3d2c33c848f1146464c632868d0d3230ec45291d923ae02545f08c2916a630845c58c2f0bc636448d451db912e2dc28ecc8fd1a59475e73183f7091e06dc2128069057e0ae429f829f0cee0eec27a8117216e2a9c0868df717462abe55788870746276c8b851d5981630bc4798bbaa3a72f7c5ec88f31755464e2b39192a3830bfc49751b78b2200324b2c9cf17462d4c61089651715))))) (q (q (q (ReplayFast.packedGroup 6 0x484c6154239a25e03141f984ad0ace12fc13482270cee004434c81ff027a01943468f550982140c86d8c650cf208e462d828f15e108e661d921b097e004c247876d183a09d425e823906ee13d443681cd230908e68d88c3b232507fe89780c507e612b42b384bf04d2089c33b8c6504463d540ff83dd15ba04e417987ad0d5a164c00682db04710bce89780c507e612b42b384bf04d2089c33b813918ca0f741118f5503fe0bcc46a44b9a43612f46108b53182e364c5b842f390ba2592113c3ad186903160628899095a12e4346912f044e487413480c50d32122433b8567246a41c43cf8011027a0194179801300ce31943a29239242609d414f84f5235912e61d680c4890f1aec64040c5986e12b461a8c65044e4874062823f9886316c1478c6c818b30dc4528227243a12a40ff84ad0cf209a48978c350d321a342448677216e004409e81831146476424387b30c9201940338c6500261d1413a884311de233c8bc829f018a08fc0868be11bde2e8c5dd8b8b16662dc460583f92141121e61d84a90c920044247879b11f235ac0228377077603140868be123b63eaa130c4f50211089e1138899095a07fc61a8c651c8a07fc2568c3518ca3e3c3348227090e30d428084fb095a31941ee82690ace07fc63683b10b2609741304487986a12b463282270d1a48f489782690ace07fc8e784b90b72121c33b813907ba31b44b2c9650761089e91e8745225e09a4256856703fe123c726879f0f3a3d2c8e78011090e227c33b815d0272015456e8709044e0f744578eec844f057402a86b1113a0244113470987b21c3a113c6ad0026089c00880c50e12164c006825d05920a541d84709808a1c1c384810d17c6268c8068bf29c9b48f43a2912f04d212b42b381ff186a319434c868d07ba3bb448c8e4d246213ec28092370d5a3c3c130c4a91ada0982918d1cf097216e456e84870d5a19dc2c9813900193c3e918859284c33c3c09c826100bd48fe3848470a47b1e5c3a2912f04d212b42b38799239e12e4243867702ba04e402a8c3507ba3bb4435885d12ca21b2917cb43041a2df2897d22f225d48ee38c8d00a3e708648f9523795ba48c63348f8e92cb09744b24e6b806a00c4308426984d222641348e6b095a159c9189235246e48e661c907123c948de3468c38a46b1e5c3d184c0a467228461c523184d248be44c9191095948b614787d89cd709a444e8e6aa45730945ab8c2d177e2e3c5d391a918fe37f2735c269113209a425686670ace07fc61c8c650d1a1a4c73584c10f523e3c914d1ad115e0dda90bcdf516c2224c5b45071921234a2735c4ad18721a3457b86931cd609a4359876d0f0e1e7422d88b49cd709a444c84ad04d21e5c2b387a309821a2434986910bd61e9433381ff1f1e485c83842df97222d045e58b7b1bfa2ea2134c2690d9e30da134c2df095a30d4346869918ca159c0ff8269245247ec47887ad181630bc4798bbb05ca32ec2388e6b08d948a647884ad0d1a477a134c4ad186a1a348978c3b05be48a433c848f0eda30ac16f84ad186a1a3489782690d6619e42548c37114230ec6058be117e230846178d71179d467e0cd8c4499070f7464142df986e12b461a868d18ca09a436886d311f2467c006883505bd48a613484ad0cca2abc160800d0da630da90dd1b317c12bc657888d4a25f463c2564269895a07fc13485670cce40e2130c261077112b6256921b225d47168e28bb6a44f0f3c1be8fe696db489c69c8b6ca44f34e475f8b4e9fcf0ec415a846c9c9b0f4c7f380549abb39346ae512f875a12b2806c6170c322c8254ccbc917b62fac8978c108a6f0bdc54c44ad8a6e12243368537091200442568c350cea3ca480651c99a1e2f4c5fa8c251de6472c6a344ad8a6e122433a8133186a12b479481ff186e1b4400688a120c61eac3d684a500aa0f7416d88db11c608e28d1cb6103ba2d0a87ec8d9095643f2256c4ad21fa23627f4c3d11fcf09747f34e698b7e351a11cc25d04720a7a2c1c5830b2221da4b1cf291fd20b0400648b5a396472229bc53724360eb429bc96304d207fc73488b512c609a40ff8e231cd209a40ff8536916b489c2ad92270cd648841dc826504d601540b28a47234622d229bc5370cd60eca913c67507561f628d1c193012539a64b182692246099433881390cda14e40ff83b118ee0a645238cf51cd2002a4b1c963186d2a9e33686710ab604cc02a496384d2258c0ff8aa70cda237c8d14aa7954e04cc2ad805504c20ec41ee8c3492c709a44b18ebb0a6d48961ee88d8a3a309840e54d9196262bd460d8b5716ea05ec5c74bd1984a2d5c5e98bf5171e2efc21c8b36934747445e88d911345488e6198b57171e0bdc497423984720b227accf5912a5397648b8e5ca12f034c84b4e8f9d1e2dfa910c26d0771389e1ec8e2711cd04261948109064519be09c86c70cdd4106820806324271f4c160884484d309a490e921311ca486a57bc06915ed487e7a385eea42f22dc90b8299064948761349213243a22bc8ad521da42609a43ce8025243722bc4695219974e30946198b57177e13545c751c9a3922f9290bc8b7064d48567a3915d0a7e019c8ca4da785823fa46d3521398722264134521198222d345da8ab116d548365da83f9170d46f62df86151bb93a4e7498bc3237a2f52387c3290646) (ReplayFast.packedGroup 6 0x2d145a78b390b7e48f2952cbb9171237f45a852a383ea30c2950c8a3186d2886349915485af288416b415782ae06da94fc8fd06f2446294ecf1f0ce20a640ad8054a5371a3447d8a38a4fb14cc3365019a03217b24d7c3f918e505be224844b054605bc4d7526d91fa1812828d1850a661f4a120d0e5186e319434b86991196233c0f8823f1db249f403385b720a22ab402f8329064602b4120926ca4fb07c48f8927d001245e28d0ca3918ca1a648d08dc2a53307c41b452978d2619c48dd90650cda04b42998c511bed4a5603380651085396641d8e589d8f07cc763417f8e461c944908a1902fe180a949cf4d23fe01826f5c7211bd549f629c8aaaa28f0de48a3517ba2f649f45c451698a6645a2948c2e508d546ee8dd9154a51b15ac336442797c62fcc6c08b72829330dc0a4928d084e30d2946cba302921e645e7879b16a6308461b8c3524e647644518c2917762fc4452872109964a32940d28118414a3e61a88f922114a365c5928b9bfa31fc4a644279002109a944c41f0b72017a213c8f9084d1b360c181570d9949fe2ae8676a2ab19c48ca85f2829330dc0a48c3521ef23e483188ed98ca202481742bf8a7245520a4cc351a5e30dc61a88f911462fc48848be10b7e486c5d18c21182e1c645868aef159e21243b68bbb057e218435986c5181649e44528b8b07f20bfc939814890c323e48848be10b7e49fc9398a6d114a30a45c588c524f90afe5dd8c37186a23e44518bf122122f842df921b1746308460b8719161a2bbc56788490eda0fdc4528b8b05fe4a1c35986c51be223b46059279057e052661488c5136626448528de514aa297c5168351099613446ac8b710292218215fc2bf21ee19948365287986e23e44528b8b07ee228c884876d24e628e433c8c6522be2dc48c690ad0d1a30ea856cc210e322fc45f085bf17460bfc61488c513fe29b451d89cd161a2bbc56791930afa42b2939c7f124e54a162e592838d7a31f2940cdfd171549fe3b688ef10362294680875b17162f3c10687a716a548f6462923ca4fb0bfc4ff4b0b961601cc581527ba4f62f22212c8a5084949ee6088bdb1cd22faa430c9f722162182212c06700d220cc21288eea4f3228c61d5277835e1c4a93ac38508e533d620e8cf500c149ce9398c6513ed258e29d8962a4e7013c4158a23051e35aa42ec04f10b949c662a8342a4df02dc8dc526d8c9a143a935c0b9210149a65388dd1104a41cc152885682e7209442681731889499e1329257148b316c5225265813e006a0d2c1710349498e34988d711a60f6c27a85690abe49867a385f294433ef451089bca4bf1a3451c4e158c460d7c5308caf19c2385464d8d4d1e06006c4478d50a4b71c6492d525d98a21a6463188d6a4b7326c00d87369283250450452599e4a17ba2c2d0b10b6e16143e9525784ca28aa92ac69721fe2352929cc6511960b9423652518d2e234a927c0b91e810b6e3ff804705b6288c3ec858b1089393e0998e4f21b114be1bc83e523d63192295c52b0a5e139a926c8d9237202dc628518787ee411a872d0e521c5455655591daa2973f448b99155230d086610c914aa4971a2c2d6870ca493243446d8475035633a28b9c63d20a93abe5f28bf51de645ca183ceaf060e2472923c1fb038e4872430c8d710c22362922c90b1add48c634688d310c7218c9188ce8a4871cf44ec8d9c9d9706547655241857e0eca91ec2f9132148e65328d12a2b309741d851098d2634fc83688d319d2379c0ad91588e071c0c0d89108a46f0f4c20584708bab298467085d513fd2c1e1bc81f1048501ce039806d160e132c27b512f87a644ba0f2c1e504c60a7a91ac385036211d2918c1610e2548a60b38054a43b436429987d8a1b3436402a51dd89ea235a8edc691224547461ec912e80e301bc038844e879700241e541498cf231942f286f50de209dc0a4518589ea2362513ca270b4544be1d983b1026644ba625c3e10812312c1d8912f84ca0152896c02d00561d7286dcc65224542e6299856c9da7248c1e68ed31889420e1469082a16f067c37d45778aee3ef268fc9170362347a850c3d511b540662f9863d1e49403605a85f29f573eac0fb8c651e3d3eae14c87f703de13d429990ea9eab319446c4c418c7a310278cc613187631045604f0f816e0caa726c7230eb1364e49f8f1890bb02f442e40c58e8203121e8c3d12259312634886708907120c6264af1801609c256ec83310ed268e14c842b246e3c7a4b2c1f90fa9109e21388d285930ee41648139001521b64f381f718c9163e29d848d0fa6163c909485d8d2217ca358c4d909191926338866d026614bc02a45b9827631dc7c783b30cee1a4425c81690aba1ac229ac5f3203217b2280cc4900c507261e881c923a113ee38985090e2112e634591dc895b17b42f980bb0ca1120e29a806285e714d4006427580a642e2134c3b3076e0afc138423f818a226c8fd80c48473003409c867683ff2f4c6078fdb186503160ff8899044e07fc89784ad0ace031426087a9246a1a3491c9229095a120c0ffd12f018a12b42b384bf044e31943468679091e1db40ff88a3187608e411f8c2a847330ec260848f11f21e9c1bb84b883ff44bc06283f3095a159c25f8269044e19dc3468699002213042818f550cf2123c3b681ff21b604f461d80670472)) (q (ReplayFast.packedGroup 6 0x48144f487dd059e165c37d86f90cf21af433888d9188a045c1dd8eb5239a12b45f042d796a605240b78c3723b22eec1208ba3185230bc3b688a504fb30845c5928118fe46a2120c16f018a2e8c0a48c2f184230dc61a87f723b21d3c5dd8fab16e20ef41208b5309aa483a120c7f70e9e3b1c0f48c6521d614cc94e416f986a305c0a48c2f0b3a30a43ef8ba3118a05bc21882411036308438c87ad045a30dc3b6865311fa229475c88a31716486c5f08bf105fe16fc4c889b32152263c7be8a5f151629f42689269093e326c42b8deb04fa0b5a2cec16f186e49b461a44379d6a3c0a0b7cc37029205bc3b68c2f17461eb45dd8c352536302c60b8c290fbe231412092951036308438c8aef159e1674338866d2376045c8ca85190b16486c5f08deb108629f45418a7b0542298c4e189e3151a326c42b8855039a09f421b8b7118622e2c45182ff1da110de8da83fd086e3b3c739459d986e05240b786530eda30bc5d187ad186a4a6c60b8c290fbe2314120881b18421c6433c869318ca486c5f0827713ca0c240f883eb06d22e2c45182ff17e230ec7688c2b0b7e29f424f90a913fe263c6f584d114da31d47de875b193628944cc859c93cb1db45d18bbb02de30d4349921b0cf230dc94d8c171e7e2dc24efc8a5186d05be61a8241186e3b640b78c35048230dc41e883b22d605b45dd8c21182e1c640a487ad045a1eac5d18c2f161a2bbc567876d16e2225417c92a117e2277c349868d18ca27945f08c3b04ee16fc76889b5112227fc4c88f7d151e22944dc89c913aa29b452f849f17164634767857d153d277e5dd8b71077a0be444a883d107645ac0b6881b0e322c345778acf0eda19c43368987025a14cc3e681bb114a015411f8b8b231a09dc80c83f91f662f844ef8a191bd21d6424b849f14da24946708ecf128d27965f88ba317762dc41de82f9182e2c345778acf0eda19e4349868d17c230ec60588a5171646341fc89e482df30d41208c3702de3b6646e90e4930f41948f7867082df1f7411f8c35048230dc5dd8c21182e1c640a487ab174630bc5b8889505f24a844c3816f0ce2045c80c88a517c22e2c76883f90e5b27748da416f9776090461b8c3516e24a846108149185e1eac4c38bf117460ef417c8c17112a1fac3da881b0e321db432986790d261a344528be118762e2c8c68ed10b7e1cb41fc8ee113ba27c453691b50742277c0538e2502dd261e5f88ba317762dc41de82f9182e22543ee823f0fd21fac41e883b22d605b440d8719161a2bbc567876d110e3b6483286710cda04dc28c8a47037622945c5918d07f240645f089df1f6628643ac8a6d19c236747678735128e261c4924fb3859e08542249073194227b276ccbf117462eec5b883bd05f2305c44a87e90fd61ed45868aef159e1db432986790d261a345f08c3b181622945c5918d07f2277c9568ed90e6a0b3c7f28d76887f32bc6c042419842305c38c81490f5a2e8c6178c370eda090461488c50fbe10fc61a929b11fa229475c88a311de49e45c5921b17c22fc41fb82ff0b7e28e494f89910cf22dc48568a5f145a326c1878d729b7317942b9c0a724c910fe61b814917461db46178241177630d494d91a11816305c61487df184220744628b0d15de2b3c2b986710cda045c28c8deb14fa2a0c53d89cf0db2278c546885510ae166445188a517e22e2c6d082ff099e0e8c21f8db88ae730dc329876d029230bc5d187ad045a090461a929b182e30a43ef8c21103a231438c86790d2631947d9921b17c209dc1f5830903e20da45c588a305fe2fc461d8c2b1da216fc24f8a7d151e26448548deb1926215452f85731f7a095464d8a25133207828d0cbbb1f830fe49074fb3982e2dc444a8c370eda2e8c1208bbb186a4a6c33c86931e7f22945c5918d07f2228c61d90ac848330dc61a926d0481277e06c809f1f81090661b82410cda14cc61a8671189e41940a487ad1472468462888cd0262291c4ef815903ce0ca24efcc370482313c61a867118a204b48b582a10fba2eec5d18149253622945c583f905fe19b428c8117252e2f8490d8c0b0f6a308460b8719185e2c345778acf0eda194c5b8918d077a228c5f88c3b1e7e16fc1de83f905fe486c38c89e51f66247c921809f03be277a7d9c5bf0e32125c2ee8319138a3ecc4df49e5a4363b8404f89e4a34337dc949916a9e7f3b44789c9dd0745277e2df83f905fe486c38c89df13ca1a1c342894324b6297c6508c551a1e15f4766894e93cb486c77092ad014e006c25ec4bd24b5277e2df83f905fe486c38c87e91db21a1c4a389431352279492181d71ed624941cf84cf090a277a4f2c5dd092e006c18c892513ca2714109884f14e241ca76cc3f905fe486c38c8ee1255a029c00d89431e2626a47b54241986a31943ff8ed904ee1a6433c8bbb186e4a5c5f0921b2536302c6108c170e322e8c0a48c2f161a2bbc567876d0ca6468479f8a230a76093c52388a5114601f45c5824117e230ec17f83f916e246342df83bd1dc2029c789801b23793c4e1de83f905fe486c25e8d770e6e28b43f48c551272250c6af8f13073d090661b929725361eac3d688a304814ab644488870e3246f66ce91bd138a26fc24b8fb394e231546878fb29da33b445f852ab901a07b43a752a998ca232c0fb874ea54f2d345a787211686) (q (ReplayFast.packedGroup 6 0x38a469791bb120a42f433c869919d223541dd90ad183d42f64828a38a15b19e434c8c6519d20b9c46a88731caa0eec14c8847058a0914797c34f215a2dd260fcb75183e42f48564b6fa3de2dba592cb2516c533667978cd91ca54af618c923d137d38a64f288011a2d2ede5da8bb3175a2edc5d488c51d092f367148bd496a32f343bc877516a12f365e6877716812c1681e81f5049a0924170822a889b2c14226503d83de40f295dc5670e913efe05283551f7d433632390cca5730e0c7c652b78c8a4aba95ac1f5070240f2959c64507062302958c1cd1b394abe1c588c0a53f4a7c1ac8b189deb08344e88933045d39fe7708449013e39fa704c3bd05f216fc30a81a1014a0d7c77a8d451dc20ff41fd89bf138e33846878a5913de38242288c4505a63ad273fc125059e39fa956c7490e96473c0f981e921d54a966ec92a4a553209462252a585a627a2950d1cf252f0b0471b87d89e0339cc37d4e858c2e16fc38c8f00935f24543228e848b0f0bfc1ac89ae8a1b0fcc286848b0b0e139a867c20114c24a5c1244cb986c232e218ec73506393c0678090cea53f0d441aa8b1ea52f073464e45d3807a0efc2e94b2d9796191c596529385fe3e5c6fe528d85320152867c5bf0e32263c63a849d0ee248ec8b287371036433a943d25117a549e60478159018131ee4478c7b0649497e50c8602a4a31c6424e92309fff15ac2b1887a9f670f8c7ff4c318ef22d2a0b7c16f186213ec6c28693117617bc33885ed02b208fc6289214964b2e545ea8be9175a3ecc5924cb18996168465850c196d62d845b48b6321822d7a60fcbb3175a2de45d58b3f17622c7c0ee85bf06a632da5d0cb511742307c60a8b6f177241ac95251ef96ba23cc5b34fb391e63bd227dc16f113213ea50dc69718ca13d414d88d489f705bc61884fb1436241c3468d6f11a6331c64cc15b0ce1286e618816f09f6218e8f3879723ca1e7c8d688af0af519ce954857b9dda279427a44fb82de30c450d857b120e1a346b788d310c60a746438e0707de204c0ad81610ce61c4c29c84fb017d321e6b7868d190e32ea2bdc16f113a15ea425c4751d46061c671457b9f66286c618816f0eda15ec3d487a5184a1ebe6198c1b1932212a2bdcfb3143630c40b787af0f4647bc60d8c25248a43848f2857aa3df47bc60f47af8f5e309264cc7191932242430291b116ea3f945d38bf517a63bcc17c9194a48b46c45d38b7516ae3bcc61682f91f1148c67b385e0a3df05bc3d787a318651ebe618816f0f5e24148f79231248947be0b78c310f5e241450d876d23de28e2905cb4116be1c745d451ef98363e6e33c8e930e322f94763cb7517a62d5c7798f9a993322544498b60943730c40b7876d1eca3ecc8f78c990f523b1c612852f8a5e286a64ccc99184947be0b791ef18613d96483868d1ade234c27a855f251914be484852f19e5286e60d884b9d261c645fa8bd31de62f945df8c0f171e481c24e84cb112616846e58cb11eca284c5088a1b0cf2298465089370e6e358c3ac8335109547be8dd8c32a3bf241c92f50b9a172461264cc16f186246ec3d78c991f6630cc8de91df23ca22742bd51df920e19046b7924b09e946f68dd8909222f0df488c4c9982de30c48dd8ec721ca438447889071866227c2bdcba7181e15ec60d889317c915ee3d7876d177e2d5c60d857b15970b5456a8af5171e48646fe8357077e0f044e889cf1ba249a44f891171bb115ee60d87dd0eda1c643f587e9171e37f426a835707f227344e889d3139e0eec1e08a6114e229644f888d9159644b464c8d8b00e219e4491917f0af605ca8ddc90522be3194886510ba216235a8cacf011a0141ae6618ab082ff0fec0bf4b3580d6097c023906a884f109c59a517b8ad62062856cbe517ea28d459b4fe5903a30b27d9c89f02dd3cfe3448f1d8c6e17b264fcc9f0eb103b607680929db312745e94ec7913a05ba6cfcb51171245ec5dc89cd1bf930c61d6816e956f02ec1c1863f156d2a7e6ca8a6c90872d145d68b6306ba0be402e47b1937226d23d5c9110f461e94022838903621914089871520ae06449054033838a00ca0b7cc3702de1eac61a929b0f5b49cc6178c0b11e649b45dd409d85fe1c642df898f11223df4538849f092e1d643ad8e2509a20854640809d18891eae0b788f1186e30d443087ab0f624a6c8ef87ac8f6305bc4788c3510c230dc45187b10f32210a3d8cc3702de23c461a88610f561ec40628eed100227dc63282990e9d21863498a388f5730d461b876d0ca61eac3d387a12536228c60e921b24f22b3c5778b0d174630846148be117e2305c6178c0b118a16fc3ef88a517160bfc4c789ff21523df45388a7f14761344267849f18be37ac10a8c811f7a181c51286bd12591eae61a816f11e230dc430929b23be1eaa4f2c80b24a1218661a8c3711461e6c421cc1d24362e8c6108bf1182e218469792868b3b0d4c5b8416f82de30d216bc0d306b60d02120c6210b42308440e8721161a2bbc5678bf11b3e132c2df8a730db237546558a59151e1af435d84f710b23cb490289e9059e3c7437d416f986e0524120929b181630bc0b782d70f422f3c2d0822d23b22eec6108c29103a2e8c46280c5161a2bbc567876d23424a845f891971b3e132c5368a730db2276c6558a59151e13dc42a88591e5a) (ReplayFast.packedGroup 6 0x2dc45dd8c37185e16fc44b82f9077a23cc4dd8dcb1c12149c44287190e461c9460b87f70e961d240e6848f062e26fc4e38ce11272343c49a89ef0bce3b5404f892712fe04940bf91cc9c13225c05386871dc1372e5228b709b3f066c374925e966b1af450ec19b0de92616412821184221d6a293c7b5077a0be45f0889717e2194c15687f70e961d240e6848f09660c5c4e389351c0a19e494e42ad985e23cc1de82f917c2225c5f885bf18422c345778acf187a305c25e809f063227144df89c719c231d45388d0f126a27bc2be85e71daa149c64d87eb055a3b8a293c1df0e6a49a477144bd91e60ef444b85bf097a27144df89c719c231d45388d0f126a27bc92d857d1d063b543f58943129e0ab641282ad0eb512f61de82f9112e16fc18c8ddf03be075c93285270fd21a1425e452791e60ef44a18923143a2474267898513e23b542938a730eba1d64156898390463112293c9b91306180c35d8526930b133c51e86d9130a15f429349bb820e30dc5b889bb148b22948c649bb820e2f845f885bf16e20be461488c5112e3084390923d137e297c7688a7d185e2eec1de83191d9e377c04f81cd105a26ec3ee8cc71bd61a6428c866c937705bc3a5482d912e30bc6108b0d15de30f460b87df24b51ebe083850d054f0a9c9398c36854f041c1538ba28b0b20a410a918a854f14340838585054e302a36fc48f1aed0a9e0838bbb020e30ec61b810716e2225c6108c290e42231417c8bf10b7e26cc4ee89ff139a48f44df8a2d077a2c345778acf02de23e4452918d1716354415383f91d9a40746af90a501b20e8410a82130d761b7c1288494854f3084614872116e2225c17c88c517e216fc4ff8a3b247a26fc4f683bd161a2bbc56788490632377c6a8809f0f5e464c33c82a7182e200446942a78d0a0be41de88970632027c6a88ddf0b7e2ac40ef81d71d6a250c4dd891d054e133c37086028f5f07345868aef091e006c60b88010ea116160838be08a1b30d4083c3ad23be227408342dba4fa13d20e5c7f70e924a843a541079132072c08383ad02de2fd45f28c2515aa2bd45898c0f22fe30cc16d85d31836224c38c876f0a1a19a45e986870d0a132c851849d1b961aec35e8a13142229846508c9d0e6e358c7d6923a8a1b05bc1d681cb05b6174c8728107113213a42c283830a1a319446788cb064a0c8c056828d03d629122e9c7f71f561d2a2c2c899166e0eb40e5810718663bcc8bf8c0f17ca2fd487091e51836227c0a6c893177e06845898ad5174e481c5c7858706b2034c4e689d3139e32bc4ba89f11d0603e40a6844b2222174a16dc899075a072c870810723ca05bc8d6882d03ca0b6c3fb92ac85b722640838c3302de0eb40e590e123ca46b441681e517a630943ba889f0f5d07960f287f70e921d2c25981f318ca4a720f2c38b0c8e227c0208e2f21c2143434b869918ca233c46582db03ca161459a851707e61f620e5c89d113e072a62dcbf5184a2bd45898c2d177e303c6198bd3103a1c843ba84cb1f4a168445a8c9f0db21aec35e8a8f03fe0b54167803a8397226462d83ad0396241c484810702de38246cf450d8c8e19b4858850c9c1330cc70492b91c973094915877716ad38265d38b8f05fe309461687211de62f945fa91b11836142c449876f0fbe3df429790a9091e191c0208c709b3f0eb40e58907121223c408388990ca62d6c8d88bf517ca30945d38ad515ea2c4c6168bbf181e45fc7798c33240e2e3c5ba872106a2225c1de90a5247a224435d86bd145a27b44f1814d1a9e0e8c3708e7e98b7227444f8899174e22641d681cb120e242447891b1020e481c62d4c9983ea460a643c8cd1c9613d262dd17517ea2f946128ad515ea2cdc6168bbf181e3bcc6198b8f03421c8417f85df8b0e0d644e689d3139e27fc4ba89b914b227c47fa8d7f0896113c2ef80a30d7a0efc1678f00983f46c4592cc1b17ea2f945d38b37177e3bcc5c7889305fe3e5c2c348e58abe204a425c1f70e9520b65f28ba716ea225c130cbf515aa2bd45898b3716ea2efc6078e09186508a60f9874a83970eb4114889f039508a63468f651ade234c14e8c8719320fba0e5c3ad14720eb40b786970d32072c6638d1683970eb434b8107113205bc0e582290706286c13088c0845319e48d89217105a227411491aa905b47948d6838b1c5e230444e86130cd330cc5f28c1b17ea30946078ef319622f4a0e5c3ad0d2e041c44c81cb143613d48c191bd113a2f946128ba71836224c60e91b11b3e142e60d876f2455072e33c8899020e0eb40b781cb0452227490b91b1235508a66329071052e0a6c34b8cbb070e494c42582448397485c60e88992362041c44e8c3316b645d45f29207164a16fc4c88a2d0bca2cdc0528b74820f22641d6816f120a42b4714889f02031fc448288d520da31941478c5b0d1a4b1444e82951caa139c439882d053223942858e2f0c8e08a446085130202041c3ec81cb0cd2024c00f450b920a41b43f888d518ca46ec5ad868d258a227414a8299077619e46978c1f10f63cbc460850b049942b61d68905215a1a346b788d3193233a2856c89f075a46ec482889902de42b485e92c3258b1a5c34c8c6519d2235414a91eea587191c960c8c1257f008c5ba50ad913a42b28f7c87b1caa16d2856c3ad23762d6c44c890502de)))) (q (q (ReplayFast.packedGroup 6 0x225c5778b0d159e1acc4528b8b231a0fe485288c524e630a2079c12501e63ab40805181870e1ea446050df8c821e740114ead8d8a3e6c346890711a6309438c87211beb306c3fb8c2c9abb04c40b54101824a03cc3628101184911863d292ae8203049407986c5174e049407986c50d861acc17c91810d1a241c46988d7053a04048f390e11a5e32ec6fa91b111ca15a42b28be523261b0c32087171d5a118446087a90e0619d427380111ab90406483868d11a6235c14e83bb05f20c2470383ef02c205948c58be5235202fc38b864517ea2f4c86f8100a353241c32091ab1de646a28d5c7dd23622efc3fb8c1b0e3a2d5c3d48022a3532f9444b82f9132222444df89d5235246aa1c6c8c1113e0e328d5cbbf16ae227c6fe8b8ea3530be48668100a317241c34688d70612234c14e83ef02c20be469687f11bea46c45f2918b23272fd42df89b5137239a45e9518b8c823a2a8c0c12501e63e6e3628c389dff19042d9877f1ddf010c829402380462302080cbbf1a8a2cda079c12502023a140798eef075909866978c3881e722645d38899061221fc77f91e501e62f943908719187209840c48c1b0f3e072c6164261861247941304eff91321c6461c8d2d18353bbe8f390e1183904060808e8591323092080c125020222645fa8899174e38a42df889711323a14359830905f23bbc61c91e721c246c44ff8a3b1cd230cc60d8bd303124912777c2f90b7e225c8ba8c3921c246c44ff8a3b113e330a767c3890c8e3f22742cd2f075934ce6c08b3699872cdc6bf8b8e820304041654c5b9562330c6fe41018202316c44c91e498b704940808e29112e1acc1848899187203cc699818917ea34cc0788c0f22fe30cc5e98c5b2146306c43181ca8313191c02087a91cea1b5c0c981891c5534ce44b830904c1307e51d8ed6976f35d477f8f70946b1dbc40e87df10aa2a84545410182020b2e44c8ba68203049435983091c520b2c478889918722fd451a8bb7177e3a4c2df8d2d112e0be460f87a5113e04048d88de509962f4a60fc30918363b3c6918f9a976f1e8c9614a3597ea30e45df85bf11e2225c17c83bd166e0d7c6a28a35137e19e491e906d18590b2e0928e29112e0be4359830911322bdc07987a5183e30e44828d2d113e38bc7778101239243145db91b113da234c46b83bd19d2056c33a8589108e34cc43c82cb08920d445bf8b7b1d0a2e1260fc897061230e469680f3113e1e940808c1e90872f0c1de88429d9f348c44b830911a641b476787dd14be482c24e8b6ca1bf26fc6878e689d9f0c24469906d0fba1c749534e2991322f92696c9050f2e38a2677cf0321e117262b285b68a1b39cc37c42a78b92133c6f2427394fe263a092c1250a1a041c7b08c3682a30ff48da4125820e2f8444b8ba3184213ec18481510e321c8460b8c29024a30d469691d90fee05fc86f88f101e61d2425981f318ca09ca092c107184205443908c290e322e8c27d8309024a437a0a8c10718762f845d182a702a132762d78cee897b225c05386870bc90a9e6058bf10b7e225c6108b0d159e30d47678a5f145a0a9c4248c9d14da30dc8ec8c3d182e12f473fc8971d0626ec4918eb51c13029c2f24c9d85f227fc4628e7e897b16fc5778b0d147638242be84bd188926ee3f581df193512f64128c370eb6229410a8b8a854f30d46978c2e82a3041c6108bf117460c240928bcf0996194c5dd8c3b18162f842df889715de2c3456784fb186a0a9c61789bb0eea1ed486f849d216a32c45098a61195e32742f3809f02a20c3c25e50df986a072c60b42a7820e0a9a2e1c8970b850276449809c82a7225c0a9401791e6005a7dfd1b1240139263928e489af318546bc4edb912e3b6a658c5bf1961396609b8e5893d30bdc7df406f80de27a2468c8d11bfd391e3cc90de87c70f8c723516d8ee248ea8b2c77723513e4644b8f90a2a30dfc8a845c585fa171269bd15b1a6d34ee485915f1c164432544c90f151234ec65d5163867e036c06c916c95471dcc55145c386be170a769c0711da5054e66881529b3f01bc6cf4017802e4a92750c8c31d412a968008aa4a257226c8c050f58c2e4592878c89524b5175644a85d49d0b224c7424e4f9c9e01526bcc5bf1af142ae39090aa9db70d7c76d4481805a120263dc88318f532c63108cb0a1a322549214e599cb247fa03bc61700ed35c63108d70a18b1a349624fbf912e3efa381c7050e0540663499018a1871dbc93447ab8f5626ba7f3c40b1fcd27a600b89e891a3234489550bf9226431285ec05321e1407e343901e9a8b225c6a250ad9126430a212c8f90849413e20592269d07224c7414e2780a6389a819c5eb242932e63128cb8a02b1c848b1449b8ef6126a7f7c6231fdd404633d90be9fa7245c8684d5f85ee357a2e2c5c51fa53a7e69b8e9e9f7b18e492746958d2a49aa734c6171cd133d641e8cf4960f0b94583476390121d8a7d6c61b21e9117622e90109ecb10c494f4f618d8a4a6a2bbc6930bd9151e2a385769e5f0d9c68a411980d20462771c5471f79060e0c190329dc3122480a4a87853a2a1a767d23d1cff30a49368c36930b248c4a18c45130a2472704ca3b0d7a3b5c61b8dcb81b6483a3d7c385209d149e7b084a282ff1fdc3a541258f5e14340838c3b02de194c5678aef161a30845f08c0b17e2) (ReplayFast.packedGroup 6 0x344a48fc81d0b423e943ba8da891db068430a8b351ce6028c84b8d729023034c30a85bf14c625cc51e86d90e6e3fd47ef8ffb20e6125c04c92828fb706840528e150dea25c47f780fb02fa44fa2e1ca3112e6270c2e146e1859e215a302c02d005200ac67c45dfa4aa234a291c85710aa0b4c16785990a8e1af480f8dd51296013426789b1144a148c3e28257038200043ad8d0721e1151e2cc881d0ede1c6430a85bf188a39cc4d58a01014e407c25e891f0a8e28b43e28ca10382317a2e9c41f0ba5142e285813b1f95174e09c922100ca1b4c94482398a7608e2285c83d04d633d429d87da89f703141d68905089b23b4816438f86a2273c51e8ecd203a0cfc1c7860285b715cc18b42b78c821e744604107820e404c7cd427d8c8a415a0a6c10104fa0534483857a84fb041c3628c250202041c36286b3029a46ec346890721c646c460e8907183630cc3b788b5113e142c7178b24829b3e6c0834101820e1b145ba40c5829a30dc062814d187604045b8827d17e10ab63d08f8c84fb2e8c156827d17160d9c61a88fd20f20f9450d832284fb308460b871924362f842df8c0b15de2c3456782ff186a23f469790790c0a34a46178c3d18ca30a43ee8277118a207404e89ff0d7a036c60f40c5829a031461b41d583ea40f415940c5829a04045b88c2103aa1c643908c17185230d43fb8fab0ba603143a741d5829a2eec61d810116e22f8461a910b03aa22946058c2f11e62fc42df8ba318422bbc5868b8b04fa1db40b780c50d6637c4150881116a61e845e78e010ce6090461487f7217109f65d18b8b07f20bfc4798bf10b7e2bbc56785d31852231413e8b53056e2ccc0d085de84fb30843bb827c856f23cc610822d03ea0dfc81e82b300822f3c3ba82408567093412482b7045507560a6810116e22f845d18c3b186a442c6058bf1182e30f40ea88c51852263415986b30d761af44528bbb185e23cc2df8ba318422bbc5868acf17160b6c5a9928109aa27344e883c1077e32bc5388e831b16248c95442db97762e8c5c583f9185e23cc2df8c2115de2c3456782db069e0dfc59981a10b0e034c1cd89cd13a2274c4e78099014632bc53889b913e23a0c304844f099e0b4c4c242db97162eec5d1915f012a0e6c59980b718a20b6c63288cf23d50e6e0d083590b0e355c7fa42b3914a05345f08c1717e204045b88ba3187630d48858c2f181630848518bcf03aa2314614898d187a486c5dd85bf1716384c59982b316a60e6c36886d31be2238c22684fb015a02dc6288f4d12c6291a27dc37f249a0fb427a8efd0a6638b40488674889b199463288cb23ed0e6e5d18be10b7e2eec7098b3306fe308427d844c85672e2c1fc88f318422bbc58682d525021354408820d13a20e6c41282b2889b2e8c2df8bbb1c262ccc61790a3179e2bbc5868acf22be010404a80b718a2113433c82db85b62362226c8f30b7e17945168caf1942343c5298ed70c0615f47fc8b350de2036426184cf0b2a167c4c285110fd6123c48f41d5829a04045b88be1187630d48858c3d2436305c6178bbb18162fc40ea86b309f6229435e86b311e616fc5d18c2115de2c345678b8b05fe0fe44da8891131e24d44ea893714fe4a042c38b5316660dfc8c58c2922be025405b85e50bce314433c86e1093a23645e783bb06420104226515fa1ca0c94467915ea31720743ef8c9304a202720eac14d02022dc45f08ba3187630d48858c3d2436305c6178bbb181630845778b0d159e2fc40ea920ea2bf0b6c19241d591e616fc17f89b5131e0a9c6f289351372296463a8a7109a23a0c76b8ff901b60364640898520e61fac4128c9b03aa2862885c8f922be319488589f6829b0534080918a95cb2e3c5ab8b37198608341ad80d315c9462e431889920a330e4809d1e721c246f26e5c6471655218e44c8b748a5f46ec61c414d9d0a0b2c44f889917ea2264607814d0202372c44c8b75075a14bc43185d31597392c619452f829a04040838dcb11322dd41d68b1123ca2bdc60d8c33177e2d5c2858acb0fba14ba565c76f159514be22d9050829b04046e5889916ea0eb4297814d181d14be1c0810715ee218c0fa903d045609148098322829b04040838e291b9622645ba83ad23ca30cc0a6852f0eea2f4a0a6c6150b7e13a40c48b37029a306a756cb2b170a384e6bf8d890b0d20463bb82d51bfa0d5c4e889d3139e24cc53889b913e215f45528d531021372e44c8c3923762dd2522c2ff0f6235fa092c76f1c2629ac6c5410181e6049408086c5186d0ab68ec8c34820303cc61081010e4230a438c8c17024a30dc6f88a45186904060798c3b18162e8c5f08125020230dc17c8bf10d6637c461a91d911fa34bc15688c50c0a30a2156cc3d185e305c15085bf112e30845778b0d159e26d44c88de5126a26e452f84d11dae39fc6e58c44820303cc5d18125186e37c461a8101055a23146148a458fee47c463291fc855b03cc6058be117e22e8c0928c21186e1acc4528bbb05f2225c5778b0d159e2e2c8c683f9214904060798be118162fc45d18bbb024a30843298c37186a040461786b311e6407c6f882a11876305c61e8ead118a29141564ead97460ef417c8bf10b7e225c6108aef161a2b3c1848ed1136a26446f289dd126a26e452f84d11dae39fc62283fd02ea4732080cbbb05f2)) (q (ReplayFast.packedGroup 6 0x39a476686bb0bd22c4c57a8ad518662b440ff434396262b54265861512c61d7c1a18e69090e386a1a1c615147e30e46968c330b423462036c43f02a618540248a8f00da22641a18a2d146e328462a8d0f1392258c7758bd305ee0d447668d5118722c4c56a85bf1d8a03141ca86531a5a07946198c2d0e42317c2be8c81042a31f44a485c5024f25fc093434382a610fc0248a8f00da225c44c8eeb01230cb43cf86150b7e2f4c3238c391a5a02420dec8f11c5e2f4a07dcad110b101b611686150b7e226459b80a506be06840368a2d146e328468789771392258c7628abb1fde03ec066803d1276247439282fb0eb606f46c6406d966e06841af80a5045a1854395806d147e290c538897712c60d0a036c615112e3344116872b166e02941af81a11b023e4434285e923ca1774539897501f601b401e8941127a11e475a86dd240a30ca2eec1a106be029411686150e56258c4a084a301f628244b8899919c2177477545e99a5a30e22eec35f05ee38946a28d8d078e078a024c153018a0124039cbbf06162ef2024c89916ea2264607860500921ddc44c807316ad0d0e6c08f9101f61a144a04073887e18140248775109222640a9807306863baa23ec38b0082191c7158f730a2a429c25980670b6d0d0e30a876d112e28c42df832d17a6191c048c189091e38142f38679012a02420c4c0411ee6145c2c08d3d0b6d01ce21f860500921dd43bb88991dd616fc51e86151d8a2c4c1a18b368093226460786d912c610fc44b8605109222648f28a3d142a28c40a980c5072a194c30a8cd1031201242658e6920d201cc3af86bb0bd101263958a1b0b7e28f430a8ec51462225c66884bd0db2258c4d085dd1d020124464835d05aa081c342847d03b231742f34963899e39320ecc93b1286009c0ec823488fb1b644e1872b08fa128c4b18a0905fa3ebc02648c9913e2bfa024c6d91d02081c16a835d0b7e28f430a8ec51462225c66889a10e561784781847d12c6279448e89270092066c49d896d004e03741198ffb1d4d17762df8a3d0c2a3b14518889719a212f44e7872b05ee3b3459a86850bba179c04f8b571626232259ac5bf147a18547628a31112e334436c85e11e0611f44b1804911922d5a50dc5bf147a18547628a31112e334436c8973014a0d7c0d08d811fde3e4407d8685019a11f450d8d2716ad286e4a08207000d062621f8a31112e185466888990db228f450a8189099639a4680906900e61d7c35d87230bd332047754189913e054c21f8605109222640628a1b23ca0e545c785bf147a18547628a31112e334425e89cf0e56194c17b8ecd166a19e434285dd0bce02545e98091871601040c486470ce2024408845dd8db238942df847d0bba128c0038a0301b225542f48126966b1b6471285bf147a18547628a31112e334439585e11e0635cc23e89e5012a065c8668bd2943718544b98b37014a0d7c0d08ff51dd5250601e894109450d0e0d08615147a273c4b985bf1eca034c7ef86091ff603e435e8755007a0d0c49d83ff129d284e1858b7293e7132c66b49e5923a280c00385270b3e36c454a49b7a27a03e24b1c72b000e081c7128e8088fb133c23e875891931b6410389cf041a3b343af901d07fe2862302c89902a6148e61c84fb9a5a30ca21fc0c502a62f941858be2863f215c4f98450861723dc157ceed0553279487f415391322dd444c8c1b11322efc44c8bf51132309444c8c0f143638a427d889923ca0eb490b80c5063e0abc27487190b7e1dbc30a8605072a194c56a8b1316ae0d7416a815313e2295454785230f6a0aa435d86bd087e209462288c906161fa43f5884d1d6a1d5e85b892286170b541ae86150ede1c642df8d131bb2297c53386dd0dd2264449a8451061635ca21fc2d506ba1dbc4b188590fba1ba4228844f07760fdc46c8e2324ce3192154c35d05aa054c52a81dd0e3216fc3b786150c0a407c1548825104610fc6898e8913762134491919f0df110fe52f8a691a1e269c3018757045d0aa680f835d05aa054c54781dd0e3216fc3b786150c0a258c76088591baa1fac2cc84cf1246250c49e89b7087e267c51d8a6d055208d476b8c4501a2009a21fc9ff1ef235220a9c1dd0e3216fc3b786150c0a298c51889a113863a240a98e7f046a029483a431f9c52286c44c831f055f1c642df876f0c2a181456a8b1317a6428c21f86bb0d7a284c5088a61195e328473f8d63055e45b2592c89f16f510fe26590b4863f38a450d84fb113247941d69217018a0e5432984e9063e27c452a8a8f0a46079411687190b7e1dbc30a860515aa2c4c59b80a506be068459286bb0d7a10fc4128c45129e24ec01e80fb12e21f6e5308caf1cfd10fe35d81a106be1c642df876f0c2a181476087db0fd610fc34383c91fc510fe35e86bb03420d7c05286151286248c4a7893d059e00f442c80fb0dba10fc4b847db86be1dbc42a88570dba0b3c3ed4b25966e170c0698eea8b8718547f78f691dad148e3b78a8f1fca3b747608a7d0e3216fc30a860515aa30b43ef8522863f13a411687190b7e1dbc30a8605242e298c18f8b2503ca2c4c2e18b36964b1b6438c85bf0ede18543028fe50eb2130c3b78a63063e1ea4274822d0e322c4c61685c30fbe2cdc6c380410c8e417a50dc4fb1357226461941e58f5206240f249639f16) (q (ReplayFast.packedGroup 6 0x30e2179c5a709ae0bcc42f48d18e3229946c348c98c82241c34688d707be43fc436c5ad1f090aa602482a9187121465d68b79163e16fc7ef45019bf61404254806284731b1c11c42a98d1a0aa2324d08f0e990406024810101e5099e69182671791177e5f58bc918222e148fc8b4a8203040402490311871099e6188c1084bb40e4338414d97ca2fd45c78b751aea2cda083cc7704ce09743248060820301242ef80f381e60534083810085bb0b7491b427d871206c413e481582be11d22efc5df0d6620540248c39108b241c22d4815984a2f4c3b0cc330eea22d23afc9bf1b390aa648382a911ad1c2601f824c821f0e240d88645021d1bb6616922316e9177e02485df187119be3a6829b0e9108e611c81390b72488402f423980ca019c11c45df920e1a346b785df212a0f7c87f8565190a1c4c386866f0c8a06ca374c56b10291b76115824a837b24240de421f843e092a347cb9917622e0c6fe8b488cd304cc302d241076d18062b182bb90f621c415d82ec8bd31a6467445dd920a30e22e1c3bb21a1163e0fe82b28afb145428985610b6d155e5d98b851bfa2d2a297c79f07020752149cec90525012644e80488a531f7446690c88a470d441ab8b388a0f23642b690fe84531a646328cc7045113ee15d824a898315a4260445ba4ba177a024c0c5009201e427d845b17e513ee03c8bf4890b3d9c6a642619cda420a03cc8990092098444c804920a2226403c445b881e23fc0dec8d1212901e661c8c0f17ca01240628909212a41c4632829700f219e40de85bf0c2a2dd460d8b8f0cd20bdc22d834f070e0e245ab9087166d116e484909520e2319414b807907aa0a44515829b08da11d4206840b01de403c8a186471c5e23048cc912b0a0e14021a1c5390ce906f644c91e9009322645fa8899009214bc44c81bc85830c0c49241bd98720d0c8f281bd05823074062804907b6443c44f8c1b08b6279c3ee8c25177e30cc5c78b571fca049222dc00f0d3231940f5870e868730e4062804907b60b041a1813b145609a4721828d090e23521a1c0c500920f6c16081bd0686227c5f2845b02661c3c0fd829b13ce235433c8c1b1126303c30a88b3156602546b98c33145a30946168b8f16ae32848b2445b84d20edc029804f21061c221a1c0c507b6460c0f88c65068609a44f385690abe04e4336845b15e50b0644c82c088fb16fc68842c1809214bc44c82c0874f0f6c23e92571c8a018402f90668583031402481bd058230e4136800f07b6411c88783b702663144387842b248d0b060628049113e12141d384fb06460ca41c19279076e0ecc132826b085a0b04033805f21ba2114058851ba2d2015227dc3d907ae14cc1608a4b027613ec33b8aaf24250e9e06283a703f6420c14d829908560ec21d3c0c5070207c41608a4b027613ec90e83a7155e1b5c909827f0a660f6227dc81922f6323a1d3c13b224616e433b83a70a6648a419242c18a760b0440c917b0ad24194794845b9c6a1b5a160c53b1b4e163c160845b215d12161ed90e5090a121e4598322890b12140fd829b08563912242c1f108fb31944f387fd1c9d06f644c81bc8673207419c443f80a2013c40a434387b20154099826886731ddc8b28a6b1af906f602480c5037a30e2185c7f90a660b049098da708b614a433b813b208107fe3cf92b483cb1e7471941d98ff243620dec57b07b60c2c0d1889f037a232c34b869918ca21b4387903f027628ac45e8cd304ba1a3c3a841bd87b6279c663880b101a04cc86c8cd31c86099c63c842c83471fdc43681538e9e08fc3a54049818a054c02481a306162fca0d1c04917e902463ba8fda8093054c0628049184a0c2c611404991320122039ca171b26254a024c0c502a6012461c8d2d061630cc1858d2d10361cac40e8fe51bea02443e987d5239e09941368c668093054c062804900e502463fb830b0f3a05fc3a484b3134643fc7aa404982a601240628c0f06163032036cf8f04e1012644c8b7502a6068c0368049151e024461c84e9034634b427d8b510b42216416a8b56834730e469691e4812330e40368049087e054c06284fb1dd62d5c3bb8b5705aa2bd456a8bd306a20bdc19688970c2a2a3c52a89f10b7e35f442c8091166e2b940d086dd0312155c4764091951e0b5442c8d7d0fba27c41a88d530f3a03c43a4848f096643fc46c8c65012209dc374818908a20f247394091951e0b5442c859f1afa3b741068351112e185480f80911c0a28b45198ca118aa24cc4b18e2520ee3a340ec40918fba29544f886790dda23641dd885080db01b40a980c5142602420c4c3ff059e113a048cb7500db054c036809111321dd42914091913201b421f8091166e3bac0d0835f014a18542df80d31fea170c4b78c551a1e0d0c30440919872054c02481bd1dd60d4421f82f7112e024451b89c91aa2068c2df8615145a343c7628c551d9a3284519806d0f3e27c469681ff0d762f4c589864703ca30b40c48721091e0d0c3b08609042a0ce46408c451faa121428d892286871d54300907683ff1e7c30186070986031c23e8bd280db054c21f8049151e01b444c81fe81f7168407d41ff89d21e7c0628487113e07fc5c78a2d19420d0a243c8f118724794862902c83ff16fc30a84bd099613a444b879f113e2e3c1a18a7314ea32ac4dc89d500ee) (ReplayFast.packedGroup 6 0xec6208b331852305c61787df18161a4c52583db13ce3d4c7e288a50cda2eec472829117e23c6404a8b8b0a320d643e383b112e225bc1fb88a114f631546398c21111237aa29fc41d22b114d60838fd682df1b3401d889902de12d48c7853482df1b3444c816f186914d63388c77026614d20b7c899182e2dc444a8c29185e1f7c38d8b0d159e00ec3498671149640643368c7702de04cc247853f075643fc2b788a3114a0ec45f888a1171646341fb8c3d18420bdc39b881d14be37a462a84cf22c51f1e0d083591fe91b3644c86cd142a30d23e2c7c50f8d1eb68c2855310251b3644c8c350076237c05745cb8aea3b8a057c69324c6234c46b80af053a204a2a9d18509ea43ba231c5530a9a1bc218ec4db091906de4508c1c82df01442588534826f118c2339056815f12c42af90190ce900ee44c803b015e49cc61a40af826e02bc17341378076226409b87ad186904de44c81b7114202bc0b7803b0b960c748c790650cda19c4299812d026e015474b81ed148d0c7644c918f114222646108c170e32172c5e78c2f181616843ba81b7174602bc01d90650cda228c6e48bf1232e12b42658b7105f22254366881b0f9a314c8b68a6d14e630d46708cab1f8a2364279809507760c72366c03b015e419444c8671026e291c3368533025a015413188a100ce228c2568065036e1b340c68df711de254451182970536246c23581cf070a0d122e5c8a1113206dc057816f0076172c61a41b7815e00ec44c91db0a1606dc3ae85d38ba645aa4f5c4d11b89073e0e786708ebb1a4c3ff92248c17154c27945cb8d2628848328dc9096e4a740bf40af913200ec05784e518690a9e39182a689cb23f467f40af8d8a00ec44c80af11e230d4349906d23a902be44c928f11321b3c362919711421b4427286b300762b3c5778b0d179e37c46058c2117e22eec61782a10a1620f426587750b4205c4279848f015e30d20b8c5a10eea132c5088a171942343c5508a571a8e3d5c30588230df2222c2e5817103421d746408de0815f1a4c7e28577155a3d1c3288533015e02e40308c5123d926be0b28a4e80772264509803b11e2218461a403b942600ec173c9af22ed00ee44c803b186901be5b891cd1e46399a01dca1311422264349886111f219c45258bbb11462f3c6108c2f0eea30a440e8c0b0b421a4c3908b0d15de465c5f889eb09963e943f187e1193e29cc36c8cab14b22a3c27980911fba123c167806f095a3f1437c85971e4a1af4078803a849b0b9c0f8824c953f011408541ed83da1d2a527ccc700aa236414c874a87570eac64888d8949723f44304a139346284a515c37f1f19284e44c8c351426285646f915a942722648c78a13113230d450a88df11a6235c9318a1b9c223d6a50ac8fd1d71284e44c918f1132228436786c511be30d484a91d5185230bc60b87df13d527ce71d88d693d72f3c5f88c29181630bc48f8c208f8b22143e249e5979e30bc3bd8c1693871d0411f49af91f621824d1c899251d0f5e05a83d6933304e48b5496d834e375a4acc3c7125525260cf844a87af239c1eb828d076d057e0af905692833ac42be42bf86ba2c5a0dbc6d110760afa0afc1b702be058c2f748ff8e320bdc4a681dd153d13ee624869124b10f2e1e58a4f09aa27aa149c2931e1213ea43ac0af0be121466d686f88ed32a1c14d8cfc8873192444784388e0b2ed458f8bad17522cfc3248b788e0748445ce46c798c215da361c69324c6235c63080210be51a2e32484cb1116383a334c61d0eee27ca324c4cb041a0d6c0698fbb129916e64288baa8a57158c2db4459990a4172215d083076d109e6198c1b0ef62f4a036c06d0771102e44d80f286172fd45ba8b8f1ca62cda179cbe51a662fd215bc13b056e31da16ec76910e90ade93f8d6c8553242484a428b96d20bdc5c2423997ca07265e98b7516ae2cdc65c8c1a81e72264079410f8f520e2c822410189963f0a079c89d00d70124079804902021904154806b1f923b3c3d185b306fa3bfc36190bf08b21922035c049055224540808641230201ac4ac83cf06fa413c89b82b708ea0c9484181b124f20eda035c0490552245472f81010c824604035840d0816043c84f86c30b4e1c3438a8679097206c40e487dd085646920e4c30b16e5043e205840d122a19048f382b72386102c20684590b4e427a035c049055224540808641230206f4145810f101e01ac36186c7213e072411c823f116e3f9c1e9868b0ada1c5c2958702847324543209181135e3bba0e4c5ad0e0a0f4c16e866900a901ae1548049122a040432081bd0516043c40786ad0b72492c1e9825d076204e4099806b00aa07247f48a4b05e6427a087c2a9009206f45b98be3113e2e3411c84270d661b0c84f826b19ee03bc1d883b9077638c4087917d17e5109e02481010552190448a924b225d0c2e6118c1916aa48e4213428b80920aa448a81010c8246043ce89af00860c2c32486c30d8e414c2d6870507a611c41d882b505162bc2324c641122a1e748c0924b07a6097432483b1026612a40fc805507a23d2a185c30b225d0aa602482a91872241c34688ed87b6235a464c7210f85217e3bb8d7c8a6f241c61c42a98092040442f8c39113e0aa40248101120e1a3446b88d31c5e0eec3ee8c25177e306c5c78b7516ae148c29b485f9192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c5a9408b995e15bc610881d17762fc40048be118162c345778acf1876022c51f8a431ba229c44ea83911b4216147128ecd143210dc622408b97e200245f085bf195e30ec60584bd0ade3084062839517762bbc0578653020e022c0938b5304820f2e1148bce824f08348b28c7f0b7e12f444b881d18be407436c8a8f0541022e17b889714c221242df8c21161a2b3c60b882d1376356406c809f1256049c0454139827245aa1c8c2d30fc6215a17acf27089e0b4c76942e799a604cc66389e70cf21b7c33942c992c631f462f42a19dba33442df810707fe311412e87e109d5097676e8cd110ae21542a78ad084531e841148c770ce214040998cc6827304e420f825d0d2e19c2149c21520e500b601680291fd62ba2131c94f123a03647fd4257985e091e03a8b52820722640818dee83ab29c439f414980820752083c6bd1f71040e61a80090bee228406280af1142041c0818bbb07aa0a4a083c835029223e41738256820717dc4508009018a10c413188a1001217dc61d82a1015e194c2858c0b18520b245b88103055e23740834103984230bc40e8b0d15de2b3c1ca85bf187a305c3ef81030d7a1aec62287db151a3b0442a885705a62b442a384bd126a2a02081cc3d18421c84617881d072a16fc6ea8103048d0b261ed8292820732bc61e84bd02050ade79680fa820f0abc20e850b00d20adc14988cf07be23341ee8107154e10cc3a78061038a0b240f482f485cf0ae443985e914710a4e29a853f18c9095e41a88f911dd01c60388ad112460efc22440af913237c400486cf015e142c0b7423f8fee05fc4e1874e815f002412b823f0d9e002445080c5186a23f420b83d5015e235a11fc899047d098e0048be0847f1b3c4508009018a08fc61a841d015e418a12fc84316c5095e45080f2847f2264450825700121b3c062841d186a0f6c057823e84af00243678c3b114230a46058b711776031412f8c3d0d9e002412b80c484bf0e546178c21103a1c840048be10d661b3c5f8901f0b7e0a843298dd5048e040c12bcc3511be0aba123c81d0b7e1c846ea84cf09a22c345678a3b14da3b5c62f8c81241d040e6178c170fbe308440e8897161a2b3c5308a7b105a36f46ac8001009a252c51289b104ae040a0b7c8a1018904f646b8a1b11a5040e3e285cb1a7102be6328667190501ee6028bd9178e39a45f4406f88e2040c236403b8082405a00fc041048d005657e807b15f500264d1816f00de22640048c3509ca4752004c06f0076226413184b1002a002400f8c35001e1a4c4c380ae803f226401d82630012005425884a700de30d401d88990d26292c8c284f522e6314480380bd114a0ca419281e70725002600a803b04c612c403786cf0da21b4c00f80b5001220f4452813d20923884049866b0262015473b829d0536366209ec6910cca0d1473b40af816a00ec34984e5230a13d482481b91aba314200fc8991be201bc01d8263094e12c400a80af0da61b4425a8899107a01847a688a5003e206414b829d05361eb446f88eb207645cc12f8329036a11c46cb40af91be439200ac899186a02bc00a803b04c612c403786930ce204c46288e58825b010482940af913230d403786d1002a1b4c004850b0d9e00ec44c869309ca41244528c0b16e22e8c5f88b3317162eec1fc8cd8802b226461a803b04c6005425884a700de1a4c4308671015e04b462888dd1bed02be00a8693149619c413188a1007612c425a848f00de2264057804f02661a540ad84fb11b21f7431588a5185e2dc45d18c171842468444a8502815f01543ae813c803f1b4c368800b107a2ae200ac899186a2264367803b00de098c45084b50da61b4434984e5015e007c22a88a507220b9c2f785050a66238c41e829311ae290400a8ba107760f2a173cac1012a0b9a299c4a7096a123c6178b711746305c6108a4717162eec44a8f4d07f21f74281d17114c242ca22ac263003e1a4c01d85031e9e008411fc8df11ad007e349803b00de129c45086d30da21b3c31e869518a2234c11f88e312823d3400f4345950e43ba131c45504c509161c8824484c71b14037803b1132313c832866d0ce214cc48d917310ba40342f68f530be60154309809512a226648aa805f114207ac13188a5068a48241734999913226624a8c0650a1604f248dc03b0d8a246a12fc06104be47ca3d6c051009e2af440c853b23e91b363d091148d8b45dc367806f007622642bb8fc50c2618f4057809509ca2294173cc0b17462eec5c58bf107362cca057c8df08b501be01d889900de23c461a915b015d01be037816f8d8a0b9a037c03b113205bc03786cd096a12c43d68c348d9b229444c816f0d9a01bc5d18b8b186a226401d8c411666302c3498a4b1ea63f145dd8bf11e3202541cd47ada0661a4c3d6406f913230d444c816f174630a44628b711816254481986cd00761a4c3388a4b2102045c5dd8b33077a468403749519132463c366803b123722643389019186906de1c28e6482df00ec44c816f036e12d442e8c350f9b1a4c66389e6836f05bc36688990f9a30d401d84b107b2123c44c8c29182e30bc3ef8c0b036e1a4c52589e722e62a9c5dd8291053640ec59988a50aa60ec41a788a3171602541fb8bf1158222843e38c3d12e225bc5308c550e6e220c63947cd913205bc3668c351132) (ReplayFast.packedGroup 6 0x2dc0c88c3507ca11ac11d9178831717042df8be681cf079c1f29178811b092407f83850082086c03380e901ce069c582907b011a004c84e408d81fe0e1410d81a71ca202dc83d80e90492039c0208b0500ce414c0c58191011a0d24159851303e20c84261848b00aa16b42b18565237e0ecc94b88d9183a46bc8cd8c35043f226473d8b8d17c630345f986150b7e2cc45d2421b88ce092407f8385008202ec05680b701fa086c04683490a26135c26c8f6f01de0b8410f421b8026079c81e8d1b0016086c26e909a8693023425283e100aa0b941a4424981fe0e1402087950442146c7b784df049202b445488a701dd146e3ca83850082431c07f80e10322069c02f8e5109b602dc28a85130ac20f84948805484430884170824a8a1716942884505920232f2281c3851a2903fe07f8647070a13ea1a4c501049611ac1a4822a8a0301a403282e10496338c2354249870a010472885150a2606ac2b083e11f9e015210dc03101de079c10d824889f7345461a446788ce13ea27cc0030daa23ba233c385064a119c68a84f889f70e1468a90cd186913e67178c3489e303840d38e2c859b0b341fd8a9089d71e243a44483913e392a22dc4b515a510e63ce863b1ba5045605e83830c7e43cc08a42b997a62efc59b8b8f16ae226c44e8c2517a22fd44458438856b0bb415a82b9076111564828376889f0d5c1068c8b1b15113636d8bf51cf635c2225c89b009110de2e08c0087e30f9448488d48757241c46a88d307371a8427a432b9d56472a02dc1dd1bba016c04f80a71f4d053e1c092be81f31ea495a4079986630dc5df81a10db62e3c06985f7184a0d6407880790d2618ec79d85771e9e306c24784b1012a1dbc38c90ff01ea23644b887dd14c21cdc4408895007a2dd2038cb8f174e2dd459b85f7077a0fe44f483cd17ca23c46c2403d971e2efc59b83590342034c36d85f716262bd456a91bb186647941d583f1174e161c1cd8e13139a274c4e780950d761af45308975137229644f880f90c120624888844b12a631145ab83bb029e24fc1c08071007a0cac2a884f109de07340fa873b18350fc68dd8c33166e06841ed840b0d26498c46c83f108660e0445f8b571e9e444404a89f112e603d2219c325207e02f414d805487e3102c1ed869311b246ec2fb855f0ad21ff433685ed0d6618ec44d9034875746ec1fb9207208e334c1ed840b026604ec34987cd0d860eac46c866d18a20a4457b881304c215a419188bf0bd90f365ba830b166e273c4f88e6687973a5c3a781f703de43ac2ae8054873f41847fe8165198d0bd61bc8f8c855b0dfc15642e78f1628aa01bc03709f10b6e5f28ed918350abe61b80039132000a150c359166505be14b829d08e104e63de83a0800730d47b088a31132000a004c1a724e9000e61a800902de04e4004840b000623c422691d4800722640014293a2361c3a13ac9b90c11098e4ed91b48007228c001425d85f20ef41cf42418d1e3012001c009000605ba114ccaf19c20b6c2f04103812a38b2057c8250525000e0018103015e002411485d3107614e4626867704ea04cc28d422988b6436c4708e4482971ebc0e2822a818b251c4a1892504c603647bb4003986a00244508003018a04e647e840f07aa23541e88c652129000e4528002824f052c865408b83ea321c1b4400391420024062800321ee30ba001c8a1001203145c58bbb020602bc09c8003069e46341ac835716e22ccc5a983db237202b419181f103ce31942414003815e040c4508009018a212409c856f17e22f842df8c2117162eec6148c0b161a2bbc5678c3b011625c44e68a3b14da2a34083916516a6000c5b883db04ba0f6c40e8da10b0a38944b182291432050c03e830322f2458c7369186800730a46108fa5179e45945a98c0b00122f842df8107015e040c42481390ade2eec5868aef159e0bdc0018a37139235440938229903a0e442c28e73188a21543f08922800715bc42480af0006049e1148c3c800716fc25e82f7112e041c40e82a10005022e2b78849001203146108bbb17e2302c61d8a61195e29ec0458b7107b6090451f8a43147a29c44bb893714aa45945a9812704bb30f40fa8fe1064602541bf87c71665049e1ca8bbb00122f846058aef159e049c2c286bd033610047fc82f484832dc41ed884900122f842df8c211776302c08381270eee30f45a981f51fc20c8c04a837f166649e406987c719a618244b783f70eaa49c2093cb71103a0e543908bbb00122f846058b0d15de2b3c329824113a2374453883911f4a317c2c2896312a624b402c8c45140e28944d88eb50382355443e81270a4e35da120cb7107b620743908bbb00122f84120887d110646cc157825d18e60cf4599820d16a60b260fa837f064509765868aef0ca60fdc1ff904719a614a4496824f0276279c5128d5518ca11dc1f8424196e20e545dd800917c2302c5868aef159e049c60b824107ee09740a18687198e35cc4f3809518ca07dc7f0425d903a000c1818301059229d436c8937151e0e4412e8ebd0fc20b3c1e68448800720748b1833d000600144b182151d7a1b645478390848300241738be0824f0f6c40e8721161a2bbc56787df024a1ce45a981cd1fc20c8c04a837f1ae62ccc34381a110222a3c12e408b909200240628c21015e022c3bb8775187a)) (q (ReplayFast.packedGroup 6 0x411c1db818d11660c9421990210ad2149e4588576890f17b42f78569107d0a4e06089e70a060f6c02988b308650306281850107b6232c28d900b01823834146848681830a4c0e3828d0182059c288c8b3064903060608055064a400c2b388bd0e91140e1ed88d70a22140c28dc693081514461ed88d511ae15ac11b800f0a16370c02a8e43011e42f2285c04f2009140e1ed88d511ae15ac11b900b0522383402a829302ce071c801450187b60e0c68e8323064a102c05b80ad08fe0a3402a850111aa15ac46b450187b60e0c19280b71a3a102c056847f0646071c146890911ee227c280806504e23144215805500ce24142988dc70fa5140609f8605085a0eca215c06300c2017c215447f87b611fa27dc8f712122efa278c0bd0bdd11fe8819046846f0f6c46a88d71952331c406815d223607bc13440f786fa2ea458f8bab0c4a0e0459f803906da2de41a785b9175a28fc52180d3126625dc07b809509e20f6c7f081cd08fe2ee411b890519d511fe5d487810462083423f44f1975a2eac2df889905cd0b865c88bc316422f041708b7a89d7068431386fa89bf118c2f044dd903a217a26dc8fb1ffa0e6c46a44d991863aa2264c7f71e71060e0c180e4898f314446c42638cf6170465b419985d61e9c70c418398c6060a0c0c8c7023e06641fe86c101a2098c0c044a585f23332245c1dd1b291226349875d224511ae106835305ee034c3458d8920ed11a634e906c88cf45ac215c899228506b605c81ad02190ebe830869d053a3ff21b7c80113ed0d3605e8b0086970f94400890d11a90d262b38329223617ac35542e7971e2fd45f28b37177e2e9c170c6191c2506ce82980671cea1c3438a816303650b7628f88270f810b0e48a864123010ace54381690e9e159c244922d00a9052e0a58668849b17b446988d70ad232ea124c9c31e7d090e31b8f408477094c1d04237920a40b41ed88d519d2446c0ae842a845719ec6d742239de6000c0c5c22303162f52111c18b1c3904a609491c6843f1a744f9421da3d6015210dc89506310866069861d1fd907f631f8874834f1fa48374191881630020c1c8d70ffe382a0a5ca111a1e3eb209bce13171d043e3a488bb11b504261e387a906be114414182d3062a30cc0528be50c76177401140ff8ba218fc7ca8d2481fb131c2648c4681d33c845f040e591aa234c1ee8e0a815733844ff8f79062a0bf448e83c9128500d6543911c806701546638e16805f2f84790818b0bc90036020838504423b3c17591610f5e3b240d3800d053211d44868c34801b010400582eb070a45843d7821d001a069c02a81fd005e00cc26d84a90a2200d4004847503220594085403590ce13aa017c385015613c2006c05100a616bc0fe84b3100a0b74288400b8016191c61a80e9006a0154006838500821e5486380ff0a0602b401784db094a144201ac00d0f2a03f2006c00b0c8e00d4006838501ca3452082c5310fa5039608283e502120f941c2823b08ea00c647e8c36801b00d41f280e9001618c431e864700620e1402080e505ca0b8402a8503015a0414073802f001a042411b810f115a104c1a6410f91fa106423740e5806a0e1468a80e90f5e07c402a81e7070a0104125803507ca002c056810500661404072800c81ff0f942b1856511b10036252800d09ae142a072c23701ca08aa074c031070a02dc0d58e2c81cb104c4b6406f870a01040a5824a806b002c3238c34801700c41c280410222348411181b7015a069c03780e501d2002c07f8035021e00d40748031036e069c0208385022202ec3ca82e70442003484d410fa33a414c289857d0ac2093402a403580de467401881b700820e1408880ad1a42088c05d806f01ca03a40d3800b01fe00d426d848b021e060c006836f05c2130c82982b304962c140f8832119c63c2415e919b00aa0ebc2b287d7186a30748d7821e821f012415740ff8c22136473540e981ca00c489880e9044601043ca84df0a2a169402a80fd83e20b943d740e980d200c40db81a7070a010407487a9113e38bc09b8469221e1b72074c06f18690396037804101ca467473a40e5808200c40db81a71a420392005c1e70432002a072c08d01c3228c755408d8daa000c36b406f811a00c40208385022202b405d822301ce00bc0db81a709ae00341b782e109b2136c037841719c6043c456406f806206dc0208385022202b405d822301ce00bc0d384d7001a0dbc17084d909b60f9403788fd121222b2046c041070a00c408880ad0176088c073802f07ca3484046805503e245e2046c4a50a26143c3d385a50b92158c46c4031870a010407f808d0f421ea415780e122960394111834907ca039c01884d91a2a0c8c07e81f10476015423584a501d2086c28740eb8ad61aaa074c0e101d2039404687a9055e03fc111813f01d60e1402088a304920b841618243160e079c02a8031094a14c435842499ede10bc26e83cf076e09941368055006212947304223870a02dc0d58e508437088c24685590afe1502071cc2f1842317c61440e1870a023407080e30436092405b80fd06920f948eb823b069611aa1a4d19d01190926070808d0f523cbc61a421b81fe086a070c0ff01c2086e05d85f122e6159c8a340e1811a1ea407f83850082038482b80fd09f5038604687a901fe0e1407081a71ca2) (q (ReplayFast.packedGroup 6 0x3dc458f432d9c52102c33c86a9004a12340e1889d03161e9444f8e2f11363a4c44c8b8f18022dd45e98bf5184a225c17b8d4714b628ec60d84d907ae30b20e1c89d065a287c19684e1091a11fc20586a9004a19e429a889b038514d6717889f16362e245bc8b5916fe23cc7cf41c3865a3a6c749840b03160cb4270848d08fe1aa433c8b2503863bc46a390a31ae228fc2ac88f314e21e7c1eb91c4865b1384246847f08161aa4012867911360cb444e818b1c5e227429a855111322f4a2a3c897195e14fc2a38d728ab32fac5d98c15182223cc6b84551913247942a7cc25089a30ca29acbf716ce30146048be9178e225c17b84cb14b61dd48558c030a6a301a196c89d065914d63cf8e9e865b0cb4270848d08fe102c35480250cf2062c8ba84eb0a6a2c6444c82448a8f1f746df82288a83273451d8e6322c514fe5308caf19dd14d629a8bef16c62eb44798f9c8a6b14d45db8b6e8a77384446a4535976e36bc5ae44eb96ce2fa45948d8118d23f7a271cc010b82478a20ec41f083a119a270c89b0816123423f8bab23a613845ef867917ba22745e08bd717b22f540c58e931dee36b46a344e197b219e4717889f113a2c8c8ba8b7d17aa062c6d7448d91321232256c8f30b4213aa246c40b1e7911fe20586a907aa37fc484856b2252103c600840b0d5224246ff856b07aa44a42078c0f08161aa44848dff0ad60f54894840f1e7a2b1423f862301e2102c33c86a9004a24246ff856b07aa44a4207840916ea2274122447f88161aa44848dff0ad60f54894840f166e2b1420586790d52242444d8dff0ad60f54894840f070e1aac0b1847505d63094717889d1cf62fd423f8a3f14e22f4c52d8df51f4a30ca23fcfad17a50fce5af8e6916c50f461d983d102ba0152094c637025217bc78283e18166017a18ecc25177e2e3c5ab8dfd174d0bd65a18bdb17ba1c643b9873885e309b41db429b922e49da130c419082e119a110c4532281087625a86cc83532fc4599861f179d04a634f913a81cf1d2c3a481f7096e0152031c29b03f501860c99056805f00bc03180610a6a3142031c3e506f20bac4868ce9197a058c924406186f20f9419280631196243c47e8379005e002c44d83e500c202dc05680e7198e130402f88a706460a6c472848d098604a472182af08fe04fc032826082533a4c90d80951e8e39ec0748bf108fa2f82031c37900c607d488c406387ca4222017c3e506f200bc0318d15064602c40fa8c5119d24462031c3e506f20c94017806105e233ca017c8a7115223f444d81290f2a00fc3c588cb121e24341f2806106f21d9c192876506462c1c04a927903ce00bc33a86710abe0fcc4728af70b12388402a8aad00c504a6465890f121a23f444d83e500c20de445488a7064a0bd4191809524f20a6c0f3802f0cea19c42af88e515ee162471080550a76018e2338129200d00be90d920318162ccc5c58bf1005e2ffc634821880c30de403185690abe15942b5900d24660f941918d1d03ce017c18e848d007e138427187650442119c030889b0959018648781a921a611ba02fc05f00c1018e1bc8e7107c20872030c06300c2119a29cc5690be514d602884f524dd14463ee8dff18710db64499250848b088c5fa82f318d2330a112c8c717ea000c5f3401f803e0912060c36d06fa03020e2c1c50449140e05d86391dcd1406348917280571a449304029805200ac83b8ade89f71a7446b44d7870a335225dc7a119e110ae2e3919487bf039466386a307be235a211c37d122a23021ebc7f7074f234c3a485671a2d092e211846683d7235c3518dc282832ebc5a38ab117f103b644e818a81832fac5d98ead1735011e44c80c10ea6011c05e80ed00a6350c2db8141064647ac14d804311aa22bc82941418ea6011c05e80ed00a616dc81b88b720a503063a98047017a03b405a8025018210ac88781eb06460df40a088b311a905063a987ff159503b67068055057a2362060c753008e02f46a184a709ae17b470680c1064647ac14d804311aa22bc28940c1894e1d4c012837d070240dc28988bd1b862b2a023cd43004a0c941948f4f0bde17c481b8e0d0d4e129c85e81eb117a10ac4a08067028203b2012c3db0a06241c48488f7120a011c0078011074e1d4c012824b018202d444e832520060db481b88bd117e014c2f883d7097604d44a084f180d210b2060c50309f60a4c47b890711e2140444f80c0804b0e9c3a98293008e00440078503120a23dc48489070a020f6c64c84f1008622742888605076614a478f87f7113e22bc458842d0e92019c4a080248a23140c1ed8047011e1442294c3db076e09a402785288a6728bc2f2452980a60a4435589e689e3011c28183db016a366419281f7117e38342f743a78a0623dc4af4293808e0044007850311ee2424205851b18ee417480683a71d75092e023800f07b6334c0478e27200508ae30e8dae831b18742e38dae808f140c47b89070a02011c27d889f081623c4060c89d17ea39ec0c59175181e2e3c5f28c0104562cda023c0c113ce140c1ed8047198e202c05e84331fc222fc3a385f4808f0a4c06089e7031a011c28189e7120a092c40982bd8ad217b2125c4f118a1011e28189051212011c28083db117e22ec31d8323086600fc0e390830ffa09c415e824a831b140c06089e707b6) (ReplayFast.packedGroup 6 0x172c3088c2906962eec69d8c0b15de2b3c5868801110621f43a4876d055e1e645ff80e9179e30dc47c8d6b046e0eec5d188a525022e2c4e683f90bd2276c09083a28c2318441e545cb90020d2c30481f70e8a172c61b46099002182422a83770c2323e461b460990021d3a2f4c883110221fc43e83f91bfa4a2c4e689d1139e276c5388ea10742161435c825501f9177643f887d0fc609443e14589a05221fc3ac888110fa197c32d8d41023e04842ba85210b11174e2e983eb07da331c2dc45d391f615fa2e5cd6b13ee23e427a85670ac61d440fa82ba8b73382c7fe45a585aa113a1a4c34911b116263e187e3130902c60588328879708dc3fb90e319520ddc0b483ca8aff235446b880d1c1515f6406884a8a1b1b2428645739c522f822b0c4ad0342195437c455f8706449a2acc3810649153e1be8fb28a6b1fdc65488d302d2015414c82b31e9514be297840b21fe14f478f858b02ae2592297c7d9252e07e487f81571e3d14ae3fe88d3190a159c264450d8d96119a279cfad17b109d613a89b489c31cac3da84e109e60c243a484b71872138c3498f4f135e3c7a279c4eb09e31d243a584b7095e07cc0f4805500be02cc2f786a7187113ae39587b509c1138e3a4874b252e07e4770858b0fa913866fa8c38891b1dcc4a38efb1f2502ae1ae81dd0ee61c644498a6119c2344c8d38ff30636155424b8889111e02aa0f2c1e51512303a0f2c1e507d20f9c24680338f3a00ca246c1e507ca2dd444b91e707aa2e9c7438cbb1016300435a86150b8224245e9889b113e42446428c25171e159c2658b310e9e1c8494b8c2c83cb479c60086b50bee17444848ca9185a07945e98ca91136235461288010ec107968f38c010d6a18542e0890900e2227c5ab889b171e391c6128c3322ca29cc4dc8cc307120792122c24516e9019e03384f088ff306c6128b8f16ae0d4c23f401f8f4e007a23fc2f71a26272c637444d98fe362a225c2ff1f2e39e2216c7d50b161f621ccc19508cd0e2e05c81690bdd0cb616a877d045d0b9e87f89050d4a40b2088c63f070602ec088415f90921b6c5df91e51fb904265df82d50342188c42486db23ca300473d8e870dea294c52e89fd126e3db45548399222100f61118bf5004a1b6c173803d1cf501e66198c0f00e22f4c612807917ca03e607980a3889a022e33d8c0080f301c431f8bf517a630942658c330eea303c2d0861b00f2123c2798a111942343c7d28ff1185a300434986c71e9e22bc05c8c511b4e156c527854a80f3303c5fa85770bda300473d86791d323eb2038c7a901162dd41cd80a317ca227444f863b004624144848109113601c4020815f00ce12344a085ec80e3028c5f2863b0f52226c0458b75004624245df8905186623c444f8b8f113a2fd41cd8c0f166e187407c807900e1042604592be81f3303c0d08bf501a618741a882f715ea2b546008e7b0b8e08646d78a3b148628f433f8ce113aa24dc52a8f771d9a042428640a3829e174420585d1113a088c3d4808b16ea0e6c1c58c0f180239ec33d832d177e242444f8e2f0489022e3d48381004a22745d38bf50116226c717889f1182309459b8b8f0c2618ec3208be5044603cc07c8e7b1d0e306c44987191489022e44e8907120a022c5f2889b113e18ec6128047119e336c27a408b920e22742e8808b089639ea045c89d17ea241c60786150b7e17444848bbf120a30cc4788025174e1ea444d80f3184a300433d842d166e0b9c0d0808b0dea306c52a88930ede28c405185e0885b17440798e87113a30945fa85bf0f520104323889f0a5e2e3c60d82ff11261c647578de5091e31c2196c5d10862226c0798c01113a30945fa87a916ea225c1cd8c0f0cf610b41c58e2f113e23c44828b8f05ee0d4423f80c70c0e28ec5218a3d09b2275452a8c2d067e1bd421a832c88ff191c02087a9233238ac00890a700ce139c2be442d9802303c33d8b7517ea174459b8619113e09121cdc9070c82008a051c49d120a23dc619871911ee242448388f117a6053c44e8bf5146217042e8838b0bca125c247801d147a194c0518603098610b41cd8e870c8e2e9c01284e2885b2bd44d98083124a3dec1828b75004a2e9a051ca310b8217441c585e5012a2c4c24f848f003a28f45318653113a2fd430184c30736191c59b84e3064e028c0e68ddb128d0e6e3d4889f0a260104661438b913a45fa0e1d0e3073607aa0abc89d08161aa40e188f711e211fc01286791cf6062c8f1889b113e102c35481c3119e23dc48288f108fe19e45f28c0f02ae153c5e9415787161ea40208647091a019c034842d20ae055c1d9448d8a56414a196cb1315ea0d4465788970bca338417b82291b3a306c0e6879f02fd070e20586a9004a19e424681c3113e1e9444e818b1c520cb45fb8b6717062fa444b82f709d638bc44d8bc7180a01ec52d8a3b180613641eb8c06865b38a423f848d038622743d2889f065a138444c8b8e89c319e420586a9004a138429a855191322fd229ac40b0d520094431840b0d5200947b29175031619e41ca889705ee3dc46868b2715f22b6c12280230c9614d459788c31c8e2cac38d89b5126a26e478181071186225c38d89b52462264449a89fb093e26fc2f284bd1eda15cc091831712b225fa29ac7f11056235443885af21fd13865d68b5d16f2)))) (q (q (ReplayFast.packedGroup 6 0xc7c3f888171132227c44d8ce902c605745438679100e1f741bb8349113a226c44f88990062099c17088470c0a3efa1bbc18b063e19e40ab836b80e23a4c1b442bb809220247068c65113a062c18f87f1102e226473d889b113e33a40b3816302ba2a1c33c88070fba241415d836b1d2616d406082e102ae0da2170c89d1136227c44c803104ce03dc23a806720723efa07bc899257d030674980250abe0c945f280c101ee309454982e086d701244048e0d18ca227418f87f1102e226444d8ce902ce057454386790fba16a403883490a16157c1928013008622e42738512869322740c588991cf6227c44d824507660fdc23f8b74848b307401891b116b622444ea82451d9e0c72122d17504890aee44c8a87098216f427f80131182142c95f4049913a227c44d8899120a234c46a8679063e01240298fff0d421a5c352856303160d241f8802505760e04460861306d300c45d3807118362f946128b8f1d0e0bfc9434349920a227444c8e7b113e226c1dd8679063e0d2422f82eb1182184c0a6cb5718362f94612814d0ee61c647678ec686972a7c325434982d20aec0ab83ee8093226448288d311aa05a402a84f5052a21ec024870725810126482889923de0124355863b25810c5e5ad8703062e31bc59c821b16950c5e5ac8b851676077444a83168093226c482910900910c7e4008797120a0e9a171c1b1122e11d2166c2e3082e11ca137c56b150e0f420ffc1ff1c1508fe0d89023226507fe1f390d4816f06c4321871681630b540d0887f10fa207426e831f151a2a5c53d89370f860e5c888403d8fee3c6c11f8348806315cc44b803d16e200c461a921b016e00f461a8573112e2dc405883e51f6a199a05bccc7223600f42b9889716e230d40589079186d02c6018803d0ae6153c44b8b71186a486c1a58849016e03a405883ed04dd02c62b98897007a2dc4058854f0696212490d8c35016e03a45dd91d50062302c5778acf06d20ca41918b53012a0d3c1b582d516662b5c93c81a10ce62e8c0ff911108a20b341fe83bf078239cc49886fb091e295c1bb8dd10fba216c3b6874c83ff15cc01e834b1092486c61a889716e2153c058803106520c8c1b592790ce62e8c56b8b33012a02dc0748bbb181627c44fa8a3114b2178c256848f179e07fc75b8c208ce708dc672891883ff00f490d80310ae6225c5b88c3506ee331c3a6876d02861f7478d8c291776153c60580b106460dac59981a115ae0d2c1b48b5305aa0d3c42480b701d22ffc8ea8aef159e207426e81ff063e2a3c54a86b9077e1b6452c90151e0107fe1a5881d007a15cc5dd854f18162ccc0d08ad71092486c61a889716e202dc0748bff23aa2bbc5678b0d110207fa338c3490e9d09be663826e816300f461a921b0162331c1bbc03d243615cc44b8b710696212461a854f016e00c4074826f909202dc5ff91d518161d3c1a4837709ea24642598def11422f3c35a8d71184102c601e85731716153c1a58849243630d444b8b71016e03a45ff8bbb0062302c44083ed016209bc5998ad70af62fc4451911b1232235a2bdc6b5014509be1bf8f0e816f000c48c857a816300f42b9889716e200c461a83ed016202dc1c98e02816f0fb405b83288063199c4508667114a15cc01e889716e2486c0fa8b53069630843bb826f0a9e199c00180e917fe30d40188ba318162bbc5678b0d110221fc43e8b8b1b1629b453a89fd14f627549408bbb07ca23f41e588d518521f7466385dd20520b743e181431246094c6a086b9188909be01e86670696206c1378c290cd72074334c8a1184109be01e8c350cce000c2b980311746225c5b8921b03ea2d4c0f781f7039a0d2c3fb83cb252e1f5447e826f177601a416a8ee10e921db44528b8b06ae22846108ef52501199e01e8c36806300f461b803d0ae630d490d80310fee30a444b8b71046e07d45a981cd069621fc47e8bbb05aa22844528c21171620743bb844e806300f42b9887f039a225c5b8921b03ea07dc61a82370696153c0188bbb109224645a982d50cce279c0ae80550aba159c3a4876d0cd230a445088a518422e2c40e844e8cd323743e94667807a0d2c4248c350ae6225c5b8921b046e153c018891911c2334a018c573007a486c61a889716e200c411b466590361f4c6144655921e236a2a7c573112e00f45b88c352436174c61b40eb91ae03ac46a453b87da14ea22ac90907ca32942a78dc2807b15cc01e889308a9189687181eb150e0eaa29ac907256d14ae2958534807b15cc44b803d10c5162635a8d70807b0eb444e803c8aa302dc78a41ff8dea295452986d913fa29ec795858880671e742be803307da157a01ec551113600f2051c8f31b5d00f630c834b109215cc44f803d0796226401281e503fe2b2a01ec0f3004a2124478890911ee303c8bf8c25014600f45e9879d00e248642be83bb0abe00ca311ce7b1169186648383ab0afe0fb4663434b869618264d58c2e86970d2c304461187ca33a44328815064918262b98601912617a660b84559132306a1a5c227069611522e5c8d31d3a235222ac573112e2dc43cb89051002234c46a8455257632ea22ac801120a2354469879708aa40c41ee90ff02ae180222ac801120a1e5c7038d16869720041a5879708aa1d221a5c8010b960d2c6db8c2086971d4c30481f516a6) (ReplayFast.packedGroup 6 0x11ac5f5402d80b600543d187a5063e174444c80c1047201dc44f802d002a1e8c3d28045120a22740d8838904fa19143d581ff032608fa03bc0c1113200543c6889f005a174404987a30f4a0c7c482814d113a0e2473d8e93026e235403b88d2829b0c7c00a87a50f46016c06088990391030600a802d120a03020a0c6a1197504de403886519761fd423a402d913200b2076c3f9089500b600a87a317a6174401680ed004a00c402d8093002a1e34482889d113e34ec73d8bf5171e30945d382ff04e103b618f8c1a805b227c02d8093002a1e343d2831f005a227473d903102ad03061be83e50c22235202dc09301da227c0358093002a1e8c3d280450f1a1db418f8905198a030431f889d00b62adc2e3802d17f22f145a38b6517022fec2fe835311fd0306662806b012600543d1878d0f4a1db418f89050182227402dcbad17d62f0c5bf8b4517da2e546fe805b223e2d8a060c88f1116171c5e28b47164e2e043248bfa80f72fd42e38c0080ef19e41dd814c80bb30741a489fe805b2274016405b912a27445388933139a298438c820d129a077420284ef1e2100b604980150f461e343d2831f005a01ac5ad805b17922d7c5e18b91178a2f2c16f88950b8e231c38c8f9680b700b40358093002a1e343d2831f120a016c5a58b9b17d62e145d98bf91822155c26589d3251626e460e8fad20da1a74601405b805a01ac00a878d0f4a016c5ca8b63175a2dfc5a28c5b17d9016e016806b16b600543c680930f4a0c7c482805b16d62e745fd8bb50e06483444a85c7118e0ef44df893913f226441d08c1d049e41b43f887d90cf2451202dc02d00d6005404987a500b62de45ac8b3b16ee2e042e388c70949016e18f80150f4a1e343d18045012601ec016863f00d6016c265871916b625345a38b3d167e2ce42e388c707f2148c1de889502022644448861b137e27545a48f5d062d016e5368ce100b6171c5b28141172d016e53a89d514e626e426590010c1a0904063869d035a33a44fb8156805b00543c680930f461e943b6831f03160174818802d17aa2f6c5e08b4317ba2df441c820d0996075451f402d920a01748168679002a1e8c8188e93072a024c0c5803100f603c43c687a50eda0c7c424802d15ce2b0c5e48b5f17862d045818ba916f62f2c5e382f706a608340bd8719093e016c4e289bf138e31d44998a71132224d468982d120e61edc25e87ec80b7127c0ee8faf1aa20c6c2a3809f133e1232016c90500ba40b433c80150f4640c474980310f1a1e943b6831f005a2b245758b0916d20a2c5a58beb170a2ecc608927b06a6132c51d8a3f148611f46578ce1142e29c44ea80a700ee3ebc2ef8e49128d00b6482805d205a19e400a87a320623a4c1ca8093031600c43c687a50eda12748ab8a2d146628dc6878c75142e27240168e8f1616016c6a383f302f62d1202dc031002a341424e80930f1a1e943b6890516d62ed45a682f71d7e3ebc29187dd00b6150c2e5405d8126062c01880150f1a1e8c3d2876d063e24145ad824504ce01745c98b95172209c45ce405d8316030402e8bc5118e04da060cbd7118e030202ec18b04ce2d6c018805d0e3209c412f8bac80bb12745ad8b6b17f62e1c5da8b4d0e0648344638523077a26fc02e8c57127230743ee83a110563c5a138c6170e32132c52d8de50cf241b41a4426797b62e6c5f58bc91822185c2ab8d891a8d091618f80150f4a1e34049818b02af2dd460d8ba7177e2d5c6128e87094904de5e48b5f17222d045d484a5179503065ed8b9316862f745b084a51755024e00a878d120a4424079407b802a1e943d18899057101ae48282e71a7d01265d38b37026e2efa00ac07b009233a4482801511ae379c1f4910d205a1fc418f8899113e01ac2f7863b0c7e0ae2035c89f16b6226c60e889923622274018806b031622444ea831c80f7226403880490fe2241400a902d113246c4886889f16b60c7c40488d71bce024c018889b183a2274035818b136a26e406084610a6a184c73d883900f6022c1b440c180921fc44828015205a22648d8910d113e2d6c18f880911ae379c04980311136307444e806b031622444ea8ce907d2481c1854093913617bc31d85f3117218fc01f901b0026163a014c09300bd005644c804910123834632831f0fe2205c44e8015113e055c0c58679063e226c1b54015863e01243f88809102e319444e8e7b1c1a062c15d886919d2059c0b1815d150e19e440387dd120a226c44f8015064a40dc1be88b905da01a482980c0802b307473d818b006219e417982b5118209c41a78349048a27fc4c789b51d2643041338a99133e273451d8c75126a00a47be8739002a36e441c42b597ea307473d818b16ea300461688c3006227fc51d8613056a300c5ed927b090a372a15ac031131e31d415a91a305e90ad64da8935131e31d43098d812462127415a8d1316590ad658b8647168109c633c9039056a181413842f396b60ad430283b304e30edc22b840d04e2230400780ef0696191c5ba8b571836309491c82f286ef2e9c17c8b74869344845cf88c717f90b8621b8be485770124674816710123834632831f0fe2205c5438679100e1f7444c889b113e227473d818b05760b84285855f064a15640608013008622e425f8b1485c3241415d8879009220247068c65113a)) (q (ReplayFast.packedGroup 6 0xd2e48b82eb0b66435a1a4c5ab068f240456e43438ac616d21a0c4110826119a0b9c823109a1d5c0b9431f921611a218ec6390be90c6e0d8891709ad02ce2e380b2862f1ce4013830b9b4629a217ac67b0b110bce28b85130b02172467842459b5a3eb201ac245006a438a126c9070d3a18dc12642ed920e445a173ca2d0bc90b7e33d8cb085a30b441a441afa13207ac469816518a106662518e390b45030617585b30f4e066443d87f1100220246748817053606bc2c88ecb018211c216ecced100232ec76188db03e6382a168c00323610b1e17e809f06350afe3e287c91042207c7ac423b85fe24944908953080608ea15dc5c714890ae6896898484cf006413342b791e60ada0b8c61b02e103ee47980fa8453224c1144079802a01e2093c8f3024d09c600a8270847f225411f4239912a08e215ac8970909064e30e81928147187405142a98eea314a092c71902490a4e4498d7885171c8416e427f912635ea124c61d0f8d090e3b789ba83b31a741cf40af8ede02ba0e2c845035904fe41b87d2816b43840d6405f816a017a097c12f00bd04d609a805e815b02b402f413b8276017a047c08f00bd01f603e805e8023004409f400f801e04fa0cac0190b7e1744018801d0bcd04c61b18fa8818719ec50e40b38c3a15ea046c89909d5019e098805e80431fec25c8021001e04a420540219d2e008444d80f3017a090a010ce97113603cc7de82430042000c0618637049213845ba40218ff63a5c0998067032a102c348808d1f7a090c09480b300420bc2046c1c51d2e04cc3fd808c832b1fdc61a408d8d2219d47af87d107720edc8b78195199e183c04641c59d2e04cc3fb87fb1892102c61a40679d2e04cc3fd81d90fa219dc3fd81d90f9e3a5c09987f907b21814001827f08ce332c03383430b1a34d46258fb3223607141be87430ed622b20ecc1d92439019e0018aaf0ff23a5c1ec91d11c9e059c192834700cd07f631e8dd2830b15ac237846d02c60a5c02a402f87ca00bc46a4115817641e41bd911d21d23832088c6a7198d02fe38887170d9202fa077c0bb0706011408a80ef113a2adc25b8d1d251a0c9a077c111070618fc6d2818503fa3f4407741018b8e040213ec2f70e320d4c3b9848a84e3115488c42678cbe196c0a3847b18b1098e44a835d1f5e2704168425f848a0f746318e0d11a5091646b86a71b8509061f68324847f0bdc0ee89910ebd08e617b81dd1dd108c65018a091352253c48e804d192e1ae42e78f2a844b02ec7d141ff835a000c61c41ed88ea11b40c3900e835b06b420541cf986600c42138c1b05b6459a0e5c0511c2246120e4c16505320c841f741ad835a36140e4903311623d3a0e4c1ad0a4e36120d6c693055206b40018bbe835b06b40018c2c835b06b400a8003186506b60d688f105261a4c0018b75039617b47a7915d02663c940e48c1b039e2d5c8a681d59fca257a0e7c90711e200540ea41cb916206b20a6c887029a000c61c91b1002a0094205851b0ba206b4478890718d6072c316863f117618ec44d8c2d18663494612903517a61acc48f866d18ee073c3ee87010a9607b455341cb829a000c61c91b10a360aa45df8025035a241c478840b002a17b47a7848f22ba02540998f250392072c0eac89d113601e20e5cb751112221443e81cb184e304c5a781dd0efa1cf41ae8eb283972dd4444887d16ae30cc60d835d0fbe07743be8eb316d9072625b8cc7220106b628d840b0d8e235c31f90ff08b21b0a0c9c6f91b5a35fa0a6c899029905ee87d8e0d101a40ba0a6cc2d1186300209bc90707bd01de6078be518022cdc03b8b8e81830b1c233409381262c7c15f8b188127024c1b0835f167d024e5ae83631671022e41d883d08cd01de17b826280d7022c5f2405d8fee1d240bf81cb239e009479b405b8a3e251200ac89f002900e644a82f9136900b62658cc91a8d005602e802d002a1e9418f87a3008a00e444e8ab70f1a01ac02d80931132055a016c05d00ee00b404980150f461e9418f8bdb17822f5c5a18b7d17561c646f184cb129a4a2c5398b93137240c4279405d80ee00b402d8093002a1e8c3c687a5063e2274662803117b62f045eb8b4316fa2f5438c84cb129a29b453989b91f5a2f648188edf1a762d6c02e4077802a1e347424039805a00543c68905007201dc88f8bdc80ef00e4482911f0072009401680150f461e9418f8bdb17822d0c5be8b2317261c6417f86491bc500e601680150f461e343d2876d00ee03040358bc116862f745be8b2316c2468c917836100720bdc66e889d1799030600a878d1d0a2d6c03b802d00b6024c00a87a30f4a1db438c80c100622f045eb8b4316462d845c991a3245e0d8401c88c71911030603b871916b6016c04980150f461e343d2889d01822cec5c08b77026e2d62060c0150f46227403b871916b6016c04987a501822d1c5a08b4516722c5c59e84cb0c3e034c44a88c704e9030600a87a3113a01dc38c8b5b00b6024c10680c1178a2f0c5c88b5f1642034c463889506a63e5c1a040c1913a01dc38c8b5b01822c643248b62818300543c687a3113a01dc38c8b5b00b6024c3d2876d112a07741a980c1164e2c7409bc8c7094a331438240c1841a00e43248231172a08944d3889080ef00543d1878d0f4a0c7c5b48b4b179230445c28b2b113a) (q (ReplayFast.packedGroup 6 0xd6c10680ef0c763f240a2c0d108aa30e2077cbf501a6303c30e837d184a00c45f2822301e601ac67c8e7b0bfe2bb465789ff148a31ec1e782ca80bb2d5c44e805d01dd03de0c880d081df2cdc5e9889b184a1de444f80f680bb0434022889f171e01740778b7516ae0d4c0a2863f17a630cc0688781035a2efc16a889b184a053410681571872306c3da8045181e097c6fa815f115e05fa0afcb57177e0b543c081cd03f208bc3ea89a110362a3c0af41d598a243f20d6c0d100ba06468898c38828b23c408680d1028a479202ec89d008a01740868be5181e2f4c5fa8c3323ca30e40f280b5183601ac658895e80bb2f9444e8045181e2f4c5fa810d186603442d080f91872017460d8293032103e607c8be4834b069461c40f981f2309202ec78700b9069600a91e482af08341a981dd04fa2b320a6cbbf05960ef490c414b981e30cc8f28cfa828b33fc61c4045808a30cc086c0151871018e0a68b8e808b212406880451836018c61c40f7971e2fd430f80f71116223c32440f797ea2e3c06984cb041a383c67c8a43111a275416b4063920e34dc1b44045909203443da806317a62d5c3c080450db62b5457a8c39120e0f9c76f81eb0c4a0b2c5df83bb16ea0b540ee889506ba2ac44e289bf19c231d44998c55127227bc2498d09045e2cdc44f8645113a2e3c9038bf51abe08141048447018e03640cb810d123a24a40b2898913620fbc0d28277028a096412e40638a6e018c3d180d101ee2dd43128c3881ef018c3d180d103aa226c3208309035a30e40a583e701ee055a0d6c0630f46034476f8c3880c7226c612864100c6108c0d68b7483ab19043ce853721be0dcc03141ad835a30e400a83e701a106b63a9864106120b2c61c8015120e052c06890df1d0e3b7c0d6815683671f543ec858b0a7903de07b889901a22dd40d781ad0f3a12d40468748835f22647438c3921ce241c12f41ad9132306c6128b57177e034461c89070d3a097c0d782cb00f612920abc2e102ad018e32088991182018c1d683ab257d018e0d9806282971b1c0794063835a16b4320889900c60e348ee8c3880c72a1c02181ad0b4e190407b889b071a22740a5851309ce018c337808d0afe1ba2031c013150e226428580630652410c0e7c69d1871052e44d8a870b5a22640e7814b0d5a02340f584bf0ed245ea0e7ca87002612a4253850b00c6410c194414b9136073c0a586190b79073e2d385ad039e10e404680f3087e1aba0e7c80f22f60ea429e8aaa835b19040d681b39132190446092b3257d03de48886410f4623040d992b301ed06ce2d989110f4619040d6c043113622740d9414d85ee264209ecbd3026f01c461c40d1987204dc0e78be501a2053434e8907049a3c744f9813c829b03440e78be502971a744838f1d09f60eac2b484f4826f034461c8619113e073c5f280d10c6e30e44838b7500461e7c09b889b049a2b2a068c1cf1872303c5f28c2d186607540d6889b184a1c84068814b16ae01c444e8bd317ea01ec73d87750299052e6168c250e4206b46078c3303aa1ddc44e8bf500f639ec0a58bd3029b132c30d8dd4829708b461681d50296242444f838908720bb41388c1b112a2dd20a5cc33177e47940a584391835052e3ef81251dd5034644d8c2517ca34c40ea8c33035a30b43908b3701a2010c5ab8c01181e17dc0a586b50b8e2f4c31d814d16ea00940ff889f07ca011a0ffcc0f113e01220a6cc2d029a0bcc60d8895113e488a068c071113a2f4c5fa807b1cf6416a066c0d1019a311a0e7c5d1039e07fc61c889f11360b840188c33184a0bb40388bd30eea0b0a176cb8f185a30cc0a68b570dda470401282ca8587227431141cf8ba207fc61c8c0105c20b0c17681cf026e1e1c3cf889f1595073e16185d1185a30cc0ea814d18360c1c5ba832b113e2e3c17b81ce8657075461982c3060e1744018814d0f221ea42098c24860f30b40a68025060e2f4c3c887a909050c1e01282cb0e3617440188b1315aa2bd42748d4b093a0cac52f8a6714f224d46498fd90bc2094412a85490a421a0c183894285db174417082c3180200c46168c3303aa05341cd8bd3113a2fd417681371136186461283770e421dd4215439b91360e6c0388b75113e009456542ed97ea30b460d8c330fbe075421b42c3920e30b461981d5029a0bb444e8bf503ca306c3ef82c3086f2f4c44d90ad18490bb66168c3303aa1db421b8c1b0fbe22745fa82ed0f261ea461290ad17a50bb66168c1b0e3630cc3ef814d16ae227c5c7823905da2dd221bc1e51a61104e44f86ec86e7108c5ba42c38e360b0c3208b57084623043be8b7506e608e45c74411940a128a206c4c30c19012659b861d009110167a18a3b195e35da1f9c1e518710b5e5fa82d7171d063635a818c83ab22640ea43f19c1a2a1c14b81ec83ab075461943e7920e060a1eec6bf0d82254a179c4b50f3a18ec17943d18996187c737410f821e0f0670683eb0781043e0878cc7079702f41f68b00821f0f441e585ed0e9e0c840878bba87a317cc1e5c4b723090f0670681f7065238340fb86a7198e17ac3a7434d82f60d347068693119607dc338434d93ce0d3466343b998fe31ba1cfc82513050e5e34e813c87030f9c2dc436b8b8e41621b4c3cb0a550d8e488863711810d862e386c101a2181a112c37f0449) (ReplayFast.packedGroup 6 0x262a111c0ff0b99006e07f8025003507fe01280ff154507c601280ff1f0d07ae0128a1883cb03fc012849483ab03fc49341cf81fe24820e2c02501fe3a820dec0ff124906ce07f891c835f03fc0128c44835b03fc0128952834b009407f894e834700944a5404d804a01320c8c025128d05ce012892282bf00944a14153804a3a9a0a7c0ff004a35020a5c025190104f60128c7c8277305c6108719026f30845d18bbb16a64a4c5c5413587b63e640754133932204ae1558ba282530f6c830410d8c7223ec1d7869d20c2140c2f6838b1c760fba084c2eb0f1e0b72017c8fd005d03fe577889915e903e678681f31c1903de18082c081e70b446178c2116a630a48e08ba281df107c1d983b101a204ac6288c6d0fa503963b68749187903461368265026a04ac2988054802b1fc448688d5002a30dc65d890d0fe220ac060cc850fa502d63d3904a814318ac22d408d878217cc25b84f5065101e6175807880f70d2c0608807197501e61c28fc680ef0f5484a807384de2352038c12f00a901ae47d80e480cf321487f405992020f943fa8504808f16c448b82cd0832143423387130ad60d1a01fc0bb211607c489a402581de2c32011c17f004615f43fb8749252e00942ad91cf1c1a4612011c1a31f5500860118137004230e4011879f00b2241c00a83d701a1008601082db18362f940188bd300b2008c44e889b17ea088c61280f30ee21c64600803f0f4a22bc61980d118720f9c3128ba706ee3a1c87a9195109a3dfa01fcc1b11363094010889d2396088c5fa889f171e019c5f28059004600fc29a8c38807f1c645e9877109962cdc01f80d31c1e33e48678a3a8043016429b802100b201ac06881af008e30cc31b8bd30046227c44e889b00ce2e3c5fa807b184a23043ba879f18361c640388b75112a0bdc8ca881b0fa6152c0e785ec80e301ac02c80d1008e0eac61c406b80b218dc01189110f4a019c4604047804201640d780470e562274213807b113601ac5ba8c39120e1a74815406b808e309438c87dd00b2225444f8b8f05ee3df424781cf1e39011e60d804700461e7c039805880430164011806b18361e7c038802101a201ce033836280e3008c02c868902a607a40f9812880d7016479f86890c6e1cac2a5921f038a30e202cc89b00ee04340688059004601ac60d879f011a13c2035c89d184a01dc08680d118660164011822d0e561c643b78c3900e2444c5e9807300d615dc2a5866d0cea487c5888133192a075409d407397ea132c6198c0f0b42186c5df8af51626300403d8e7b01423eb46ea819b034228fc412882300e501de44d8be5113a2fd40118059081639ec03b814f118223c4607810d186603e409e4077821a30cc60780230f3e1ea43c98c1b17a6428c6124059913601dc31f807916ea227c02c40a1981e300473d8fad1b5a052a03cc0771872005406888b1006901de011813717ca01e403b863317ea0fcc03b863300f2306c0868bf517a62f946078c33187202d444d8c0105be309203cc0770c6630e40d28023113601e203bc89d0c9501666128b37171e184c6078ad516261744316863b01fe34945e9815f14a227b44b78a1100b201dc5df81a50342353c61c8ba7002a03440a586b3091239ea02cc4cb171e2cdc1aa8c0f0612008c1168ad515ea2c4c0e680f7177e06940d0824901420a0c2cb8311079a11441ff840100b231144de892305b2166c3ba860b095903de011810901ed01de03b8c39002a444c0684077971e2cdc1aa80f300ed057e26580d306aa315468790771c1e3dd41e889eb2509055e5778acf188d053641587d4828b1e6c825406988e20bbc7db806900ca13e2084c77f0f4a0e1c175863f0c761c22077c8991625030e3c7904a8157243c67f406b800646442054067829e008a031c5990d6e1bc202ec6b90185012626985750af2196a022c29902ca0152019c06707c245747e2402582fe1fdc94b87491dc212cc25480691c6e06ca011cb57008a303c02e80230f3a043461980d108722f94024874b18720f5c4848063006600947d58b37059601ac44e810880c7043402e80230f3a034461c80490e961d2425484b3008a10e4297840b09c50126011810d008f13ac0684023821a008c5df805d009218ec60d889b184a2d5c3b9804716ea30cc16a81571dd5008e02e80490c76011c5ba80f70f46244c01140499872011403181a5113603cc1708be516ae306c0238b75002a03bc619889f00923a1c0a282ca80c7226c0798045181e01ac5f28c2516ae011c5ba8c39002a30cc07780631d0e46b40a28bbf113e2d5c16a888918361dcc5ba81dd16262b5457a8b8f1b220834646849f045e098c4cf89a514c202ac52c8d130bb605ca0a2c89b008e2dd444f81bd0a220fdc23f40ef86a63baa031cb571836011c5ba889b17ca03cc1708c39002a30cc44f8049984a1c643b981dd112a2e3c03182f7041a175411c899d045e29b44278d8a808f226c44e80ef177e2d5c44f8b8f06ae30941068c1b0e320174024814500f630e40128047059600c474380ec828b0e0c07985010176342c68e404981de227c022804901e630e4023c05d0c76227c0778c25008a005401291e5008e0eec90c404997ea303c73d807b0092009461c40ef913a01740778ecf028903be1be8c1b184a1c645ab877300ba011459b889f171e))))) (q (q (q (ReplayFast.packedGroup 6 0xc400b837920f223f40ad40178fba00bc6058131005a017c60b8c35055e2ffc0648c21159e00ac018887f17760bb405d837f22a243a45f882df1c1a45cc5e791970b42132c1548fad104a28fc51e81711ba2295427b849b1aca005c37c42ed97760bb4274802f186e00b41578bff11462124116837d241d0d1e36c80e285db2ccc0178c0b186e04c41578bff019230845e78ae3053f00cc52a8a3d04d33eb46f740338b421582017cc37186a00c48309107005e13d40198bba826330dc0188c3511e24474016813117760de40178cf302b704541f84131806230d44788849223a10c48ea869d23ba00ce2b48c35006241841ed8ba30d3a229428185ed0c2618a45998b8b186a0abc5ff888117e2056c32c8e12805f00c434e802e805b277c61a803106d200c461a80331c1a03246108b531716083428c8c3720f22eec098881b103a30a401a87d311f62334628802d017a0e4c192413185aa2e2c02f8c17186a0324610802b10fe362c2278a750db21ccc4ea8a8f10be4a0447888ed174500ce5a98c35026209a45dd8c3720f200cc18342698192308402f8c35182e2e2c106803106ae30dc8a78c2f04d229d44d389d5065a4a040e68fe1174509a60648c21041a00ac28c887f05d904c60648c21186a2d4c5c5826900a608340158519006221fc05d8b33186e453c617829f17760e4c0988a7505db362c071881b155504c66108b8b041a269c4ea81312502073481f8ba2853f00c461a914f01762ccc60582af17fe032401584e501c629cc45189b904322fc2134c031075e30da016c02b0062220443f917320aa2f3c309862f17e20b7c016405f8a32017c61a4247910221fc74a421d86fe3f3a0fbc8cb15b231420f4c8d9053e38320adcb3317162fc4441888110fa0fe42c389cd13a6276c4dc83a30776056c16f8ac11afd056e0189061186d032601091fa806700c41a28e0c805f0f947d8402b804230dc010802b005e089c0ad8801185e19a401887750eee2f3c10e8b528057089c0ad81e9119a00bc66380310d4e00843fb880d00562e8c06482688057008411381f302b600bc4008c2f0fee30a4335802103d2089c0f988fd17763f0401081f716e207a411381f311fa2eec1de802f02b61fdc61487dd110621fc43e802b0f8640941d0402b804200bc113815b0fee30a40f9800317fe14740f488fd177600c4663803303ee2dc4567887d04a20954015825d0e5907ce0108c3682b3095412e40c980620564846812e806730a435384770a4200cc5ff402b805e089c0ad8cc70286008456781910fee30a412a8253072a00c4353880d0a32220c4408247037a00ac2f98bff012a02e402d825d12aa032459941e9805e056c11380310042200461781e9096a2f3c3ba91fb184107a601782270062056c66386a703d2059446b41e9805e056c1138cc700621a9c2f9415b844e1db401783a7004200c4113815b119e3834017876d19e21d2c5e781f316a61e0470f8c2e82b700bc113876d0062056c46c90ff096e1d220adc02f044e1db428c815b252e05fa0adc031044e008461488d9077600bc3b68cf10e961d245e784b7149e32ec14c814302b645745ff81e91816441c61b41e98a3a147c2908021177600bc0188ba311e207dc5b88acf044e220c43e8c3711f230bc3ba878118422d4c0f488a9171646341fc82470742276c4f784491daa09c2123c25104aa0d1a0fbc02f044e146402fc03107820bb402f402f805e01d601090ba805f089c0188021182e07dc5f88c370006453c5ff8c2f13ca30f403a82470ef600bc1bb88a9171645cc1be90610c6a23ec27a83ed10d90df65f88b3301a62eec1ac88831102302c16f91d51582068410c8193148615c44bb89d503e226da1bbcbbb006219e4352869d09ea302c8ea88a906ee2e2c0c68b3286ef00c41b9c0bb237107de1138021006207dc1b4cc2f229e30da0fbc021109207da1b1ca01035d07d605d837f03ea0c9a125c42104950d6e08e805a868f12dc257805500fa050c15e432ba52e1d3a176c03107820bb2194c4b51ea507260e4874e86431e64786430780620bce47e8cad11aa1a9465d42ef896a12ec26442ed998e0f2c01841f7914e30f2066c25304aa033206bc0d7036507be31e85f481cf12c47a9405f8062461425b8031078217b42f980bd01ce1d3c0fb81ef0642015402f88db0ada37e443584fd0e1616042dd42e1904a1b8208dca0f141a090c0eb804d0236073a16fcc0b17e230dc35a800317fd0b765a9859d171501de47e840f00ed008644c802084fb09f44e641d583aa25fa16dc3c912910b663528e0d1976203446a42bd8366057a0abc1a502bd03fe15e805481ef03fc07b4025804a055a16bc0ff004a0f72066c0ff004a0332166c0ff004a0e7a118c0ff004a08c211dc0ff004a08ea15fc02501fe0afa02dc02501fe016a133c0ff004a099a0d3c025034d0b2e07f80250a7d0b0e012854081fb03fc01280fc858303fc0128f92818b03fc01280c4857303fc0128ebc8453009407f8228824f03fc09342b781fe009415b417181fe00940b84017804a005a155c02522c50a4e012838e81f703fc01280fa8507009415c400781fe001a138c0ff004a2b42137c02501fe43c204ec02501fe0272136c02501fe101a131c02501fe100a12ec0ff004a151212cc02501fe4292126c0ff004a) (ReplayFast.packedGroup 6 0x30dc1b78c2f103a0abc5ff851d0a3e024c36c8a8f14e626e40508acf005602c43ee8cc710ae050c13890931e1602e43098361166502c60188017012242ec1948bf1096a024c53a89d5186e2dc41578bff0162195c33f80f91d9a483a07cc091002e30d446c83bb0192308485d8c3706de30bc40e80a10056024c36c8a8f07220abc5ff851d0a3e29b44ed8acf0a32220c43e805b04e20b8442c87bf0b2a0e942838ba2816300c40488017186a23641dd80c9184242ec61b836f185e2074050802b01261b6454783910db60ca416f84b514e6296453689fd055e2ffc5678519110221f432f80b11746141c2ca88590dee0b3c0cf819b00b502c64418881023e047407d81c48123024c36c8a8f14ea24dc4d38a73137229b44fe80a1186e005c5b890bb186a0abc5ff80c918422b3c0158031110221f433c86a71c1a1a74663827718160c1c5dd80b1185203e4617881d04d22f3c0168b531b9a0b5442c80910222015c35c812702ee197a048c69d1816067c1e4809108a22f3c1ae802d16a5044640e851d0a3e2eec018869d1816383413b8acf0056064415b827100b624fc5e7802d16a637341058233045e009c1898e9081f30abc5ff80b11852005c61a8c37217600c43538cc7060e2eec34e8c0b1c1a09dc33c809314da276c567888310fa23e469f817b077603e45d140fb87f6016a058c017186a30dc85d80310d4e331c1838bbb0d3a302c33c809314e629641578bff0a3234dc17788f9179e30bc77b8dec812730dc00b90bb186a0abc5ff80c918422b3c0158519006221fc07d8ba3012602c43538e0d198e09dc0b88130816303ec5d182af17fe024c090811f0cae19640508c37002e2dc485d8c3501923084567802b1106220443f887d016230a4290851f02e209441e1836f185e038c40e87e30bba04f41268a831516278c1c8885707420a9413640fb986e005c85d8c35055e2ffc0648c21005600c40bd88fb11fa23e461780b11852038c07d88a317e23e945e788a51e162e2c31e820d06f903ee00b8c35006242ec0bd88cb119e03246108c3711f230bc01580b11852207443f88a317e23e945e784b5005a1d3c5a981f91b163e0c5c54093986e005c5b88c35055e2ffc5d1811111f623f45dd80930cf203ea098c1d9185103ee440887d0262084432f4093986e005c61a811111f230bc47e8bbb11f62e8c5b890bb055e2ffc0648c210062220443e8093016230a4098865f05be0da41948bce8163005c85d8c350fee0aa2049c01716e22e8c61b8c35022223f45dd83bd11f230bc47d8c0b014242ec1578bff01923084567802b0a3200c4441887d0cfe03ec46c8f1f0fba331c614881d1b42130c6fc835b177642ec0158031096a0bb41f080b90d9a2ccc04980b116a503ee1578bff186e005c61a88fb181619fc2a488f9185e23f45d180a116e242ec0648c21159e00ac28c8031119a0aa46148521103a368407d84c307de37e413b829902be0ddc5e784b51e1a4aac3d0807d16a6081c0d943778192308461b8c3511f230bc46682a918520da67d28dee855330dc00b90bb186a0324610802b0a3200c443f81d985de1f4c5e7881b1a0237b207dc165177600ac018851f103a368407d82ed179d03ee0b2804f0cfe152456784cb17e2333c309862f166600cc1af8a5714ba374449b8ed501f504465d180a1186e005c5b890bb186a0abc5ff80c918422b3c01580311106220443e8d3718520a7c5dd83bd026204440ec865f0cf2234c3ee8cc71002050c0b28c2f103a0aa460582ed06b72f3c6b38a8d13b6017c12a83a485db424c01842a9806234dc6148ee517e2424c7d28bce83b3005c61a90bb186e0a7c0888e07006234dc61480c918421acc154869d075e441c0ec805510023b940b08c2f17e21c447d28635179d0aa61088c36822300c446a811111ad0a7e0188307198e1a9c6954131949a278c43e8fc12369028661b801716e242ec61a82af17fe03246108acf0062220c440887d11e205ec69b8ba31852148428f80a111aa0c1c46983bb177619e47068277026229b40b8829f0cbe29344f183a50746095412983fd087a009402d809b12ad0a7e0188c37186a0284883821198160abc8768bfe82e31474290802b10fe047c12e811d00b620a410841318062005c61a88f1217602844698e0d04ee19e461b8307177623541dd910718160abc5ff8d37185205ec5d18acf110621f44ed80f981f20e841d283fd07f60d6a07cc9fd110243b40a740a18062005c85d8c3511e234dc614817b17460abc5ff80c918422b3c43e87dd198e20040a186a7185e235c40e83bb02ca0fa45dd91d51dca2fc48498bcf1f4a29b453d805f04aa232202fc81d0a3a1484441887d13b629ec2ee88c904ba094c1d183fd00b500b63d086a7005900be3d08329014200b666380f8802f00c461a8369005a30d41578bff006230dc0178c0b002e44741838bbb00be2ccc09886791c1a233c94c8b8b016702cc6f74131986a30dc00b8307005e017c42482af0062220446c918513ce0eec0988bcf01ce22944bc4131986e0abc5ff802f181603246108131186a005c1838bbb00be2ccc313829e80bf00c402f8c35002e44740178c0b026200b460b80c9184200ac28c915117e20b7c0ad9173179e465c2d084cb048e28d4332415b81763834467821c802f00bc61b802d186a)) (q (ReplayFast.packedGroup 6 0x2fc42e38039136626e406681c507fa03a2066c5c720022f3c46389b314fa0a2c44889e3159e1bac1538fed018e00ec59980cd074a195c3e440e9982e2dc4463803913f642ec17c89b311222b3c0e2814f01f610ec0ef8288803f447c0678ba31c0e1a9c0bd8e0d052a0a3c14c88a1184203ac614872101d2229400f40fb96e20be44638acf182e42ec01c89b313f6071479580fb0cb503a62c18424803f2eec5c583f9223e47844508c2116e20be40018bff118e04d440d801f179e47bc074876d217610ac6f7401f864247845c5800317fe231c5b88bbb182e42ec09b8b53003e080407685c71bd904de8359280826b21cc43b85b50f3214243d38c17033a2d4a075c82b144503a66108b8b23de16d43b6879b10ee2d4c40d844d2501033e87c9062813323c48ea8c370132228c61d82df000603a45ff8c351776302c45088a5205a2e2c0678b7123c20bdc0758c290fe220ac033cd6b00ce3e82075cc2117e22f842e0803111e62b3c461872104d209647688de514a610f41ff84011492132c26886f3034a089451340cf986e000c61a88f102e2033a04ccba31776277c5c583f9025630dc0018bff118e2f842e0803123aa30d46058acf114243b4610809923c22dc41de88a31bde30ec12c87210e321c946148c1705261fdc882814c819f0f6c0758135223605740e3852881332e2c4788171185230843908be1186e000c5ff85c111863c848868c0b177600c45678ba3025604dc09983f9112226cc51689e3019e0eec6b588010132305a067c5c111860e8c1d081c5023a047c090825104a6095435b86e503c902666058be104fe2f3c01888c30b821c844d98a7d04d228ec4e683f90fba33a4145816702c609f45998ad706b217842f2844b1ad2093424b80990426033c012427d86fe394471686130c62031c7f68bf0846f4434001823707b635ac0759125026a446c1bf908284db23c488f426980622f842e084d8849b08541ff833c848b3f340c8424186960c6c327423385ee3dda112c51d0d02196a108c3851cad081e3b18e0a83b318541a982f7054e1c647e181dd13fe263c4488991246213444cf8a3b14da31d44e48a2d093e041c16384bd03fd065630a8f43032a120480840818102051c09141b5893e1a046bb419d85ee09f4637406d86ae29cc53a89b9134e24dc5528d5301390196032841f00d9062e40192ba830b027c05382bc80131064004416589ca07ca07fc69d02ca0a7407f417b8d4e33a20bbc8f11a7e30d20b7c7a70b5e145a08ac04106fe154411240f3918620746f588c91d82215c1188f80813b24fc0d6406980422ffa02fc851200100ae45088a311fa235c46a87dd00d202740b7840f082a04ac5d18c29185e308440e872100062ffc4618679159e0b7c5f885c700be0a7c4c789b314fe2924015405f959e23f446b88d50fba01a404e816f05be30a461087210cf2103c5d18c2f103a000c5ff8bf10b8e093452f805f04c215bc20a812b17160fdc4618c171c2230f4075811516e242ec85584d91366326c26789cd038a0c34155405f91fa235c46a87dd00d202740b7840f082a04ac5c58ba307ee30a4610872100062ffc4618c2f166603cc70880eb07e20d3c02f8b5306f242ec45182df17e22b0415d40f38fba02740b78c0b081e10540958b8b18523084390800317fe230c33c88fd053e331c353816717c2170415a80f31df22dc20b7c40f082a04ac6108261082e30a4617872100062ffc4618a8920c2143460b8c3d00622f847bf85c1179e42a44c785a7098629fc6f5851911d2164a04ecc29185e308440e872100062ffc46187dd11fa2b3c0bb8e0b15124184451827702de305c61e803117c2062c5f880770362282c5999203114a2e2c04e86c1033905de47e8185185230bc610881d0e42000c5ff8c0b02ee2dc41bd836706f22ccc5c58b530eee362c53989b9043237ba0bbcc0b11fa06140018bff1852230c33c856b185e05dc60b829f198e1a9c5f085c1114a30843908b8b05ee24bc0bd4177985230bc610881d0e421f74395876f1c22204c14b816f114a2e2c0bb81b5070a2d4c65f8d1282ef4a5476588ee80d323f446b867911aa1f7467f8edf1952370c60b814302ba058c0348b71114230f40bb840f076505de610871900062ffc5f085c1181600c45d188c703b2105409988a302ed076617c800317fe231c2e0846f114a308438c8b8b047205ee15a8b53070a2cca0bbcc3b14be28b4781826e80d323f446b8dc302ce41340ae8cc102562e2c4c681631952305c76f8c0b19fe2f8401888d50ffe15ac56788a1064a228c6f7914718420d3c03482df0e320fdc12c4171a1c630dc8ea882b0fe235ac0b484f50aba1fca098c1670481049e04a8314822332ec32a40f984a6094402d404d809a282200bc021002d02c61228a6e81270d8c292409183462a143f7405f87724592015c14f1191005e0648519006230841578bff002e30d485d8c37012629cc4dc802b18521fdc1779107179e302c7d68dec8057005c61a90bb186e02845dd809106de30bc0498a6d14f60abc5ff80c918422b3c018887d103a00ac605906111f6441c1dd817b0fba331c5d188c90286095402f402b8192308400b8c35217630dc04980a117760abc5ff8a73137200ac1348bce814323f414f402b8062005c61a809121760ca45f880c91842) (q (ReplayFast.packedGroup 6 0x148428f80f721ce080417f8305073a22841408287004a073c15b898113ae082c1b240f7811234341ca8123114a25f407b80e887670bdc07483ad914a07ca1d4c8d9044d0e961ea8226871f00842f4822702ee07ca1bac2270fba0dd487382f905b2328c0f9437587aa2354133c8fd03e5092e1c4805483772434850419b8b8219ec2998d8e831f235446983891975030e48680c2804300840f94069871e063c034416d8c7a336a0abc19f0336055a0a5c8ab05c50086395839f044e1f7447c80210ae6331469f801f13ed00862e8802100cb228c17040218e560c1c113839f00ca00846f7406580ca228c16f40659bde31ac149867b0e5618042e085d1118623e468687dd114222944fb8d6b056e03a40b48a5b07360bbc2b188710f4e0ea419281d905b1008663582930cf618543958601060e230c1cf87e70fca1c6c2fb82df1a1a206c41a882f10660adc233816d00ca28ec53680211c82021c6538325099e1dcc0a9875a80cb0a4c2e383071186343465789fd13fe0e946b985e11eda439c0418267022e06ec03240218e560e7c41a883308ce31ac149867b0c2a18042e885c7060e230c11387e70e3617dc16f8d0d1476294c043814b0e5e35dc9188a2d13f2196c7b68117040201dc0328021064206ec7fc826a8403439c182829a829720bc15b829318d618542fb82df1476390426785c70c0e031c6538a6d106a20cc233881b0cf6174438d8d0d07521d6c16c8201029603a41258ff706ea00841908f9d059d0ea614985c711f21f9c3f287df0e3617dc16f8c6b1a1a1f748a78ca3221a2354018857300420c8433c83db21ce0e9451d8a530de23fe41d483ab91420ada1d4ca5b194e07aa1d2c8c313fa0e94290865a874f133c24b8404874b27f44ff8f6d060a09721cfc3070c121f7c2f441f99b36360a06bc5c7132626540d282d70c0e11e406b41bf8e921d3c3d081f8822b230c6d08de914da1b6453089fd14f62a3c39c87c119260a2c76088570a423e040df811480e72d6c1ea807286af089c0508074854703a41ab832484630be495e41958d6a065208ac2a3046103fe07f9106806723cc019405380a6154a038d07f00e100fe01f81148737194c355400f8ca6003a008c65300210e4e329853c80d319d4034438f8cda01a21c6c69900d10e2e349806887131a5c03443878d1a01a213cc8490575065633d8194846309e4118434d8dde367a11dc8c5047503e646180f8845308a40da40ff81fe4182019c627006506d644b8cb480bf186c02f414981b60522046c3c1011906662a68198830b224c0da401980320612160c3db069900363ca800c803b00741604007803a001a1c2d0ed05250b1e44b82c680f7243c03d428b91860a2a121c895048508e611c82e081cf1a94073438380ce07ca110c1870441026630482b7064a1ddc07140218042026201cc021007104de010813684830084120401f8042007a134c02104d10df601091e085bb008416e42578042095a16fc02105bd00ae010802a82670084099412b804204aa012c0210049039601080e486f700847984377804227920d4c02103510da60108ad681c700840714367804247521b1c02125010d760108ed086b7008472e4359804230aa1a9c02124050d46010919686970084560434780422c3a194c02107250c960108b52864300845dd431380422462186c0210c990c1e0108c2885df00845e742ed80421942171c02117e10b860108c3a85b300845b842cf80422cca15ec0210f650aee0108c3c847300845608115232d021e73e85c7010e3c1c4da89fb0cbd04ee0108be10b82008409d40678042019c61a40c18ee608e2033c82b11f21fc46b58067018232ea033c8f920da0aec033882b02d246da15dc7f111f220ac46a80c109e90ade0108c20825b1e9c09642a180422e2c1508bba855f008460b80210e3204ac5f8905916650aa60108b8b17e22e8c5228b32820300845f88bcf16e2040460b42a580420d1a038c7d500e21f4a14fc83508cd0a6e0108acf174630a4090811d04d50a5e17f8f971ad107b60f688da81270a9c33d8719051227fc4da82592462036c19a8a6d13f6127c0578c5f0126196a001c069000607ca14ac4cb0b8e3792149c00300d103e63e180f90f81056612881588513171c3d8860684ff0f64219427d85f2047c4d98f12848f186c3ba824684e309c41a8845103120f1c0ab426b8a42147415e4237839a3c6a112c8210dc102362f9808d096e1d1c8c241eb82e628a20f2c8f9046d071e23184a0819f23e4067419d91b20ec41328e0c80cf20ac47c87f100cd05ee47e87f7195232ec64284b3065505de47e82d902e323f48a44167a0c2441c31a80ff1dcd046648b8cdf0221034648b80d119761a842d888070e26119443b40d1922e034408c8ce910d238fa08cc5b1122e3f4c088886f247d034648b820711b60a6c674407184d6099406884670a5a0464038416385d60de42364115801618f408a9172829b0bac171414981b207aa09ac401035d03ee1bf87a1029103ae45087891ba618ec61b40cf819e34fa074c021171502e62f785ed017212dc52740cd918626cc0e2403991e2302c5dd8c3523aa30dc04c81770776033c5d1801f11a60dbc83687dd19d2379c7988c2902c223c488f800317fe228487688a3182e2dc4610871d16a642ec17c88c7159e) (ReplayFast.packedGroup 6 0x1d43ee82e305be171c4d9898f132227fc52a8c75145a28ec0818197022615cc170867b0bca1bd4379830f10a61ce2089c02b19762a1c0b641038526171c02081030ae618f401581b71976031c2b2840d15c1040e2e3867b0c2a3b5c2f280c7020501861a7837d05ba03440f9804518d60a4c07482d905ee182468685e900ea089c27288fd18a236d42b988a1035611bc2e082bb056e0fdc130840f114615bc87382e305be0b844638092808b01040d889030c86044c02288a31dbe45ec03040458362203c48781131026159402240d186fa03440f98111044d044e172829d2469044666383e9005503ee1f4821081a32004113408f92020bac8258e55053d01e648b8cbb07d20f5467481410b623a8c55f8399023101be40d8a2280c3044c0308710801b01e43d382eb058a01bc418800c808b243c7058716805f24341759027100e33a465d8210805b03ac25a87a1005e023c1138d5b005a0d2c8498095097630fc3a687dd198e202c79281cd008a050c07d8307056e182416c82cf05c60b7c390881d01a231ac686832102220a4c2e3813921ce33940748d7f1ed2092209cc3bd03020c5407c8a79137d044618988d681f7023c113802d0f4212d461f82d9059e0d7c19080d182e207ca047c7a103f900be017822680d70eb40354007800e023c2b987dd049d023e00389170fba023c07d808f000e089c06889170fe9034600382271c160ba41c385c100d619e404785d1006204e448b830708e2358423a840906820b641b890e70b5604441678715056e02943098721247a0b9a047c06b1156174409c8007122e1f7404785ab03160d6c38982271a3e08842328cbb193a034472d858b0ad9062e0038141044d044600385ab1062081c113408f8ba204e400383070fba023c1bd8721056e04440b487851d86062c9464111848a16c4088408f85c6023c2df823e811f092c2b98007011e1a74113408f8ae6023c3ee800704ea0446088822684eb40241fa408f800e0f4c34d808e847f08fc16c824b87ca089a122c9170e260d6c2328dc0847f08fc1d290e6847f1744018806b068204e400383070fba0be491e89bf047e089a120c79b064908fe2e883bb122e32ec2d886a10e261c340d88241059e3d241924139800e245c03587dd044e04e448b88db1c161bfc37e820705d216441a08470827332ec35088d281f7236c113408f8fba03ea008c011011d01ae09c80070fba089c03581f2827304e4113419b86aa0b3a09cc139000e066c3ee81f3070235aa0cdc139000e066c1cf413985a2092c183832104ea0df409c839f0c121f8c3f081f30e56439c16c83bd01d20fe42b980311a1a0a4c2e088a1056e1c84949923d0462112c4df80a7042609146ce4139844e001c3ee890b02720e1c4694139a1ce0c8413a82d9077a0df407483f902560b44125857300620c1c68687dd0b8204e406482b70e4209a4099827d046226cc2258a6d137e029c4ee8215042636741d081cd050a1eec11f87e50e6200640af8759099a069211fcd030bd104e612585730b82439c190827505b20ef407483f902560b440188307064a08fc14082b71e6607346ce89bf127204e491e42818e424a4a11fc3250ae617048738321077a0b4407485e906f608fa13ac00704ea089c69d839e84eb001c11385d303e5093e80482268497001c3ee8227220e07ca0cdca89044d008639084cb04e9001e18387dd004217a40f980c9056e1c840cd8609044e207412581770642001c17788a501d212d430482b709761d3c0728325039a1692123c9f9137d001e06481f3000e066c18382b70c12207439082931186228c2748c6b05c60b7c12381ba84970c1c06482b7033618243f087e300421c840f982931186001c451814682971ddc192404d8b82230c32d8f6d0a4201320a3cc6b0ae619ec2e08031056e343417182df06ba0b840a582a7149226440dd8f6d145a13a42f2804d8946051c026419b860e032415b872103e60a4c4618007004217a46358849033610c412580310ae6170433d82271b66228c65d82e305be0b840a9814b0a860a9c0dd88f509d2104455a424b871e066a0ddc2df05de0b8c1a88294833707cc01085e9031a089c0ccc8f906de007c6d9418d8072212418380c9056e1c840f982931186001c01088a302a731ac2b9867b0b8200c415b82e305be0d74170814b054e29546f29011099613440cc414b85c248c207dc1bb044d0266177838b1f5a052a043c543010e1f2a003c00703e5020e1dd83a880870e34125400791460a4c00382cf06ea00e4190888f110600842f48c6b1a1a0b8c16f834b01f615cc186819b0cf6363c04a80a50106063452a82d901d228c451e86d92546228470283610c060c9402182b7091e11e426184d10996054c17780990f32144a07dc22701f60b0416c820b85ee080645280e881f722940954007875a001c2b980210bd203a409582f705b20b0411340078ba2001c07082e081ef0ab4192408986fa03ec1514007800e07ca043c24f21fe0ec2003c8a306ea00e4190888f111a220c44480210bd231ac17182df044e0ecc16c81f3052619ec0448a31134228f42f086030c0e021c2aa8479114a03a40958301065e0cdc1ed8007059236cc27684ef064a360c3044089852619ec078888f11120c1c68689f11492295432f865b1ff2017404487b90f7e)))) (q (q (ReplayFast.packedGroup 6 0x3a2a010c69d03e641844518053063e0eec009810d06420084074405383e6059c0f988fb0d3a3ff48308293002600bc19080e905c6171c02988a118a21fdc63187fd056e058403a90e7017e231c1fc8639055d014e190906107761a74009804f821a0086149830711860b8c2e382d905ee0bbc68688fb03520b3c069802121f6282c2c383f91c2606044e689d30d7e276c4dc83a307423dd40908255047500860698293060e230c2e382d905ee01d401083aa806f231c873403584be05b40fb9100805317b405c84b70e824402009c3ad011a004c01b869d11e200d401481f30526453c83081290a06136c8ee853b0776282c3ee85650a8603a417f830706f6023a01fc5b7216220ec3eb4013875a014c01a801311f607ca009c09d0c12014c01a808d0bd203a419083130166004c70686a7119e056c192825705aa41f445081cd051a0adc38c806f089d004e05d8c6b0c123d44171801309ea00fc17782930be6228424782b71f5a3d146e74013a2e62364263804f01760dcc83e81fb002644e2059c09d00a600d4189829318d618240748321059e02f433c80b2817b0274029803506260a4c0748321017a439c45180c3859e0b8c1a585c705be384a05ec3db13ce03bc26387ff0ffa09fc0dc80bd065205ac47381e7025e121c2f988a3094e0bb204ed14f03e5014e04680e900520c1c035837b03e60a4c8a780530d3a441c830812911f6282c0e583bb09ea04ac2a185690aca023c05d831c811f0c841fc88c31a1a0b3c7c286290c6a0b8c177858706d6273400b842913b629ec3e484c502b20e8a029c1f3229e18240358307011a17a40748321005231ac02986791c1a0fac04780f101760404192825705aa030c274863d20fa17c40e6848f0e7629a453089a7126e2a3411a8d531bb2089401385990139030e304832505aa095c14982ef1aca2a5452c8a6f1bdd023e029867918d607cc8a78609052603a419080b3059d014e0f9914f011a01ac18381cb011e02ec061803f00a60152061d15305c631ac8a7860905de247c1d5408f811a07cc8a781cb18d6182414980e906420b3c0d080e105c60b7c10c85c70326290c2d0897705de092404a805300aa12c42f9408d83e60f042e9808d058202f4663918511b212dc0e4403f896207ba014c3ad03e600a4150809b22a200fc17782e30a0631ac19080370176040470685f3091e08e416f808f0526453c73e860906ee28fc51e8dd1142e29546e780fd056d00de136836680530a8404d80bb020238342f9810309ea12ac063834f064e079c014811707764544281823905be030c01f808f01d231ac17182ef0256439c01c833303e60a4c8a788c70c120ddc1d1803713c1040e150834f1a3904061f5821c81fb0bbc2d0829314de1be433c84450be61f74035854b027d00de2d08cab14b229bc37c8679032e17cc085848f006d030e1ed8d1c81370a8c190408f8542043c0fa82a280f31ae40d7405187fe04d2019cc6b06421824183806b056e0b3c177881d1ace2a3454a8a7b14b200cc6f54047983a343463585e9060e01ac15b881d022901163b88a9a805f000c006c2dd06fa0144175804501360d3c113890d016a00340d8814d063632ec0238078801b038416f837d05ba026c0228051044e0054183800d118603a416c82f706a200bc15b81bb020202840f9402f86fa0b740228051044e030c41781f2801b089c486801505d60dec390879b028a0adc6db802f1caa0034084918880130bac03389010012023c3cd87a70f1e0dec15b81bb0692098418d40e7921a114c751842f11b60d0c55f4051844e0df40288cbb016f00ac0f9405186fa099c06480e70d4a15cc1c485c1006201441be82dd0136011407e80b718d6182407482d905ee343415b81030226439c46381f302f6228c2f4827905c60b7c170871905123f0c199809389a2024a089c37d07aa370a081c2b70d4a15cc1c485c1006219e42a18c6b01d20b6417b837d060e01ac40e8721118626cc4c88a4914fa37ac081807703e5040e29088c300d61f0c51685c11a1a439c12a8251029e0a6c00c86b90bca03e437383c502a9039e02288d2816f243c0738141016e16b465d40fd83e6089c1be88a1056e01dc14990e7118e089c022837d05e615cc30480fd18d619ec17786210b8223f41ab80e905b20bdc686877506da17a40b8802b077632ec642856706560c1c134881d0e4229b43ad89b306620e140e240fd808a0df404d82dd0702039a07dce2501f61c8c0de40fb9c4a1d6c3ac821501f9039e487923511b60b9470540b5801a02d2022c37d05ba026c022822701a30bac674890d01f5026e074819b05b1011602281f280c3036c06c8024809334340d280250136057a022c2270526228c17185c701a2011417780e905b20bdc304807506fa23f402484e5068e0dec461898f14e23e941d5404986fa0a4c068804506ee0bbc07482d905ee17a43ee857315360c1c6da802a808b0b6406885e900ea1f7407482dd06fa0d3c27481f3052601146358061060e203c1bd81030bee228415d80490ae6039c65d802a8093182415b881d11860bdc68685d10b8219ec1348991136a22447be90ab14da297c4fd849f092e01240718e250e72283419a811b0b8a073a081c1f30526018418388c301a20dec407834f06fa0b740228c6b01d20b6417b86090bd2) (ReplayFast.packedGroup 6 0x3a42e083211a1a00c4183837b1186013c873812b01da0a5c4da898f2462081410480d913f6080c24f8032809f07cc149830711860dec0358093064a026c17180990bd20274635800d0ae619ec2e080e9064200e416f822b059e343401880110c12095c1ac8497012a27fc4c889b50512294c5468a5f13f6036c7fc8225009e016c32d409585aa0c0c18081cf036624f401380a9039a076c7f08047012a14ca054c30b0e71024e2f482e3013231ac0f98293001a15cc33d85c101d20c8401c82df04560b3c686803101920adc38c80af00ce182415d80a921ce04ac46383f901262cc2054c37f03e60a4c00683db015203bc92691b906461f7404581310736079c08280ac815f17a415b8719013231ac0f98293001a15cc33d85c101d20c8401c822b059e3434018806b060e230c05490e7025604cc1fc80cd14a2096422086f481530adc1bf85e903e60a4c006857318d619ec2e0803107b600448dc8323057602540e685e514ca326a04ecc6b03e60a4c00685730cf60b8c16f8a5b0755026607481f3052600342b985c10642343401888fb1a76136c2e980970a761f742f4830706f6003c46190e702560fe44ff8991136a263c4e68a2d13f6061404c809b064a095c73c8297040a08241018f7d01b200ca04cc00d0ae607cc04b83071a7618242e985e906f600c414988c30b8223ec29d800f0256264452f80e921ce27fc4d98a7d14da28ec26d87dd1a1a0c2411680c9056e0aec6538585103a389485988c90e72035c12881e0812f23ec0e1408f8ace05ba008c1f3001a0792007c4db11f60a4c1ed88d71c160a441a29047076e107c0078010811b1a1426f40558b8232bc02a404f8e361f9c027405593fa17940408f6c809f076c39c40498fee234c65481690faa1f4c1478c8500a9011e7fc815f0d0a3cd2019c497003a06f412e868305ae3db2016c5c10d063822014c7d907260a6415940258a420092011d0e700460ab43c48363064900860d781a502e6069c24f90b2802f259c0d283ff01b9004e2e0849f1be5003600688f1002e097c00981f300ce0d9c4528b5b005e228445182931a6e01d408680e9064217a487382e3059e0adc1fc88c70e320daa00bc00d0072005c0f9800d11e2004c34e9061075e18d407f85f5096a087c1cb83ef0b66058438b401783e60034009832100721a7483088a30776229402780e8801b004c010800d064207cc0cc8017096a00a43fb8d37037e23743ea402981d60adc304806b060e00b419284dd151e1b648b28200802f004c010800d03e6066400b87f71142228c15b82ef0c120a4c63582d905c60b7c2e39001016228ec51f867919c2285c0418dcf091e1d3c0e688a5005e049c2f9401785de008400681f3033218241498c6b00260b64190806b060e230c00b90e7077a032415b87750e4220746b38a8d13b629ec00f828b1bd6232401d85210a3a094c1288255033e19fc08e804912b5005e0f98293060e230c03582ef004200340cc860918d6004c16c8d0d072a032415b8775123e20740198d6705c62a3c546862f147a29ec0148deb1192383404c801704ee03a415282f70426070402384d8810f36ec4b2406f812e032c07a403b9a1a01ac183881d01f100361d6800c803f231c08f8150801b032415b801303e60b64190800d21ce008463585e9052601d42e8802f026e0c9400f82bb0c1237bc15b80e921ce0be401f83f90e320ef44638d0d0b8e4164099844b13fe0a5c13e89ed137e084c536814901b20b6c18c8ce701522584166401f81d2004c01785e90e320b6487382f906420a4c03a88f91a7e007c4fb8ce91bce058445188c705c6030c0dd85c70076031c14b405387f63d8a023c223135900360f988a3001900d60ab86fb0df219fc01a403f815e31fc126403582e601e2006c1f3019e004c16c80750042174402984e906420b8c006803f0c260d2c0648047006a097c4678e0d04ca07dc0ce842d083900fe01082df03e6033c1718c6b0bd20c8402984e900260b6414980750ba2228415b82bb008e082c01f82010b8e28ec30184cf194e39f452989cd04be1c6468684e90ba20b0c126821902920fdc02882cf03ae281431e81f7038e170c0ce403f8ba20084009807503e60b64067805309d20c8417188a1008e17a415b82bb05be080400982d9019e1824530824306420084635820b0e320a4c2e38d0d007e3fc46ea8a43147a209441189d514aa3b3402f81af0cfa19fc0b9403f80260b64067860914c2090c12f871918d60c8468682930986134403782cf0c7a07dc24580351b2a0c9470686a70d4a233c0e6804104ca00fc0f485150a1e08f42f58fa280df171c0518d7f01a619f433f8a4302be27540f840478bd20adc38c82bb0526171c3048c6b1a1a01ac18380471186207426884cf00de13644c789b31efa29b45468c7514fe430c52480e307221c7c079406f860e182415b881d229a0a4c461806b0e32343417b82fb05fa03a40d981cf0836280c4cd806f14da2a340718225042d01be5308a7b1a72021c250405f8dea1bc4031859f02ad014e0f980cf00260b64149802106ee0d44686832105de17a463582e30c120b7c02983aa801b0a4c452800c80a7171c2d08fad09961c64058805f1476375433e8a61104a208c121815680430eb434e81f320c23ff447d88a300a633a40b080210c6a)) (q (ReplayFast.packedGroup 6 0x3a4190802f006e18240088031072a006a011c00111e60bdc0b9827112d201440d781a101be083c19d401b860e230c2e082f70cf600cc4798d0d0e56006c0da80a5013e009439087270e520adc0de81cf12fa00f44e68a5300ba018c04080230bee00ea01ec2f70b8234346578ce1009a17846ce8faf091e07346598324807719ec36d8d0d05c60b7c5638041149228ec5298a310329009617b85c10cf60c1c00d81b5013e230c03588f31a1a263c4d98891007629fc4f88a55139201740318d9d1faa09ec0e983ff004a0afa00dc8c30b820bdc33d803311e634341e3803b0e4e1ca402485f7009a25c44e689ef14a60174031801b007a3c0c5168a3713f2272416380550b3e147437d8661086a021419f405582e6068c02881af132e0cf410481e2809b230c2e08caf13fa3c0c2f281bd04d625f40bc40498b820bdc33d803311e61b6c68682e305be012402e8dad020d012633d82f70b8201044e68a3b14a603142cf9010808332bc02a8f0303a900ee46185c105ee19ec01988f31a1a26cc4da889124620ad45248a55126a275402e80631e06179401d85f7004625ec0b9851d02f100ee33d85c10bca1b6c68682e305be29bc046804c806f004400781f3052631ac47d83df0afe381c01480e9064207cc63588fb00220f7c87383f90afe0eec1498037001e0b6417b802f0c1200342b985c100620c1c06482b70e42263c118827d14fe029c01d403f8b82230c39092311122123c4e492b10ea100f60e78022806b206c62140298fee01247fe85b910760a3c014402392d206bc06f82328043004400781f30fee20dc0438f1a803706840378189037a073c0d680230b321be2008c1f3001a0044032801118d600e42f4800d0ae60c840f9800f05b20a4c01880c900362124033818d060e00844e68a53075a00bc46182b70cf6170454987191a1a03a417b824d131e2244019923114fe272424f828b007a07ac01a402183e6006c03383070192003c16c8293001a229400ec2b701d20bdc13440138fd2127c4688012803707cc0068293001e0b6419085e9002200e463580c90c120aec45282b70ae619ec2e08d0d006203a401782f7007e00cc00d8a5300ba018c0d2801d02be00845328012803b090c4ec803c803715cc2e082f7006600fc38c8d0d00622984657826904520b2c1218f030bc20ef40d3801d003626a4109825b12b900ce05383c9036900460f988a503e60a4c00685730b8217a41908d0d001e0b6401880e9005e0bdc01987b500ce2284008860905760adc8738037007e1c644c889b307f20ef452f89bf13ba0c646ef83a11aa2027c7b5826f1352069a019c1f3001e0b6407482f7005e0a4c00685730b8217a4190803100d60c1c1bd88c30082032415b8269008a26444c789cd05de297c4df8a7f049a344c6a8803d05160c9445182b70c2600342b983211a1a003c16c803105c60d4c76680210c1240c401985b30259013e1de88c301d20bdc2e08d0d05c60a5c11885fb0bb20332020c1f305260c1c461837b00d6003c16c80e905ee00bc00685730b8217a41908d0d0062032415b8269132226d44c789cd145a26fc4fd8a7f049a00b4009828b007a057c0b981f1034a01440ba80d502fa0cf4331821304d500f60ef83c71b3900ce0f986c90849004647d8182801f07cc0068011001e174c032400f875a004400681f3001e025c032400f8bd2004430981f3052600342b985c1006201ac183837b1186032415b800f21ce04ac09d8133136a263c0228a8b13f629fc177803306d200e4635804106fe19ec01e88f9221a1544047839a807b0adc46185e91a1a182415d881d19262154371814e806707cc149800d0ae61704064837b060e230c018800f0256263c53f89b513f60adc1348a6d0266297c873806b0bd200446868d3b01c2182415d82e3103a42cc6d08c930bae17e40a7400f802200340f9806511f634ec29d800e804f123c11b40238d6e01e2008c1f3114607cc45282e303e60a4c00685730b820c84686803101d2026401c8c6b05be19ec11582cf004e0044873812b118e0fe401980670c12228415b82f5054e0bbc156808900460c9412c89cd13a613543928caf13fa29641df808d04ba3db2019c1f305260b8c04c80270022439c463812b18d600342b9867b0b8203a4190803905be08ac1678031060e032415b8721050203dc0dd401198d607cc149800d0ae619ec2e080e905c60c8401c82df04560b3c1ed80110592182404d832505aa00cc3fb80ef007a228404581cd056e1f4c038820d02961464669822f07ee267c4ce89fd18aa36ac32d403398d607cc149800d0ae619ec2e080e905c60c8401c82df04560b3c1ed82c9064a0044304806b060e032419c82b6804f0b8c04c8c6b03e60a4c00685730cf61704074832100720b7c1158d0d006217a404e809301360c9401980670c12095c06482b70e3208341d3804f004e04aa027c2b7041a19ec2e08d0d007e013c3f5805f14aa28c44d085e10e6a0cb2027c2b7007e0b8c33d83a7041a1c6416a85c104560494411806d009e2bb406d8061034a074449d8316809f0b8c33d82b7074e1c642e08d0d06ba09644ff8991051248c452a8401133e297c06c849f1ff207fa013c303060202540d987eb1276011c01381f88067024c192809b0bd207cc149800d0ae60b8c04c8c6b0cf6) (q (ReplayFast.packedGroup 6 0x145448007002e000a003c0051a76000e0008005121e000c003869d01564254168832505b217a41a390e705f2002c304800d1f12171c07082e2800f00040028edf000e17a4001825700d60c1c0f980e111420b8c4528012800f000400a85e906f60044183806b0ae60b642e088c303e6000c19288a5114203a406082b6800b001400381f3000233140074007800a001c0f9800107ca36cc0074007800200141f28007002a02da003c573006200141d68001060e0dec0f98293001e328c45180070b82230c67482df05c20f8c1544005875a000c000802f064a0b6400281f311fa05dc1ab8cc5000e0d1c2f486090056439c0ee884107764212002c003000200140f988fd000e0024183801511420f5c0bd82bc801315cc0f982930b82001401882d9075a03a417b8003064a230c0048609125e0eaa004c293118600040b882d9075a03a417b88a3100236cc4508cbb056e159c3a487210f3206ea003c077000100162b9803105b231ac0018325075a03a468680010bd207cc149867b0b8222844518077056e0b8c16f90e7118e0762001c00100062a240008005000620043cd9027121a0bac0108c9d19762352001c005001234ec1d680050002002403d8003003e07cc03b8cc511422d6c2f48007060e0bbc2b98045056d002600280e1075a006400482e28033000402c8018801301d400283ad00060e0c2e380e1000207cc16f830706f60b640748077198a230c17b82e105520344004401980020bac48683e506f232f40b1845d153a061c67480e700020bac48687a7193a02d465d81ec80230004486801a80173314000400581c2000430482e300161cac0f98293151205dc0b88111001e028401585c7114a004465d83d50a8615742b390e71b760cac46382b700d60c1c390881d000a09440a3400b875a17a406482b70e320aec07082e31a1a182400080e9001601ac183881d03e60a4c2e388c3001e0b6401782f7002601d4854919513fe263c7be85d100ee134426789cd14fe439c1558fd904c628147c0401381d2003c16c82f7005e0a4c46185c70c120adc40e8719000200c42b9801d2152263c4488f7d14da133c63a89c9093e38946de801904360eec015400f80020f94015400b81d217a406482b70e320aec07082e31a1a1824000802303e60a4c00784e500ee171c63582df05c200c42b990e70256004c33d88c716620e9c154813313fe0a24268800b14be28b453680db01b20b64121802d0505008e15b82e30c12000417781650ae6003c63582df21450086000890d10023954752401f802a000200dc18f101233a40218d2a802f00041f280b68023000447e8b5b081e01ca007cedf00010036000890f0d3a4254055818f151213ec14e88e5197601a429c400183e6229400081f3001a0194008800f03e60a4c47d857f002e381c01480e90642005c87383f901920adc0f9800d0ae6003c017800105b20a4c01883070e42228c0274017802207cc47d83de8003004439581f3001e0b64149800d0002212403383ad060e03a446182f7002e00e445088a3056e1c840a9401783e6003c16c8001075a03a417b829300ce0c1c461801106de19e46d983bb100223e400685730b820c8401883df1c16439c14c8f33056e0a04120803e800b09cc3e1400183e6229430481f3052600342b985c10642343400782d901d200bc17b80370cf623cc00d800121ce0ef41fc81b5000a3b6c4e689ef14a635a476a80530892018c0d681a505a625ac02386b500fd000600d81f3001e0b64149800d0ae6170407482f7064200bc01b867b006618244798d0d00620e5400081b5013e00144e689ef1476294c546805d00c6008402582d304e211241ff805112f6280409188a3009623cc149867b00c61ed436d80e90b82343417182df20223d0c45082b7069a133c0e985251b3a091c32e400583e60a4c00685730b820c84008800f05b200c46578ce10bc2009c6ce4001803600dc007802f01d2182400f89cd13de28ec5298a8d064223cc0f98293001a15cc33d806300ba003c16c83c70f6a170417b80331a1a004439580250002001400b85f7114e008c15b859f027a1bec21a901c804b0c8447981f3052600342b9867b00c60174008800f05b21fdc04183c70776170417b80330db6343439580211e0628dc4e482c7039a015478d817f0a86167c3b6839b0df6057422182f110b200d403e4021864207cc149800d0ae619ec00887b5001e0b642e082f700661cac451801791e619ec031805d0db6170468682e305be028c7f68a6f2022011c02f80170b3e38f4158824d067a05cc0488857041229dc3c1401f802207cc00782d90642006c3fb8083078e0e543da8293001a15cc2e080e905ee00bc01b867b0066182447986db1a1a1cac0188caf1e0617842f2848f0622008407282b7003e0bbc24c849102e6068c0488191003226c4392821312ba096c02b82cd1ace29ac07d401f80221fdc3a4800f03e60a4c00687a1037e1324216855d083a0ed41cd401b83e6003c16c8293001a15cc2e080e905ee0c8401780370cf600cc30488f31a1a00c4183801b21ce0ef41fc81b51db6027c00f89cd13de294c76a80530892018c0d681a505a625ac02386b501be357a00fc3bd118619ec2e08caf13b627f400f83a104a20954129814f0d6e0ae200dc1f3001e0b64149800d0ae6) (ReplayFast.packedGroup 0 0x2270002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h60 h62 h63 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2790,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3629,Z898,Z898⟩,⟨Z1540,(R Z4139 u63 63),Z1540,Z1540⟩,Z2188⟩,⟨⟨(R u1 Z373 1),(R u57 Z2917 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3808,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨Z561,Z3299,Z561,Z561⟩,⟨(R u57 Z1231 57),Z3986,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1837,Z2467⟩,⟨⟨Z709,Z3451,Z709,Z709⟩,⟨Z1416,Z4068,Z1416,Z1416⟩,(R u71 Z1991 71),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2810,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3666,Z931,Z931⟩,⟨Z1578,(R Z4155 u60 60),Z1578,Z1578⟩,Z2234⟩,⟨⟨Z433,(R u123 (R u121 Z3036 121) 123),Z433,Z433⟩,⟨Z1110,Z3840,Z1110,Z1110⟩,Z1715,Z2369⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨Z1312,Z4020,Z1312,Z1312⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨Z758,Z3510,Z758,Z758⟩,⟨Z1450,Z4086,Z1450,Z1450⟩,Z2028,Z2689⟩⟩,⟨⟨⟨Z187,Z2854,Z187,Z187⟩,⟨Z997,Z3722,Z997,Z997⟩,Z1599,Z2266⟩,⟨⟨Z469,(R Z3104 u122 122),Z469,Z469⟩,⟨(R u71 Z1152 71),Z3914,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,Z2395⟩,⟨⟨(R Z630 u69 69),Z3359,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1346 u59 59),Z4036,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1902 u69 69),Z2579⟩,⟨⟨(R u1 Z804 1),Z3564,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1484,Z4102,Z1484,Z1484⟩,(R u57 Z2070 57),Z2721⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2896,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3776,Z1035,Z1035⟩,Z1625,Z2301⟩,⟨⟨Z501,(R u123 Z3244 123),Z501,Z501⟩,⟨Z1194,Z3950,Z1194,Z1194⟩,Z1784,Z2439⟩,⟨⟨(R u70 Z673 70),Z3413,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4052,Z1389,Z1389⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨Z866,Z3595,Z866,Z866⟩,⟨Z1518,(R Z4120 u60 60),Z1518,Z1518⟩,Z2138,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3641,Z903,Z903⟩,⟨Z1561,Z4143,Z1561,Z1561⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z385 1),(R u57 Z2925 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z3823,Z1079,Z1079⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨Z569,Z3303,Z569,Z569⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,Z1842,Z2476⟩,⟨⟨(R u71 Z721 71),Z3469,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4073,Z1420,Z1420⟩,(R u71 Z1999 71),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2819,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3690,Z949,Z949⟩,⟨Z1583,(R Z4159 u60 60),Z1583,Z1583⟩,Z2250⟩,⟨⟨Z443,(R u123 (R u121 Z3040 121) 123),Z443,Z443⟩,⟨(R u7 Z1120 7),Z3865,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2376⟩,⟨⟨Z607,Z3325,Z607,Z607⟩,⟨(R (R Z1320 u89 89) u122 122),Z4024,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1879,(R u57 Z2506 57)⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,⟨Z1457,Z4090,Z1457,Z1457⟩,Z2043,Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2859,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3737,Z1001,Z1001⟩,Z1609,Z2270⟩,⟨⟨Z475,(R (R Z3129 u62 62) u63 63),Z475,Z475⟩,⟨Z1158,Z3925,Z1158,Z1158⟩,Z1752,Z2416⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,Z4040,Z1365,Z1365⟩,(R u6 Z1914 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3570,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1493,Z4106,Z1493,Z1493⟩,(R u57 Z2078 57),Z2725⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2901,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3783,Z1043,Z1043⟩,Z1633,Z2311⟩,⟨⟨Z507,(R u123 Z3255 123),Z507,Z507⟩,⟨Z1204,Z3959,Z1204,Z1204⟩,Z1799,Z2444⟩,⟨⟨(R u70 Z679 70),Z3424,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1403,Z4056,Z1403,Z1403⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨Z875,Z3611,Z875,Z875⟩,⟨Z1523,Z4124,Z1523,Z1523⟩,Z2143,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3652,Z911,Z911⟩,⟨Z1565,Z4147,Z1565,Z1565⟩,(R Z2218 u105 105)⟩,⟨⟨(R u65 Z405 65),(R (R u57 Z2929 57) u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3829,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2360⟩,⟨⟨Z577,Z3307,Z577,Z577⟩,⟨Z1286,(R Z4012 u62 62),Z1286,Z1286⟩,Z1848,Z2484⟩,⟨⟨(R u71 Z729 71),Z3483,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1424,Z4078,Z1424,Z1424⟩,(R u71 Z2004 71),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2838,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3710,Z975,Z975⟩,⟨Z1587,(R Z4163 u62 62),Z1587,Z1587⟩,Z2258⟩,⟨⟨Z453,(R u123 Z3084 123),Z453,Z453⟩,⟨(R u7 Z1130 7),Z3875,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1730,Z2381⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨Z1327,Z4028,Z1327,Z1327⟩,Z1884,Z2554⟩,⟨⟨Z784,Z3524,Z784,Z784⟩,⟨(R (R Z1476 u89 89) u125 125),Z4094,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2051,Z2697⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2875,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3758,Z1013,Z1013⟩,Z1613,Z2274⟩,⟨⟨Z481,Z3204,Z481,Z481⟩,⟨Z1174,(R Z3934 u60 60),Z1174,Z1174⟩,Z1763,Z2422⟩,⟨⟨(R u6 Z651 6),Z3384,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1376,Z4044,Z1376,Z1376⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨Z849,Z3577,Z849,Z849⟩,⟨Z1509,(R Z4111 u62 62),Z1509,Z1509⟩,Z2117,Z2736⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z2906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3789,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z527,Z3264,Z527,Z527⟩,⟨Z1213,(R Z3974 u60 60),Z1213,Z1213⟩,Z1809,Z2456⟩,⟨⟨(R u7 Z691 7),Z3433,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1407,(R Z4060 u60 60),Z1407,Z1407⟩,(R u7 Z1962 7),Z2650⟩,⟨⟨Z882,Z3616,Z882,Z882⟩,⟨Z1529,(R Z4129 u60 60),Z1529,Z1529⟩,(R (R Z2167 u105 105) u122 122),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3658,Z925,Z925⟩,⟨Z1570,(R Z4151 u62 62),Z1570,Z1570⟩,Z2227⟩,⟨⟨Z425,(R u123 (R u121 Z3026 121) 123),Z425,Z425⟩,⟨(R u70 Z1100 70),Z3833,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2365⟩,⟨⟨Z586,Z3315,Z586,Z586⟩,⟨Z1292,Z4016,Z1292,Z1292⟩,Z1852,(R u57 Z2490 57)⟩,⟨⟨Z745,Z3496,Z745,Z745⟩,⟨Z1431,Z4082,Z1431,Z1431⟩,Z2019,Z2685⟩⟩,⟨⟨⟨Z161,Z2844,Z161,Z161⟩,⟨Z981,Z3716,Z981,Z981⟩,⟨Z1595,(R (R Z4167 u62 62) u63 63),Z1595,Z1595⟩,Z2262⟩,⟨⟨Z460,(R u123 Z3088 123),Z460,Z460⟩,⟨(R u71 Z1144 71),Z3906,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2386⟩,⟨⟨Z622,Z3341,Z622,Z622⟩,⟨Z1339,Z4032,Z1339,Z1339⟩,Z1892,Z2563⟩,⟨⟨Z790,Z3540,Z790,Z790⟩,⟨(R (R Z1480 u89 89) u125 125),Z4098,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2061,Z2703⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3762,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,Z2291⟩,⟨⟨Z490,(R (R Z3209 u122 122) u125 125),Z490,Z490⟩,⟨Z1186,Z3942,Z1186,Z1186⟩,Z1774,Z2434⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z4048,Z1381,Z1381⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨Z856,Z3589,Z856,Z856⟩,⟨Z1513,Z4115,Z1513,Z1513⟩,Z2130,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z2910,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3801,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨Z552,Z3292,Z552,Z552⟩,⟨(R u57 Z1223 57),Z3979,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1825,Z2460⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1412,Z4064,Z1412,Z1412⟩,(R u7 Z1976 7),Z2657⟩,⟨⟨Z892,Z3620,Z892,Z892⟩,⟨Z1535,Z4133,Z1535,Z1535⟩,Z2175,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z3632,Z899,Z899⟩,⟨Z1545,Z4140,Z1545,Z1545⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2918 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3809,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨Z565,Z3300,Z565,Z565⟩,⟨(R u57 Z1232 57),Z3991,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1839,Z2468⟩,⟨⟨(R u71 Z714 71),Z3452,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1417,Z4069,Z1417,Z1417⟩,(R u71 Z1993 71),(R Z2671 u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2812,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3668,Z939,Z939⟩,⟨Z1579,(R Z4156 u62 62),Z1579,Z1579⟩,Z2236⟩,⟨⟨Z434,(R u123 (R u121 Z3037 121) 123),Z434,Z434⟩,⟨(R u7 Z1113 7),Z3841,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,Z2371⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4021,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z760,Z3512,Z760,Z760⟩,⟨Z1451,(R Z4087 u60 60),Z1451,Z1451⟩,Z2034,Z2690⟩⟩,⟨⟨⟨Z188,Z2855,Z188,Z188⟩,⟨Z998,Z3724,Z998,Z998⟩,Z1601,Z2267⟩,⟨⟨Z471,(R u57 Z3122 57),Z471,Z471⟩,⟨(R u71 Z1153 71),Z3915,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2410⟩,⟨⟨Z633,Z3372,Z633,Z633⟩,⟨(R Z1347 u59 59),Z4037,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,Z2580⟩,⟨⟨Z814,Z3566,Z814,Z814⟩,⟨Z1486,Z4103,Z1486,Z1486⟩,(R u57 Z2072 57),Z2722⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2897,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3778,Z1037,Z1037⟩,Z1626,Z2302⟩,⟨⟨Z503,Z3245,Z503,Z503⟩,⟨Z1198,Z3952,Z1198,Z1198⟩,Z1786,Z2440⟩,⟨⟨(R u70 Z674 70),Z3415,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,Z4053,Z1392,Z1392⟩,(R u70 Z1946 70),(R u123 Z2625 123)⟩,⟨⟨Z868,Z3596,Z868,Z868⟩,⟨Z1519,(R Z4121 u62 62),Z1519,Z1519⟩,Z2139,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2796,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3642,Z905,Z905⟩,⟨Z1562,(R Z4144 u60 60),Z1562,Z1562⟩,(R Z2195 u59 59)⟩,⟨⟨Z391,(R u57 Z2926 57),Z391,Z391⟩,⟨(R u70 Z1086 70),Z3826,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2357⟩,⟨⟨Z574,Z3304,Z574,Z574⟩,⟨Z1275,Z4003,Z1275,Z1275⟩,Z1843,Z2478⟩,⟨⟨(R u71 Z723 71),Z3470,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,(R Z4074 u60 60),Z1421,Z1421⟩,(R u71 Z2000 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2834,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3696,Z950,Z950⟩,⟨Z1584,(R Z4160 u62 62),Z1584,Z1584⟩,Z2251⟩,⟨⟨Z448,(R u123 (R u121 Z3041 121) 123),Z448,Z448⟩,⟨(R u7 Z1122 7),Z3866,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2377⟩,⟨⟨Z609,Z3327,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4025,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1880,Z2541⟩,⟨⟨Z777,Z3519,Z777,Z777⟩,⟨Z1462,Z4091,Z1462,Z1462⟩,Z2045,Z2694⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2861,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3739,Z1002,Z1002⟩,Z1610,Z2271⟩,⟨⟨Z477,Z3198,Z477,Z477⟩,⟨Z1163,Z3927,Z1163,Z1163⟩,Z1754,Z2418⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 Z1367 123),Z4041,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1915 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3572,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1505 u62 62),Z4107,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R u57 Z2080 57),Z2726⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2902,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3784,Z1045,Z1045⟩,Z1634,Z2317⟩,⟨⟨Z510,(R u123 Z3256 123),Z510,Z510⟩,⟨Z1207,Z3965,Z1207,Z1207⟩,Z1800,Z2447⟩,⟨⟨Z682,Z3425,Z682,Z682⟩,⟨Z1404,Z4057,Z1404,Z1404⟩,(R u70 Z1951 70),(R Z2643 u113 113)⟩,⟨⟨Z876,Z3613,Z876,Z876⟩,⟨Z1525,Z4125,Z1525,Z1525⟩,Z2161,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2802,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3653,Z913,Z913⟩,⟨Z1566,Z4148,Z1566,Z1566⟩,Z2223⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2954 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3830,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2361⟩,⟨⟨Z578,Z3308,Z578,Z578⟩,⟨Z1287,(R Z4013 u63 63),Z1287,Z1287⟩,Z1849,Z2485⟩,⟨⟨(R u71 Z730 71),Z3488,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1426,Z4079,Z1426,Z1426⟩,Z2005,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3712,Z976,Z976⟩,⟨Z1589,(R Z4164 u63 63),Z1589,Z1589⟩,Z2259⟩,⟨⟨Z454,(R u123 Z3085 123),Z454,Z454⟩,⟨Z1132,Z3881,Z1132,Z1132⟩,Z1731,Z2382⟩,⟨⟨Z616,Z3335,Z616,Z616⟩,⟨Z1328,(R Z4029 u60 60),Z1328,Z1328⟩,Z1886,Z2559⟩,⟨⟨Z786,Z3531,Z786,Z786⟩,⟨(R (R Z1477 u89 89) u125 125),Z4095,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2054,Z2698⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2876,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3759,Z1019,Z1019⟩,Z1616,Z2276⟩,⟨⟨Z484,(R (R Z3205 u122 122) u125 125),Z484,Z484⟩,⟨Z1178,(R Z3936 u62 62),Z1178,Z1178⟩,Z1768,Z2424⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,(R Z4045 u60 60),Z1377,Z1377⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨Z850,Z3578,Z850,Z850⟩,⟨Z1510,(R Z4112 u63 63),Z1510,Z1510⟩,Z2124,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z2907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3791,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,(R Z2326 u125 125)⟩,⟨⟨Z528,Z3284,Z528,Z528⟩,⟨Z1214,(R Z3976 u62 62),Z1214,Z1214⟩,Z1820,Z2457⟩,⟨⟨(R u7 Z695 7),Z3434,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,(R Z4061 u62 62),Z1408,Z1408⟩,(R u7 Z1965 7),Z2651⟩,⟨⟨Z884,Z3617,Z884,Z884⟩,⟨Z1530,(R Z4130 u62 62),Z1530,Z1530⟩,(R (R Z2168 u105 105) u122 122),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3660,Z926,Z926⟩,⟨Z1573,(R Z4152 u63 63),Z1573,Z1573⟩,Z2228⟩,⟨⟨Z427,(R u123 (R u121 Z3027 121) 123),Z427,Z427⟩,⟨(R u70 Z1102 70),Z3835,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2366⟩,⟨⟨Z587,Z3316,Z587,Z587⟩,⟨Z1293,Z4017,Z1293,Z1293⟩,Z1858,(R u57 Z2493 57)⟩,⟨⟨Z749,Z3500,Z749,Z749⟩,⟨Z1437,Z4083,Z1437,Z1437⟩,Z2022,Z2686⟩⟩,⟨⟨⟨Z162,Z2846,Z162,Z162⟩,⟨Z990,Z3718,Z990,Z990⟩,Z1596,Z2263⟩,⟨⟨Z463,Z3095,Z463,Z463⟩,⟨(R u71 Z1146 71),Z3909,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2387⟩,⟨⟨Z625,Z3351,Z625,Z625⟩,⟨Z1343,Z4033,Z1343,Z1343⟩,Z1895,Z2564⟩,⟨⟨Z792,Z3546,Z792,Z792⟩,⟨Z1481,(R Z4099 u60 60),Z1481,Z1481⟩,Z2062,Z2704⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2885,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z3763,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1620,Z2297⟩,⟨⟨Z493,(R Z3210 u122 122),Z493,Z493⟩,⟨Z1190,Z3943,Z1190,Z1190⟩,Z1775,Z2435⟩,⟨⟨(R u70 Z667 70),Z3403,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4049,Z1383,Z1383⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z858,Z3591,Z858,Z858⟩,⟨Z1514,Z4116,Z1514,Z1514⟩,Z2132,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z2911,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3803,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2330⟩,⟨⟨Z553,Z3293,Z553,Z553⟩,⟨(R u57 Z1225 57),Z3981,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,Z2461⟩,⟨⟨(R u7 Z703 7),Z3443,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4065,Z1413,Z1413⟩,(R u7 Z1977 7),Z2659⟩,⟨⟨Z894,Z3623,Z894,Z894⟩,⟨Z1536,Z4134,Z1536,Z1536⟩,Z2177,Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2792,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3633,Z900,Z900⟩,⟨Z1546,Z4141,Z1546,Z1546⟩,Z2192⟩,⟨⟨(R u1 Z379 1),(R u57 Z2923 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3816,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1661,Z2340⟩,⟨⟨Z566,Z3301,Z566,Z566⟩,⟨(R u57 Z1234 57),Z3994,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1840,Z2470⟩,⟨⟨(R u71 Z717 71),Z3458,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1418,Z4070,Z1418,Z1418⟩,(R u71 Z1994 71),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2813,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3670,Z945,Z945⟩,⟨Z1581,(R Z4157 u63 63),Z1581,Z1581⟩,Z2238⟩,⟨⟨Z437,(R u123 (R u121 Z3038 121) 123),Z437,Z437⟩,⟨(R u7 Z1116 7),Z3854,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,Z2372⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4022,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z761,Z3514,Z761,Z761⟩,⟨Z1453,(R Z4088 u62 62),Z1453,Z1453⟩,Z2038,Z2691⟩⟩,⟨⟨⟨Z189,Z2857,Z189,Z189⟩,⟨Z999,Z3733,Z999,Z999⟩,Z1604,Z2268⟩,⟨⟨Z472,(R u57 Z3123 57),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3918,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,Z2411⟩,⟨⟨(R u6 Z635 6),Z3373,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1353,Z4038,Z1353,Z1353⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨(R u65 Z821 65),Z3568,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4104,Z1487,Z1487⟩,(R u57 Z2074 57),Z2723⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2898,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3780,Z1039,Z1039⟩,Z1627,Z2304⟩,⟨⟨Z504,Z3246,Z504,Z504⟩,⟨Z1200,Z3954,Z1200,Z1200⟩,Z1797,Z2441⟩,⟨⟨(R u70 Z676 70),Z3417,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1399 u60 60),Z4054,(R Z1399 u60 60),(R Z1399 u60 60)⟩,(R u70 Z1947 70),(R u123 Z2628 123)⟩,⟨⟨Z872,Z3598,Z872,Z872⟩,⟨Z1520,(R Z4122 u63 63),Z1520,Z1520⟩,Z2140,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3644,Z907,Z907⟩,⟨Z1563,(R Z4145 u62 62),Z1563,Z1563⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3827,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),Z2358⟩,⟨⟨Z575,Z3305,Z575,Z575⟩,⟨Z1280,(R Z4009 u60 60),Z1280,Z1280⟩,Z1846,Z2482⟩,⟨⟨(R u71 Z726 71),Z3472,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1422,(R Z4075 u62 62),Z1422,Z1422⟩,(R u71 Z2002 71),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2836,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3707,Z951,Z951⟩,⟨Z1585,(R Z4161 u63 63),Z1585,Z1585⟩,Z2252⟩,⟨⟨Z450,(R u123 Z3050 123),Z450,Z450⟩,⟨(R u7 Z1127 7),Z3867,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2378⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨Z1322,Z4026,Z1322,Z1322⟩,Z1881,Z2547⟩,⟨⟨Z778,Z3521,Z778,Z778⟩,⟨Z1468,Z4092,Z1468,Z1468⟩,Z2048,Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3741,Z1003,Z1003⟩,Z1611,Z2272⟩,⟨⟨Z478,Z3199,Z478,Z478⟩,⟨Z1168,Z3928,Z1168,Z1168⟩,Z1758,Z2419⟩,⟨⟨(R u6 Z648 6),Z3380,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1369 u89 89),Z4042,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z845,Z3574,Z845,Z845⟩,⟨(R Z1506 u62 62),Z4109,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u57 Z2081 57),Z2729⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3786,Z1048,Z1048⟩,Z1635,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z525,Z3257,Z525,Z525⟩,⟨Z1210,Z3968,Z1210,Z1210⟩,Z1802,Z2450⟩,⟨⟨Z686,Z3427,Z686,Z686⟩,⟨Z1405,Z4058,Z1405,Z1405⟩,Z1952,Z2647⟩,⟨⟨Z878,Z3614,Z878,Z878⟩,⟨Z1526,Z4126,Z1526,Z1526⟩,(R (R Z2164 u105 105) u122 122),(R Z2777 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3654,Z916,Z916⟩,⟨Z1567,Z4149,Z1567,Z1567⟩,Z2224⟩,⟨⟨Z421,(R u57 Z2955 57),Z421,Z421⟩,⟨(R u70 Z1097 70),Z3831,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2362⟩,⟨⟨Z579,Z3309,Z579,Z579⟩,⟨Z1290,(R Z4014 u63 63),Z1290,Z1290⟩,Z1850,Z2486⟩,⟨⟨(R u71 Z732 71),Z3491,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4080,Z1428,Z1428⟩,Z2011,Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3713,Z977,Z977⟩,⟨Z1590,(R (R Z4165 u60 60) u62 62),Z1590,Z1590⟩,Z2260⟩,⟨⟨Z457,(R u123 Z3086 123),Z457,Z457⟩,⟨(R u71 Z1139 71),Z3888,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,Z2383⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨Z1330,(R Z4030 u62 62),Z1330,Z1330⟩,Z1889,Z2560⟩,⟨⟨Z787,Z3534,Z787,Z787⟩,⟨(R Z1478 u125 125),Z4096,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2059,Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3760,Z1022,Z1022⟩,Z1617,Z2278⟩,⟨⟨Z486,(R (R Z3206 u122 122) u125 125),Z486,Z486⟩,⟨Z1181,(R Z3937 u63 63),Z1181,Z1181⟩,Z1769,Z2430⟩,⟨⟨Z656,Z3386,Z656,Z656⟩,⟨Z1378,(R Z4046 u62 62),Z1378,Z1378⟩,(R u6 Z1924 6),Z2604⟩,⟨⟨Z852,Z3579,Z852,Z852⟩,⟨Z1511,Z4113,Z1511,Z1511⟩,Z2126,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z2908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3792,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z550,(R (R (R Z3286 u60 60) u62 62) u63 63),Z550,Z550⟩,⟨Z1215,(R Z3977 u63 63),Z1215,Z1215⟩,Z1823,Z2458⟩,⟨⟨(R u7 Z697 7),Z3437,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,(R Z4062 u63 63),Z1409,Z1409⟩,(R u7 Z1971 7),Z2653⟩,⟨⟨Z886,Z3618,Z886,Z886⟩,⟨Z1532,(R Z4131 u63 63),Z1532,Z1532⟩,(R Z2169 u122 122),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2807,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3661,Z928,Z928⟩,⟨Z1575,Z4153,Z1575,Z1575⟩,Z2230⟩,⟨⟨Z428,(R u123 (R u121 Z3028 121) 123),Z428,Z428⟩,⟨(R u70 Z1103 70),Z3837,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,Z2367⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨Z1294,Z4018,Z1294,Z1294⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨Z751,Z3508,Z751,Z751⟩,⟨Z1440,Z4084,Z1440,Z1440⟩,Z2023,Z2687⟩⟩,⟨⟨⟨Z163,Z2847,Z163,Z163⟩,⟨Z995,Z3719,Z995,Z995⟩,Z1597,Z2264⟩,⟨⟨Z466,Z3096,Z466,Z466⟩,⟨(R u71 Z1148 71),Z3910,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,Z2389⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4034,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1900 u69 69),Z2565⟩,⟨⟨(R u1 Z795 1),Z3550,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1482,(R Z4100 u62 62),Z1482,Z1482⟩,Z2063,Z2707⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2890,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3764,Z1032,Z1032⟩,Z1623,Z2298⟩,⟨⟨Z495,(R u123 Z3242 123),Z495,Z495⟩,⟨Z1191,Z3946,Z1191,Z1191⟩,Z1777,Z2437⟩,⟨⟨(R u70 Z668 70),Z3405,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4050,Z1386,Z1386⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨Z860,Z3593,Z860,Z860⟩,⟨Z1516,Z4117,Z1516,Z1516⟩,Z2135,Z2753⟩⟩,⟨⟨⟨Z368,(R u57 Z2915 57),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3805,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2331⟩,⟨⟨Z554,Z3294,Z554,Z554⟩,⟨(R u57 Z1226 57),Z3983,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1831,Z2463⟩,⟨⟨(R u7 Z704 7),Z3445,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1414,Z4066,Z1414,Z1414⟩,(R u7 Z1978 7),Z2660⟩,⟨⟨Z896,Z3625,Z896,Z896⟩,⟨Z1537,Z4135,Z1537,Z1537⟩,Z2181,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2793,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3635,Z902,Z902⟩,⟨(R Z1559 u63 63),Z4142,(R Z1559 u63 63),(R Z1559 u63 63)⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z382 1),(R u57 Z2924 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z3817,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2342⟩,⟨⟨Z567,Z3302,Z567,Z567⟩,⟨(R u57 Z1235 57),Z3995,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1841,Z2472⟩,⟨⟨(R u71 Z720 71),Z3462,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4071,Z1419,Z1419⟩,(R u71 Z1997 71),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z3689,Z948,Z948⟩,⟨Z1582,Z4158,Z1582,Z1582⟩,Z2241⟩,⟨⟨Z440,(R u123 (R u121 Z3039 121) 123),Z440,Z440⟩,⟨(R u7 Z1118 7),Z3861,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2374⟩,⟨⟨(R Z604 u5 5),Z3323,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4023,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1456,(R Z4089 u63 63),Z1456,Z1456⟩,Z2042,Z2692⟩⟩,⟨⟨⟨Z190,Z2858,Z190,Z190⟩,⟨Z1000,Z3735,Z1000,Z1000⟩,Z1608,Z2269⟩,⟨⟨Z474,(R u57 Z3124 57),Z474,Z474⟩,⟨(R u71 Z1156 71),Z3919,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,Z2412⟩,⟨⟨(R u6 Z638 6),Z3375,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u123 Z1355 123),Z4039,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1912 6),Z2586⟩,⟨⟨(R u65 Z824 65),Z3569,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1492,Z4105,Z1492,Z1492⟩,(R u57 Z2076 57),Z2724⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2899,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3782,Z1041,Z1041⟩,Z1629,Z2306⟩,⟨⟨Z506,Z3247,Z506,Z506⟩,⟨Z1202,Z3955,Z1202,Z1202⟩,Z1798,Z2442⟩,⟨⟨(R u70 Z677 70),Z3422,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1402,Z4055,Z1402,Z1402⟩,(R u70 Z1949 70),(R u123 Z2629 123)⟩,⟨⟨Z873,Z3602,Z873,Z873⟩,⟨Z1522,Z4123,Z1522,Z1522⟩,Z2141,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z3651,Z909,Z909⟩,⟨Z1564,(R Z4146 u63 63),Z1564,Z1564⟩,(R u123 Z2202 123)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3828,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2359⟩,⟨⟨Z576,Z3306,Z576,Z576⟩,⟨Z1283,(R Z4010 u60 60),Z1283,Z1283⟩,Z1847,Z2483⟩,⟨⟨(R u71 Z727 71),Z3479,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1423,(R Z4076 u63 63),Z1423,Z1423⟩,(R u71 Z2003 71),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3708,Z973,Z973⟩,⟨Z1586,(R Z4162 u60 60),Z1586,Z1586⟩,Z2253⟩,⟨⟨Z451,(R u123 Z3083 123),Z451,Z451⟩,⟨(R u7 Z1129 7),Z3868,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,Z2380⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨Z1325,Z4027,Z1325,Z1325⟩,Z1883,Z2553⟩,⟨⟨Z781,Z3522,Z781,Z781⟩,⟨(R Z1475 u89 89),Z4093,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2049,Z2696⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2863,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3756,Z1004,Z1004⟩,Z1612,Z2273⟩,⟨⟨Z480,Z3200,Z480,Z480⟩,⟨Z1172,(R Z3933 u60 60),Z1172,Z1172⟩,Z1760,Z2420⟩,⟨⟨(R u6 Z650 6),Z3382,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4043,Z1375,Z1375⟩,(R u6 Z1920 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z847,Z3575,Z847,Z847⟩,⟨Z1508,(R Z4110 u60 60),Z1508,Z1508⟩,(R u57 Z2083 57),Z2730⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3787,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,(R Z2324 u105 105)⟩,⟨⟨Z526,(R Z3261 u125 125),Z526,Z526⟩,⟨Z1212,(R Z3973 u60 60),Z1212,Z1212⟩,Z1803,Z2453⟩,⟨⟨(R u7 Z688 7),Z3432,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4059,Z1406,Z1406⟩,Z1958,Z2648⟩,⟨⟨Z880,Z3615,Z880,Z880⟩,⟨Z1528,Z4128,Z1528,Z1528⟩,(R (R Z2166 u105 105) u122 122),(R Z2778 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2804,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3656,Z919,Z919⟩,⟨Z1569,(R Z4150 u60 60),Z1569,Z1569⟩,Z2225⟩,⟨⟨Z424,(R u57 Z2956 57),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3832,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2363⟩,⟨⟨Z580,Z3310,Z580,Z580⟩,⟨Z1291,Z4015,Z1291,Z1291⟩,Z1851,Z2487⟩,⟨⟨Z739,Z3495,Z739,Z739⟩,⟨Z1430,Z4081,Z1430,Z1430⟩,Z2016,Z2684⟩⟩,⟨⟨⟨Z141,Z2843,Z141,Z141⟩,⟨Z978,Z3715,Z978,Z978⟩,⟨Z1592,(R (R Z4166 u60 60) u63 63),Z1592,Z1592⟩,Z2261⟩,⟨⟨Z459,(R u123 Z3087 123),Z459,Z459⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2384⟩,⟨⟨Z619,Z3339,Z619,Z619⟩,⟨Z1336,(R Z4031 u63 63),Z1336,Z1336⟩,Z1890,Z2562⟩,⟨⟨Z789,Z3539,Z789,Z789⟩,⟨(R (R Z1479 u89 89) u125 125),Z4097,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2060,Z2702⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2881,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3761,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2285⟩,⟨⟨Z487,(R (R Z3207 u122 122) u125 125),Z487,Z487⟩,⟨Z1184,(R Z3938 u63 63),Z1184,Z1184⟩,Z1773,Z2433⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,(R Z4047 u63 63),Z1380,Z1380⟩,(R u6 Z1925 6),Z2613⟩,⟨⟨Z854,Z3582,Z854,Z854⟩,⟨Z1512,Z4114,Z1512,Z1512⟩,Z2128,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z2909,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3794,Z1057,Z1057⟩,Z1640,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z551,Z3291,Z551,Z551⟩,⟨(R u57 Z1220 57),(R Z3978 u63 63),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1824,Z2459⟩,⟨⟨(R u7 Z700 7),Z3439,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1411,Z4063,Z1411,Z1411⟩,(R u7 Z1973 7),Z2654⟩,⟨⟨Z889,Z3619,Z889,Z889⟩,⟨Z1534,Z4132,Z1534,Z1534⟩,Z2170,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2809,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3663,Z929,Z929⟩,⟨Z1576,Z4154,Z1576,Z1576⟩,Z2232⟩,⟨⟨Z431,(R u123 (R u121 Z3029 121) 123),Z431,Z431⟩,⟨Z1105,Z3839,Z1105,Z1105⟩,Z1710,Z2368⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨Z1295,Z4019,Z1295,Z1295⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨Z755,Z3509,Z755,Z755⟩,⟨Z1449,Z4085,Z1449,Z1449⟩,Z2025,Z2688⟩⟩,⟨⟨⟨Z164,Z2853,Z164,Z164⟩,⟨Z996,Z3721,Z996,Z996⟩,Z1598,Z2265⟩,⟨⟨Z468,Z3097,Z468,Z468⟩,⟨(R u71 Z1150 71),Z3912,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2393⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4035,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1901 u69 69),Z2567⟩,⟨⟨(R u1 Z798 1),Z3563,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1483,(R Z4101 u63 63),Z1483,Z1483⟩,(R u57 Z2067 57),Z2710⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2892,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3775,Z1034,Z1034⟩,Z1624,Z2299⟩,⟨⟨Z496,(R u123 Z3243 123),Z496,Z496⟩,⟨Z1193,Z3949,Z1193,Z1193⟩,Z1778,Z2438⟩,⟨⟨(R u70 Z670 70),Z3410,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4051,Z1387,Z1387⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨Z863,Z3594,Z863,Z863⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,Z2136,Z2754⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2916 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3806,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨Z557,Z3297,Z557,Z557⟩,⟨(R u57 Z1229 57),Z3985,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1836,Z2465⟩,⟨⟨(R u7 Z706 7),Z3446,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,Z4067,Z1415,Z1415⟩,(R u71 Z1988 71),Z2663⟩,⟨⟨Z897,Z3627,Z897,Z897⟩,⟨Z1539,(R Z4137 u60 60),Z1539,Z1539⟩,Z2185,Z2788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
