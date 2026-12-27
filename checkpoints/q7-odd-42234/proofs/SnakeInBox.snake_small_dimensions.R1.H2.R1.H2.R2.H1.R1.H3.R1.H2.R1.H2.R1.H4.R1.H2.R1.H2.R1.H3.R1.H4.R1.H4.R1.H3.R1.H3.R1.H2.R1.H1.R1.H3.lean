import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2312411 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 128105521225897) (lf 15704490090) (lf 128105521225897) (lf 128105521225897)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 5436448837) (lf 4501492001575335968810)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 1777813) (lf 9372026984762365821102)) (node (node (lf 106113677893785) (lf 126456320278586) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309487) (lf 12839366271999406604316) (lf 8255266907))) (node (node (node (lf 303109) (lf 3342667) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 10403094675) (lf 15033491552) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 1695823) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 11274715176) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 122610110881943) (lf 141303419363537)) (node (node (lf 93469629776035) (lf 139650862661696) (lf 93469629776035) (lf 93469629776035)) (lf 292768064666533920) (lf 69825364451415) (lf 141304358887647))) (node (node (node (lf 79790579942186610048679940) (lf 1106053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218155) (lf 128107668906183) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 11274616849) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 16040845519) (lf 62129856929895)) (node (node (lf 12684894365) (lf 12482723892) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 53332287234073) (lf 1007735)) (node (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728433) (lf 140202699612375) (lf 141304291655872))) (node (node (node (lf 1417373) (lf 15033171973) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 7896026205551489900678) (lf 15033171985) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813353) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 12819095707) (lf 117659958689846) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 52233044189259) (lf 7986798679)) (node (node (lf 1384489) (lf 15033368672) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 436900847076114464) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 401425) (lf 1105972) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 7315628109) (lf 130307900137643)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 1613973) (lf 62129856946281)) (node (node (lf 7084274890716363292816) (lf 12483264570) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866527) (lf 14832853197) (lf 68727664902236))) (node (node (node (lf 1351813) (lf 3178841) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 57729796874309) (lf 4353927054535982596166)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 6375989319) (lf 68727060930637)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 122060287959190) (lf 141303419347153)) (node (node (lf 29140078370853) (lf 13422592072) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421857) (lf 69825364418591) (lf 140754603065566))) (node (node (node (lf 7379454313395251101828) (lf 11274616837) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 12214255633) (lf 100615582834835) (lf 100615582834835)) (lf 4353683833214512447510) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 14832607389) (lf 14630469684) (lf 14832607389) (lf 14832607389)) (lf 105565801365676) (lf 15101272279) (lf 1007715)) (node (node (lf 100616656707747) (lf 123159932829786) (lf 100616656707747) (lf 100616656707747)) (lf 7121298999747529801888) (lf 140202699579599) (lf 3195139))) (node (node (node (lf 253969) (lf 15435874309) (lf 253969) (lf 253969)) (lf 12819243183) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 48930482233365) (lf 15435874321) (lf 48930482233365) (lf 48930482233365)) (lf 35737953558553) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 122610245001371) (lf 66528373178456)) (node (node (lf 3837174995301750308872) (lf 15704342628) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 11953940561512599404548) (lf 123710025179345) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 118211393151171) (lf 6913024067)) (node (node (lf 1450129) (lf 12885426183) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (lf 105565532897432) (lf 52232775720983) (lf 508966138500743216)) (node (node (lf 8265006124671490523280) (lf 119859653066816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751548590) (lf 1008927827197264028) (lf 68726725247036))) (node (node (node (lf 319495) (lf 3309923) (lf 319495) (lf 319495)) (lf 1053944578930204834) (lf 3837319124235667931144) (lf 131407277777095)) (node (node (lf 10268876947) (lf 16107233392) (lf 10268876947) (lf 10268876947)) (lf 33538930286629) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 4093911069) (lf 11275108392) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 1777753) (lf 141303419314353)) (node (node (lf 95119098552483) (lf 13422755912) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744825) (lf 140202833862875) (lf 1153061708313116862))) (node (node (node (lf 368669) (lf 12214255621) (lf 368669) (lf 368669)) (lf 1433647) (lf 8560262142083443769540) (lf 62129454243881)) (node (node (lf 118209782161559) (lf 12885426193) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 61030076833871)) (node (node (lf 6375612447) (lf 15704342580) (lf 6375612447) (lf 6375612447)) (lf 105565801250972) (lf 123709622509721) (lf 549504032302579762)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 3350935))) (node (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 101715094462613) (lf 16107044881) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542185) (lf 5839151171) (lf 140203773485287)) (node (node (lf 53330676293657) (lf 12214829110) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 120960977551514) (lf 66527433523256)) (node (node (lf 97318121824393) (lf 17046683748) (lf 97318121824393) (lf 97318121824393)) (lf 13758963909) (lf 141302345490593) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 7896134315035445444742) (lf 486445941139456068)) (node (node (lf 3422724115) (lf 14362001415) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 14832738501) (lf 62129722712165)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230938) (lf 4353854988144777773078) (lf 132507192107185)) (node (node (lf 3615787041520735256611) (lf 128655746220096) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9371806279240076607646) (lf 53332690001999) (lf 572024230804963390))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 110514274869385) (lf 130857454854342)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 270245118056103956) (lf 14966972619) (lf 131957302050988)) (node (node (lf 10537361557) (lf 11275272232) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 66526426882121) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 123710025162911) (lf 141304358772929))) (node (node (node (lf 1679505) (lf 13422862408) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 10805829783) (lf 17046683700) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 14564270233) (lf 8121147447)) (node (node (lf 127005875364007) (lf 15033204832) (lf 127005875364007) (lf 127005875364007)) (lf 5570601027) (lf 53332690051105) (lf 3178765))) (node (node (node (lf 1433735) (lf 17046683653) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 131957033337000)) (node (node (lf 119307280507017) (lf 1015825) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119913) (lf 14832836805) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 117660227125306) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372703) (lf 68725718605901) (lf 8389615675)) (node (node (lf 128104447402121) (lf 15436054630) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 141302345441441) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 139653681234026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494649641645491191824) (lf 7315529805) (lf 4501501008774590709802)) (node (node (lf 7969714099905612644488) (lf 10200973336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 1810629) (lf 9372026984762097385646)) (node (node (lf 123705863938201) (lf 128655343566906) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 15101305051) (lf 8255266875))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 48933166964805) (lf 1892455)) (node (node (lf 10403111059) (lf 819207) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 5436465223) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 100066832859176) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 119311441649815) (lf 141303419363505)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 292768064398032928) (lf 69825364451407) (lf 141304358887615))) (node (node (node (lf 110512261243017) (lf 1187973) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 128106595147913) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 11275477032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772698647) (lf 8781650092566125297862) (lf 69826572574827)) (node (node (lf 14832378013) (lf 12885426228) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 66526963769369) (lf 974947)) (node (node (lf 88858040197222780681601030) (lf 14362280022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197728417) (lf 122610245099679) (lf 141303352131776))) (node (node (node (lf 1679517) (lf 15033475168) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 7896026205551422750854) (lf 15033573472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813337) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 122610379350219) (lf 7986798647)) (node (node (lf 2066251531580122365960) (lf 15033401440) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1613893) (lf 436900846807679008) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 1015928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 663569) (lf 12214255623) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 14027432139) (lf 131407411765419)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 120960776175764) (lf 508967238281003088)) (node (node (lf 8264866511433774596240) (lf 139650460008506) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 14832853149) (lf 68727664902204))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 57730333745221) (lf 4353927054535982596134)) (node (node (lf 29139004465171) (lf 15704342535) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 7449731143) (lf 68727060930605)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 118761685827734) (lf 141303419347121)) (node (node (lf 55528894308389) (lf 126457259802696) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744829) (lf 105784551419033653416149022) (lf 140754603065534))) (node (node (node (lf 237585) (lf 11275378728) (lf 237585) (lf 237585)) (lf 15906218149) (lf 128106595131529) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 12215001142) (lf 118207768879251) (lf 118207768879251)) (lf 4353710854812276670486) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 8117414157133615939732) (lf 15033172020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105565801365660) (lf 14564384969) (lf 1007699)) (node (node (lf 127004935774371) (lf 14630551642) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545776) (lf 140202699579551) (lf 3219847))) (node (node (node (lf 385041) (lf 15436128358) (lf 385041) (lf 385041)) (lf 16040468655) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 3246879176145877762056) (lf 15436226662) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524816023607) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 8191210140627843104918) (lf 128655075131446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 122060556427466) (lf 66528373178424)) (node (node (lf 101716168335525) (lf 16107044964) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 141302345490649) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (lf 10994736874783114616866) (lf 127007486173379) (lf 6913024035)) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 14027432133) (lf 129758144315562)) (node (node (lf 50031738707987) (lf 10201366552) (lf 50031738707987) (lf 50031738707987)) (lf 105565532782744) (lf 48934106488855) (lf 132507192107241)) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (lf 9371810785588751548574) (lf 1826911) (lf 2089087))) (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 3837319128084159971336) (lf 131407277777063)) (node (node (lf 10537312403) (lf 983047) (lf 10537312403) (lf 10537312403)) (lf 270246767524986916) (lf 14966989007) (lf 132507057873101)) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 53332287348809) (lf 141303419117745)) (node (node (lf 92370051022980) (lf 13422788680) (lf 92370051022980) (lf 92370051022980)) (lf 106115691323553) (lf 123710025195679) (lf 140203706269886))) (node (node (node (lf 9887797121271134814212) (lf 12214902838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 7969930299079227113608) (lf 66527500755017)) (node (node (lf 100615985488019) (lf 12886089792) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 101553901350691461298487312) (lf 61030076833839)) (node (node (lf 6375596055) (lf 16107044916) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 119311441666201) (lf 8523817079)) (node (node (lf 100617059360931) (lf 14630715482) (lf 100617059360931) (lf 100617059360931)) (lf 9445602263833815416992) (lf 9371950412022486253726) (lf 3178761))) (node (node (node (lf 1433745) (lf 983045) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 129207314800843) (lf 131957033582792)) (node (node (lf 88520954929289) (lf 16107315312) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 5839151123) (lf 131407411994831)) (node (node (lf 87045020344130017658339344) (lf 139650191573046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 122060489179290) (lf 8523849851)) (node (node (lf 128104984289447) (lf 128658296356966) (lf 128104984289447) (lf 128104984289447)) (lf 918844288368394372) (lf 141302345474257) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 15906480325) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 10201530392) (lf 102814874558611) (lf 102814874558611)) (lf 4501275802401721630746) (lf 4353827965996922093590) (lf 141303419363561)) (node (node (lf 11208532131) (lf 131954281152576) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 69825498701911) (lf 572024230268092478))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 119311039013063) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 17046757502) (lf 30238650343447) (lf 30238650343447)) (lf 270246767524872212) (lf 16040714443) (lf 130307833036972)) (node (node (lf 12684861595) (lf 11275305000) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 48934106505241) (lf 9445818464107209818288)) (node (node (lf 56628003282983) (lf 14362116182) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 140202833862863) (lf 141303419248833))) (node (node (node (lf 1286277) (lf 14362001413) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (lf 69823350956087) (lf 123709622395033) (lf 8523800679)) (node (node (lf 6715398561535624495238) (lf 126458870415456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 53332690018385) (lf 3195149))) (node (node (node (lf 1695879) (lf 17046741118) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 88520954912905) (lf 1187964) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 1810649) (lf 140203773452495)) (node (node (lf 106113677910169) (lf 119859250413626) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 68725718605853) (lf 8523833451)) (node (node (lf 101716168319113) (lf 139653412798566) (lf 101716168319113) (lf 101716168319113)) (lf 47834058006599) (lf 9445746397716005191888) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 16107110512) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 91882494649641645356941328) (lf 6241755205) (lf 131407546245323)) (node (node (lf 7969822190145161576596) (lf 100065759117336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94300641436780481776779288) (lf 14832672917) (lf 9372022478413690945710)) (node (node (lf 123708011454621) (lf 131953878499386) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866551) (lf 123709890977997) (lf 8255135803))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (lf 129204361715875) (lf 57729259987013) (lf 61029942616103)) (node (node (lf 84672462880915) (lf 1106020) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 6376005711) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 119860189937736) (lf 29139809902627) (lf 29139809902627)) (lf 292766964886405152) (lf 69825364451359) (lf 141304358756543))) (node (node (node (lf 6198790635083801870468) (lf 10200743941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 128107132035269) (lf 62129454243941)) (node (node (lf 84023517438318590189256710) (lf 426001) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353710855362368127014) (lf 1712209) (lf 69826572574823)) (node (node (lf 12684861589) (lf 13422362676) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 66526426767385) (lf 974931)) (node (node (lf 88859811084653856798556166) (lf 14362312790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197695649) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 1679533) (lf 819205) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 1253401) (lf 819217) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 122610379350171) (lf 7986667575)) (node (node (lf 3837174995301750325284) (lf 139653010145376) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 55530236715075) (lf 436899747296051232) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 17046683768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 1187977) (lf 12214919222) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 13758980293) (lf 130857723322570)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 1761367) (lf 508967238281003056)) (node (node (lf 8265006124671624773776) (lf 109964048269376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833759) (lf 15101305037) (lf 68727664771132))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 3837319128084159971396) (lf 4353900032388126785574)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286643) (lf 7449862223) (lf 68726792429645)) (node (node (lf 981886983952621714) (lf 119858042454056) (lf 981886983952621714) (lf 981886983952621714)) (lf 104466155389082) (lf 999917878962077846) (lf 132507057660081)) (node (node (lf 55528894341157) (lf 128656283091016) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389105) (lf 123710025195735) (lf 140754602934462))) (node (node (node (lf 368657) (lf 425989) (lf 368657) (lf 368657)) (lf 15906349229) (lf 128107668971721) (lf 66528037642343)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 1302559) (lf 819252) (lf 1302559) (lf 1302559)) (lf 864795044787617948) (lf 14564384921) (lf 1007667)) (node (node (lf 100617059377319) (lf 126458467762266) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545760) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 647185) (lf 15704342533) (lf 647185) (lf 647185)) (lf 11745452199) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 88520954929301) (lf 15704342545) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136297) (lf 8855446076609906933904) (lf 140203907735759)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 999920078253801626) (lf 66528373047352)) (node (node (lf 128104447402149) (lf 983140) (lf 128104447402149) (lf 128104447402149)) (lf 13490495683) (lf 141302345490641) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (lf 10994736881380318609451) (lf 127008023044291) (lf 106993846205060452603936802)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 14832771277) (lf 130857655943338)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 52232641470487) (lf 141303419363565)) (node (node (lf 2886000675) (lf 12885721152) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 53332690034775) (lf 572024230805094494))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 10537345173) (lf 1106040) (lf 10537345173) (lf 10537345173)) (lf 270246767524986900) (lf 16040730831) (lf 132507057873069)) (node (node (lf 6241624093) (lf 128654135607336) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 66526963769431) (lf 9445818464107210014928)) (node (node (lf 94569074278532) (lf 139651399532616) (lf 94569074278532) (lf 94569074278532)) (lf 141300197744817) (lf 123710025162959) (lf 141304358904033))) (node (node (node (lf 1286289) (lf 12483338298) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168982) (lf 114912858317001) (lf 69826438324303)) (node (node (lf 6375858207) (lf 983092) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 15101272265) (lf 8121147495)) (node (node (lf 127005338427555) (lf 14630748250) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 1843297) (lf 3211529))) (node (node (node (lf 1695889) (lf 1089656) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 129207314768067) (lf 131957033582760)) (node (node (lf 101715631349911) (lf 983057) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023605) (lf 6107586627) (lf 131407411994799)) (node (node (lf 87046200935750735069642768) (lf 105565599039546) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117051) (lf 1810525) (lf 8389615723)) (node (node (lf 101716168335497) (lf 131956831289446) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 123709890896033) (lf 3211543)))) (node (node (node (node (lf 73733) (lf 3227973) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 8486466157489704943750) (lf 468429893160960036)) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (lf 8855234388183685070992) (lf 15906611405) (lf 62129722712141)) (node (node (lf 120407060603027) (lf 10201563160) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 4353854988144777674774) (lf 132507192074449)) (node (node (lf 11476967587) (lf 12885884992) (lf 11476967587) (lf 11476967587)) (lf 35738356228129) (lf 69825498701903) (lf 572022031244836926))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 10200743953) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 14966972615) (lf 131957301805228)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 66526426882073) (lf 9445818464106941382832)) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728441) (lf 140202833862815) (lf 141304291786976))) (node (node (node (lf 1417349) (lf 14362386518) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 1663051) (lf 66527500738633)) (node (node (lf 7895918115861830975622) (lf 14630469649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 132506252353743) (lf 110620845065368920025317422)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (lf 69823350956079) (lf 1008925627905540248) (lf 8523800663)) (node (node (lf 8486285992611741450374) (lf 128657893703776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 436900847076180048) (lf 3244301))) (node (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 1679437) (lf 4501501009324950700106)) (node (node (lf 101715094446217) (lf 17046683665) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 14832836757) (lf 140203773452463)) (node (node (lf 123705863954585) (lf 123157785346106) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117039) (lf 68725987057741) (lf 8523833435)) (node (node (lf 128105521160357) (lf 131957099724906) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 8302034753247350751392) (lf 3277089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 16107143280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 270353) (lf 425991) (lf 270353) (lf 270353)) (lf 97318524526761) (lf 7315497029) (lf 131407546245291)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 1810581) (lf 1974385)) (node (node (lf 123708011454617) (lf 12483231802) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 123709890977949) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 48933703852101) (lf 61029808365607)) (node (node (lf 1220629) (lf 15435874311) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 7449747535) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 105564391079976) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 122060287959238) (lf 132507057856721)) (node (node (lf 55528894275619) (lf 123158724870216) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421873) (lf 69825364418639) (lf 140203773386943))) (node (node (node (lf 7379382255801213173892) (lf 10201636888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 114912455598217) (lf 66527500755045)) (node (node (lf 87421443301523) (lf 1187892) (lf 87421443301523) (lf 87421443301523)) (lf 4353710855362368126998) (lf 53331750412361) (lf 62129856897103)) (node (node (lf 14832345237) (lf 14362001460) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 12691792317210438467608) (lf 974899)) (node (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (lf 141300197630113) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 1089636) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 18143619768329) (lf 1187940) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558569) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 14966579351) (lf 12214632502) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 121510733373595) (lf 66527500640313)) (node (node (lf 3837174991453258285064) (lf 15435874404) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 55530505183301) (lf 141302345490653) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 17046683772) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 14832738507) (lf 130857723322538)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 105565532897448) (lf 52232775721031) (lf 508967238012370992)) (node (node (lf 8265006124671624741008) (lf 117660629778496) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084410014100092207262) (lf 15101304989) (lf 563017030879117372))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 3246987285079943315464) (lf 4353927054535982366758)) (node (node (lf 10182728842672787832836) (lf 16107044871) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 31339638579237) (lf 14027448523) (lf 68726792429613)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 122060220711062) (lf 141303419314385)) (node (node (lf 88255274378863047984037892) (lf 131954818023496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389089) (lf 123710025195727) (lf 1153061708313116862))) (node (node (node (lf 630801) (lf 1089588) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 119311039013001) (lf 62129454243913)) (node (node (lf 118208171548823) (lf 12483436602) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 69826438324327)) (node (node (lf 4228128799) (lf 15435874356) (lf 4228128799) (lf 4228128799)) (lf 103916332482716) (lf 123709622509769) (lf 811059)) (node (node (lf 127005338443943) (lf 128657491050586) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595480224) (lf 9371954918371161129118) (lf 3293443))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 15704662122) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 6107619411) (lf 140203907735727)) (node (node (lf 35736342732825) (lf 12214796342) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405495) (lf 122060556427418) (lf 545000433077911608)) (node (node (lf 101716705222823) (lf 1015908) (lf 101716705222823) (lf 101716705222823)) (lf 13758931139) (lf 123710025113761) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 127008023109831) (lf 59930430971941)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 15906513101) (lf 1941613)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 4501284810151336230954) (lf 4353854988144777773126) (lf 132507192107217)) (node (node (lf 6644097059) (lf 126456722931776) (lf 6644097059) (lf 6644097059)) (lf 9371810785588483047582) (lf 69825498701915) (lf 572024230805094462))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (lf 4094009387) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 1106044) (lf 702645114753925252) (lf 702645114753925252)) (lf 252230719546621972) (lf 13893198023) (lf 131957302051020)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 53332287348761) (lf 9445818464107210014896)) (node (node (lf 94569275629700) (lf 119861129461846) (lf 94569275629700) (lf 94569275629700)) (lf 141300197744801) (lf 140202833862871) (lf 141304358904001))) (node (node (node (lf 1417361) (lf 12885991488) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 132505178595533) (lf 69826438324271)) (node (node (lf 10805829787) (lf 1015860) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 15101272217) (lf 8121147479)) (node (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 53332690051161) (lf 3227913))) (node (node (node (lf 1302663) (lf 1089660) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 981897982156300482) (lf 128108541313192)) (node (node (lf 119307817394327) (lf 1187960) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 6107586579) (lf 140203773485263)) (node (node (lf 88521357631641) (lf 109963645616186) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 68725987057755) (lf 8389615707)) (node (node (lf 128105521160359) (lf 15436021862) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 123709622460577) (lf 3227927)))) (node (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 1646665) (lf 486444291670442020)) (node (node (lf 10134659219) (lf 15033171975) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 120409073885339) (lf 139648178307096) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 4353854987594686316566) (lf 132507192074417)) (node (node (lf 11476983971) (lf 12885917760) (lf 11476983971) (lf 11476983971)) (lf 292768064666533936) (lf 69825498701855) (lf 4686022498755334094910))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 114912455614601) (lf 127558852591782)) (node (node (lf 47832446984211) (lf 10201735192) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930791) (lf 16040714439) (lf 1957999)) (node (node (lf 10805813397) (lf 12214255668) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 66526963769417) (lf 9445818463007429755056)) (node (node (lf 56628540137507) (lf 128657222615126) (lf 56628540137507) (lf 56628540137507)) (lf 106115557105825) (lf 122610245099727) (lf 141304291786944))) (node (node (node (lf 1679493) (lf 14630821978) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 58829174300739) (lf 66527500738601)) (node (node (lf 7896026202252887867526) (lf 14630920282) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558581) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 1794139) (lf 8523800631)) (node (node (lf 8486322024707295297670) (lf 131956428636256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 436900847076180000) (lf 3260685))) (node (node (node (lf 1695903) (lf 10200743943) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 6241755211) (lf 4501501009324950700074)) (node (node (lf 119307817394313) (lf 17046839422) (lf 119307817394313) (lf 119307817394313)) (lf 66524816023593) (lf 1777861) (lf 8855513644349823500462)) (node (node (lf 123708011454623) (lf 12483067962) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117023) (lf 68725987057693) (lf 8523833403)) (node (node (lf 128104447385737) (lf 15704457322) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 9445746397716005191840) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2312411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9632b877097c7075c3204be183ae18fa5efc65d11ad2f7623c857297b7024404686430cbe08344614bd98d9e18a25ebc59b0f292f56266871097a71d54323876897a31b3c3154bcf86061dc25e6c2dd0ed92f163ba8bc497970f9c30c4bc989e21f125e3c355058d2f1634f878a97870d545404bc18c121a6432b86188f9320fc3e44bbf881e1152534ca6900dd2ef6049809100b2015c37386bb0e712eee05e82c8977313343854bb785460b1a5dac77b0d9e0d6c54e4b8b8122023c17a82e51716234a5d9c33107412ec63aa86470edd2ebe17a8bad854a0cc41594bab85ea1dc25d4c1d105b51f663ec8052974f0b9456b4ba5963223fa5d1c32f0f192e8619c878c973f0b745674b9d841607444654b9b8ee21da417a82e505f21d4c3aa88d31196230c47f88eb17330dec5cbc1d116e12e5634f878897271dd43c44b918cde0c0c46147c786021db23e2c7c70f892e3e58d88fe971b0ffc28b4b8b970a232a5c4c73f170f1a5c3c44b8586f60f425c1c33f0f192e0634d8788906f01bc36e87ed105a20da5bfc60906971a7c30c4349869601841a44b7d8c0e18244fb86df13fd2dee3b9878c96f30c1c5bbc1d104152dd63758b7383aa18ea5b8c30705a52dbe4f687070cb2285420789b096db1ea43d6837f152d2ce620b8b3896cf127435d466796ce199c494865b1351199e333865912612dae375873c96d3015c02c80930d761cfa5b3c9eb135e198449b4b6586fa1ec637787b096c71bb426d873c96c30dec3d64b5f861a061c0844b5d8ab6180a5adc40d0c712d6617f877096af15342954b558b6a17ea5a9c2ff0ed52d46335863a969f06e40f34b4d8a722c025a5c539159d2d263be8798968f0bd45674b45881614aa5a1c1c905ad2d063aa8b3f8ca61da259ec77f0f312cee321876896731ba431c4b378c861daa59ac6bf0f292cce29887709663075c16b4b2f8eb21daa596c7570ed52cae334877096530d8c5794b2790da1a7c4324b258cbe1daa591c6650ed52c861ad82c490331d7c1ad879886db01bc1b687eb106a206258fc7570c1e19341ff8628963b0bec3b64b1b8ea61da258cc7530ed9129e25284a6962f198c3b8482f85de2b5a3f7c82f0fa301bc3e887ee962b0ce418c4b1386a61e62588c3db08352c263ad8b08961f049c1964b0d8caa1daa585c7530f312c2636c8794960f1d4c3b54b058d8a1e52581c33f07412c063ab876895ff1b1457ec6070c512bee303862c95f30dbc16a4af783a218ea57ac385064d2bce2cd8af18eba1e62577c5c915db1bec3d44aeb881e18e2574c6db0f2d2b9e0f983ca95cb09cc0414ae387ea18a2570c5b70f59129e253879495bf164c3ca4add8b5a14a256dc2ab05892b662c9879881d7007c00e80ea95af1d643b64ad58f3212b43cb4ad38d961e52568c29907a12b3e3ab876c959b16843cc4acb86661e32564c5bf08e615ca563c6e70f552b160e882d6958715242db85289583170c2974abf8d7e18ea55ec4750ae52aee010801f05752ae62c1856e956f008400f82b6956b17042974ab38aee1e32558c3fd0c51200e41d8802955f103c5554aad881e18fa555c54b0a552aa63dc854f0b6e180a553c2a506720aca552c6070c352a5e25f8a9695471bf425f8082954308a434a4a9f8dbe1a5254ec7530f2d2a6e304869f0cf92a6634f8a4a952f09dc0414a6b94d627743ba89e2952b06e40d04a938d82276a548c4910ae12a3e0de862a951b06fc0e08a419482001a545c3230ae529ae53589e294f70e24536c5cb0f6529ae5358a6d044e08a411088e31142218c3b9877713ca272423a847308da006c041806714f6049c1c48149064d2a261938a8782d215ba53dca6b14da089c11488e31142218c3b9877713ca272423a8a7b00362a16093856e95070dcc1934a81817a0b1a539c1bd058929c605e851894d729cc5388a6d044e088447188a110c6278c3bb89c9024a047c53d8a6b00ce15ac53fc49d0d1929c653f857314e129fe536822714e2238c4508a7314f7171c2e2808294eb0bd43b54a6d9142238c53689e514f629ac34a8a7513c61ddc4e48473010629f61c3832c94f729b44f28a7507120cb253ac8e31142218c53a813b14e2049453b8a6b14e529de3478695049a12440334a7591c622845388125064a29d434a847313c6020c3b98a7694f309cc0d04a77870e279253ac16111c6228413b80830dee29ce53689e494e32724537c77713c529b63b989e294d71be437b808294d31f9c533c0530f971f2c3ed4a658d8218aa531c2f514511f163e2800694c311d43494a5f8cae186a52ec2410649296e1758a2894b3145c1fa83e094af14c43b44a5588e6294e2e2856a94a319343b44a4f8ebe0d8c3cb4a4d8d4e292e19f878a9493103c2934a478ec218a2522c405148711bc1f04a4180de1f2441f87e6947f1f9c0374a3b821a28ea51ec2eb0ed528ee05380a494730aac3a84a3787ba1a3251ac30b021128ce0e5863e946303442954a2f8c9a1d543b54a2d881e28ae0e8863e9453195c3b54a27929e19344a94a2585ea2572511c95d14430bfc4914a1f943e26e429f89a2943f14d429c89a6943b257c29c89609437285c4ae8a1985ea24fa50bc2e505d6250a50aca1513da27dc3228a04942b28544f3864d13d52856323865713e9284e4dd853513b12846094800900cd) (q (ReplayFast.packedGroup 6 0x11c41f04cc98f76139439e46b9865a0c9409d8a768d6f1adc03286b8998f181c3ad86c50c5533160e882d299870d644ae4cc199821d7c3b289c6998325843ae8972997f1d5c3ac8960997b27ec3ae89bc8727075c16d4391872601f41c84cbb86d632e62d487988b330e0c54b44a38b32178c2518516996f0ef41d582d2996b1334360864f0d361c2a60bc755182d32ce1bc8cb1819a0b52657c7630c1e1d42656c98306662662655c49709cd32a6307862a994f0aac1aa82c4994b1d8c5394ae580722b92651c6ef19430e1c3d54c9f851e1bbc39e4c9d854a0a8c4ad4c9b916a020a64cc1650a5d325e2778750992b181c30489f2992706ac30d47e5907a1f92647c3dd08f12fce1ff8595191101665f98059171e160c47b8757191d32463d987a906ea1f0a647cc3711c52fce47388f70a0613ec5f94c8d854a0aca645c38505b532263b08516990f0a8c5404b958eea2e525ebc77317ad32163b9878899070f8c30c4c818c8a186263fc69b0eea31f62ba878898f7166c361877b0eba1e525c7cb8f11ed31e6360867c98ef0b8c1634c6f82e20e82605c77f149d2f7e3b98b82974b181c3258c12971f236c59b8091011a2e3c47f875317be302c5d287690c86306c63788d311d62de4461866911ae31d62a58a4898af160c02c4ba597be302c5c78ba49817016459b85310a52034445f85430b06238a5efc8cb18662f7c5c788ff0ea6016459b858311c6315c3b64bdf91d6232c5c788ff0ea630cc637876a971f2f7c5c788f3166e024c04787b50c061ea4298854f0dce235c5a088ea97bf2e3c4798b3711c62f7c6054c73802e028c5ee4bdf971e23cc3218c6f11d61b9c31c840f17be239a637c64711cd302e60587590eaa232c47586e70f660dec4698c1b0ee2315e298853f1492235a605c7690ed614c42a18c330a522fee45f80d111952e3e2ba88fb18ae2fec2a588d70cc614c45c78c0b11d601645fd854b11ae198c2c185310e0e2cdc3788c670f661f0c1bd8c6e98172fec2a588d70cc6302a638c77b0f2d31be46587590ed131b600b841501b614ba633c6f10f51302e29887550ed12fee59b8c0b18ce14a406888bf17f623ac3aa80590b06238c635c5430ed12fee6338b370a52034445f85271816103c46b85450ee22fec4634c6791961d646058c6698d30c341e44c6798661daa632c0a3064d302e3318c0b11ad31763ab8c378a6a1da25ffc4ef17fd2bfe322875b15fd301e2998c0680b3239c27d88df166e024c047805500b215d447d85910eee180c62e8c3718c71eec46988f718c30bd44634c5d966e024c27d808f00aa01642c8860311ce317447b865718c223cc3a987b511fd318662e864311be23ec3bb88e70aea28a432388f311d61e2462fc09301221a5c34f87390dbe23ba62ecb37012613ec047805500b2164430188df11f61ddc47388f7118e1dac3a988ff0f6a1ee44798a4d11a5316e0e5863a98b330cc5fd88ca98af2e044774c558a8a1dc2629c75711ed302e049808d0c861934605845898a313bc2ca85350a2d313e2cb8794989b0d643cb4c4b854a0ad2624c6090c351fa63f4806e988f198c3b44c4589de1462621c6cf0f2931061b18798973b0c0c5ce88c2987f13bc2ca85189877005c0938bdc8f230cfc3c84b818eea2e02615c7750f192e863bb878c966f23dc59b88c697131de45d04b379876234c59b88db0eae2e244798c2b0122023461f82dd05ca0be45c588cb1186179c47185350ed2190c3268b7911d530fe3ab8c20987715d447d8b8911e630ec3c8833f118d30ee35388e6973f0bac56b4acb8ef22b2a5c4cc2b171223dc3db88d30bce238c59b88db0eae1f1c45f8535011e02345cf84fb0a0e042a5c4cc2b166e236c2ba8c3b11a623dc47d80930122310437088ef0eea30fc5c44c418126024439e8c3f8c861d5c3b4876b0a720bfc46b8671118530ee47d80930122231c61d87a706ea1cec4678697187b1de419c878e987723ec048808f079e0cbc04980910f1a1e443ba8697187323bc370873a986314f45674c2f8356079a615cb3700ea01c42e885830ba530a601f81e6966f23dc6148c31119630bc61588fb11fe15d46198b37184223ca59bcb370ee6024c0488b88986f23cc61ac6a70f1130a647b8c2b0bce238c61888cb185e1f046198c290eda1dac2a188bf061a230c32f88e6985330c44658c33185e1db42a1853f117e30a446b4c3385ca231a618c8f7185e13ec28188e7118e2fec3b58bf381260234321865d17e530be61588ff185b1d4c47b4c2b80b201542db85c10b2130a62a58093011e0234084810b0a4a309e2828452984b1b04611c60f0c51308651488e6983f133429f85dc983b0a8c1594bed87ea2fb260dc08f011a0b741758301119622fc068854d021130660688b568f8f150c3e34c178c8e1daa60ac1ab1549304e0d5861c9823195c3b44beb8ef62faa607c77b0f29303634b86189817103c4754c0982e2177a603c4cd0bb930161518750980706ac159427d84fa0e7a600c1ab0c412ffe303875097fb0344184810897f7023c04682dd05f622fc5fcc0d102112e363b08b8c97ef023c04682dd0602042445f4bf583560aea538c76514e12fce22d88d697e309f43864bef8d3e186a5f6c6bf0c512fae361879497d3182434c861a97cf1afc3d44b9d8122023416e82ef1739) (ReplayFast.packedGroup 6 0x1d4c3ac89729b4f27c432f893c831705740c54da584e209d40d04da383aa19026d0c9ed1b3f2f144ff4d9d8452346c3474d9b9a361a326ccc08109721a5444e822a9b2f19ac31c4d958ef21dd44c14d93997e1da26c8c4bd09720f826c7c03b006e14aa6c6c16701c1362e4838c41120913b625984ec9b1312f420e4d878eee1dd44e74bd18c1e1d6c5e84d8586b20d8c4ae4cc38f3231046614d7f9afe360e501869f13e136060b181289aff280c6bc89f0869732541a54d7d92ea20644ad4d7b907e20b46bcc6090c31357e6af89fd0d3e27aa620c75f188135de26087031aeb01f42e84d738e361c943464d718ef21dcc4c54d6f82ce03726b6cd6d1ade14fc2a289109adf269c2a1890a9adb278448d8541136135ae1f884529ad30fb42294b3f9aa22cfa6b3c16701c52a4e54989dc9acb196c33289ec9ac702340234d619ac2248c17489009ac30bf417389049abf1a6c35389e89abb24e44c38955116227b26adc9d90a86244a6acc9d90aee272a6a8cd51137214f448848ad966e16244564d5781ae0b526aac7770ef225ea6a9c23b0d1d354629a8543121935364408535111934364038577110133c61ee83ef116d331e3bc8b890f121a9c4a64cbb8c7619042208678967f27844e1853712352cb6013802b0a1529ce4a589470a6a255245dc03b0072190245bc68d113a1af245ac665165922c60d58aa6915b158c2c5889d00cd22a615288a585e2300a450c47507c1227634682410d29226e3b1889785560d541738a7291271d5459f488f8c9a1dc200dc8710035223642e88929113215c447488590a6223243bc87711112206431888490fb21d4440485f90f621f241fc86f107d20f642c883c9077213c41d4835908e20d2418c86b106120b6433882c9037212c40d480990aa2022403c85f100d020e42180828fff210c3ff4035804a00d2420c02919e101261328d4c808f00940244045804a0112016c025008d0076042802d0039020e42080828027004c04140118022020a007c00f0105006e458801a9127226c00d488f9126006a446c88d0035222645b801a910b228400d4881916a006a43ec8bb003520fe456801a907b225c00d483b9112006a41ac881003520c6454801a905b229400d481b910a006a404c88f0035201e44e801a8fff21f400d407980f2006a03bc077003500ee01d801a807300e400d4035806a006a03dc07b003500de01b801a80a7206c029406f905a01ba003c82d000d1f7e41a87de8f9f20d43e747cd90761f323fbc83b0ffd1fc641d87f68fdb20ec3f847d790761f5a3f5c83f10111f8e41e88068c2b20c430a406f8fda01ba3efc7eb00dd014e3f180528fbb1f7402947cf8fbe014a003c7cf000d1f363e6800699671d743b44a8d80622a32636c01318d92db601d8b6c95331dd454c4c158ebe34325ebc75f19752e2e3ae8bd696d302445b44b298efe2ca258fc6c1163d2d963228cc68b3300ec2cc4b47861232ca551c64b1829133e3db8b6488070b745c542858a6a2d1a141c03b1545031601780c485030224141427f81120a020bac089050905ce0438172815f021c0ba401f803e02ba0d7c08904fd008601081ae818700bc06141c5806207120e1c03103850fa601984028047008c1f440418116133a00ec01d0081134e04584d289a3022c2684d4f8ee6292a54dc775153533c611e8cf09a9b02446a64cab812632aa588c03b162113b604984ec883b00ec20e44198076106220dc03b0835012601a804889cf024c27344eb812613aa274c09309d102de01380b6853b024414e429b81220a6a150c091054106260478188831f023c0c74045806a01120c8c08f0321011e01a80468317023c0c54a9780762a5a06dc03701b5037601b80dc81c300dc07040df806e037a0edc03903b5038e01b80e2853f024414f41b7805206da0c6c08f0319077e01c81de83bb00e40ee43f380560fca0dac029036906ce01481b299a7023c6694c8f891a323a6a6c23b053d352e0b882f30741352603283509a8f010c0844d4588e615aa6a1c77315e535061a987969a7f105c3204c8987fe16842778c889a7b11cc3464d3b83020f4a69cc4c109661cf269bc737096a1cfa69ac3531a4d34ce23986f30d1934c602184589a5f11cc2614d2d86a634ae3b98a9c9a4f1dcc3cb4d118086042a3f3c5a10f291f6e2a18b1c8dab1dcc68a86d500de1f9c41f87db1a4e3442694c2e50ed9349e35286a300a5349610c82789a47150c3b64d2182c60c9a68fc5450edd347627186009a371acc35a80668fcb1f940374d1988ce1a3268bc2410459308e1ff8c229a2b15fc689c3430f1934463c5878906860d042be80529a1f098c13082c49a1b0dac685c59f0f3104ce09982b48fc3014c41687e09a1313bc28b4d078eea341634d878a9a0714fc3b44d018e6e125c39e4cff84f61c4267ec27b0e1933ee353870a99f31dcc3c547c98f92001a67bc2dd0ed51f2e13f80530f96203a40ec83b103933d6113832499e7029c15a4cf1833a06d2677c19f064933b63bb8ceb8aee1e22674c7750f15339e197878a99cb1bc43d94ce38d7e1eca670c2e5165d184e3b181bf0c2618aa66fc4df0bf93376114832499b7164c2934cd987c6187266bc2e5145133562e087b299a7055c09b818a967f14e459f4cd18a721da2667c6a70f153336353870c9997))) (q (ReplayFast.packedGroup 6 0x37a44b6425d86b22cf2075c4b109d5030e3ef856a8007030c19b89e1000603aa00fc7ed003d000e19b8b89018624e419b825d0f82000c17089e105ee06943bf87950d7e1e644b7891b05ba1ef419c857d0afe18544e184a30a6626c44f688f5116623dc43a88730efe1e2c6d086970d5e299c6fc84a1161227dc335863b0d1e067c0ec8b471c09128e06183371272000c17082f713c21dfc0d284a30f31000e4f08003127103ae26389d281870cdc061892f05f212aa061c0eb066e0be43fa82fb05ca371416e877f0f320d941b383531202377c4958535018503ae19b80eb0efe32343cc876d0bae2e22075c33700071dfc68a877f000603aa71bc9ff0c1227b219bc33713c538d605c82c68d3b132c34e870a8ffb14c458e433794161dfc19b8c4104ba1f044b887db123a0c2449d891d0efe31044b8879906a61ff46ef89c48ffb0be471547df82c615c20b9c1730fbe1ff2719c1d90c8138c617c8b229c5b379c48a4e2983a60b4a6f1c139014202da19bca0b0b36164c19b853f127627144d982f918ea378a099c2a502650cde6e187f50ed904ce19b81329c1b0cc418c4df986ce0d9451f4ddb8556376a637c3770905097612e809b92aa37e418a8d7112b2252c490809b0606348a04ec0b30295026e4818955118a221c426894b013615f42bf8c6f18821e643ca893f06a60d9c1b2835912860c246ef8a73128e0274533833b0f161abc4a64c6f8b26166c2eb89471bd237143b6409b920625544628887109a252c3c6878915960cec19e894318de31043cc893f06a60d9c1b283090136377c5394c6f920624842c9859b128e37a46e2876d0a7e251463a894f0caa2c1a424c48b09cd17961998c6e8907231c0078013002220ea04dce0d0fca026c3fc84830bc920ae29a89c6898f15dc5c4425d84ba24f426387f385f22832263c25d1bf21f3c49e442f898e0fec21747cf8672380c4f8425d9bf2097449784ab05f227822c0c5810f9e20aa255c3391c06276212ecdf9062a35c4255825d0fe621243cc485b8022206a424c9390feb371417d8e2912011fce3cc8b890bae1db449c425d862a35c412e82e105f20bdc0d287988c2b23dc6f48ddf0b8616fc1bb8c9a866b004443e41a592de069448d425d9a2a03ae0758e2d0f322e2412e85d710e62e9c42840eb9c5a1e645c485930b36175c2ec825d01d6216c6f4884484bb2e242eb825d0eda22ca12ec59d0b3e2e242be833514ce097451f44ab862a37e46b88615095624e2264c57d099112ae1b1892306a6323416e82fb12021fcc1b1836506ce0d4c061c923120238a419c8b890f1615f43ca8d15124624047148883109223046ef892b013a299c3578930813b1fd451f84ab0a3a145c04e80c29c53164c2cd8de9125532361b1892306b20d4c691892712020c243b687f38a6a38a204dca67013628fa30acdf9062a35c400182f705f20b743f98614956f0a5c39f47fb8d9e27da3f9c36312de246c0d28359133a23d4459887306ca0d9c1a98339062a2e2468a878b0afa1a5c6ef89c30a6626c44f68da10d5e1a9c5338a05147e1e5458486bf13ee19ac39b863b0d1e099c14b81d7045518566fc83151ae2000c251c3151ae20be41b1896f06b20d941b38353054a0ce45c48d150f1615f425144a7898e178a251c2f905ee246c47a88b310e60b746ef89c3094e06ac35782b914ce1f3c3fd8a3f0fe605cc00f84f30945129e17c89ec834b164c2cd8de91385026e2ce8e0d094e15f46e585e2800b0344083400386ca0d9c1528339171234542be8e2d156e323419a82b5116206943f087cf0fe638bc2eb89ed0a86007c002809b0ea2000c58386550c2a1b543ca4e2f91621db44f64e2d8672380c4724e2b8a6a2b3a12ec797054a0ce412e83169c53377c4954e0d8b3a3832713c9530d8a253a712c9510d86254a711c66b15d5388636789dc9c3f067c1154e1d817214620f2c1b903c9386e1988d4a9c3326841aa89729c2f384c0eb852f0b7e381270ac553081e14aa709c1d7082e3812708c085011207a2707c56f021a0c626e6c2c71a1e37340624e0d894e1772705c16d0bbd0cd619a81a91919382610f868e9c0f05741e74e058026003c01c4e0383563232700c4b9191d37fe36f86389bfb1b146054df99bf2255a27bc4f70f9937ee17c8b249bf337cc49d4df781a22aba6facdc50ed537ce4f78df30cbe282a6f9cdeb141537c647488a714d137be33489a89bdb108c21085dc9bd70be43b54de98a9a379e06885288bcb05cc2f24de583462eba6f1cb0d13f1132626485dc9bc331d45578aeb0982059c2e74ddf81a20b520dec1bd17a1377626285dc9bb70d8c1634b1b8cd22c6a6ecc4b109cd375e1b3836514d137561528c969ba7022c04385e29ba327644dd85951395237e46f8013001e00444034dcf8efe1e144eb4dcd8fe21fa26e5c1730f9e1ff26e4c9490b2a251a6e3cdc705fe0bd44904dc7924e0be44a14dc59b8a0bb417c893e9b8b248417289229b870be43b648a9866222a26e0c77f0efa25ea6becd7d1b8227242d089b89b83165c2cd89b69afb27944e3859513ad330e6618d7c9b7f086c3484dbd93c215dc4e94dbb8b92172c0094db9896612f422c4db786aa0ccc1cf4db584521ae26d9c92f1b6314d44954daf97a626f26d6c87d11122e7c4424dab92d61a7c4b34da98ed2) (q (ReplayFast.packedGroup 6 0x21f43ac8b1c9d9f00ac01385490a153b363cc8ad50b551ff67638863001a002c004887d10a61d6401580271d9a201c2c187fd0a153b36006800b001200a442b88771d971ddc5c14ec7801a002c004887d10a61d643ed402990ea00a4427484383b61902014c853108621ec006800b001200a440d8ec710cd3b2625b86409d8f197c1728b069d4b1d7c1b582c702a61e62637c34118dd02ee3af836b01760b1a738c30d1a192efe015802509ca153c22d4029908621ec429802b004a0034005800900522efc14c8e7110c63b1c41e867109ca081c664845504ea18dc0ef4e71977e003400580091ce214fc2a1883d108e19c47524e7185ca39c25dfc2e50ebe00340058009177e006a763c86705ca19745834ea5861a3a92761c36305563a42738c75f0ed9343601380251ce1210e4298ec310860df41bf80830b9216ec43a885d0eca0024005800d1a9a3b1a421c0090016003442188530f561edc43e8d0d00353b1e006800b001234a441d4d0d8eb20024005800d1a1a20ea762c22701053b0e4218ec310a50ebe1d785fe9d87002c004800d10761ea43db887d00361d64686c2e5177f28a44334843909e214c006800b0012210c43e875906fe01fc02f82e51a1a223473685cb0f5a1edc00d84eb0ed600ac012800d00160024321864d0cc621ac5df883c9a1b214c68688429d830b943ac876e9d7f171c2b54d0d8a1a0034005800910fa0b943ac837f1d7e1eb42de8d0c9d7f14341728759001a002c00487b91a1b35343b64b6d8cb6391a421c85310861bbc37e826b04ea219c0068009001620c43b1801b004a00340058009005221f451482dd05da3afa508c3750f59210e04186f710de003400580090dda006c43386990df620c442984bb0982210c508800d0016002443b8775195e0a8c4274a11801a002c004874b0f5a1ee443b8789001a002c00485750ad63432421c0830dee017c02e86fb001a002c4378009106212ec25f84c110a6210c02d83750f46215450882ab0f0632bc421800d001600242b9880709de22345b6852f0a9a036a75fc20310953af63bf83671a1504c61d18131073d3aee2a9852895a7169c5694eb9839e3ade14682789d6b07341bb82d89a1f0da46878a9c9d67089c3474c4d8efe3132758c6df1c453abe431828510b93ab60c383d09d4b00940148ea49d57139422d4ea982d2058c1944ea7959e2172752c29904193a8e2ba878c8c1b182c30687c49d431dcc5264e9f804e00940024e9d867e0ad2601c33f18053a361ff860f1d193a6e085810702b20632075c45701d6116a74cc6490c0e291e1ff8a469d2f12e42b84e95804e00940bd80cd02013a4e1748e918eca2a02747c15d03193a363608a46989306b46244e8b80c6018435d4e89823e15c2743c4e508b13a161ed841c9d070cfc1594e81865a08fc1a84e7f864e08fc196425982ae17f20cac259032a084273ec33f05e239ee0d58e769cf3196c6bc4e778c361d3c1594e7582ba0622411c3850649207e3bc8a6b12f91c3e4718011001e2202322c56f0ae60524247806687d30d041ebc6af0f15010630386450eb61b1431487730d8a1d6c3ca84a91cee00cc3cb8e7502aa191430386a70e1e1c2c3f287d11046207c30c84a907ae12041f4859b008139de36286450c0e1a9c38584210c3139d612f8b6496db2db42934e738b921bec3d94e6d8f722b82735c15f01b538be0aa8a3e9be7010c22b4a658c1e2992023cdf30672026c7178046966f00440098036808f38c404d83151be62cdc1a487bb06720d8c1a981e91cd6380c023896e9cd738c404d83151be62cdc1a487bb03d20ce41b1835312ce011e73680471cd539b618a8b371cda0d22738c187021539be3218b068b47168c5844b379be60ce404d8b371c5f38bc2ab8e6b9236244c701c2f91c0538be29882f71c5d399636f863a966f37cc19c8359166e38fc7018994966f37cc19c835906c60d4c718809b0f762cdc3dd81e91cd52cde59b8e651c0539b604d8e310f7607a46f98e6b81ca011473382f7116227b4734ce4d1351399e27282f7116227b4583876d0c86195429e845913ce103c4dd4e6585ba0be41e6818712352d5626e8b549cc7151429d89c2808f061c18483d1048a0d3c0a481450c0a042c27280469cc3138c3024e5f830e0c240854b37932a259c59b89129cbb027c05b4e5b852e1cea72bc187079938c67188e4f1cad396632b89309caf24dc19c877f0f161a9c4984e558cb6394e35387109ca31a9c4f64e4f9c62393c72882f906721dfc66789ec9ca30c545918d5c9c9f0ce450282f91c0627aa726c669160d392e0c385fe8fdf10dc1ed83f28b571fbc2d54e4987be12dc20c4e4783562fa2718ce311275391610783169c8716e42da8e048e1f022c044870e9c831dfc1b28e3a9c2338440d588e4966f061c18483cc83d307a40478093166e18125ecc1870aa22ff2140c60f17b107a604780930c05079e0f481e704a60a0271fc2f905e2267213ec33104f938f62a78a489c63282c7188a069c771b343cb4e39991a37e43ec857d0d521e226fcc57f067a1e32646c33b18df1aac3c5409b8956026a3fac25d12851fb61bc8c6e8fbf154c6f347cf87ba12341f946159b8e1daa255c003127a12ac50682f90f9d12ae0018a0e87ef0fdc255451787fa18ba255c4f10a2d128e6f488d8866f) (ReplayFast.packedGroup 6 0x52403344f589ea13da702c4e50aaa17ea6dac66d1b3b073c31d4bcb8d5a2f2a6cdc37f0f59363e37e8d1b86fa1eaa686c8cb0022003c009888490670a6439f45d98f1a17641d046b189ca1eec302405380a620cc3584bf39d2e15ba41ac8bf0022004c0078834977f0a8c16f82c4966f051405b4b2d8d822542322c7ad1ade0b6a002c0050c8929de0028e429177001459b48ad800a384a43dc0051c0921d60028e1690e300146ce486b800a36d203cc00500f1219e0028d9a90c700144564077800a01da01bc005006d01ee002807a8073001401c485d800a363a01dc0050075216600288ba8d73001435c4857800a346a033c00500cd21560028a76909f126c1f9484b89de2fca423c64f1d191f9e3be87e6900f124423c47fd8cde18fa255c5590205020e246847680bf04ec094405b8466093a015c23d045500a62528e2e804f0c1c1b78cc4804b001401c803705460a944428c8b1011003618382d88017036416a400986f639b2002c84f00b600ac43a82dd0a6200a40138025001a002c00482f505f20bec444884b108e0014768402b80b614c4006800b00122cb42ba887710aa160c40387770f12016c004800d0016215443b853110ce00a43538871005606ac4258eab10b221f429c8545111a211c1858e9e8057016c015885d00be218c42b405f90aa00a4006800b001221f429e884706123432015c009001a002c02d8531165a12ac41f88770ffa21ec43588670d4e21c434b88550b0600a4015802500be21f4431888917b220d42a2883d177e3aac272866b1036114c733840b1012020c23b8ea71d8a1a4a431c009001a002c02d8531165a12ac41f88770ffa3bb443d485580520034005800910c621f46a68543108e3a7c06883091de11ff643386a710e21ff455388548ffb1b8401483850f561ecc3da87fc90d71d4c43a44ab90ce003400580090d3e21da02dc86700520034005800900b612ac435884706163c72759c6f51d653c7e37887aa90d703944358f1e9e2b057c06e4a6d8e2e1802435c4ab1e2a21ac1cd805b001a002c0048f2310e221f4189876d159e19b43a9888d14da21ea791c05b10ce2f9443a4f218cda2bda78fc009001a002c43380290956016c44483071e3b21f440d8f1b8cbe1dc278cc41b0a5d3c56006800b00123c544334f17865e0c9a78acbd310f93a9e014800b00fa036477b486f81b20b6a056c343015a0aea255c875095600a4753887b06f621ba772c04100353b3e76781dc9d4f3a9c43a4ecf84ea3b92763c3cd07921cc43de4e9f9d3e00a2686c5571a19146627785189d3f153474f460b87ca182c30e408380520e0c1c080828a33168428c4eaf89ba1cd2753c05b16313a5632187708fa71f4c00e4d4b870a1eaa255c00b0012003441d88570956352c76785750b063b1c43b4d4b801a0024005887d00b63a9a566c77d159912ae0068009001621f4431800d0012002c25588351076215c437835310ee0cfc6a54e718cba1dc2437c05b10ce00a43b88bd30cbe21ac662884a8957002c004800d1076215c25585570a9a3aba255c05b00523a7c753405b801a002c004887d1076016c17a885680b70034005800910fa219c02d8bd31061016e16e800d0016002443e883b05f2212c78a82fb108e12ac0148cc506f6016a255c5571ce1016e43d802906de21543bf886300160024006883b095600a474a805b001a002c004835306f60dbc1bb887b0252020c3cc8af30f2e165c446880701a22b2416b886f03a21b3c4184f1580521d543a9886b10f60dec66241518ad61304346414f829e05443cc4f138c8214943d94f118c6e14ba787c6411e1b0b442974f0b84d20a7a784c3390f153c1e3d9871b0f593c161848f0381a22be2780c0d10aa22b72536c0290dce18ec0ec8b3901060e345364eff84e6077277ec6971a9d3bee184818707913be60dc82da9def077416d4ed78f6e3b5a77ac15506d93bce0bf85fc9daf0dec3d54ed18a620034005800910ba353429e8e71108d214e12f8253073d1ff602d805f0b2215942e385c514fa020a014c029109d01762c9881880530024006800b00ba2174768886310fa14d4014885710a6017476b885c80bb00a442b885305be0034005800900ba14c456b887c80bb00a43fe88471da20174067805b004a009c7774ef180b6009c012854d1ddf040c74785289ddb15d45ef4ed58cda18ea02ec02910ae214c02e887b05be3b54014885710a6017443d835b1da21d7c02d818d0ffa211c15182df004e009471a81029dab1d7c006800b00123b5202ec7fd108e3b4402e85c100b600ac013805f0a9a16442854eeb844e0cb2774c7810ea13b9e25486289dab14c43b6887c80bb00a4768805b031a214c42b805d001a002c00483511daa3b9c2988b9f10f93b9e01488570ffa211c42982a305be009c012800d0016002408180b910fa1d641634ed58052215c429805d001a002c004835306aa20241928ed50f653b96136868e9dc715442944ee185460b7c71a4edf84ee0e5a53ec22714f93b7619f839e9db716ec76cc7b50f513b5e16f8ace97670b7c1aa8bb29dab09c404186f704593b4e3618c709d5700ac01286711d553b463fe88470052215c006800b0012155c43b8b2d0aea160c763cecb100d1ff6006800b001221f476388630ffa15d4767885d0a7a214c004800d0016)))) (q (q (ReplayFast.packedGroup 6 0x1064519405580aa23dc2a088bf00b2023438387c300e60c24465875900e101ce02a8059011a1c1c3e188f70a8222fc20180710eb21d5c4658f0311b501c603a807300e2120c046809111ee0164471876903d228a2201c07500e601c4241808d11f61a9c467808f8ef23c22046c8f3011a23fc02a87b711a623dc048808f17ed024e114868e811f024c04688ff00aa1edc469809111ee1d643aa8757119623ac46d8c2d0cda023a049c08d11fe01543db88d3012223dc2a088bf01261d643aa8757119623ac46d8f25185a023a049c08d11fe01543db88d318ae024602a88f70a8222fc04688ff0c86191c32b865f11d623cc4618f25177a1edc37088cb11a61d6460d405591ee015432186570125015602a88f6811f2d64461405783a2034416b405591f62e4402a88d317ee1d0478e4055811a23fc03a807300e2120c2018541117e01541848b2e80ab0244047805700aa1ffc1e94b9b83920b4a597cb2f1195024e04988f29723023447f86a7187223ca5b4c3a1074a095413f4a2d8dc21edc477c3750f55024e04688ff0126024439e86e116d1150647b854111d6016447188d78a862f4a3a7c74f0c3515062a088d700e601c403a88f7145a23bc5cd8b9103a2230c32f84830356182404688ff01260244723861b11e61a5c373866b0e712e6e47b88cb1e823cb402c8d2311c528b602c88e311ee150c04688ff00e601c403a86f109060bec5168ad7119528b602c88e30a8628b45cd4b9d85460b222a0c54111ed231e67383d28a833d147a4841f118e2e7433c808d11fe15045cc88ca8a83016447185411e822b5a5cecf45173a3152463cf45011a23fc47b88c70f6e3d264698f4786023152463c08d11fe23dc373805911c6150404980910e7a19b446183030122024c04688ff0dce1cf433688c30e761a5c7a28f47118e186a7a3c8f70e861dba463c1ab118d3d1632e88f69e870dec5b84c598cba31525c8c8f7172231627a0c2e3118d3cb63ac88f698b323dc04688ff16a223cc02c88e317cb150c5f24be98cae2fa25a8c6e716a12f6e3a986db1a56097c762408d80ea01cc038848311ee1d4c02c88e30fb622fc04687690ed607a6298853518b2236a046c8f703d2234c02b86430cbe230c186808d17b5318e00b80b6985b016447185430a7e22fc6fb88d6894f16742534a2d8c86197c79641e983d201644718c2d0c8628b446d88f70cbe191c29a88c311d63c946314a2d945a23da046c08d036928b6321865f0c8e197446188eb145a235a616cc2d18ad3b16303862a98c3075c0db81a098af23dc5fbc05911c61dac3b485310a6a2fda629c2ff16492a3e3af86070c962a3a619c7c10e7507a60f488f6811b0244046820d0336082a5c7c20d0416066c0da41e9971e1afc0f488f311961d7c60dc2eb183530861ef841a98370164471876b0eda191c32e853511d6235c71188da971f23dc465835b1a5623ea0f4c8cb0ebe296c47b405991ee023c62b809318a6235c2aa85fd03d202340388075171e23fc02c85d311ce308460d8c3311a6232c7628bd911d622fc5c8cb911739308662988d70aaa315c04780930bfa2e3c03a807111fe01642e988e71842103c60b88ea9843314c46b855501262e3c47f808d1cde11625c7c1e90f72234c63087b511e630843ab8753171e23fa79fc69b17e13cf619f82a30569318e7a088be98a707a46298c6318a607a447b8f3d0f6a2c1c47f4c539e7e0e6c4798f4311fe23dc3318b8f18a633425c7c8db0a922e3a7a1c1e90f261efa79fc1e9011a234c3dc87bb11fe23dc47986631e7e151429c88bf11b62f644658c33160d3cfe0f488d311ee1ee447f87bb188e23ca0f4c1e90a6215242aa88f711b6235c3ab8f3e9e830c045674f3f8ed23cf632e88e69e771dcc3cc4b8f8126023c46d8b8f0b6e17f279cc19f06593cde36683691a553cd63bc83330f153cce25284ad0e153cc623a856a988f1d4c6234f2f8c8218e40fb867880b3024c04780590bf93cb657b88c280b316b402c88da97f7198c62a4bf785d62fdc1808bfb11b53cae17d876a9e530b6c0fb82d4904b049c19544d1904a1342793c6a70c313c8e1ad879c9da3049c2b84c398126024434b869f1871317e329876e8fff0f441ba834e80b3023c76888eb0ffe14d429c88e311ae239c02c8f230c86195c47986b111a623ec62f8d4f118d3c96048808d03a20c2c1054f1d80e601c403a8a4b09052c060858109013e038a3ffcb011e3a235c76888eb0eae1434048808f011a01c4792876d0cd20b745ce87ff1186082c45f801703a2038c0844b018c862c02792ced11e4623aa78eced111d61d5c79286431e393c9676888eb0eae1434049808d08b2116c1ed876d0fff0244047808d00e601c403a82dd173a22fc084810b013e038c3ff81d70906082c17c88c29da33b444734f238ea63c762868091011e0234039807100ea1dac3b482dd0a7a14e445f88d702160424058848301c60bd417c88d3118619bc5bc4eff88b23a1422d4ef1883a0f7c3464ec58f763b12768c6470ea61dac3b4853511c607a46318ec591e6010447d4eab85321cda753c6990cf93a7e16b8eff05a931c63ad8c709d2f08a43494e8d8cae36a253cc685049629e435c4e67870e1be43d94e4384aa38ea717c53b1719385e2e181230add384e37a86f912d201044b944f7893a) (q (ReplayFast.packedGroup 6 0x61c3398641082a3f3c42e81a1036207fc084810b0a4a02d428380670bfa122c24b868d149e1b0c4a84fcf8162032c0824fcb8c76253c4a6804112ad231e4aa8fab12b21d4c3b488c71f813ece06588ba918f3ecc13b88c7128e25547d589590ea61da4321876d06a63f3c2418b390dc63f2c4a74fcf92aa05a40b285291f9e240c2a98f8a9f9f0c04177894306f224fa7d9cfb31f9e253a3f6c90306020bbc4a187ed127d3ece463894712aa3eac4ac87530ed2190c5758f8b928a19744a64d4385de24fa463c9551f5625641a988c70d7e350a7b9c1610add350e6958956918f25547d589590ea61db43b48fc51f161a5c6a1894b1f920b7432189551f5625647b987bb12ae1dcc7d9893f1b8a0bbc14c8903030e231a7d9c6430c760de47d9887a9ee7285c7b98dc69a87255c7d5895906a6350a7e7cfc712a93f2e5de89509f1725547d589590ea61da43b68fc50c863f2c7e7894b1f92255431d863904e612c42418f8b06f22bdc6e34f8b9f5625642cd8955127e285c1b98f8a9f9f190c27289450ca619a44a7892115ee24fc50b8fcd8f763aaa7e5c9551f5625643a9876d0ed2190c39a8739076a285c6e3893f15ee3f264a78fc797a625327e2c9551f83254c32b894c9f57255456b8fc10b92251c3ab85bb14e61e9c3b48fab12992b3e50b8ace9f83255c7df893f12aa1d647d38a170ed63f044a98ad702d2120c1c3894104d23e9c4a187a50f4e190c39b8fc38d2e3cd27e0cad71f7e24fc4aa87591f4e285c3d38a2f0ed6253c3218f76947b1d6451e4fbf871a0e2c2414fbb928a3ebe29c894695af3ebc1bd8943070a250456b895312ae3ede475894c9f5f24fc7dd87a912aa1d6456b89531f7e253c7d787a912aa1ee41bf837d09063edc3b486430cc618e420689449f7f25543ac864d145e1da450b87b906fa3eda7ddc9550eb22b5c4a982770f463eec1bf8483096a1bec4a78a270ed23edc3ac8a2f0ed20bbc29889031f7b061c3014fbb92aa1d6456b8fb192a63ebe50b8a2912992b5e4aa8faf04ee1b9c37687a3129e120c1bf815b071a250c49f8a1715ae252c3aa8b9f0ed614c4329860309ca251256bc9550baa3edc56b4faf92aa1ea43da87b71f623edc7d7838d127e3ee650b8ad69f5f1ea43da87b71f623ebc2414fb792962554298854314e614fc29489030a4e2514067840b09053ec61a9895507160e1c49f89410eb2285c15582c70eda02e4298852914e53ebe3d487b712861ed44a589551f623ebc7db893f1f723eec4a2853f173d3eee4aa840b14e62e7a7dcc9550c8618e47da4fb792aa3ecc7dac94f0c8e25327d9c64312aa18e457b840d124219a44a24fb192aa1d643aa8757127e253c4a38f0f882e3c3a7d7c7a90f6e250c3da8faf127e25543b58769060214c45398de712053ebe3d487b712aa285c3b54fad8dda1ea27d5c9550c86191c7bb894e9f5319c439f4fa786fe0df42414fa58b6a16e42414fa381aa01da7d0c16501493e7e0be86029f3b377439e4f9b8aea32127ccc4af10913e5e1b182ab0595031e06380769f2b026c4a04f938dea1be4372894f12b23e4602089529f1f059c0b482d49f1b08ec14d4f8b96b225027c4c819127d3e1e02a85ef030a215c39d4f85839a2dc27c1c041129d3e0606a812301493dfe2ba8b949efb076431d4f7b8bf617fc26c815b09053de622e8a9a9eef05a431d86391eeb12f443d4f7395ee24fa7b8c19b1d6e06da7b7c3ff0d9e2bf253cc05508ea11b408f812700ce29e403c4f6d8ee62c4a7b5cf3512813da65ca89509ecf07540d04f658ee61e527b1c3ff15f93d865c089509ebf2504155893e9ebb123c23c4f5b92fe06ac4924f5982ca0e3a7abc5730ad604f40944f5588a20f7c20e4f53930a1a9c4bf4f51814604a27a7c0550f5a37e43d44f4d80aa003c45d4c818c0e3202596c953165a253a7a5c439087e127a7a4c4af091613aa7a2c0cf0a513d060e682d29e5b06340c7813f0086041a792c055044e1ae278ec2211e2b05141a84f0983723b12781c38b1cf13ad62e48ea78dee1ea273cc6f90f5539ae13b86fe9c9f102c2934e4780aa0044009800f10ed38e670d891c9c3f09a41054df982ca2a5a6f8c043041936d6021820a9b3309d43ff4d2381b214a23ffc0550ffd323602a85cb1b7600440078d0d007200dc16d4c718ef238e2632c1e11c9d312634c8e7898831d6c620434b8cf60d2a610c2e318411a863508c4885031d6c1404c5780aa04e4033404783c2011a001c793000531063bd8c429813150c6044173810e05ca434c8691be130e63a98794985b18247534b218ebe2c82610c765190d30763bc8df898371de4646442f8a6610ba5fbc4c11b312ef63678c7097231bac6da4acd8eba2b325adc75d0a3100a604580288b471df42d14b598efe3102597c6f10c812b961838eb4946709b470f48ff896e3082015c19d005523ee0518e6a91ef115c258845a91e70154008800f002620c2475c6a71e69239e19f88a58e8e2292471c0550022003c009888891b72d6c46548d381463c52467c385064e0b6c0af8c6501b9232e02a800f0026004442c48c3927207444fb48bf8162029243dc05515c91ffe008887a80ab0154473454186c62b6a201c2df183907a614284828123165c2bb85dc811b1b043854075870a0b4a039c015016d01c62ce8b0880b3) (ReplayFast.packedGroup 6 0x2f963a9875513f61d5c4e384c11c4628245f289f0a0f731544da507982d2130413b9077801e004c42f5075898205a413b8010a0e72cac49e50719d2a18fa826d04d136941be06b852ea0db105c835c01120b541a6297906785a2418c32050658dea1bcc7a650638dd21bac7a650618e7a1cd4123829a9e23172c06c8f10a0bf1b9c3db87aea0bb11d47ee505b882a105c007803aa0b3075c00886fb1a7d415e009800f00222232604c577181141563768d98a0a71f0c3d650518dde1bb445d504f9e9a0e2c6cc87b2853f082c1048243053d41362a28bcea0971bdc3d9413f80c604fc27485fca09318ec0ec88daa08f0e2c16950458df61bf47a650438f861ea2820cd63021140fe6dd852ea07b041c0808137031a17e43d4503b92ca152465f5039870a1eca7eac5b31fa940de372828f0e7140d61868187020940ce133829ca0630c2457c502f86fe1eaa816cca30f561bb47a6502b8e621c9412750298ade15ac08f846d00cd189e3b9835b0ebe189c3cb5027913a28ca812c7550eb225a2811d02312120bac482502386020bbc4ae4e758c0a39d42fd5021865e0cc457a8980a03f310c4df501d8b1e215a322c64505a508961128010a0371bf43d550198e5e17fa80bc347068a019a322c309167e1ee4322501586de0b4a41bc753153a2b5441b50138dc61b9400750118d1a1a4c13886e310b5403e2af8d551565403680689310caa279a806c6470cbe24ca27bc9ef0cbe24ea02ac05509ed001602a800494ef015453b48bb80aa22ea456c055115921d602a887490e30154438486b80aa21aa433c05510cd004602a8010801f0154007401380aa004a6ddc0551b75166602a85988d73015435c485780aa215a141c0550505011602a8044805b01540164a9780aa2a5a033c05500cd215602a8854961b1d54586500b80aa0c941938221023e019a804c66b0dd2401e206863ca00b01543ff800f0026004401d863ca0071b9c5a88639081a21ea800c6070c8e18625fcc30b17f13ffe02a858b0b12019a7fec2f5145d3fee16980f505b52fbe3048bee9ff309240da4fe9958616dc2a480d701b21ecc29384bf1e9a3fa4138832d027604aa7fbc30b1bbd0cd602a80130669326e02a85c50b8e326a7fac7ab1b320b6a7f9ca0906b6266a7f8c5ff0c0612542744a6d8e2a29b242dc0550026216a6fcc05505ae18fc6fc863a9fdf12ec7f6c573156a15ac7f5c13d1ea129463aa8a509fd30e1c19282710f6534860b48d209fcf01542c6858f00cd3f962c4857094e31d2c2cd8a709fc73f84507877713ad3f863b9877d13a93f7e503877314113f76349868d04e208aa7edc0550022003c00988089fb312dc1ef84769faf0064238822c9fab015423680670b0e04642b74aad8cde2ab27d9c0d705b53eae00b80dc9e271bf43d94e7392aa1fb43ac87570ea624fc4a3895903a20b6c73980d909061bf47894f5182be3d427d2c5ff0e5217f27c1c69b12a13dce0b48f729ef713ec2b74a4f823e0caa463c2210d1d1fb64aa8fab12b21d4c46385310fda1dac3218f7b1206150c29e8545149e252c4a389451f4a09dc4a68aeb0c8e253a7bdc9551f5625643a988c70fda1dac2988f7b1f06251429f86630ca619a429c894b12a6253c490894717223e927c1cf7b12aa3eac4ac8753118e1fb43b586430a623e0c7d98fb49fa309a439c4fa589063e940b285289f6701545758a491c2a09dc0b48fb29f073dec4aa8fab12b21d4c46387ed0ed6190c2988a73129a28a4592864712a624844a784e500862e4422d84830a1205940ad81029ef725547d589590ea6231c3f6876b0c8614c47bd89451f06393c53984d9129a2c943238921129e010c20684589f0725544638fab12b21d4c3f6876b1ef625143218531098236e47bb8043129e19544904f7b8c86198c329853912a6253c59c89468fdb3eac4aa87ed00fe020452789031f060e5c7ea80550fda01fc0408fab1f060e5c4aa8dc7149e240c16e853112b22d140218a7309b225344ab8fd11ef610344a7804112a619c422d850907e2042c083818305a2019c14a820a9ef73eac22c84530ce2140c3df8f7a9fa325344aa84c1097a12e46dc84531ad619c41f188b712a62f044a84f8392aa1fb4527890300fe0b742988fab12b23f446e28faf1fae2514021840b0a4e36e43388f829faf255452789030a6214fc4a581870b6a149c4a68957082e12c44a7860300821eec4a94fd192aa1fb452789031fa23f564a2853f0a72252c4a38fd38b6a37a27e8c36f128225543f68a4f120614c45a28a73030e13644ab8fd10c0617f43dd8575198e254a7e8cfab12b21dfc4aa875306a62b625a2c0d11689293e29885430a7a15144a58947128a16d472747ed92aa1fb416e853112aa293c0b4816502b614a408489470a7225140218dc7168e3712527c2dd1f5625644aa848310f609a4527837705ae371c06889470a7225140218db504163e0e4a9894d12ae19bc7c14a4f84d209bc13b82dd0a6225547d589590ea60d4c49f8dc5142e0dc44a0877f149e36d44a2853f12961eec0c383d312ae3f4456c85fe9fa30cbc5bdc57516f53f2e36789509b6b19c46da4faf8a6225544a38a730a72061c4a28dfd80862c02527c95512a63f2c6fe8945149e3eba6fec66f1bfa253a527c05512a61dfc4aa8a1705ba14c44a2853f1296))) (q (q (ReplayFast.packedGroup 6 0x150c71641718eaa253c096893305f21d5c4de85210e82164c2db85cb0b9217044ed88f3139a27e42bb8171122a30245c18996981303442bb894f206242320b8c5430bbe17743b88171098a190c332899713ea1bbc3db82910e792fee068830905b104b629087550eae39cc4a789bd025a16dc2e585c90b82276c47989cd039a3d0c4cb89f90e822ace19f8ab2825b1d5c3aa8e73137a253c29090a1025a26ac2a58c590a520364479904f1e86265c4fc87b3067e1d543a086f90dde34144f9412d98121d5c3aa8e73137a107c096807f01b23c62096c7551ce6107c6048521025a106c47981cd1e8639cc3aa8757137a41bc850909b0a4104b685087551ce6253c3ab89bd181214843a0904b13e62fec561854901ae149c4fc8831097e072466a87af20723d0c09687b5132e4084682cd0513e92fee3aa8e7313b614844a78757137a37a448a82fb2132260481c86ed17f5426673987550a4242844a78757137a37a448a82fb21322fee5fd89f4a1330c543aa8757137a1bb466a909913f14286739909f8eaa1d5c4de8de9122a14841c6838b11e631644d58545129e0bec3b890958cba279a62cc54b1c9d30263aa8e730eae26f44a7852118b230241a9838507160dec4c08dbb132e37a429389150a92386c4ed4c098eaa39cc2908757137a30244cb90951b7642760e68f42a12b1d542908e730eae26f44a79095122a0bec62c80170a5e1ecc29380d920a2152c4fa8bfb135530261cd8e730eaa14843ab89bd212a245462c801713f2426c2c985b70b82276c60489cca13714bc3d987ad0a4e03642a490510f8531663aa8e730eae26f44a785210822101c4d59097212a245417d8c5913cd42664e68339201d425e1c5838d002542560688de9061636ec0e682d8a1270c2c76a4e738eae148484981d11e86263c2908e7321261d5c4e281d11bca27043a08a4d1375424e0e8886f212641641c586fd072619042928f12a12707444378a3b0716416c320838b20b62cc43d3852ea1230dec7fb508d97122602844c38b20f3073416d503f8026104481f50719c362452803c6fb200d41360e88aac9dab0e3474ac0cd05b137963738ed4985f11d43464be5882a00ea598c0d9208928ee43782db1f664114845803690df0e3443745218ea625643aa89fb0eae271c59889a105ea148451d80d101b2247c6f281b903b2074445687ff127a149c26085b50c7227943218be5136a00fc6174de594761d4c3aa89fb0eae271c0688521166237944da840f155a149c320831320ce0b4a6f2ca3b0ea61d544fd8757138e034448f80d912b22cc44d082f50a8a379474a84171e9a0b4c1898b91162e282274ac7530eaa27ec4ac8b3113420bd48384de585ea0b3c74a8df894771d5c3a989c70a4214a43aa89fb0a56105482682db02d2105c4ac8b3113420bd46f28a3b10bd41ce1858d6302053796008838104de262c6f281a094770d4c3a38741001e0e044c58331056a28ec18c504d8ea61d544fd8757138e1484295840f136a14a44ac8b3113420bd40ec81d103ae29dc49e89e50cd2148e29f87708a431d4c4ac8b3113420bd43aa89fb0eae271c2988521081e26d483987530eaa27ec3ab89c70a42148c4ac8b311342074456282db06160d4c48f904d1316386c2a489e4a09b105c2cc83810706232a290c5310ea6256459889a105ea1d544fd8757138e41e4290904d127a0744838504d8a620bd43a9904d0ea61d544fd875718ea271a83cc7530eaa27ec3ab89c720f22abc4da50798ea627c4298895916622684738c2f51ce1419e83a9078a09b2cac4da4bcf9b3218fa598cbcf0ea61d544fd906703a224f4598904d0eae271c321866b136a422429885450a56034448f50898ea642344ac4bcf8ea61d544fd906703a224f40ec8b31209a1d5c4e38b390ffe2d1c06c891f0a5614c46d38bcea0cf2cc482687530eaa27ec3ab89c720f641fc83390770dd61902833c7530eaa27ec8268757138e419c184891f05ba1ba480490910c7941fe32086e90dd6004283dc0d906f20b6a826c75312b21d544fd8757138e103c4da906b172e24f417c866920f6419c184904ca0d7105c1bc837720d541ee3a9875513f61d5c4e3840f136a19a44ac82f903b241fc4564b318ea625643aa89fb0eae271c5048b31002a035c8448aaf210e26d449e866305f241ec82d907f968e413283dc75312b224f417c8a090eae271c3aa89fb01ae2abc4da866316ae413662a891e96631d4c4ac8757138e1d544fd8b31123e0bec504904d155e424a826d0950ea625643ab89c70eaa27ec598891f05f6282406c909910be11ec0ec81d10ffe24f4022907f0cca413223dc0d91662247c31f864120ca41ec022909718ea152c1f6907f1ad20f847a4848b0b5a11ea83dc63f0c8641ea84cc7530eaa27ec3ab89c701b242544ac8b31123e0bec0eb8be10c86426483dcaad20f542663a9875513f619048328a030ea624f44ac8a0916da27c284bc93d0c86413284ac75312b21d5c4e3875513f62cc448f82fb1412103c849cbfb13692cc60688b5706122cc2848c9b5211f190c62a4b31882a2cc442f508d85f21dc2845c4150c8142260ec83771f65421e1838ac4a10b0dbc193506785ae0b4c06c837720ce105c7a6508383a20c1c33690819bf22e5a83fcc750a9612cc6b44c2f985e27c283ec2690e75) (ReplayFast.packedGroup 6 0x149c86e90df8f6a17ea86ec015070a038c00c83f306ea0d4c0c6850915ae436e25590d9967e42a286bcdc70ee143563b48a0aa1a72834868c12d0ed1433e14d8c32a19b2834865c93d219327c485c8958a16b26cc85a8a06974b27bc4fc893b174a255a863ca0f138a166c4f150b7a16e26ea862c9db0b3626f285dca091382166c4ef50b5938a280442389f8a15b28244fa8bd113f932f63ad8cbc992b32544f4860f13cd42963b98775140533363b08cbc9427429400c8bf3217611942b484af07e6112450985fb0bfa0edc3df4a13a14a2fcc191831f217612dc2b4801908ca0fcc08f80670892149c25d847306a60f8c32190ad0cea06c4127827b052633345098a6312ad284e0968a13141227044ef859b216942b633790ad2187282c860c9ef12ae24ec85cc12d1bf542ce4e1859b13c142b61a986432166357c32187ed1afe42b42cd90b9125e06ac4ec50bf941224dc4f589c1140a254c3ae8dfaa1772fcc18f811f064642941f18e970ad616fc25e84c121760fc403390b1217e19d40d8824f03e60682509c7690ed629cc4158a1305ea01044cb50bf8b260d4c32190b2a17b284c4f6482b93ca20ac50650b3a16606840eb8cc11e7635fa85dc6730cf2072c3204be994022fa44f750b99afe188485bc59b13b142d65048fdf15e22702859c19b0c8142c65038a0b14022f044f750afa1521fb2856c9c3137627045e089bea14b429418f8bf2a14b42942e2856b09761ea2855ca63141542a66c9896f123630844e150a7825a25bc3b289c29f633ec44aa50a58b8a0dd41c2807f003200543e1856b08ca12dc25783f317e61554293850908960c8c08f85fd01c6019c0c48107061e08040fe824e94c704b4503899f14c627ba7d8c12d1f6224fa666c9f713fe27b45028a0b0d823332851c2dd05ca0b5c68650a1951a0b12772cee51059427e033846d10cd426e0b2815f065942661398396a11b057c05180e29f2f1d7c7cb507780c601941a7505985f6256281dc7bb1f79409609686471d89398616e8ce3825a1daa62fc12d0d82183c32686288da704b417d8c5e837706ec369862a997f004483b4b5d8f763982599c6a70c352c5e1468a1986ee0f423acc2990cda082a291cbf3191e15c2096c12d0eb2148a3abc6e30dca3d323a9c4e516b9148e29181710ea6409465f896d12e6416450c8971162e1d5c1bf8ce512d61a6c5994b178a4632fc3a9897320b205c44b68a1900fe409463a895f0cc6259481d8ac31f6605644828ff10a8a1ee458b4b3394321d4c4b98cbf0a4641648128c7512be05c44b686630eae13341bf8ce30e1528660b8896d197e148c3a9897320b2409468684171432149c297854d11f625c44b386a709f615bc59950598b92172c686504f9b8a1dc250cc12d197e1d4c3ac897312ca16dc81d85268eaf1d640969025197e1d4c4b9852314321d5c4af4b17a0461dc250cc12d0eb2257450c853f0eb204b40b88b1712d93ece2938529082e033c7a64b3399da258a291c759025a05c44b689710a461a9c4b34523825a1d643a98973197e409437e852319aa258c599896519da25c2599c759025a148c3a98973204a1bf465f85b70f65239e3538cec8a4704b43ac875312e60df41c3895b12ce25c43ac812d02e225b4475895c84fb16dc3d441718eb204b43a98973204a05c44ae87b70dce1ea43ac812d197e1d4c4b990250dce05c44ae87b70b96172468d8d0c82e31d4c3ac812d12e640943738cbf04fa05c42db85c10a4625944b1826d12e22ccc676452184e6076a0b8c1710eb204b4812875312e609f4373852103b609cc3d94521825a32fc8128fb311ce09f429081d50022105c0968cbf0ee214c42934fb3825a1d640b890250ea625cc4b8827d197e1b9c03e8a7b03b6256c0cf8f3516671a5c3478daa82e31d6409690250ea625cc473827d0a4232fc373866d03962ccc0b88be50c712cce13e812d204a073c3368cbf16721ffa473c27d025a1d644b39025197e1d4c4b9865f0cba248c4af81cf0ead148e2e585228eaf31d455785cb0b923d3213ec759025a24fc2909025197e1d4c4b986e71c46379431d895f1246190c13e89670b6e1ed463389711b5639f2291c5c90ffd14860968759143109f6291896482e303545998528825b1d5c13e89bb0eae09f44a385211f6605c43738ed7131e04b449588e7138940fe3db87aa9f6709f43ab89c11f6626ec35389c49f7f032418947438e86324a7d9c757025a09f449589c10cca251c3a18c9313751d560b1832d1a4208fc116427d82e204b4290875904fa17243aa87a50f423234739c1d905b628ec2928da2914b003c0ec8fb28eab09f42e485cb0eaa1eac1c588ca8eab09f42e486fd0f4e323213ec8a50eaa1ea4373827c914b005483788a507160e3482d48a5a0de1ecc31b8fb28eab1d543d98b3107262f94297475587160e343d1905920b6232c03d903f05a2190213ecaef16c21eb484b8dc706a60e141c5838d1f7e3f6c82c800f11c6206c13e801a82e31d5445289f502e21d5c4de812d0a4239cc3d987ad0dde1bb43db88f301b237a4810c31305a939ce0b8909e914b1d540b8894f025a24cc17c8757137a148433288a5132e002473948a58eaa253c4fc833f025a24cc45289e69ce7276c60487709c5b03442a8852d15c21ea41c68a969a0b1edc3d64c098a62)) (q (ReplayFast.packedGroup 6 0x1fb42b591090ce21f3a8b1cf7320d24504321866b0cda441404d8769130d41a61bb864320d242ac298914506a61da487350ab8a52149c7a680d7082200ea834d05b20d130ce81e8f7302e20d4c1ca839104ee09cc8ad8593186642ac2d6878307c644b63219141225a42c28b0c43722b142ae04085d1215619cc8afc43707da2aac06b8078a157148c3208437215530ce7b9903d072a09dc134915b010230cc2d6859307c6190c1a99141223930ce86c8c32a2bb441c291515b8102323c2b5515987b610628abc0a301b942ae1f186430ce619041ed803b01460b5c16e91572156255a8abc7831abe455c8a9911d22b235e40478950a2b326544ec894d067e17628abc12d130e023c4aa50d3a1a6449404d897f130e45364928dfb128140f60b883e30c86148c0b0903d0b8a1e9c3d285b10b8243648a6826907160df439d90a71f6228948a990ab22ab357c047515392fe261c5148984a1b3111424984e6a07b148c0b0910702e20d4c321856b191e123425d83dd095e020425b83f300f608cc224844b0146047429380670fda1ea48a9903d071e1ee41d883b70216436281ec161220e0dec87a85fd031240f4166830b0c8219d28a9c7310ce21edc0d98349049d45460d9824ea29f21f441f882d1782006a895d12b06694536009800f2297391c6bdc83f105a1a7c6bd4a25944a25bc16f899c944b285c51251498ed62edc4b750d7a282435a8a3c9f1140628245e08a0ca28304b48a08a0ca28b04b44fb875b1419450e0d1820299af283466b8958a20f028488351418eba270a3c1cd9513121e0c500513d814644f447d513f8146037489ed107021544ee19791399abe1e2a89bccf7040544d64fb8a0d2267010450250bba176438a898c12d0c29296e249873a82e305c47b980112222296a896c7991afd2b5e4ca833f12991d1e3a389730ec627ea52dcad702e2323c2b585931ee600441c3835307c6190c52d90e7225704b488e5129825a446252dc1711ee6004413b912d15ae05c47b9801122460e1c647856b0b260e041b8801906a60fcc0329129195e449c52d4ad782e23dcc56b8010a1fb43f450250ef936628044fc89c5163e281a56bd11100fa09cc137912b0892068400a8171191e3d5c8778ad706a6190c2918129220e04dc03087ed036e19c40fe8d11221a164c873812d226216b406e82d70f32335e09689f11412335c4b95131a1ce04b43cc89e521a6150c48f512f830a019a895c07d003200541f98063225543be13b90ef225b10dc6d150ef82e2323c00c90ef07e544ae0948522a237357c88d89eea25319b40db51278f324496096875f12dd2b5e888817115ae01f400c801506a6190c64785230ad604a488381370b62170403180e307e61124225810321b21fb2891c2732243088c0d0511f870e0e240084745a23a32bc3a2511d995e1e6465e511b94021a645035119a0461daa52dca0d025a27c44d08a0914b625ca88ac12d222a27c2624c9ed127231244ff4cafa14a32ba88bc92b18a6263a88ac93d18a62682889c09b1bea261a862cd710efe262285dc7990f2e42ec36290c4a22309dc137868ea21f31944aa50ef80c643ba886cd71195f43ac50747458e8a1d1e3ad875f12d11d163a3874513f6280c6578972a2171eec39d50e7a1ce2832877d0ef21ff05a40b0856ca1df00548774ad7871a0e2c008417182e22b5c87f8449086e111488584730d1a41d42b5510b80fe02041cc8395002a0d4c3218bf30252441c0308137045e1fb4630910d0b7e16bc885510d802a149c2fe910b9426438c873910903920c1c68880dd05ad442600189251bf625fa630c66f18c1441e09c8128a20b287c4d889c30a66278287fc07f02e2006400a83f300c604a45f950db8c86435e3cc90e295af05c4040807f002a0d4c32185c514aa15ac5f98465096e12ec257812900c204e409b90ff0892112c29385fd15ae1ea486d90d721ea1f0c33a83b11a22436286bd0f1045e0d4c32186710f6e06dc1c781a105a212ac59f90d521ae24e44c389e11236267471f85e4a2070a9458a50db802a190c5f180e321b5440634f8c00a1ff00641f950fd93ee26c44ff90fb908e270a87cc5fb076e17f287bc69b0e1941c64ed8981132e41c44a750f1825a43c44e150f586f6410a879c449086e149a878c12d0ec227da877c1290ae1437664a861d21b943a65018a0f069627c2666cc95199943764f489bb13ce26a41ff8280999b18741a58951035624d265ecd7f141d284e6668cbd138d05c650983530c8643740b885930b7e12e42d78e9721c643ac874866d197a1e62874cbf302e212e474b8643142643742df85af21c643ac25984c10b26047c191835321d20dbc6608798a1d71dcc3bd8a00875b0ec41d6873aa1d3020400c8643219e01941f9844b0cd61424874417194262fcc86e811f0646020403f801906a6190c2b58465096e11cc25d84af07e61124225866b0ce243ac2fd85fd0f7606241cb8f0121de05c466689c2a1df43b48738dc7160d43b6506893d13e237ec4ac50eb80ce00641f983530a4e438c65e850921d20dbc6fa90e6a1d3438c040807f06a60e5c3e0818d0e76090c0d082d109562cfc86b90e793fe43965de89f6a1c7283441590d08ff71fec4ff50e193d21b3c4f350dd97e6047c03f80190c8617145298465096e12bc1f984490896) (ReplayFast.packedGroup 6 0x2b728e1c97f06b226528e0c123001d46fe8dd8671086e11241d691bd8c86149c8ae51bb8f9e0fcc24c856aa3732cfc3b450e7930e26741ac90e6a36f260c1ac8998a36b261c4b7836321cd46c6148873aa29717142e3914aa35f003c09451718b621ed42c185fa9abb282c49d897105da45c2666cf4d05b50eb60018f070b6235748d78449086e463c87886432362000c6ae8643235e19c42248437231e0f8c78385b121e20eb466690bc875b33341d651b392fe2654706894ca36345ec50551af8006357432187cf07e619dc0318065092612647f28a531d7e15ac88381291ea216c42e08015001e441487882310dde0a3c13c873b03ee07e40e687b71d1e435608090d513de27e45059023182d43563b48987209f27b44ff90db12a93576321866b0cda1b9c3e783f31ac61eac66a87b300c601947f287310f6a1edc88285c71d1e17140948015001e08c413c81d9214e0c3c27f8b0121aa35848278d5ca35b22c44aa4cada2da1e345ca8caca3571e5c4fec9fd0d8a1b0c4f949fd93ea1b3c4fe40038a06000a8d4c26f04d2093a8d3c3870b8a004a8d2c1a30c3a468e3b591a192ce0b944a6519f84421a4a8cec8bf0069466e33883f2a33331d455785bf1e990ebe0b483aea2d300448b4519793fe28145c08a0aa32b17048c78a970f51464e2e286f71a5d46464aa87751705463e2e08526a31b05947a6518b8d822fc28c4c987230f2e244aa518585da2c321cac01708ea0e528c1c09b131546062c380669ec32e247b08952a2ab01fc8aa517f9702260a8bec1a100f13ef63dc8fbc9e7f24e45028f3f133945ee4f19179986e27128bbc16502c2029403b5175905a006c6a68c10a2e70ce419989429ac3371c6b0899ca2e327e45058b0d127545b64bf8acb132941f613b907ca2bb45048adc09b130625fc4c48f5b17dd45560408398a297391c6bdc0130022003c6bd513393c614d44e24af193da1d964ff834b14150ebe03f8161191e15ca1d6c76913d90e562b98171827a058409440038eca3dcc00183952266449c1d6817106a60ebc22483ed15e222348a3c85f0eba21dc56cc77315b12bc6893885c875f1f3c1d747659ee6000c1ca9133224e0eb40b883850f4e17042e285b11a1a28dc43e888d0eca190c81e43959ee6000c1d681711e622a14814882d04422bc4347885f00f201ec72383530d7e0e52578c171075a000c5428f3100f201ec7b98e47205208843218f3100f23dcc03d803900762cbc479860707c61a3c3708f2700350ebe34983230ae10e566958334804b35140074003a26605c41d68f73004a13fc3f6800315e22fdc007400387320e542b590ab08e6450443d8fdb1e9a32fc16b8307075e000a578c593226605c41d68f73004a0d4c707844907da45a443b807b10be415c6b88af09c1f1f3c2b8812900c23f72012d13302e20eb47b983530c86295443d8fdb0026003c7a68e470ef200ec55a8b2f20ae23cc3b087ed066a009419c8e0f0b6240f2899d111075944b64f68a0d141644cc4fb512b92ce0bbc489447b950a11ec2b55127801e12e4768510fa1ba28348b2876aa1f344143b450dd825a449450650d78e02232a869c987141a443c49c4e259c4a25621d7c3b1075d4266869898698cb26245078a0b1276255c0968c64a0d3261c4aa82a5063138e671c8956996b32d45024e0d854a3832167c103059e042a660ca0f0eb627e2619c081071d0eb60b883530c863dcc1d68523024e11ec2b58c3306e20dbc1ba9069198232bc2c990990b5e1e6465f5099995e164c86b5069995e164c2df8cbf1a1a1d7c3cc4c33875a05c4291812708f615ac18f811f06463dcc1f18643186641a41cb8edf21320204134807907b60fb41f78067049e43e432081a30c86437487450f98b5a190486c87c10e7619ca834c643070e294c009914aa07b35343b44c338b260d4c1c08385195e4574657859306a60f8c86b859306a616fc895447b991e0f7403d43ad9ee605c481e8c33075a11ec1cc915b0b2611ec1f1878306a6449c8a3447b88f63dcc834859307c61e0c1a9912c9eb73d6c4a050bb8f06190c86b506986ee45b48b4447b88f642ec2249068a17715ac64784af21f141662a490aa88f70ddc3c18f7306a6190c23d9059142642ea82cd0ab089219ca23dc47b07c645045e0856b0f9e19bc04d4bc1930625fc4c38bc1130911ee1bb87831ee60d4c6f48c7520b619e4297906f03a23d3403d86410d7e45543cb8a0d123e416423d5155825a44764c38a0b21a745544aa4fcb9f96253a1d6cf73207a434c1cc915b075a16b42c9864322393dbe4f689ff1362270c7b789f6a2df25c44ab89c5184224728b2c97305ca256288eccc106a60f8c88e50d3875a30cc81e87831ee60d4c1bb90d30b2645762d785ad22ca32fa869cc33075a1eec70290698f9e15aa3a2c9f1138e26d47b189fa875b30cc81e8f7320d20e64040827704d2456c86c83ad0e760edc27f85931ee60d4c1f1864321a61d1286dc69f011d434e321866b0cda45746b1810b1ada434a834cc33207a3dcc0b8835306ee41a427f90daa2db14c41bb85bf0a9a003c2418835066a45ae17d9167825a1db286dc5930f06459c8b48a130f06436a8b4c5bf0026003c42e51678b26190c8b190d6a2cb45043cc51638b7e416c7a6852aa0d33dcc1a9864320d2438c8a0916321ce))))) (q (q (q (ReplayFast.packedGroup 6 0x470c8d94c658a0631926bfc9851712254a694c6f919ef086c3474c65878e229454783ad0ce6112421b918f21e211148c983f10896000c321856b0ade14243d986bf0df21a2c573815702be046409184ab00ce01dc59f81b1179b06840dc8769207d2f06353808e95cf009445d8d0d0906004419a8d4d1a512a3e3378d330f9e0fcc8dd868d1fca018c37a8163235d22961e383ad0cf219d42248437114a000c1f1864315ce2a3c6998f1f0b8e1e84597868f04da232a573c3c7075a19e433a8449086e229400183e30c863394547cc652282026c4bf8f5b1ea61882452cd330a4e2abc2e18f4d20ca1a3c320821b14650f1e1d687830006140c5479171078e164c45285b30b5e16b464791410ae2383c33788bb237a335a45dd0d7117522961f19171078e140c88d864309fe148c452844b086e19bc64a914522ae475c8a28163155616fc7a68f51014604dc01b81c715ce335c8da8cf722792b9e8a290b110ba2dc416e90e71afd22960b187bd07c6164c32183f30ce632f4031806520ee3d446c08015046222948a090bb0ba244145e084bd09820d641b186411e5e2f34573895c914b00542c986430a5616fc45291630c6a18c486e911304f21dac1468fb0878f45c428183e30c8646ec879856b0ade112422584450cde45046478c9500fe02048ec91c50bfa1efc1e38137078a3d4409482d5002a335c0ef91a5236947668a09157192a446c8ebc619217945c628183e30c86475428484ff0a46171c2d885c50b82452c8b08c610ce643c422590d7211a455c59f84ab020e04dc1868e8ea2af1da488e50d7839a0b4c16d830b22ad318637e81cf0c812a3e1d68679086e112433a800307c6190c8eb852323b2164c0b191db22822a3c2d7917121ae07645ab86411ea2028c138806118c200da8edcaaf23323d440518061006e06dc6d28da2a3b319e42228437089219d41f185270ad62a3c6478ffb238a17f403f80810c821efc0c283c51ea204a416a801503b5475e1f191d5231e446c8a586fd0c8207648538df513da24e46008954a3ab1ecc7fd856aa34b469410151d38b5a149a8e8c9ed1af227fa707c6730f9e1e0c1f186430ad6164c2d985af0b5a435c8b09141039e190435f8e0ea1cf1dac87351cf92ce01044b651cd8082266a5e6cb97198a2f344ce4fb1944a3ec20c5c2dd0316408c14683d0a397023c4a551bd93fa1e528b8d15b19ad3fee25d8c8e9c1f1e5465e4a8fa282026c5e0487592ea0d6c4ad43ad8a062a3c43a83ad0c86383c061846d0f9e466c224866b1ff6451e0bf86b09ff7451404d91709c1f21d41d680031ff61b9438d86df20261b8c6cc8757002232fc7ed914505b600ec70788850ce22aac04d836320ae451c8e24ffb951e21d41d686430d1a11b43e7919b09fe1114335914522e23fec04d5171930e24944a0898b22bb0be4583512f86720c6a7fdc7bb0d62396c8974fdd844a1a3a547c503151d3efe10f8692951f0eb4547919b0ce2018c032848d237615c46c080151fb92a3e43a83ad0006190c6d484450cd6451454785091f5e1c6c7df85b31ff53efe32191c51ff53ebe061846d00fa33342b781670b6602947d790ce999b04640918faf00cd2a3e66686bf0dca404c3718d990eae32fc008885b11e620b416d8a8f1a193336346868f08e611b411285091d9e0d247df8d5d199a01e4132821b0e76019c3e0811d0ade17c40a54fbf85b60b4c7df8036a07f27b476289f69ff7026c30a89869ebf333472347458ad61d142b84da98f9e19dc36f868c90eb140c43a4ccd801e216c7ed8335090620b48b98e0290eb0eb43708003207e333400183ad10ea36a42248437231e43c4338844b0dc2190c6ae868d1e0e171c2b4850906920c3c7fd8b010296363484f80a51c1220ec7af88889ff705b46fa898712de26745d989549f5f382403b4ccd80060eb443a8da9089211148b8867114aa1b8476b8f070f56171c6b9868f0ad214241a48faf213e382410d8ecf19993ebe030814b14663fec0c74f5f903620b440483331c0621f26d4c3ad0dc21f3c3464a17993a3d7a43ac66b1e3e1f3c6b9474582c6441a1d6c3ad0c8646f443a874508921114335867107c62bc41f185830b5a32f48a08593221a0fc450b87bb0d6206140338b351cb5285e8a086148e8b0eb48de88750b5a16cc2c1800307c6190c1f9806300ca1d148ae866d197a45048da876b1b520b7450e82e505de47247d78a16a393243429c890aa2bb16b48a085930c8632f48adcdf52227261c5ac896e8e8b16b48a085af191e16cc2c9910d0c86444c33b85711b0246bc00a828f039a08c413c86bf0f2a1d12889c5711ea246bc5abc1d905b522ee00788bb0ffe0b6a43ad1bd075a000c3218875089210dc3358671228a444c8ad914516ae026c4c3515ba2ba21762df85c30a56355c7a68e2910b92d5e8a28cf690eb0f8c32187cf07e632f40318fe51ea2058c43a866d228a3dbc2df91af083641e48da8da916ae35b243ac64310ea43748ad48758cee190c16d81d910ea45728e3cb350e753dbe88287691edd46fe4bb853f12f946f61d691bf237619c48de87bb0b0647128ded1bb086e11248de51c5889211142fd4b7f93da27fc5bf8a0aa37f46fc2c1856b0ade46ec647848d095e1124338807f010238142fe81370692019c0948015036608cc8154add8a92) (q (ReplayFast.packedGroup 6 0x43c48b1811f07c6452c3778223064a486c1a8828b04f2074c5d29199069637d44f6521b8dde1edc8d8521980064752905c18b08f60eb400186430cea19cc224844b086e463c8b1812521e247542e28011038e047c1f183f100ce06c4143820305ba1dac578447b8316000c321847b1c0244ee768887d107604b46d4c3bb0ed531262b5856f091a047c03348b592d60d6c4cc488593fe28146838a0a877700dc01c82dd05ca0b6444243ad8316000c1d68d331d6622d41dd82290022304e092832c916b19ac3368da887770eb40c58eb31a66190c1dd866f0f9e3b44061887d107600e401b812d21461daa1ddc3ad03163acc3218679089210dc1dd88b5024e449c0b38509014922d643e883b103622360968dea87772a14293887d1076006c40d888d05f222d21d6c18b189219ac8dd87cf0186190c3368ed100060eb460983f300ca06dc89085bf0b5e450437480810926482c2d785bf097a1f3c0618ed11ac642fc5f181b919de13fc28480e32276041c1dd8102a33327fc8a7c95119c225aa89dd10522761da44b7513ba20a1da45ddc9c312aa24e448d82a305c22eea609c3e3107620b441f881b0c12304a1d6c66b0f9e3b441f1864314a61b9c2e09161075a452a624c18b00060f8c2918125024e48648a78c490cde46ec0e58caf216242fc008822322760c9285fc4bd09821902624c523023e04941f186430cf20fc4033821d064a092490b81d703aa43748cc90bf1bea31228a7c3e3229d48668ea85c10b8a458490c80110dfa0f1290cc5c52431448689081d50021486643e883b007200dc03c882d003604b48518a28a42f08740d041ed83da09e290ac93913da2554909cb6d13fd48466fd89569fe73fcc4b6520f932e0d6c4b4520d84520cb257ec6bf15f9482e8678678a413265434f899896a727b44988b531329481e00881d32241481643e807900f601dc5735115a22a2832890d1210021480e4d585391379437e2d890dea13f1b8484f513da27a25ba8ebd1d701b935d60408d74a40301044bf51ff83b20b4a8fec7450a46323c03f9106a3f724dc4cd889712d947e600d8b81107d47de44b896ea2e735c43c69173131625045ef8974a3eb1e348b98941170625d28f9d10521a1455e8b99157128147c60668f4ca3df16b42b551eda28a44d28f5ca0d136a47a668189e4a3cf164c2ff51c985a603c416d4e63a392398c29e89a2a3c725dc1ac898ca36f1e648f191b6a3cb1ffc7a682d8a3c71b3c8ee51e1930a38c44a951df814600da7c1cf8312a5386670c898aa3bb26041ac8996a3af059c8eb51dba16628328ecc15f0a5d475e0af856ca36b16cc2b78ccd02ae1c6c38e860084033b1c10083ce82a311cc0a842898512093a418c83110fa206c8c28884a36708940d051a5806e00e4006519392b20bd44d0517d88e616bc2b551718d1e36648be8702a2c715bc2b885c5191d0c6e01683110405084e18d831904b6084a897c779225d457e007811d10b9455e19f8974a27b257c4b6896912d62c7c4b047a18f420f3a88cc2f522cd3e4e18781009dcb074c16d4e138302040a547cdd311c1226e1e583cf061a334a447c987127227dc4ce889b12dd0f1e155896e878b232c1d6cda310b1096604f80368317062c2c183ad0b6646ec2b78449088a09621d6c3ad078e062c44780030c860f142d785ad151e19cc33a844b1dca44b48a091190d1e09d43b582dd05a63e4c172896712e2384c4b6511984da09944209136a1771a341388692951f0f1c0c5888f078a16b48a085af22c20eb454790bb001e00447ed8cbf1c6220ea85dc6f50d1e35de1368640878b0eb41e3818b111e160c0018643237647142b5856f089210dc22287bf08e611b42fe8137030e0f1429380671ea246bc16a914104361a3c37a912d0ed63e4c482c2e505f62412452c97f1816259a447c5830b6229548dd856b0ade1124222846d0bfa055c09b91af10bb34a4033418b878e0eb432188a5151e19cc225888f2176062c2e1816702ba44b48a28509095646e20c5c3ad078e2294547888f2176062c6bb8d3d0ba1062e1d683c7114a2a3c3398449086e223c85d83f1225a45143de80030c8616fc772852b10ba019c10d868f04ea3d4c3b5807922be032c0c5485d875a0f1c4528a8f0ce610dc224888f21761ef48a2912d0a5616fc77280030c86217406b80cb0ed6446416e828d079605041e8485d875a0f1c4528a8f0ce610dc224888f21764514896852b0a1216fc77280030c8601e47ee8da503fa217406d8d11030244d650d876aa1cf06c41014ee5801e391c47980111dca32fa797c21b1e5e01e27c9c9571f26253285dc88f075a0f1c4528a8f0ce6111421b844b0892000c1f19193231e171c28490bb15ce326a85dcd290b8e1be47ee868d0d1e1eac03c81b50ad228cc13287c3014a080c5b8830d1b1940fe37c8dbe9e5f071c0d04ae7801e2b9a632cfdd00f12b9e72388f3002220b400d86a72001223e1d683c7114a2a3c339843708961124001864307e2319489685030a12149c2b5856f08e62b9c4478f511e5e383c59f4fe592ca14d44b04f5383620682797d1451675383e2558107061a0632573c07d0e063332447c10d228a1ef408c813b023a04dc45d8ae701c601e42558fdd167e09ac1e78e0f1416281c4fc9023111d383e8a28d711c1e1da489a4e0f93e2) (ReplayFast.packedGroup 6 0x18411881370e8a0f6c001921b07da1bbc32191050f7e19b414790f104f207dc0fc81cd211a43523dfc3e30c8619dc32081d916fe429c1f5d105167508060c583dd0ae203e400b8d81026e018c22480c300060fac10083ed0f7e0f8c85883db0c863b1c8748da9025a42626d4c3e322c636a43b585311ada14ac0688fb0a1d345048828da89d8f16bc2d684e9228218142988da98ed2458a100c0171b0204dc02f820119af0fb433c42018c86335c3de820099af164c2d785ad0026450414683c905ba0c1c8898cd687d70f8c001818b01f20f7406184490ae2005c02f8d81026e3b1c03083db0c8643a4336911522b61f041f580810dd643646d4515b8b2616bc2d6801322821bac719915aa1d31e0c2c983e30c8645148b890e89d8f46c476386431cc22dfa8d8c7bb0b5e0f3c1488012a2271dac889519b851a0f240fb8278a2e346dc3ca516393fe27b4502869923a1452e3219134966b405c19240f983160f7406183db01f217140098b3507da19cc5ddcc610cf12cd60c583dd0ae2047c22480f90b8216c406185c5002643641ed921b0dde3a3c59a866b220a19040dc81d9214e19ac3368d630c860c3c28484ff02161da45dd4b35a1e20f8c32183ed220a1da4578476584ce093a07cc18b07ba11242b880c301f20f8c88d86430eca04b48e8476587c642c488d8caf19ce047c1f7806707da0f8c88d80030c8647443b2801314b7086419247658b7e16bc87c428984320a2207cc18b07ba11240618571000603e43b28b350cda19ac398871b07de0f742b883211ac6030c32190170f8216bc2d685eb0be2004c8a08279037207641878a5b0a12042c5dd4b358eca19b43358731023e190c59a513b92de0d6c4ce5101932a20644b34b3587de2cd2808c1ab17dd2cd600c81b307c6019c1278219002616fc2d79141220a1da44aa8a0b13fe27b488089388ecb047c3b283210c860f8c398871b00062cd41f79016966b2bc48a287c10c2a2cd42d780131edf073413c47658e621c6c00190110ce23dbc009876521c708640f6824e9edf451432185bf0b5e3dbc871501187da19da6d4c73b04ce190252dc76b1447288c17582ed124d17a629c898e87d7004c14d8c4881f303e4336818b07ba15c4061811f00060fac52d80130dd617a4032849323620d422f4c0f903160f7406186430ae2047c335866d00060fac52d80130dd60c846b18067202e091439d827921b217a40dc81d90b5a4374846830f0a12041c8948bbb977625ba52dcc49048a1d921f5c01903660fac3b2c3ef00cd0fae1f5828b14b6093a1f5cda9002503e68a2818b07ba15c40618449023e000c1f1864301f20fac33880670eca00640d98da900260864145824e9b53312465ec23b064903e607c914503160f742b880c3089232bc08f859307c6190c33b8cbd1b52004c86c828f238d36a662483ef052a019a624c4b309821cea07cd14503160f742b880c30892047c2c9801907c6190c2d785ad002603e41f5867100ce06cc10c828b049e1d9680b876481f345140c583dd089232bc2b8811f0032005c00183e30c8619dc1478a5b064a3fe457890e901f22cd490e8493202d03e61478643039a09e438e876b05ba0b6410191d701e603e43024b35a3da2bc252dc21904e2296c03344498186054485d8012875b0a3423d418b88920eb40c580030c86312459a901107c6458c2468faf1b52399c9025011875a2cd4001818b089231247d783e320223b4490250118006062c8b88c48966b000c0c5844918923ebc321913b2022000c0c5844918923ebc1d686430cee111459a4faf9d2e15a49064b35a2c612347d786e10b82399c34790f1166a08841a380669f5f458c2b49145065a0884113868b00ce0d1c0a28b351f5e449a808c4490316000c3218cdd202244ee8cd848d227540461d68c490892062c001864320221b848b8868ca0234514808848d201536a68b18569241a0cb4110822700ce05146d4914b224d36a68a2887d1b5220ea8b8c569064d404676880c3202221f46f5883aa2c715c41908692a297059c0524e678b8e049c53e9126989311241d6818b00060f8c2b5856f2052123423982211892466c1928221024a2a141249171024a399c5738334989311240c59029044215bc092856b08e60eb400186430cea2d4c8a28325150a0d141248b3510d636940084b538dc21eca59ac61510f911ee0e382788893062c6248e010186452c1d68449228a11ec00183e30c862d4c3388b35064a088c00885bf0b5e3dbc65e4b35a2962d4c8cd849300ca19c42248caf031631247008571023e030c2c983ad228a11ec00183e30c860c841a8829921d22bc48b185bf0022071c59a5163a1d232bc8a2921d21f12d4e224818b189238042b8811f075a11ec00186430cee482c8a283e322c61d965a986150ec9458e7008571023e0d148b14b35966a09e290ecb35221531268a583ad089245140c5847b0006190c8dd8c490ce2087419283450c2a48664aa89ff1416267454c89eca2970eb43398449031611ec001914b1c0215c408f83e3195e42c489c832f24170c9410e916387e2019a8a5cc49043a0c941a2912d0cea45143218f5303923ec43b5444988f6062c0019163024a482c22486710f9e294c00886ef0446071c14782788893482c0c5847b075a000c3218677089210dc222918f2432))) (q (ReplayFast.packedGroup 6 0x40a20ddc0ef127227b433b91450c86282c3ab8d2f0b263bd41cd81bb130e49fc04d41bb9a5e06ec4fb4ef58c8634bc2c989ff13ee1dcc93d91ed21660fd493a4d2f93ee27fc3678f64837b2a8c4aa41bb93fe06f4303831513fe27dc47a88b323da06ec5de84a91de91d5e0778a0b0ee624e44f68677228a25540d58d2f0eae3bdc4c3924101353bde3ab91450cee03bc49c89ed12aa06ac6978a0b0ee644523abc67701de24e44f689550356282c4ce91c7115248e44c392910eae2a2c6ba90cf0ba205a40b38faf1ded433e3e084730dc6136c62486910476433a545ca8b213230bc37186e524760cd2617c86b185e21f2545c38307020cd423986e315161a423abc54b0eae170c2df928ea523160c94f917d0b664a3e91983349a5f3d6c50580030b264a7c04d91db130e152c6978757251e405c9088cdd25214a3e4aa91c724711d5e93380d90eae4a3a948c71f10fa4956093909915920cb42e18227001d49063cc9241008e261a920c4e52526405c3cc8353201548e64ce840312dd100636c84010c5148461b88373066934be37184db081634ba8a6c38307020cd26f5ce97024e21f2077c0ef126245143218deb129937ee7ff90288e3f11d492040ef8cee37ec7ad864301de1ad4392872710ae3ffc38f914501363ffc321914d0c2a047c92a471fa28a155430281850c2903be8a280ef0ee6484449d40ef8c86451433b8dfb0e3e03bc30a92390136249488ac79906a6445291cc643228a37ec077861501361da43b58df505f21204539919d9e0a250288acf5b1f2b405c8054ef18a8622f2077c0030cee451432184e50aaa160c94f917d0a1616b42d980ef0dca3b1c91c40ef9de23f74346845308ea15a402280ef23391c7e32191450cee37ec7ad871f25293d6e359846d09c20fc42c4849e8e3f19dc6fd8593253e451438f86970d6a3ffc8148643154a026c7ad471f9bf6164c8a2871f218a1dcc49d8c53133e4a7437186e51c8e0dcc0929115249d1c7e33b8dfb0b264a7c8a286430e3e24bc2cd892b11ae24046f48df48e3f19dc6fd8593253e45143218c530ed60b7417682f906064a447ca9017253a1afc38d871f0f2e0d4c1e5529da02e164c94e9029052e08847049150a53b405c94e52a1810e02241d1529d9ffe088494e8690a53f15542c18ab91c0a03e48be8f310e4a1c6c3dd813702ae000c93a81891fba142c058803aa53b159c195529b983a375a94cc85724394a5e372829106e23e1c1e7529592661dac17c894ea5271acc001928ca523164c4c9895d1212166c3ef898ea51f149c294840b080e035c7ee915aa51b1acc2368585093d4a2e236849ea513190c1f18c0d00054a1e10e838124854a063dd9279830e1d4a6fdd1451bf645149409278a50b055c09b8188a50713942a785faa503451432186cf0ef62f440dc876b05ba37141698353153949fe3dd927d8b06381293dc6cf05021e541fa859324ed37ee4f489511bf624d293cc933129e37ec4f352778a96149a93acab909ca15542c18e0501f21c940ab81370006062422980fb0a1549ce17f8301120149c64a28ffd131949be7fe8958a4c34984882526d8b6615ba935c53914a149a606480368b57236444c85aaa4cf14bc2208528a4cb16b49305263827a15ca930c5310a4e379c29488ff1ada15ac2b985871ea1497e4a582e512c949764a282e512bd496e3e888270861134e8888334862f0ce4152831689030be41818902886310c4219848109a5496680b9084a4af255c4cf8ffd140d495680b85710d120caa929c34514b949462b5845d0cf944ee89d8a0ca49f3ffc2b7524d823e0d42914c3e100f1449e8938a8494a748a4529524b8b8a3eb2924c6ed0e75491e37687aea48b0e0c1c08010a4870cb413c81250021490620383e0a47f0fd4612523d85ba0b4a84cc12721322a1291dc125000b39fc0028326889b180422685fe948b291403d52398022003c2418deb10350cd60078334a46f0044009800f20ae14e441e4cf5a22233d28c0c585230148d62a8903aa4674444917523191fe14ba917c6e51e493c660098f4d1e3148b623986e30d1948ae36d87e4a45311bc03d522788de004a912c99d24472e0c4aa52218aa2487e0c380f8a43b396c033520b8c861852586c9f91276282c4cf82ff161948161248350a3f315cc093821d043200ec20891d0a3db27dc14089fea3af47e472351d1802604942b94c6d8a4e154463651c7933a0cfc4aa47658eca07726c2cd851c313e4e6b18f92a36f04b44fb876312dd46c62fa83cea2e326b429f89dca2c71a7c4ca515b807600dc2965115a02e088466e81b322270a5c80b824ea1d308fc34950d9a02e0ca2611c76118451d961368764a1ab282c4ff8b9513d9000e2818002a163159484cce7f1ffd413e10e832ca03316fc2e180129d8f16bc2d980129b53061c48f4a13942646f2144d0170512019a66bc21900cd2dfe0318d810ae1062e1a883248007062c1ee80030ad51efe4c38a0b13fe27b44ce869f1e691e8614c8307079108066d08a0a83ef261c8278a0a81f340642fe400381f2062c1ee80030186112410085c50b62004c0fb87a10f86406c1f686728f430f7406185c50026006400b85711b020184118813700be335c8cd828d0f4107de10085b10b8a43640c583dd0186004c2e08019089203e400b85711b02) (q (ReplayFast.packedGroup 6 0x160c93e89b512b2204c2fb891e9027190c17d8d1e8edb01bc6618a0d228a190c4ac90ed0ce226d48f587bb20522c744e388130a721db40c382fb123d2c7614c8a0d228a1eec7d09029123e398c58e4cc380de28348a28c438c86464c3b54c2f84ca1cea527c11f0ae212e45274bfb82d2381a527d211064d2206527811f104f09bc1934813868a405c8c08d1c8e1f0a443728f868d9f160c4f689f70c0e49422fbc557243d1456009870e8953215c3728dbe87af405c1b883ce83fb0c1c5cd8d572349065619882f5073d03be4bc82a5128d01be8a2819500de03bc6978a0a81df190c0778671032a01bc0fe83d68863108c14043d7a28a0f5c901876887af32bc1eb8893203d0f5e62189ac83fb01bc0ca80ef0ce2190c8a290291dea190c8a28caf20521e5436791710ed101be0ca80ef0ce24514321888113ee27b44d88a0b00de07f44c383d7138644141ff87730f3209745ac8353133a25bc5fd851c87af22040fe898700de03bc8a28195141627b44f0867113621dcc4fb8b0911ea22cc439879904ba2d641a9899d12de0c1c6ef8d6d09920c6a0fec06f1102282c3b9819501de19c48a287950f321afc1a980e7024e426492a8e7f1aea3ffc8938cf71da2059c23688bf0aba1452073c86b185e21f435a885708ea3ffc744406f81de22048a2819514161dcc03789870f2a1e6412e8b590d7e0d4c4ce84a912dd01be0778671110226c44fb90291386160c0fe8643228a06544f68cf712aa0ffc2c185d514161dcc58488f51166078438387950f321afc36d83530a2a14c42ab85f7123626748e382f306be1f440378827102610c428e80e707ae2da25fdcafb017206e400648819986451444090c5032a1e641a98bfb01de19c432187690a7e46fc6b6825d16b2264c4b2830d1bd5330e44090c5032a45145fd80ef0c86160c66187688feb1fd44a04cc38f320d4c3ca86bf0ce214e42a28cc312f209745ac898f09522872661d2650b5a362c9108cc291033c745fd91450c8642cc78e8bfb032a03bc33891450c861dcc3ca87990d7e0d4c3b4886b0a7e441492a888108ea1a5444e8227203237ea78ecbfb032a03bc8a286710c863c748a48768a053160c2d68549205145262c185310a7227148f788ff23a53c76338858319ee07f432187730f2a1e6435f835314ae145267bc0030f9e3a2442b4bfb832a03bc33891450c8626cc67b8f1d12ee1dcc3cc8b5906a6478c4af876920260c1c8828d6d0b7e170c8f281cd17f53c763b9867112ee1e543cc8b590d7e0d4c8f184a912bd33de0778671228a190c67b89450ed21dac8828d6d05ba0bd492e80d115f226326f5d1051bbe35b267bc6710c8607f43b5894505ea49744c68c1d86de3e522fbc2990f76405c1e785f7030a4a6228ac50b20161ae480b8f1c89530c1c14c867103fa1eec1e883cb030a05fc0c38067253200b412484dd040607343ff431ba36a4a6a0fec4e3252506568a2864303fa27b4505831b13fe1a7c4aa819504bf023c4c341958ee627fc35089f70d9e181c47a88b3062a47b45e887970952097c0aa806f10161a7c0ca867e863707f450589ed13ee181c2c980ef228a255418d89870a2a3ffc9278f310ad611b40338119023a21f48898a8b8d2e023a28ac9f70b26451411a86b519ee27844c388f5116621cc8c4857d18390c6e4aa8a0b0ee6164c33886431bf61ad414a8a8b219e37ac4b7834504920a8c4ce913b144a45243a880b90a2a2efc4e181b90636153429452418afa1ab4642522b8db63b1412f8796983b1dcc2ce859f183a4a6c3ec922b0f2d37ae11088251f5e21f22d5cdeb0ae507f62c980ef0ce2451432181fd13521da43b585390a7e15144dd89d90b56244a0fec59301de19c48a2864303fa26cc3b4876b0a7214fc2a289c513c624742d5c583244237a450d41fd83fa451407786430ed616ac3b452398c861da4298850b202615bc07c8de302fa441a2d5c5930ce2190c91c8b950a62164c2af85750bae15ac47f852724060a045de8bdb0952143c0aa85aaa47326b44a891710a72151417a8583137e245c9108998a36b1abc19d8cf8a05347bc47f85268e4f01ec23c41fda052215c35a87270e4a07f42c980ef0ce245143218fff249e04dc3009012a05340a40018593228a190c7ff924f0ad611b462b911594ae142a889d22d2226004282ec01920b9444e3728fdca167340c4f150298b2607f467b80ef0ce2451432190138ed21dac930925d0a7e497a67bc06100ca160c55c8f31236a04a48098cf700493ebe0d8821f049d3e86186818707a53bde23a889c83fb164c0fe86b51bf507f62c980ef0ce2451432181fd13523bdc68189d89def37ec03290cf0b0646d4542917d1f5e20b241dc46d1d2d07f60778671228a190c0fe883b1deb26ac68189da9077164c6fd82212166164c6fd82950442019486791451076049c84c88250ae60d1412484730f82139c39d907d20263e841c180b103be0c6a41dc8811a0620f20fec593219e190c2c18ab922fa2a1481481251f5e20ec77a858322fa3ebc41d82950442000c77b86430f760d1488981fd07a60f2c0c3836f120a1daa7d0d0991f42003a867c475245a48cc8e850b3836238240d086bf037240927d7d23300213bde271928c9deb29d444441bb9e6a2672077c0ef03761a5c0dec93913da06f44fb4757a302) (ReplayFast.packedGroup 6 0x404e1c68e4690ef01bc30a8f5f10ed0fae1f58f5f8b8237ac9258f070dde22248ca854b1e3122262e0816502c222242b9461580de1854463c5c10f6a21de096864310ed185603787b50c29222693392308c2b04b432186150ce2404a0f6c06f0dc207b439288c7145a2222795c1850c01222603788890d2e1ea42e28ef506fa3caa77acef51c8d3cae3d5806e9e3b0c341e84ef59fb6023c2414e89870e21ac03c48c783da01bc37087251bd604b432187a90b6221de7c391f283db07b4744806f0dc207b43db888922263bd443b844914aa1ea42d888c70ce2381c42d8e469c0f1edc68d485b801e3f6c241885b105a0ce470148c780de1edc37086771e3a0a6439d487780de1edc77a86e11112444c2ba85830b163ffc94c8f1d0ce2136c43b8563207e3f6c7238b89090521de4448b610f5e0df41ca887683db01bc370812d0c8607b46f588c71c0e19c479584490f52171c2d88e67222640f2795c6e10b063ffc2c48f1d052a1cea463c06f03da231c79584490b8e444c2d885c50dc237ac00183eb0ce23d7c88981b30692112403c90192166427a80cc3490dc246a43d543eb825a0faa795c6e110c5231e0378ea103db01bc09686430f6a406479588c681ef01e40f68067023a02cc285814b0aba03dc05241ed8e62407c10d81ec918f190c09688c7203201bc3da90129013003c0098808a19b3d6c03c901f00ce42ce08e80b30a16052c2ac818ea03f086c81550198c8604b47c3c6710c29231e03787b5025a190c7038671118e3cae2e090f8918f1b844638dfa9e3b3a842e284e69deb018c032909e9d431b843d4444988ea1122744ca2d00dd381e096920a90ef003c4184809901221da6f5c5c10f5122261bf85c70f5d20264048acb111136fe06580369aeb252c2a189029a5f250417d89069a3f15ac22e8c2c988709b40cf81de963b1dfc3ca4a75849209141014879963a265a19bc4eb08a501be0379145225a0cdc43c89e512b229d43ed891e94eb0cdc321914500de44b443c86750ce629d42ac8769221e20ac6f380d10b7e170c5728cbe981322746fd4a75866e01bc50489fb225a49bc4d04879866e283c0378a0913e244b433a8673228a190c2af85d50ed21dac29882dd1886256488782fb123e061c021810b021203342c18879195e35c48be836f1aea32fa43cc2dd0d4e21e447e808f07d21e2c3c4898b065e0d0c2c0836f210a11f419283c90476315a19bc06f225a0cdc60489eb13ce27bc362877314ea42dc61c4a75866e302453a806f225a19cc33a91450c861da43b585311ab646840218bfd01a2379c0bd852b15ca16fc009800f1a5d302619b806f225a45143218c091a3e1da46c580410eda14d44f14d8b93b614d44de4d1f93be30dc4e04c0980de0cdc53a912d0ce619d48a286431b16302468f4da993c6150c48e4c09a28a01bc33a8673225a29d419b8d8b0c86154c60489570ed60b944b88de701a216fc2e18ae51c8d302602089db129e1da43b582e512d2302406885bf0b862b944794d8b93be254c6c587db1231362e321855300861dac172896d1bce03445fe815d0b7e14ac572800f080e34be008803a9a3f347c0208c6b93b631ac48a4d1f93c631ac48e4d1d8082277a19bc06f225a0cdc4f589e713de1b143b98c39066e451403786750ce644b453a8d1d13ce27ac321894d1a3e27bc362830d0086156c0c381090b26190c69583530ed6468406685830bfa13648f290d715713476321894d1a3a347e79589129a3b3c048d1433794ea01bc89686730cea4514321833713f21dcc68f8d2f137a253c3b4876b0a6214f416e82e50b0624544b48187008604240668c390d7e27f48be8d1d11e5347e32185931a5e26f43b4876b0a6214f42c1891505ba061c021894f021217f417284d912d2033455c913f11e622ec18f8d1e9a5f190c3b5894f05f60b9448a8f0112d1347e14681870086042c1e48371220d0cde53a806f225a19cc33a91450c860cdc50386c51a5e1da43b5853105ba347c3b6853d123a061c0218957021604241728971019a160c61c879d21d60d4c8be8f4d1aeb07348e44d1f9a3e247417d89569a5f01bc19b8a75225a19cc33a91450c86164c2c185550ed60b744ab82fb05ca24744b8818700863c0408485fd019a13647a68ab906ee435a68fcf0112e2340e1728956866f29d4037912d0ce619d48a2864300821dcc19b87690ed61e5416e85550b061afc4fe8d0322fa16b42d9876d0a7a24640c3804302122c047a68d1d86ee073414682791082080a19bc0410c0e190c2c987690ed6340c19b876d0a1e18a2681c2dd0aaa160c35f89fd22fa3cc455c856b08da0cdc3b6853d1232061c021810b021204e462b815f1e9a09647a8908d0526071c943433792a60bec1728337123133de1728bb6998708a40d04b1d85ea253a53ac06f225a451458e86431986265453a894c9987190c92b8041133629d44a94b1d93ea279c4fc894f1d42265a44dc2f512051db64e08041138917de44d832680df01bc50691450c861db433889b50bee47a2409c73b10921a422fbc06f0eda19c44da85f7141a451432185ad0b5e16cc4e38cbf0a72330c3dd876f05ba25648b288131b522c5a3b6c06f219917de0378a0d228a190c2fb89e50eda19c468189b48edb01bc2fb876d1316451404d45f780de330c50691450f76)))) (q (q (ReplayFast.packedGroup 6 0x282a80fc1f301ee407c4fb903f941627b450289ff0d82465c7bcc5751ef215aa0ddc9870376282a3d1c7a3116d407e0f989ed01ee281450586a7130e01bc3d9901f14aa15bc0b08f35066a0df44ce501fa03e27b281ec37d06fe0cd2816c1f313da03dc80fca0514161a9c4c3877918f9404e25d84789fdf47ec4fa4fe59cd61eb2619c07f18653e1e1c587b29ebf190c6714ef580fe01f437f4ebf8f722d8258fc981130a25dc4bc8b1f130537f63dc8d9a9a7b1bdc69e4d1fa3023f542b54cd1830617f2639c0a318e615cc247856e98f30e345a3905298d73f748af80789813183c63c48899ec245fc6bf444d88e622721a6d0f50f6507ce07b867303e60d342c18ab9238a11340ab8cd0869b0d3407b81f30ce604b403786431112302463589711a061daa635c7ad04ee404a604c9e3025a31648bc4889869a278c0f9812d00de190c6f59178869b01bc07b867303e61eb43d4834d04ee04b4321888918d60dfc1c6913491131bdc25d8783223631f42b5434d84ee22249338a971fde3d3211fc855047e0d325eec995147a259a599ca7f02122c041c58f4c94ff056c0b281088f4711b453f41f38f4603dc339806f03e61adc0018b331572334403e81610dfe1eca599c0f703e61e0c3d1867300de2ccc50389f913de28043608d1f13c604b432191790b12162c2a58bdc966703dc0f986b700061e8c096864316661bfc03e8c090ade441c88a4c09a23630225eed267231e3d442038bdc966703dc3d1867500de190c59987b298131e0c63e4a5785ca3f920f9c7a301ee19cc33a806f14ae1ee42c1856b08da30242c1856b1e622ae4342868b000633447ea812300ee0d240d881a103e63eba604cab9181235460b087b2981304b43218cd10006112c3d986bd10f6091c125913694af1e8c07b86730cea04b403786430f8630248bd806f01ee19d433987a30f86190c5998a5694c30a4c1e44a57981204b432187b30df231ac5308f310ade3afc20e812302323d2423686850d1601dc03380031ea607e452b845294c31ecc37c8c6b1ffe162414984eb167614c46a8830d008605ec08583c90a0a093411f845314c21072635c12d0026003c008917496671f0c1be837f076a0ec4009800f11e61ffc008882d006a006c303914316653026321854b24ce43cc8c7871f07ea110c6048cd50d7e1be47a680cf01aa057c8ad8573249e087c0d886850526093c1de8a75037204b43178c6a98130df44448f4c8f4703dc60486b7000601fc3398675025a01bc3218cd10f4631643d984b5097e12ec2b584fb08a6010c8dc47a380fe33443e1812d0f4643d41d883b718b21da46cfc5311bfa3542668c5831572155461bd1070a15302607b806f0dee11cc60488b7093a15aa604c47300de1bdc3464be78712426403b4b3b825a2cea5c6c157026e46ba2d5c11d001e11940334317891e15ca0f6c779062d03de07b81ed00de16ac64d8b8d0f6e328a5c6c1ed00de03dc2d58c9b243248cc42b811f14f9039e64d86ef070e039c8588e668b5701bc78381ed00de03dc1c38389066a16ac92544d388e6134c9318a5496a71a7c51cc775118f471c3c5489788e630222d5c06f03da03dc50589ed13ee0e1c1c483350e4a16ac4ff869f1efe2a142b7856b14a6047c18f832308ca019c81581b112aa1b3e55189388b5711cc86785aa81ef07b403780f70f6e1b3c7838c9b10271bbc3d546cf83da03dc037837f06fa0cd43db924a89a7215c91644c9947225ba07bc06f01ee1ed42d881ed130e282c3bc89ed1d4227fc34f8be70d9d03de0f6806f01ee46dc87885c11e0e3d7c4c38a0b133a0ccc4f68d9f071a0e2c19a8725245903de0f689871416267419989ed178a03da11cc38d0716492c19a40f783da261c03789ff0dc203dc75087ab03da01bc64d85c50b263d7c4e186e113c2267450589ed13ee23d445988730c860e2c134826f12de225c49c86711362204c88283ff171a0fdc34b885709922bec28e84f3025e06fc16187c51b6e2a9411c87d881ef01bc0f689ff0dc227dc4f6872509a6171c2e087a51936444c07b86770e4a171c88980030dc20d240d988630892433207bc9c30e621c94321867113620ffc57d81b904f2086c7ff905d01ed134e03781ed13fe2d4c0f68a0b13fe1c9403780030e5e1b841f58449251629542b78ccd09a50fae2ba918881ef1cbc3928003251619c41a480f683db01bc1f587b71ebe190c0f689bb118e16c493e8b4d1351231e0968643217a1da20f6c06f07d61edc7af812d0c8607b42d88583157249f42b587cf118e0dd409287af0dda3d8a463c12d247107b603783eb0f6e04b432188c703da1dac6e28b612496171c38d41ed918e07b403783eb0f6e3d7c09686430ed21dac5398c3705f21a7c49d4c378f6e04b46fa8b611dae492c2e386ef1de9231e03783eb0f6e3d7c09686430ce243e20f6c06f07d61edc7af81ed025a190c4df88c70b6249f466889ac918f07b403783eb0f6e3d7c4df812d0c8630dc4ee471b870a40b47fa46158022004c41643eb8c8604b47c3806f0c2a0fac2c185b1025a190c3b4876b0a62286c86f871d20710fae03783eb00de231c03786150e3640e4096914a9ec71afc37788f30022003c0099057107a3d8c4164877a35e004c5ee461580de21dc2d88615025a160c93e856b0f9e48e280cc38b0f55) (q (ReplayFast.packedGroup 6 0x4b7e6fc8cc4a5bb4a7c1ef92a2a5b711d47ab52d98dea1a5296bc38924754b563739004a5a7322c37e8f7c9b47006400884190dfa368a968c011223e1bf495252cf8dfa01e42048638a59b0e1c78952cb892a13aa964c6fb082618e2963c07d240117be5ba801087af17bc1eb52c58ad211a486c52c3933e0d6c4b852c1897a130431c5201a4020cb2133c26b04ce18ea95fc26d04e218ea95ec1251eb94aee11086b50d1d4ae642c8475116d0c5e0938317150935260318d48a56f11cc3798aa0a56b12ec25b8be29877104c1f04317862e30ea959d2a310f62a5c31d52b184ee1c02957c77b0cf90646361877b1859037e06f819102d54ab62b5856f024a4a8c1ef803a9487104c52152ab8026004493a52a9810201fc913856aa54f25341518966979f2f3c1e252a58c7607540cf8c1320094a8e31f8d990c714a7e25d84b70c714a7631d84bf0c7d4a6e2588602a53304940b28004a52b1afc69352938ade15cc281924d896e1142921d243064a0cb4122924c8cff183c33f529181da17f28b1c32f19f122d66d588b506b6458a52ec05514b94a3e12581b494b7296c033528d84824844195528b92fe26044c58985008226223b6c76d13794a1e48a89190082244a81ed03d132d49fe0a783a0a3d325cc8f2d1cf12d13e467c881252132483403b4f9180fa01fc8f24651a23619444f54a6980fe29ec1c491e91de923b64a7895912ae3e444a648ab80c6018435e486d90da22ac4768a68a4f7219445188e514d149d601d80370a5d49be0db8da4a4cf0a3c932c1cd0415209e413832aa45f0e0491752638d3e254292fc0d91e99457e0da915ea4ab149c29492550816497a249c45908ae124c27552618ffe0a7a92fc8fb1ebb15cc7ae856ea2d316fc2e191689e830e047a0525785be2eda92ac5270a520f7c928c8fb0ae548e612481b6a463149c47f856aa45b09ac105522187020e0c3ff82d6a43f0c94908c24d06a12d0e0688b4299eb092467a518b88e615c2328c9e7132a24c44f486512315482e7448011223e47a2548c6bd222a2a4242fced110bd2a1e543839699171ffc7a68c8b1a19480673f822c8c4f0a8c16f8627180947f62e383890f5947ee2bf85dea3db1c2c3608934a3d70e248f4482d905a47a430a8e899d12049c53e51e9824a48348f4482d870e447c1c48013105947a603e85c717ce479623a91d09d131be41138e8908ea1a528f1c7990f2a0d4c35f886a980b1dcc60251d3988227a23b6c76d1375473e8e78970a39b1de43bf8a0ea07b47344ca48138f6e474c9258c9b207a204a8e9c7b70f5a492c81e515f841a082413381de96433a4c48d44c98992261a3fac7f512b1189e3138b20a213011477f4cab8e7a32ac39b4e7986fa39e241ec00f0026004441e50a3892e13aa850c4f10ea13a862ad817d0bfd34c62ad84e51a611b5e3da8ea0847308e43d6435786ae383236ac6d70da919161bd86449c1f010c7074d3d824634f27b8cf4d21452bbe7b881b48eab0e2c3aa414782d2051a3b0c6f11bd63c7c57787a90b9621ec32088cb04de1a5488884911fb103063b082c7018202fc8504e7d825a4422527c347149d2b9e0098ae69c1f15647074d9f8cbe39f26cacd9f143d0cde01a833694271e4c5094d3d9a7a457a656cd951959428e3ff90a29ee321047b84ad38eba2b4a023c793008d31b620a8c6c9beb04b46fa5117825a445a86bc07d21ad39ce2c1856a8eab1bf4739414780fa1d5209fc147027d29e63448a78991b17246464bdb8c8e2f6a8d2c75b23491c3e2f8870e89a7171426944018eba10028e2c50523f91b4e2a286d2a0e741cc0824fed8b823fb27f4c3851fd1400e33590029e471d7c7914a718a6e29c2608c12d18212c8e0968b228f8f04b43e344a980c212a267bc12d19ed3a2637c8e889bfb16f46fe4e679cce2a12897c2a5225d46e62a491d2872b0e5479851038ef2440a8d3c169234d31460968c50962f0c1c58b4e2d8b6e38b2425c53310952d162a98b449f9f15347e74ddb8ebe376a592c12d1649314e0968c528fb704b43ed48ad83b222b26e1c12d1b851dbe096876e945304b45144d85862a36127ebc0811fad43163c990c4a0cf1e9c833408387ba020a02ac24d00a937c61868df0a36b021c04483a48d8f1b1c51f51a994a2254a8d2c35d0db61e728d1c7b305aa1bbc37691f0940727ec5018a09108e26d28c7c4b708b145fe39f8d3709cd45ee20d8ab4979313cc5e451798b363102201c1a3080545d622c845b1d0a12fc8b9cc330f653a4e1aa82ab1d2535fe00780131eae404c031848f025215ba68ec9e313b2276c68e89e4998f331c6bf514b813626027f7cfef1309452600b90130ae5450e262870aa27f15d48b65137811e2562416c00f105944d617088b0a24f09cc0ef5115893a1af287cc07700f601e443b4337807601ec19b50f5914a27c2879c48b09d143b6867898aa1d73cd44d04615801e1852867d201130943362ba9172a167066c01c505d8a52149c47f8fea9f973f2c4ac5053a1c227c281fc9e713e62a6c4fc502d85c225527f5c56b1fd615ca80fd189141523ae1be87b283e707cc4fb80f7207e23ac03781f3203e1bdc37c833513da03dc33a8987140a282c3bc86a7205a3cc42b7856b02460464236868510fa019c1498ce71f5d23ae0f9899d13da03dc4c38a0511d6) (ReplayFast.packedGroup 6 0xc7c3d482330f6e0edc650cca115ef371c8b343b780be0ec45f3831f076e2bda5f3c07f17cd0ede3d983b70716074480284b70c792bde02f87b307620c7c2b9816115ee0ede54d838e84671ecc3d48a390f860dfc1d583b5200a4a7c119424f940a27b461a8a0a84671adc7ab80150466093c0d1911d11120eda616d1050762017c70687b30d7e1b9c5768c2d0ccd38362b5929f1c1930b618f805f0762441451c8c2d0d7e1bec5768e0d0f5a1f0c5cb902b1362281432cc65913d940ae815916680b3016403b502ba4ba19748d0501b940e195c4f74ec985260f240f5824e9c1b15bc0b092b2985b15ac3d98b3506fe4a7c4654bf1a1a21e245054a53940a24e45f8899c8763190c02f831f07621b9c33687a90f6e294a5f4c01506924542421c07f02c20e347ae857300320f7c4214a53a26232821d8c3b10b06190c2ba910521a2465a1dbcbe9140d0ec633c864300be0c7c2b5856f08ba1f3c1d88783076e294c3dc8b350d7e1bec3198d7f1c1a27fc5028c2d13d938368688ce31cc6424c50d4b358ade15ac3d98161071e074476488ca876f15bc321807d1e26441c1a9838b0fda142c298855721510ec602f856b0f9e15bc33c8643063e441451c8a530f862bb435f87b3069a0dfc1d883b7211a441c28588cb0aba12dc08081f90c812bb688d90d1136227845dc8a0494a719e457687ad02c2003c5294a398dfa3c4c176c7a906fa1f0a02fc05f0dce16c488285c70b8a0c7c59a9005153628e42ba8fff0b120a2c2738e0d19561ce43d2824104f2076417689b113da198449c42ed9252459c49882ed12cd28e602f85c70b8a1b9c59a90051a4a16c454d831f1e0e106431e81d914713c1e6b1801725ba18e431d87450ae20f6c0ec850b02524234187855d026e0402706d1051a4a43446bbccad141534963db8d8e966b017c336831f166a328640989ed1272261c4aa88a91339301e00185231d1604a259ac6430b6247ca54dc6fd1b39290e4f68a0b1272261c4b7913512a9017e02f85b1220a171c2e292f525464bbc141863b039e4bec90a87718cce434231ad1cb12f9017e2c985b10c86017c2ba910521a226c44e189e1180e281202fc6430b624414650831f0dfa190c2d891050b8a171c6d1867918c210641ef80170ae204a402f8061026e08c431a837d212e1fb45128771223920fe4c48e0d133d18d63d5919b0f850c7e18f86f11d1213b444b8ce50712232a276c5c50b8e232a18fc4ed0dce18d43d487b5166a3c1c1c492cd063e15d4882923b214e190c3b490d48e5f290c009431f8ad615bc542811f063e0c8c91388cb10b212dc232907f00ce42cc8154635966a13b42e285c71b461cbc2ba8fff0ac618d4398800f0c2a391c5ca883e8e630e1c85846358dce469c9778ac704320a2c3928279000618d41f0472f8b8e17146d184ed0dce1cbc4658ca300f21edc0938ed1104e352423c472f89da2cd437391a725de2b1c39887250e5e2a6c2b483df1aee0cb254dc00307c215c424f8635023e349403344ed966a13b435b800289db2cd433c84ed259a406c2c18ab90ad62a140928a53a44e11745298da303961bec7644a5394a620fc42c86bf1535406e27692cd203645842ba8c910df60c5c7ae81251b46475a8b0c4ed259a15ac2b78a8508ba049464886bf0df6368c871ca9b107d406e27692cd14864b5c00944ed8b8a2cd433c84ed22c2000c4278c6125dd13b659a85b1220a190c2768ca1a1a2326a276cb350cf2171437e81cf09da106432044ed8b620e1c80d8ca1166a19e437e84ed18c20f7c2b8811f0d6e1f0c24f9017051a438c0334ca19ffe16242b2821921b21f0a59acb351942456696691bb0f9e4b248e84ca1966a17142e3915925452cd659a92cd2476328437387a90f661ed43db8389200a4b9c94f856aa5cf44142ba87ed144a459c86a52e1972a282a650cb3524764b84650523ba59a0af481c83850df648ec64552e1a59a160c55c856b024a489c94f92e09537185454d8e4699432cd48828ca119221bec18b86bf22364b3497f856f024a4b4441e851500260cd430a865d25cd4bfe1ba8b3519221bec18b92cd0aea48ec97f4c6982f631a25c9cb9314154bfe968801323ad328664886fb259a1f0c8fe8d0d066a2e7c4714b358b8a171c2d88b350dce328480287b70f4a4afc133832d064a047c9088d4909ce1ce251cd10514724b4c97ec9ff13da1a7c5054a3994724b4e50d91669253197432f8928947327fc51c8a0a966b171c2e28b3525fa0af49694b35a5fe0dd42d884ed0b8e1adc97a92ef25ba4afc24f8b34a5ff0dd485852fd8b6244142e285c725a216c43e18ca10dfa4bbc0078daca5f728144f58953217224da97cc9e1129642e449752f79fd611e47ae80631ea14bd62e285c725c145ce0e7863c994332848024be78f6605847ae857307be18e227ec6fb22e5038600b812717ce038454284fd0149037e1c4812501bd4bce1c58b56a2a308cc8a852f19eae489c95a87269d0b3a1424952ef8b8a171c00952ed87b646ea975c5c50dee225a974c00f002600d25e4c7d9034e2f22930c2c712b52a0650b8a8098e31f94638522da4c236649164a8192f2256c54089069c3f30cc1c7887b1c3d086e10d828704f138e64c4899f1c72278a973cbb900354b963e7869495db171457652e38dea3672970c4192545))) (q (q (ReplayFast.packedGroup 6 0x34534905d0f0615348fa8b6f93f226cc4ab86d3123929a65768b1f1ffe15d4127800d14d22a5c5b792d322e21dd45ca8bbb13292dbe00689f913c626cc4cf89570a7e194c5d54a97870a3282534c7c3192229a43d683851cd62a5c8ca84bb0a5e15349284b1f95da2dbc3c1800d049e07cc88285891ffe15d458f8d730f6e0a5c7068b8722fd38363db8b6113f226cc4b889570ca63b026b9c78323ea35ca6d1c98d05ea251258fcaed001a2dbc2ba8b1f1ec243ba5b7c00d049e2dbc7838da2904b049c18b91490ae612bc39c823b048a20925b7d10515da3ffc5b78e0d070a4b4a706c24f25a6328615e90391cfe1bbc376812519152eee3c687891706498c56b4b6f8f862eec1c28b6e9777093c3d64aed849e00342b5856f11fe383457692310a5e153429880a302be23ec8288ed719aa40e43c183530ade04347bd4aed9c1a2bb45dd8ca10f6e093c2b78d0502c21ea43768d7e9f9f267c4b8895713120d5441f4ca197761e0c882800d049e15bc0868ca106a63dee3f6883f1ec627cc4f390db13013d8e78990d099430034882824f0ad6117465087b30d7e2f4c81f4bbb9c1a093c5dd8f078f6e28425ddce0d049e15bc0929105001a2eec7834f138c8e194c4d44dad802236b25ddc12d0dda2eea783c24f20724b4a706caed001a093c2b588ff0ade37ac918852f0a9a057c7a688fb09760d32576c00d049e3834267837d1e0e48c466a85310d7e28545764f07a20a093c70684cf001a346a706c00d049e15ac47f856f1c1a1bbc78392310a5e153466a838b11f53c1e70686ef049e44143d9838b25a5385e37783870f653836040824f001a1f0c7f287a89bd700346d1d1051a3728548684bcf8dde346a127c24f0b62171c2e2800d01ee2f3c19a8bf124312f3e127800d01ee17042d891050b8e17146168bf1179d35ce4f189c512ae0a144cf4c2d8b8216c40069105185a32826b0c647186d32864f389a9132a25343298c3785ea338a616cbd321a219744d54bf18dde1edc1488caa979f23cc5a0883c96ff17142e38ac1070e209c0938b7e97771bbc7b186150c8e23ca5bfc327064a15a4914822c96df44149694add852a0834125873895830044111911f0649225e4fc8bd313dd13f65cf899689cf44f42738a51174e253a273c9f5135e134e3298d92849f003450a85c10b62441486890fc80b337148b3400d801a01643b084fd0f6e134c3da85c119ca093c1ca86f11086162c7ff858910ae139c3478e09222208ec93a88cb0e720e340b2815b0c8619b418785291f9e14c46b090d113da282c49c91ad130d210e2698ce5072a1bc42b5856f1c1a11b40b0872518d6232a27ec059001a1704672824f072a46ec02f858315ba2ae42a48165186d093e37885c1259a225c53d88ca80b300342e080590dce3354127807d17ce19b4421424f801a2b0402c86e716de16246f587b7049e1704040841709fa41bc978424f99aa21ec2e0824f0c812dbe02c8ac1001a1b9c6f587b719aa17042b5856f0f9e05848838e0d0a1619b42988ca09583016400686e70b824b3491d8a7b1196105c29785270a9a1dc647d8f7a8ccf048c7ae40598cce016400687710b821bec2ba824f0a5e149c598853116fd093e20a92f709f614a202cc7710dfa1bec35f8667001a093c02c85c10ade38346bf8e1702be2b042948415007614c41c98aed20562dbc5024b7fa126465a3b8c00d049e01643b88a53882e18e23b8c5c117ce4acc66a4667801a093c02c85c1259a456433386fb062e1dc42ba8fff0b12465c52991fd071204943e1904f202e43645f2823b0a5e149c0ac853107922cd616e916694a71bec3978283179d1dc62b792ad024a4b42333c5c11921093e2e08add157246e4051815f082e1054141803b25ee447c66a40598c8600342e080590aea446c3338783049e18c4293853117e1093e3c1800d0b8228e42ba8cd51bd61f0c1bf88cb082e149c29890d1049d199e02c800d0b8215d43218c910c62465c1d8c527063f14c486840598cf200342e0856b0ade1f3c02c8a39063e1bec31891d91afd0c7e2e0856f19aa2cd40b0837b220e232c28584170a9a23ec29740598b8215bc2b592cd150a0494913927500221bec648400d801a01642c185b1157229547988ce502c2106443d8b2e80b30034378831f00b233943d4839500be134c20c8b2f0c7221ec139866d0e4a05841c6868f249e087c0ed405f80be06ee37887a919ca3ffc2268a390f860dfc465405f99ca1bc452a856f147205844654059801a1bc418f85c50b8e13b443180591a4a2e4402f8f0725e9017e378805f08ea1064597887b04da3c7c392868e80bf4b646b9826f1e3d01662e285c71b460034378886309da0c7c02c8419002e11d45bf92b880b32eec951400d8762017c18f800d0b062ae42b58e0d0f5a3c4c3d987b50f721afc37d911b1afe2e3409180590a6243cc2fe405980b2199c8688a5280b3160c02c83df08d218fc27481d10bfa155c0dd8233a046459a006c3b100be44146168575001a4bb431f86390dce465c84b8770801b30b418f85890b1615d488283b100be08cc37d86fd0dce465c43b907f06fe1dc4006901307be18fc84bc1d1212500367f58573024601641f08637001a424e81590d0a0ff446c8cb878317e232b480d43b78cc626a2119cc2d1ffe15d488283b100be) (ReplayFast.packedGroup 6 0x38cc12c863b0882142a577c023025a171c2e285c1001a2bbc1f684ff180e01e45b98a151d0a1da459f90bd14e6010c5bfd0b91b624be2577c5c117922cfc6b78aef07162d5c68d4aef8b822f2459f8023025a2dfc57785c70b8a003462f847907be18e46308ca18c8637d262fc7450a162fc4616c079078a075460dc4410c752fc620483e096ff018c6c0857108d201e45bf8d1a9793008c2e285c1001a156428587451e922f241c591c903b207340e980390cea0f7c2284bc99e9215645e4847907be11442298643008637d25e4cf490ab211a403c8bbb03aa18ec321866f1be92eee6c48b8988a2114c021867496ff075459d863a963f43447e0890522cd2bbe50a876894d319d402284548047171c2e285c100462206977800f09a7004430a801b1a9a3042011c4d3070e008c80b843b9102296a011c387004628542e0800d07e210ec2b88469065a088c03c84fd11d72cfc868482d92a2254c683895689fb02c42ac850a88770e1c269806515de00341f887ab0046285435b85c70b8a17042b4812708760f845bf80790642481c1d68df488770fc424f84c500c6285488d83f5087a3d2c21d850b016e346c85e8a731b1642e44168325077a13f47a091ed25f520b61368265040e4bec62f893489fb0ef41e18b0089a70e1c3e187aa8473286c6714023870e171c2e2800d0f561f0c1f5823908f2405c01142398f860194577912100f2049c587882704da09941de8cb7047237147af92be87d70fb4204864107c209b4962424f84da0b6c11942398cde0812011ced1158201e2006c00d047220b437080231db100361278239004620b450586e109a600341f5881c801b093c50584d3130e00342ba9186801b093c11c8023105a282c37084d3130e00340f98a55066a13f45458954907b0df437c87ae905b093c50284d3130e27b45058bc112a91b5e37c88eb2085134e12782391d124bac8f58334849f008c11c824f0dae134a3d8c4830ee345ac41a44d38472093c2c18a55004615ac23684e91572003450a84d302ae0c7c2fe44d3801a2854011824f0b0615ac55c84d3220e0c7c5dd44d3801a093c81482390b062954744882d11e648dc5e9424f849e134c00680f704721b8401187b119aa0e5441e841b0ee2059455a483d8dc22954239858b1ffe3fb442b84b10fa91dc611c80230dc233541ca800d20ba153420d8f19156a0e2c3b8481d9e6215ac2b7846d0232215c66647b1a20a3d8c882800d1356279c273c65d21a1134e11c8023085b1b84199d2bb1bf5093e011800d049e37ac82e853106661afc3d8842c866737ac006824f004641742988332885b26ac4ed89f513f2198c266870b0d4e279a199c34d0f6226ac4fa894f12d2198c67042ed8a7e459a127c239049e0034216833305da1bdc8f58f4d002645ec8f9442d8472003417686f723d623ca176c0231921093e6f5802304721be41768cd48047139c2d885c5001a093c64d8023140a03dc5f84023849e26c42d889e1001a27dc11c8c9b1d12261c2e089c3141623d4439910521e225543bc82a509a613345c4857f0afa193c1ff842d1836023c3ee86a7103a008a269c6112141093e11c84e70b8216c4882800d0b8e171412786e101ee3b5c5f8883d09a623ca127c5c10b6244143d8824e90931a5c348424f8b8216c4882800d1356093c4fa44e7847217142d884e70dc200346168c9b01ce282c2e080f713ee261c878884912a92226132868e90930a943bc89b1138623d4459887313da181c324875109fa2f2c34b8857025e186c0d68bc89027265c4fc8f3513011f56348823b0e7113f685d868f1092099439c41e98a2a415c0f488e289cf17042d89105001a43c411c84e71362326c4f089f71386281474483ff0c9e13344c384330f863c0c44781e112de0aac4ce8355141623d44398955171228942be857f1836299c3ea82c7017a0072273c5b10b82003411c85c50b8e44143e184e71682263441e8b9f1e06257a273c8f309fa3c0c4b4424f8cc6434211cc24f001a22242c1856b11fe46e4006823909ce26c44ff89f71386211c4098a0489cf222411c824f09ce133c18c8a690dda35fc1bf8d0494d31ee43d44a118aae392a273c889049e08e475f800d0632354429884e68f634344199c64d0ca626ba18cc7b9142108e61278889157204340068a69136227fc4fb8a0b138626743ba8847140a1ed43d88239130e25bc19982ab06aa0c62534c24f1112160c2b58ab914d21ed465084e309ba11e43d486ef244e05843d64a6991122c7c0068d510a6229a44c69119128929a65a0887914d1354612785830ad62ae40068bbb220e32d677a8d50963f093c4448b1f0f632ae409285830ad61ed465084e309ba11e491383870f6132863da8ab90b06437c300855725092eee2c18bab8f9e142a58fc24f1112160c55c856b024a03c450d800d14d22c7c93889ae963f093c4448583157215ac09280f1001a2c7a078d039070a12ec7fd8d9905a622ec16d831301e22dbe2ab850a963f286c534865319c529a690191669113003444489b113fe27844fb8a0b14d2204c65a4aed933a27fc8c88a0a94d34864444cb1f15da15d4127800d14d22eac82e854d16de222426787b70f5a492c1bf8f18975729a45768b1f1ffe093c0068375068a3c1c68d85310a4e23fc8fc832494d32bb458f8575049e)) (q (ReplayFast.packedGroup 6 0x3ee2d88ab9024a00342aa85830a16378c2b592cd0e5e05c423c84d9081a17f407d845282e316c4966846509be0a0c4654023851244740b8850305121e0c0068171223604b4011856b1ff6323c1a68c590d021c9c50a8769227218d45398535067225e2393c0230ad605c464784b71ff61adc0018638845f20fc4ab4171851244741178289004600340b88a1503e61c9c7a485670eea0c7c2284775896e0f7c7ae472782e208bc2c58289004600342b98feb0e4e048c05084fb0a52346c59f90bd14e6383c5bf47278512008c2b98171196a3d5a0b8c22f0b12008c0068c7502e215cc7a484fb0e4e005c8a48479069a1dd49494727845e13ec01181710ae63d240068c7514720a242c48727003211e403f929325e21dd2393c22f09f6008c0b885731e92003463a8a39051216242c58a450e4e21dc2048d6908a219bc2d58c79008905c6006802318ea28e40b88123001e1bec1a688db0eeb19bc2d54171801a08bc2b38bf109f6162c1448f51004631d42c48f5702e20cdc0ab87ad07261f0c2d58699199916ae02c8d73217908be144911d004615bc144822f142a32d4883831f0a1508be00680230ade15ac1448a39045e019403085ab0e5e46bc0949013096e4a7c00a834d0c8219bc0ed45ab804615bc144822f00c23d44032800d0ad63d2403f816102ae11e43d687b308121f0c2d58b9705b62d1c022863308a916ae2b780611ea215ac7a48a4f0a02378c2288699194108be011856f147215ac11781230b5508be00680230ade28e42b582890c8a00641178c5708f2142c95a8880845f003414480230ad615bc51c8645045e3d24031846502523d445c681610f5a1ecc1c987c30eea293e28588818a62156458f47758a02378c34c81b7034218cc31b84508d330c346a34645948a191403387270232004a322c06308d201dc09443eb80260cda070c00d0a96156400a80e08513008c14489ff140a27b450583eb13ee1b047bc8b8087d7282c50292cd19221bec19a812518fe15ba144c023001a0fac7ff858909f6140c64886990eea0a241c290990f5a1f0c80b843b10461bfc10e8a448513003401183eb0b1213ec2818c911ffe1a643ba8a15051249544754289801a008c1f5858909f6140c6488fff0d321dd432282890dfd1dd637d84eb05051a661c481251cfd1a0650389ef12ae25c41728a288cfb406c8684645897e12d45c444d38ace04948e880111a990a261f5858b0b12285464a911b0d6e338c8d08a1b0c36068c14443eb804615ac2b78a8508ba049464884bb1ff60fac6f1850b0a62346c35f92cd0026004487143eb804615bc0928c910ad612ec6cc8ffb0d7e446c7a4845d001a15642858283192a285473591c907d6453c220c7750cf90fae4ab8ce112e10a0e966828300224ba42294287967e08ca046ca0712a60ce44c24023804627fc4f68a050d3202342ba8b92811b008c4ff808d07c600341f683f11c02148c88e89ed0b8e1714768811f10fa019c56082491416448450a834a811b008c4f689ff011a15d4970408d8046447401189ff13da326c1c38a0b011a09c4192832f178902364f68a050d32326c1c38a0b050e023450a844113ee1b042e090f113da1a6464d8387050e171c2e283eb10fa088c56083ad24722a54762444196a6282a1f5c9f70d8243c434c8609149e3b14314870d03720fd413d83e104f211a466b408d99360e1c2e385c5001a1eac04683eb0f850a1e3ba8609161e3b44107845d0d01023643e8441158248e489040238b8e17142e0888100461bf450a8c95001a1adc2e385c51b321e9c2e0808d0b1213ac14383e309f2000c7428b571a350a1e50a8d1b0a622cfc52b923d19c5023601186fd001a171c2e0808d1a362cfc05884fd0a4604740518e0f196d023601186fd142a003435b87a70b8e17142e0808d07da0fc4291800300f20a1c68d8d810a622cfc0308e85008649ba143cac1202e338c89888bb1435023601186fd001a17040468d1b0a622cfc28587451e922bbc5c4408d80461bf450a8c9504e200342e385c51b321e9c35f812d0b820cb42b490d10a622cfc5398d8b0a164724046807915c60f82046ca15223600645dd84c519c225ac046896c8047008c35b85c50b1213ac2b28fff0aea171c2e0800d09a6003c398864507c6471427c80031aa22cd459f90bd14e60a1c6d88d72850f04b414381cf0086082c10382dd061a068c8a98aa714c52cd66d9838b03b22cd41694db380b20a1c0e7863d08722cd410546458c8a14c459f80b114ae36c606480a48c8b1e0c88d90d10f12406a269c5c70b8a170432292ef09a5191601186b70b8a162427585c1001a19141f183ed09f2000c03c8b731aa3325450a8d1b1dfe2d5e59f90bd00864bec79390c08c8b13ec6a8838b0f561f0c5ab8d1b217a29cc32290b9039a36ca6cec535125d2d5e5ab91ff061235ba6a8ca57167e346c220805894af354485e8a731ae6010c22d864314ae338a6b9cdc514524bea6a8c05900862cec22d40238b8e17142e0802311012bbe1ef8d88888319bc6ce40238046171c2e0800d15de11048e28523023a028c65b8e0f199a0e2c86b4ccd967e2c7a65bd2fb18c2459c51490bc98c30b746e38dc506fa0b52220caef002e00542e0800d09fa2cfc2208d1a9793003416d8f4311a629a47a4857088832c7c1c58b5703b2) (ReplayFast.packedGroup 6 0x171c2e281f9117640820fcc00d03e6142c2ac8531046507ce0f98de3166e209a0f9c387016a07cc740882683e7006c0068569014248642e083870b8e17140f988bb00bd07ce02f8a1b003603dc2e08501070e171400680431dfe138421d832f19c607cc0fc90bd22cd07e632389f30d3e27e20f9c171182e27a467489ee82e3362c8b340a197e22d440ea807880bf40348984023851e3dba00dc02300be16c42c1856b08da003455c8a550aaa006c08e8e670142048c28591af07c61be422087b30d2e0df43f6838b03f20fac51280b3942a338a00dc02300be16c455c800d0b06295479880b30aaa006c1f181f323d6347c03b8f7302ae057c10f8ce50bfa17fc5618a1521e20cdc26284470f7214243d984ab0d7e07fc18982d502e235720ffcf53039244a20f9c7ff066a004401d8b2f15cd006e011805f0b622ae4006858314aa3cc405985550a16378c00d91eb02fa37f40b0815f0bfa33943d98ac3098a285487881f30d7e107422b804301fa0b546ae8a4302e33fbc67d8bdc8037120c30a833500223dc4514801a816701f437c81ff02e1017e02f802301660a2428186d714aa47042b744419a7a34a492742898166003402f83f1004617042e285c709d6003c74486f909fe142445b8569014a113422080c9051219d4884444187c60cdc50a84ff07e213ac6c68441217a364a220c3e3066e28548688d8b0c0e4a2477f8043088111960218efe889b07e41e286bd048e090413c81cf03b211062d58a42886f197c49b43c580064afc34741f990f64acc3f78640837709ec1d240b3801a017c1f683e3004602cc0dd8a15078a140c27f86d70ade07e47b9815702be0cdc3d685290f8623ac5a386991be907e619a8f4d002214a46a681f8878b4bac2324337940a27b450586a707d507e650a90d110f906ee00683f107da008c0dd8ce50de229547b992b30fde0f12059c00d00be0fb401185c10b8a171c04f850309fe0cdc21b8b3f01661be40ff81f90cea011474244378046017c1f1800d07da027c28484ff142a171c2e285c107e210dc74280350086004411286f90d1e1a5c35e824b07d646cc0e98df4886f0fc41f680030cea1af412580611e5e3d3470742398b8e171411c801087d728144f68c8113ed0e5685e90011b150cde50a85c50b823a249058c9b1a9a434204fc5c70b8a1bc41e284ed10b210dc5b9405f8046027c02f81bb0b123ffc006833709f6141c1ca80170e4e07cc1f586f709d6003c2288f8108390fae01190430f6611341bf800e872b008c04f805f0376285427d83370b1215d400683eb08ca0e5438f915b0a52004406c80cf0d02407c67189051ae90e5602f84fb0046027c0dd8589066e0fac0f9800d08ca13ac228845b142a15d420e839525b61eb43e18681167e010c5a384408e4f4bac8f5800e8d032854868901e88cb01fc2398f56888337d452143eb80460034975920b23d60faa19bc6d700450a0e188820482e301f4744812880bf027c2b780230dae017c091802480bf003404f856f0506378c285854b0a62008c36b856b1e9211b47988a5502e2017c0f990f1142a107422a8a69006a004408c816100ce1ecc0d8821f0d7e2f320b8c09f0ade0a0c6f1850b0a62008c36b8f3114aa0494648920b066a1bc40b8801a850700342b7856b1e92008c2368f3114aa156427e850b066e02d49058f5100be14a40f9841d08a1027e2e2809f0b1213ac2e08023001a0a0c2ac88630de21be49778bba8507027c2e08023167e02cc11cc6f910c504e65128a1b12a902ce2e385c50f62326a04fc09f0272171c2e285c10046003411c8b3f0166326c10dc4831ee2459a059c00d0046170409c809f0472171c2e286f90166086c00a80171b120a0c1c58f0305121f0c5348bc921463b3a144c1cd1e063d0c3e142838046170459f8d8d014a15a485d8697163e0d3210dc1ff1b0207e42b88675008a3d24577845483ff018c03088b70d7a11d463241f99b0215c423a846d00f2019c0d881c7236502ce01186f90b82003409c809f04722cfc50a85c70b8a14043a2847508da3d24577845308a229a40ff81f92366096403c90890166019c10d8353215d08e62ac850b0e8a11d47a48bba816f24146a18902813f003401186f109da0a0c09c85c70b8a170411c82890ad211b4150850b016e02cc04f80671a521a5c9798ccd069b25544c38319811e282a05bc0b710b201845488fdc8543140461680a51b1a38cc0ec8c1a85131d1434a850b04da4afc3378cba850711d45f842398ab213f42858c5f016a11d4236885900ce08947ee824b1ecd04e62e385c50b82008c744920b19364bbc3ff800f1a9a00ec00d8b2f027105c60118e890273294447940fb930e26744b78b21138503c66f1850a8047003401185830b62155455c856b0d6e03c41f183f11ff6323c001807f0102136425b85fb0bfa11643dc81370312019c02182a1253e03ec5f4812881f7285497d90391f6219445148af081e3008c2d885830ad6003488d8ab90aaa142c09c8de301e21e0c8838f5100fa05f46fe8cb502c217f43d984df20260064204817101f6231c5054171a3920b5431980fd08ad03ee50d8ce30c8618fc22b804303b503c600680230b0616c42aa856b0a162ae46f1845d2236049407d8319192a2854078823913fe281450589f70d821102078cde901e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316459f901f089b459c57b81f303ff21e41d68fc683e707448034123807207ca070c00d0ab2016c2c4858b01be028401c801b01ee03846f4812310ee0e343d987ad0dce1c8423283368247136c22d84510086103419b40e1801a156402d85890b16037c0508039003603dc07086e70dda0cdc43b844b0086116c39087ad1e9e056c28384aa81c3003406f80a10072006c07b80e100fe2f9c19b844b024605840f5c7750ae5048e02d857501be1e0c01c8cd5083a0f7c2b9810d195a3f3a070c38f0f65016e06f801b0692028401c800d01ee15ac2b780e11bc6142c2a588d303fe11343768d7f024605843d682db05aa1c543918313039207ac02d8644889b07fc01c856f001a006c07b80df0ad603846f1850b0a6204343c187b306a60e343f6900320e20eb45058441a38e41a21d6cbd322d6244a0ffc00d007215bc00d80f701be15ac0708de30a1614c421d40e18ab2142c0ff80b5220e3d440b085290f5a1ecc39086e71ea9037e01c801b1e0e028401c800d003603dc22784410b163ffc54b8129167e03841d686ed01be11321d6c00d003603dc01c84411ffe2a5c070844f0252028423483ac81c3006c00680e109d90eb659f8fff0b1615d407b844d09b6115414a87392422090419283ad0fd911560228455081a08cc10b4441814200e4006801b01ee15ac2b78a850882049429892270b56404c25d80651a920044226822d104516ae006801b01ee00e405084410a9614c422790390f66429c27ec3530fda289411989c31236321c4b743ad84660eb2227c039001a006c07b855909da113c092838908d215cc3d687750e421142276c317024e07fc2b9444f8072006c00680f7014215642208fff152e15d422784d309b6316422d845114e6010c2068a2504622bb2269c013066a00447ae915b09a511a61c487b2889f4b4c576444d802636b2220c56b0ade2a14092922703fe004423c803b25d213846b541ff89b64932050c01b00720034040807d0dde133c0ff858b08823e1c050801718e63d7488380db03e704a459f843a825300342a5925481b706342ac81f28143003400d80f70dde07fc03e803908823d5c2c581290eea18e47c38575099e0cdc22580db156a0282225c5591be5110600d80391c2d0eb650592fd0f2226720ffc0390036133c377807d0102003407b856b0ade1ecc134838b070e400c883850b0ab20c4419b81ff1c3e04a42278017100e1ce219bc05f042f4bf40de40398072140c10b42a19b3a445a127c1cf01f7010c1034039803617142e38039001e1bbc703801b0b8a171c01c800f001a085c291811d01f6028c70087450dde170474784ff049e2cfc0d9843a81ef19ac07b424f87e2019c14584ab020a383c2258439088e0b741878e330e721a5c0de8231a01a338a10bc01b0b8a171c01c800f0dde381c00d85c50b8e00e400782171ffe0a2c00b87310aca15d437785c1001a13ec28380a504622cfc6c6838b054203dc6c48457008a073412782dd22ce407a150c1d916a108c601c82170aca141c05280b909f617142e3800f002e1cc400d86ef0b82164c00680c9214e0a845a88b91046206e453990bd144a2e744b790b912450a8607b8d8908ae010c02f888e8463429c6cb8b9107ea147402c89c2842f006c2e285c70072003c3778e070b8a00e42e3800f01f6003427e801b0dde005c00a85c1042e0e2c0d988d304b215c428584790542019427080f71b1208c422a8023008906ce1c581b2842f171401c85c7001e03ec00684fd0b82429c50b821704f325544c389c3133a25bc48d8a251785085e2e08039001a13f414340fb802e006c00681271da20e1c193847909c2124490d8d4881432cfc1198d768073171c2e2801b00720f8c0508c9b1c8e35ec30a86430c8e4b5447940a1801a00e41f6801b0b821bbc03c80a10b163ffc2b285050516085c0e9827901f634943db837d075a03dc39b8697037a0a268068df481f73a3c1448b3f046603ea13cc387209d074e1c581d304f1028600d86ef1c0e00e400683ed00f217040508d6f167e0cdc1f5843b84661efa1f5c38b1dc90cde29185c100361bbc1f185c70b8a0e1c560811f04460cbc90292432242074c0e38ba5050e3682050c0390a4600341f6807900361bbc1f185c70b8202848e28c071b022dcc09b828903f2017c49c89ed13ee192c57842898ab2359c0b8c1050956010c18740a1801a156400d86ef0b8e17142e083871582047c111921106a23a3c92180030516074c0e38739061e111c58040398b8e17142e0801b001a00e464d92ef0022353430a801125d200ec24190b9103619c422b85590ee100e600d86ef1c0e003400d80390ac6028407b85c10aea4354050805f02e207e46b7908883f30c2c021926682e315d40b841f39c1e0c3c0824171943605c44f78ad713d230ac4f74171982e05c201cc01b0dde381c00d800d03aa03dc0f9803903f207da01cc01b06921bbc2e0800d07161eac01c8d6f0367422481040398ab2142c3a280b523922bbc0e98039039a11440d984690e521d9403341f9803603dc2e0800d03f20a1a127c205108209e20ffc28f00c23a2c39c844f22be071c10541f98ab2142c3a28aef08ae010c02f41d596a219ac0ea92ce83e7486400681f30a1617042ac8d6f0a620e1c0fc824f065907e62e0800d03e6142c2ac8d6f070e) (q (ReplayFast.packedGroup 6 0x28a218bc583062d0cde2ed870a862f061c8a185fc8623164c00690dd141e28045f58a0685d3348446542d1947a2682167c2e912350a8635a8d530e6d0a2e37c8f86850f0e143d64279931e28f44b0423982f63c72119c6ef203108be1ef841883ff3c4443741fb839637920f4c0cf1d75075600792aa83a72e7c4b841bd833e076a0dbcdf10336077a0d9c96105ca251a0c7c96d05ca254a0b8c6e708a904a61758a2882470434502843713d504366b28e59127103ce06d8a0501cf27ac32e89ae81b7036c32c89b081c3191c51e40db8cae0eda06ac2eb1441028e1e583d1202e09340a0834e8143434404fcf13212a26aa04ecb9f12c1016e4cf82eb12e100e685c892480570cc4701402593b226ec1428994803719bc8b9400d801a006c01285b10f6a49f2012c01b00721b8400680f7004a162c7ff885700561edc04f402b804a3ffc00d80390dc2162c42b8e091dee15d402d802b001a02740508077203e028c2a580d50a51028e3d9815b071a3d641438559016205c2050c039001a006c07b802b00b6009404e86e11ffe162c42b80a11c1215d440440a189b611cc3ea409d885a006a012c03914aa016c015801b0dc220747238011001a03dc80280251e62120c04e87b71dae1ebc1ba88311fb62a2c755409d8072295402d802b00361b8440e84831e9a0094798801100762ad482b851502520cd202dc00d003600e47ad805b0b16039a02dc0391d1201f4015856f1e62006c3708f87001a03dc04e91b7099e020450b805b07c6036c50d80a10a96149c66a8529086a0d4c13982690fda02e4051873900f21a5c8d9881303460384047926081c327bc30386470c39036e015856f021a00e400d86e11f0e133c7448987141626744b7877906aa1102050c00d00b6006c015856f00723cc43708f8701ee02742678e8900fa02047ad8a1b09fe039c63587a90f66018408e81370e5209cc03c9175236606dc0fd8d9522cd027603e80812566339202dc0391d1201f4015856f220e3cc400d86e11f0e133c040800d1eb6036c3d4850b1086152c63587b321e21a5c1a987ed024638e2015c0390b8217142e3802b00b6326c977800f0022353404e409f852e1cda04ec01b00b61b84241801b1dae2e9c686405b80361edc73c402b8072006c02d802b1ffe158c254405b8b8e17142e081b28057006c02d8349001a00ac1f185c101ee00e47ad86e101423c0c070809d016a1eac1a9826f22221fb47bb86950d2e28942b4814b02da027c5058b031339027e1ca9166813b006c01c86e1001a3d6c07b80a101c23c0c02d834900560fb42e385c1167e063c188809d013e01e4889869701e6327c14781c7088e082a079c2330379038642b806705161cda050c01b00b60d24006802b07da171c2e280391eb61b8428480e70142063c04e814b00f215a411286948143006c01c800d1eb600ac02d83ed0b8e17142e086e1014225544c38a0b133a0a947e1911318d60f1403c88bf21e202e40648a25178e25ba050c01b007200347ad80e700c21b84050802b0a121e9402d83490b8203dc0708015023a027405281b501e603d4064820d14362bdc67190bd0cbe0a82070c00d07da006c2e385c50dc2027c03c822508f6074c144402b8b8e1714006801b01ee00e4370805b01c2162c7ff82390ac6215c77b84a90d22326c3ff8e4725d200ac11d820710b503862e385c50b8203840d9c1e9193504a614288e2824728940478a8081c3006c00680391eb60384073c85710b903862e3803901b6063c00d800d00b60d242e0809d01ba07540d98a1701c246dc13c40e1967e07fa04ec11d0139036e00d800d0ab2142c05a88571a52427a050c72b1111016e2e385c50b82006c01c80e71d12482c39392ef191635347dc40398072003400d80f700b60fc405080db0a0615aa06dc7b71ff6323c26d8b630e6a0a5c35d40a1801a016c1f883ed0072006c05091c501b61b9c7fd86ef0dda15ac2b98feb171a162c8d7833701c20ebc87c80df0246072416d40df808612aa06dc0a1001a016c1f8801b007203dc06f85750b16036c0918f870f660ebc22740db80b6037c27c858b0142471400683f107da00e400d80f70f660ebc0c680db07160b3c43b8439088e010c26183370ace401c97882d1117d036e61992f701b5037e02d80a100361e0c006803901ee15ac2b78c8f021a316406f8b3f025247541a9822f089a1102094c00d0072016c2b58c8f18b22cfc050843a81bf003401c805b0ad6323c00d84db010201fc25b80f70ab2116402188db066d0286006805b07da00e400d80a11ff61bbc376856b0ae60c5c7ff84f9024a2a5c2698dac8143003402d83f1003600e407b9039014215d42c58fff0a0a11a406f80db02522cfc1198aec81bf40e400d800d01be0e1c7a68c59211a038c946882481bf40e484c8cd501c5028601c9039001a016c00d80f70ad6323c25b929f09b631648db80a1167e13f48ea40a18ab211640219219143608c202dc0390036028406f805b0f6e13b437685ab0b1616246cd88768b57006c376856f1a0a05846bf44ed803611563db87a881c3199c43b405b81c2016c2c4858b0aea037c05080390036003409184550f661b9c376887709da152c69144ed967e407c0ffc1ff22cd115606f805b0aea038409185890b16028400d8039001a03dc1c6844f90ee) (ReplayFast.packedGroup 6 0xcac1c84a778d7e1dcc3a38d4094e345141a986bf070629c453b83831ae21afc1a98797131529de1c183530d2e1afc1bc8a7121d60e0c6b886bf1a8129c65078cc1218a29c2534c69700aa43fc534837907060d22538c797141d29a67f1832f0f16282c4f789f912e2255c531c2e5182d12ee34784bb0d25295e3798d3e94ab1a3c34a849108ed293e3d487ab194605a410d4a45860e2be2521c3811dd528e64738956944326bc4d989a9008226aa50dc32b064a05841cb4923a5963bfa479c389070e086a475c32724a604f403348e38b3e31c246ecf31150a01da465c22906550d9636d83651539231e3dd8f2a917f0dfc1be821a853f0a7c03e922c866b06c419a8f5291771024444c3ed08a1220648c853d138121f62dc8ef290ef1054437c5270b6a217e29586750a4d14ee73189c3123614ec4d8485b82b217f240ec21b03b642fa399d0650d1a3acc233821a8e5b4b0495144c38986272a115c4911fb208aa394c167160117e637985f38dea086a2f8c37304350ba66ad82e88b9b37043ca44c38cae2742247c16919310ba6895916680f701ec86840e78d86281203cc66d0532081203bc07700f101ee06d80e680f301ec03c821a85a3398c868422b8d0a18e20bcc9f102f2210c36f8a0d22ca279450691670f2208ac41541f18dbe1acc39c848b0d1905e633686df141a0b440f881790d66138c39c4179941a0b440f88a0f0cda2e4424786970d6a130c0bc422b9c4626d20bcc84312e61eec4d082eb0cda39940f88b910396123c35a88570e521b7c31c817911b6416c4da8b4b138d05e642d817900fe072c34a822b22ce14c42fe8a7702ce271c29c853d136a0ba448f814501bd046608c8570891f1b7c39c85f30bda137410d881d0b991236618891e83e3210c4b987bb13420bac33687330e560a54147848f0be217e40f8806702f2060c10d891f167230c44e341f1851e19b436f8e650c7207c4346848d08d64a7c22d821b08320564294448f851e0a5436f872d00ce123c68c821a891f1b7c336863b00fe0a5436f872d00ce0a3c421897313420bac33681cb03e21a34247848d08d618e48b385310bfa116c53b84188e5b0a5433686df00c61cb442f868c8e5b0a3c10d8d3300c619b42e642d1908625cc33686df141a0b4414c8295051e2684175887500ce1cb410d8b3909ba271c618886f0306247a261c5752302130a437d1670a6221ba43ac6b309c61cd2396c84305a20a6414a866d141a25cc4d08b9f0dbe1cb434687350916217a396c53110ae1cb40bc886f9fce1812168c66d0dbe283439b8d010e7a13745c8821b05a21ad436f869510bf216c6ff42d18cda1b7c39e84dd0e6e215c27289f11722086c4da86b51a02210c4b9863b02f219740e582d100fa08ac42ed01706e60f3a42dcfd51fb121660c3855b0d31210e0e8866d1cc920fe37586e9043520d637487b718ce28b425c90bf204e2a7a418c40d1b2d20960968e7d2305206e4ba897f18a62492409c66d03b520265058f651419201e2bb8eca8fff1ee46c742838b92172c207801b043503ee07d8282853b08ec14e47ef8cba338a3eac66919c51efe3da85b70f5d0c0e2ad804306051ec64d0800d132107ce1c5838d03e6086a3cec0431bce03445fc815d1e591e6e0678aae8f23197436b47798b96172410d402f805e00c45ce888a84c71e5413187988eeb0c3456847718a6a177a3b4c21b0b763a9a3b2c38d04351d164c8892d1152272a398cc330f5613043d647278eb61c9c3cc877d0d8a2742393c79d0e821e6a391c59704b91c7e32f90108c2b155474343358476081a181c4e50ce2116210dc335001e086a16fc2990ce2332201dc2df1e7900d605a81830205004626f8d6a801f0cd4007861519c5003e007871f11c5003e29880110026003c01d8f4d0606206c29585310026004400780351e9a415c6a6853d16be20d2181c2dd0a620044009800f007600d47a68303106a042429581871a99185639188f3066a191c30a4723801e1ffc00880130076190c31f471f85ea120a36bc53f21a1017602e8c748d0344cc50545c18baa17044e2467d8b1a337a065c0cf019617bc01b46758a4a059c95146679c2a388c0679062831317ec301814303110f7602a814909320f7487480668cb312cc95446458892217a30ec8dd001a23f22edc0610b2117366ff86df1fb21a322e3d0091e99170648e899f0b8225c22e2c9b9138a15dc4db45c1941e431c53888188b6313fc79d45ab86b63cea2b4ce191b0a21d22b1cdab12e114566c18a0e8a07272c4ea869f139d13fe4b1835b1321099e1338b6a89fb1d7c3cb44f9928a023c4bb44ed8b6e17ea269ce7f1e2a0c9a261cfe30f110ff61fc83fd148112ae05c82c888d3379c16b82d50b7216d443d445582ce1132227c20b04120a4c0da423d80860c3421682990eb237c43ff817b089e092c11e82491d92156453f444f80860a6418687591be2072c0da41b7861a010c0db820a889b173400685d088830604688443b940a27dc53289fe886f1014229406f801a01ba21ac28d24c910b60e7828d04150f164f78a071822282a1dbc76d138d0ebe00b80e2872b0fd457d4355998a07446fc4337896a130430141d58a52033c0ea43178622003486e8a0f140225c4503911b13de406c361867d0a6228f44cf8beb066e278c18b891d05de))) (q (ReplayFast.packedGroup 6 0x11a64ad846901ed31ae0c3830907a131a645f87ac98cb19c464f4c6193122e9c0068d5498bf12b412b87e4985b0dec18383ca9857305c4bf4b4586be32e2412c2f5145108ce07b895b046616643d687a9071a1bb47ed45cb949a261207bc98712fa25043ed898912fa03dc2bb897b001a25044ad89070b9614c429a91bf12f237dc6f4898100de45a441290ec8b97250488c895b12fe2d144a040f792fe25044c4895b1856241c2e58d7101ee2e0c5a2cc1112ea26145e989812106370c49240f78b9625fc4be8535237e25e46fb8de91302191c07b8e611f1d03de8df897d0a6a25e46fb898121da2d144a085cf001e03dc412c1f91049172e4bf894112fa30b429a91bf12f203446fb8b451bd226042e5800f2112318460b4c2d801a35545c18c1112ea26145a3830906f63b5c82a82d2985725043ed897c980f0c2c2a9879c900b16643d641c5900a0712601c16720c9045601b811501491d8e2a88de68c4f1d8c3134645801a19123bfc16319690d963bf836497ef1bc446d4be982424b1a3f3c75d0fcd2f9e0068fe882571bc4346411b82ce4a6203bc11b00ed045608a80768243048403b40d781ae01da058c0b100ed049e0938076812b025403b4017802e04aa00ac0150255037600a80dc81c700540714937945e338c32a89368517020403e844d05152f963dc8f0314e128d60218a3497c7050409b88ca97bb4b0c5074b0f961e24fa5e6cb8312952f266dd8526978f006420e4bc3822e48323b4cf03071a1da25c9d2e317252eee4ed87db12292ebe6ab8b9b00ed047608e8076974f47346b88988974b0b746184225844a4b625d1d20d20ea2a825cec1870ab617f25c9c21b0de6236a5c6c49d079a0f2c0a1824700cd12ae255810688d303442344b89940e1ddc7ef800d13a1213e3e78cf1109e1a32173c2e70546300a5c0c5110f312d5e5ab91e096ff292c4cd4b57825a28125a9cd5717ca14941c94b3782d24aca59ac9db1c422792501ca0313fa2e2a590c7cf191e12bc021918e963f20fc31e45c18b82278a587c94306b62562576c0cd15892b9e047898495c7105431c499993321dec4d04a958712086a500cd87152a2802568c07f02fe16e47f84ab9a07a267a55ac5c91f592a563c089d48df31bdc37c821a94ef35548fa485f83962ab2398cf1f0de2319c0b4844d0e622fdc25e8be28e6701fc03e87048e5f26441ac897a814b029403b40d386fe0f3a01bc0d3006d1966260885e8777061c3dd83d2864308cc53840c986fa0f42001c7331242000c49680c9124a24bc263893a81931ccc4978dc51b8e0dbc16e892105f624046ef892b0a6a000c496812d14ee40c2001c73312420bec4808dc71b8a0b74096800d013624941b7800301920b52001c733125e003449e8dc51b8e04b4490809b124a0dbc16e82fb1202377c495859b0a6a2a5455c8321210a0c9408f812515c62ad449a8ae723fe2b4414b821d043620fc1dd872f0006196439c4ae7801a24f4620893295c70dbc929885712622b445e9893295a347fc16981d704590c8655c8733001a24f46e28dc7025a248404d892506de0b7417d89011bbe0cbc80b893b064233e22e8c73907821cd2190c32108da2b02190c697001a15ac2b880c30ba213041908691158324d434f89309573003449e857512761dcc5d185891b8e3714399812d1242003404d892506de421408f8a950aea24bc49e82dd05f624046ef892b0b3614d403382971c160f22475c49d00aa23aa55accdd08920eea54ac733125e0b746e28dc712420bec480812d152a377c4958535126e30444984a918e261eaa399c12d1242371c16e8dc505f62a4449d87bb126e1ee449e8e31124a2a544808187154e0cbc1a29017068e2d1c81882d301921ccc0958ab51a0e24d255acab505a6086c6cc8f24956b46048be4733865a067c13681dd24021ccc34b8cf8954f0f2465e8a97a0660b4a548c901030e24840968a91152a0f441e68245206604b41698a9586f60dbc49e8e3112492a46480818714322a442ab8fe7052e0f4c1e8805506f2086c26e8c490c052a460c38a191522086c1bc80cd079a0f441228a950ab6358c080814520620d3a54ac1870d624102548c18709ba155c3024a1985222862538cb611bfa29c2545c37b1dae1bb422a82d49503061c2ad860494ef02e461f4a718b76086a534c9471b92166c00689588e8f0a6c39c45998b761662389c4c1089916662de821a8a3712f40b3821a856b19b442181d10e320c2c48f82b505b602e4506812d0c7e18ec1fa883f01b2057c0b389c70a7a146c27781eb13ad0ad63898719060e268450682dd12b2210c0e8866d06a618fc31d929d256616644c5910d054a0cc45d782b50346029c8bb8e4503411c660e8866d25bd1c4e33681d10c7e10544e38409136a18ec41f801913e2256438989a1141a14e47388a0c8e2b0c2c74a471383a219b414c8307089e0de403c802d1ff231a2343c6e30dca086a0acc15b02b20b6a1c8c6970dca1a1c37186df0e261c5438c86850dc2086c0b08a6914e21d1c53b839102b605a40b283d314160d4c4f789f912e2255c16e8aa312760c34151916f058a06e43238aa50346081c016854b0a5129de370869714ee2a04542d13713152a0637286870dbe1b84371821b02c21a14534832a94ef1b8436f86e50dc6086c5388a768723) (q (ReplayFast.packedGroup 6 0x18f258fcb1b05991e0e1318cde8eb3393497e46159abe20fc30a89bf01b21d6466685b90a5e357c373851525fa20fc30a89bf01b21afc31b8d2d05b51d663c192090eb232e258dcac1197a39323c1c2cd25fa14fc6af883f0c2a26fc06c86e70a2a421c58d8ac08eb30b3497e853f223118566af883f059a4bf429c87588727357c3748f2119790b366af89ad059a1ba441842cd935a0b346af84090cd618e437385150d7e34f44df8d67196e2e2c6668d5f0cd613942ad88ba859b26b41c98ba5059a011465b8d5f0cd632e497e86150fb6333229bc38317d10b366af8537059a19ac5f08d3d137e2e9465e8ac119721e0c16a82db0612076497e821b163e13942ad817d08b203f459280a502c644fc2fe4b1fa4120a1466647838f0634f44df8d5f0cd60d4c65d8d73199a2c7c1c68af30a292c7e41f887b0c790b36166922105a90b363358be1059a0b6c0ec8be904350b361668383163d0e4e4d68537174a32f45608d5f0cd61a5c6b48d6f09ca4bf459b8309197235cc1c982db03b218dc10d87350e721ed413d829b0a2a08ec1228d7702420ca26bbd209067e35dc34f8e03130535de90491c31db935ce6af855b09ca19ac34b8d77070635ca6bbc83f1fa2086a6b9c17d02d20e3486685fc966f357c6b792fd0ab6139429b8ba5197a2b0433582d505ae32ec43d8b3702fa0e0c2fe8575164a45b26b7cd3d137e2e9465e8ccd1c564bf26b4cd691359359e6b392fc9ad32e9465b8d3d137e32f46b44d679a7a26fc5d28cbd186114de69e89bf174a32f46af866b0a6e10342048d67196e35a661892fc9acf03342f792689abb38ac66645379a7a2e9465e8d5d019a011465b89bf1abe19ac30a8ccd0a6e35968b392fc9abb357c41f8d969a7b357c335840f17c22abc06c8d3c9aaf0ed439c4ba5974a41344df4ba59abe1a5c21f92fd06162e9465b443f83a240243358cc5158a059410d883f04d2499c00d843f0e711d6620f9167197a07443ac871506f2354e65c82f524111d6665e82dd1abe32dc01683010eb248226a8cf13212935363db92489a8f170c2df821a9a87279c34f89f29a5332f411848338c8620cc806482f8d2e357c69f817f0f7620bc39f860516570a5c7f3482f9abe2b0465e84e5105e26b43738d28905f20bc4df86971abe4bf427289ad0a721eec7558cbd16562b0269fc7bb107e3abc692482fa5fa357c34b87bb1a7e105c6928d33081e26b46a18d0f0ac6033c65b8545105d350e2a485289a830dfc82f4d3f8d2e357c69985490a4d34f641f8ae301ad34ce3dd85b50b723492694ce4d0a29349641f821b05221cda687c415082e03642f780d69a0b34146874d1f8616015a687d2fd196e343420789ad082e14a48b3853f13b216e46744d0d8a56149c067872c9a0b32dc16e805723424bf2674cb910435032e20a841701952c6641f87388ee32c6465e853919aa1d7466687731abe1a5c3cc87950d7e17743b884c5073a2d343c88643132a0a6439c4b198a722c62666cccd13b1337e66f89e90d5e21b266fc6a50d3e49ea66ac50d0b36335266bcb4d137d335685b8ccd8d3e2772660c55b0d6126fe4df869f137532f66608ac1197a32e24d6c9ad0d3e26a2660c93b12ae32f617c92fc99770ddc1bc821a9973498c4a64cb7922e1a7c4894cb58b321eba650c7b70dce1cd42598170993716d46454c998cd6136c39a48ef8f6e1b9c4774c919922057c00a4c91a3be057c00b4b858f722e12645c54918e3105c29340d382fe034a540c2951f510d761ae8a9c94e32c2436c8ee6949337e416949778cde01ba492c2e505463a9238cc6d91561196636f8e65054228ca234c66d05323aac39c87bb1f3103de0968d0e8073261c01c897712fe19744a08b4d19c643444bc82dd1a5e0b942988468807300e407b89810cde2494321898719c60be44a040f7928200e432c89250ce2261432189871ffa338c4ba82e512b603dc4c4881b21d9196601c8643111a261a119c5a506be1e6201cc941131208cc32c80391302261c87684e512fe191c67182f512ea1eec2aa898705ba34bc17c8187150224942838d10846725fc32c80391302261c32389410e32256c1198985217224947fe897510371ee484e8a7084671ed41194719930e04b438c876a8cb319644bc898712fa206c07b4659807226044c38659149130ae0c387bb0ee9241e3238b068cb300e44c086591856261c4bf86470e32241a615c54f130e30ac16e84691a5d30ae01c8981130e25fc3238659120f2c1c4c54659930e196461585b70a4e14a47a787b90f6a25d44c2864d18e2256c6f38907060228ba638c7b912ea28f44c34c2b930e292607b871918551966298854f0aa603dc483882f130d00e601c854b0b972bac2078659149100e601c85cb0e3231c44bc898722ce338c29e890712fe195c5928985124a322c03f823c8e331c644c34c71807225e44c3897d103714d44c391670e330b944a045cb930e25d417582bd025a2624630894112fe455c5148985178a292c4c186971cca37fc36f868d0d1e06e45198c7100ca00347ec403992f2256c6308989128225fc01c89750b9625044c3897505ea206c38c830b1862241a01cc97f1282261c6438038991713943dd8267107e236a643c1d1172e0c1c6fc4c7f8b2631d263cc1851ea131ce8ab900e98e3256c4ba8569177d) (ReplayFast.packedGroup 6 0x1dc2007c7670ee2191c32a8131201a190c0074021976a158a007c4fd135a14c46af84e50c5a32dc29e89bf015a27a417792090ee21a5c65c8ad7106622d4563800f04a20a3c0e6873904ee2ef41af835905b6008415981a31b4a035a056c4071111008665b8d5f13d21a9409890e111ca228c3b982ef2412325459386a30e0e0a9c154816f004202b466f87d90fc61f14108845f0d0505be40087f70fc220440b78b68958f16d462c48b58b72348a316c4fd135a357c27289e90086116c1f683f110660c2c31680b50162019c0e482951b6920ce177813121c204b445a8d268c5b357c27e89ad1a62010c272879305de1dc40988d1103062ef403388b515ba07e425f870489fb04c420f92fd1aa213f428a847b88f62c1a27ec41f02624bf46a88cd7083e04c497e8d5105de48247a3862d199a357c3da841f02624bf46a882ef241232dc71684fc8c5b107c09892fd1aa21b5a130c62d04c218a22eec35f24fd0d7636d835c89fb28f42b1447ba5fa0bbc6a9439385ea32e2177d2fd0ee20bbc6668393135a3c4c36b43938bba04c43b88ac70c8e414c6af900d0532190c41989bf214a14541778adb0ac60ba40db85531be2010c186808100fa2104105887b1b3211ec7fc84fd06c60e4c1948b1b23be2c7e05881069637101c1f6844a95b704c4563900d0c8620cc4df87711abe2b6c56083ad19712b062a9804315812b6e3b88ac70c8e04c48068643106626fc1778d5f0a62356c0218de903f22ff46dc815d001d2b1e41989bf0bba14541778ccd1abe2c1c8688cbd0a62150c3388cb7008632e41728563158337a45fe81f91b72260e0ae821a90670bbc666853521a20bbc2ee851519aa1dc432391d28bbb0bbc66681311abe1a5c00687b70a0615dc2ee89bf0a6a16548688ddd106517766af85dd099e1edc1778ccd02621a5c4c1883321a2338c2a18cbd196e0a643388de9036d260e6af85dd0f6e136c63445dd85de333400685030aee357c3db81310d2e260c26285dd137e1de414886ef0e6e19c469445dd8b2614d42ee498385de33346af87b702621a5c419921b0ef231744df479b8f760a643cd42ef82620bbc694482f9fce3812177cd5f0f761dc434b82990f3626b478982ee8f3713947d442ef85de32dc2a290d08f0715ec68947718262350a177cd5f0f7604c40c3855705de49e481d89ad09ba35443b887751976158c4c18ce28ee304c44d68d510f050bbe0c38d5f0f7604c434b87710b320a441be877505dd1dc634b8d5f02621eec0c387710f361e0a3d3ce5b1fcd1e6e85285151abe1eec0c38593025a2c4c3ba47718c86403441987751d5612d413b87a70e0912867f38a1085df486c37784e50cee1cda166c4dd1a99054e29e8bb082634bf41778d5f094204c428a86e7059a158c9048ccd05d63d7c0a947598f6a328c34fc5990f51054e6af87b50d2e1cdc39a827b09ba36dc52783928263128466682ef24120b342b182eb1abe1a5c45a8153147a1a7c32189ad09ca34ac35f873904f604c234fc2ef24120b342b18a3d0c862e7c29882eb1abe197429c85451c9a26fc65b8ac11a1a032c682415385de0b3445a92090ac61dcc40c812d15aa0bac351869f19be054c5db8cb88d3f0bbc16688b51a5648242b1812d04c22efc65c44a185de48241668563173e357c2a185350a7e1d6465b89bf135a1e6c41f42ef89421dc466682ef0a8614d429f8cb7137e1e6c4d642ef9abe128403f869f059a158c8b3882f197a0bbc4d6823d196d20be3b88ccd059a1e448d091668ee3357c250869f059a158c34b87bb0ee20a6439f84e5135a20bc8b3898385ca32e2417c5310a7215144df8cb70b723d123b8c69f197a459c298882e8c7b16f46a044a18d3e0b346af86971a7e12844df877119711286250821b1abe1a7c59c44a19abe20fc34b869f1a7e33343ac863d0a2a128428182910e72131404847599abe14d429f89bf1c4626b231ec7b719423492250c6971abe1a7c69f82cd001a12841c98759137e18f40068515135a2c6c6af87d5907e18e420b8ce88c7b0b3434b8d5f0d3e34fc00684a107261d644df85630a2a0d8c41f812d081e18f40dc87d5197a2b6a3eac83f0532006c39c84db04351d6628a8ccd1652158a250c00d0d2e357c34f8d3f107e0b342b187d506e2086c2508b39137e1d644d684db1aae32623eac6971abe1a7c69f883f059a32e43b889bf0faa0c9c80b85d109c23e6424a85708ee3158c1728d5c8eb3145466a90a5199a04b43b8857f0eb11f5641f8ae3024e2ce42f74783997a338a3acc6a3182a1e0a34fcd5f0cda32f47af46158a721dba1c9c9830d3e25fa166cd5f059a18541c985151e422b0465e87588d471ab435189e88a6714cc68443938faa26fc1668ac7071a0e2c10d92fd0a720e4c8b34ac7801a140c50086151abe3b5c56392090f6a33342bb88ad970632e23eac6151abe2c7c3ea8515001a1efc2818ccd0aee22b482f9039195922b615e875519191f5658f87d501b20b6c0e88ac1059a036416a82dd0eb11f5658f87d5059a357c45682db05a6343c16e866d25fa39345604b1f8faa105c5d2821b071a145458f87d5082e2e9410d81691a5a074465e80d90a5214c46b24d2d8c2a18ea5d2c61503b20e2c28a863b163f357c3368b1f25f91f5697e8d5f0c2a2cdc65e8ac10faa0b3259bc66d03a2)))) (q (q (ReplayFast.packedGroup 6 0x14d429f88d911aa3bc430ec0d11fee2aac6f484bd1975166e0458a288947022c8b344378b2a166c30e408b976e10dc478808b11c20b7404288c1118a0bec17288bd11922fe486885310a6a14fc46c88d501a22d0c5188043080e2c7a21bc8f9118a0b9446482fb117a022c470843711fa128c04588e1118a0bec45e82e51192374c04288c10a7e2b0433888d49583021446085350a7e236456088d48947164c2cd84a2886f021446082990f261edc616861d065e15dc5d0408b97b2022c21b88bc8117022c59d88f121a22fe632b88e496770b7404588c505ea234404288c105321eec6158cbb167632e2045c08b176f234417a88c4811714c404288c1011623645db88d50a8a22f43528bd8976f2edc5ecc8c905ca23125dbc08b11b202144608437117a010c5ec443785f62312045c7670a620b7404288c10a1a14f429c88bd11aa010c0c38859118a042c17280b5119203345db8bf901163f9c36484d9086d022e0c3808900da01ac034804f0096022c0268ccd11e249ec72988f897f32edc12c81c917f2019c33e84df0022116c3378d8897f30a4c8734bb787e20fb40338259174b0a4c0e490e6810b23d4034806b009a01b4025804f010a21a432a8ce305f22312436c33f23690216026806d009e01ac0258069010a21b446288f511f21c7c47247b184221e22042c8f9011201b40358069009e012c045804d010a23c472a927a83c706e47324085809a013c034806b00da012c93d88c50f6206e40d58089010a078c17c88f48f631ec47324a858cbe45723d8c8c511ea190c17c8e108c8b10543208527180614aa1c8ce43035d0c8e19183910c8a28343d889f10cb2338c88782dd02a232ec5cd47b192b228343d8891f05f62a0e5418ce28f6319141c88151064628343d889c713e219648878cbb1fed1ec619183910c8a112450687b1150719644f847b18a1a2834868910f169a20ac9348859136919663d8865714110c8e506893d064628243328a82864724f41c88323131628340968a850dbe1a3c4ac809b111a1eec3218658950b283449e89fb0caa2a0e44689588c8b0c8c5db85830c8a262c506812d02f2026a322c58313e228345db8323131604b4037809b141a1ec44f28a0d12b2338c8b282fb21a21e4448f882b158226d22fac17f0bea1a1c88543918d2e2a14191c6450d2e2a0c191822706e2339c19243238c8a2fe419188eb1f2a237423686b30ae2260c763812686472fe4322869715060dcc65f847307221a5418e8323174a1e721c8c4730c8a0e4483389830ae61d5c674812697f319141148d051542304c65f868717f2260a609c3731825341634284730be221aa5fccbf922f933a623a8ef724a6419c5fc856a983b08841954b7788ea11248cf918095073f8c8528d710c8a2a0c4c188570b16047c1a3879c95072ddc49e8a83136a28347f190a51ae227c432e8583152e45f410d8ce919c52dde8648a0c9507283460e90ca8c8b2ddc322846d08e6405c541821a8c8b3a5c3224c1d93e23f8c8528d71141a34144c187b11eb630748874d059fc642946b88a0d0b062a5c8be8cbf19d2305c4fd866f25c533a650682dd1e82459266fca4b141d335e257808299ab1e6c02a8ccd8aaa1ac265ed0dd228a0c1c0e880789973061c1dd8cb789ba34dc39e8d3900aa29b2482c2f900060b944b2895d18562412650c2990f7631aa64cc7b91cf2328241ec5b70f7220f464c4cad8f721bc462e4ca18f7231746fe86f7043532663dc8eb51bfa086a25ac149096a18021c9c4cf0dda0e4c5364a41916621cc5204c5d8f561ea41be85988d3f37f43438e790d3d121e3368eaa890b121c242878e97fb0a443dd818707760f4402a907c97f300345dbc58313052ed6759821a974b31f450747f38fe624f2541c12515052d16336806e93072d1450489f1141a195c4f290d114521e442988543105626d448f8959221e0be46f480d1183224f4205804317f22b944c14b7786e242ec2368f9496d3030c226856a968b282450689f1232628a2593c6630dad04660a48145023211d40524a9581a20b6c0ec8a9504352b6e8ff91f105a92a5e2c1812524d92a562a888b4951309240a28066823b047492746458c8a467c7ff4a8182fe21724e7c161002926fe42a88ca8e07369438149ad864a0e0c1c0821a915b020403e85d29113020403e844d259920ce34d8cea85070a0c63a46c393a21b0c4e7482786d62b32400cced13b11d763ae8b448fef26442bb899e8fc702d428547c58dbe1a3a3d8cda70c8e05e44fd479d8f3a209c2b785710972086a3cec12515111dc660c8de9097a32ec6ef46c99976086c53081cd14e91b1e3378b768d4b034445a8de915ca16d410d424586f60c240c38c6b079a091454b46a39bc6134a341c5950b361ec22f9d20d10d64adc09285f28c5b4afc7c687388ac716641af44fd8b6e149c94d8ff088f71b24363445f84ee46321c3c7ab0f520e1c2cc439382fe086a1afca950f590bbe5258211a5fa003e098800f1a5107a63bc8c5903d2086a007c2ef2412003c28a800d0a0608446668577140222b2108cd5f09fa26b4338800f0a2a1a5c27287b5193e2a042cc882e82df0d7c6854021a4d2041a007c2ef2412003c1c99166801f11ec29881310ee2191c4f4900d09fa26b4177800f1ab642f4010830b0f39008617792090042) (q (ReplayFast.packedGroup 6 0x30e02c816902ce01ce85888fd0185016603f92bd02d242c40618479091604941968be9033a067c2918d21065e059c0ae85c30b262a5c006914105b6352402c8531217a441459f869911d201cc228841d254a1afc4948ce32266197c5e2893480e7190c037866b23322f14188405980fe11e46a4800d195e170c8a0848b09220cbc2c9805905ba0ef41dc80730d7e1cec89c831080e7459c494405980fe11e46a4800d0b864504245849100c6164c03e810100e6142c2ae805900de1ccc2e88a1513060edc659912c80b3016460d8640820301fc23c8d49091612440b3815d0b8601f400684430a1604042ac8d630a02106403c87008a0300342e1806f0e6617445018310888701fc23c8d49001a122c248816702ba170c2c9807d0a020424221806f15de1ccc22885d1216a280e68e8a03076d110e8a0841900b31afc380892900f2016220cc6410c76110c20c4929941a303c4ff40e781ce27fa47ec125064e39fc236920d0232019a47cc1270ae123d64f089c323b6165400689d291e3282c6de878c91d3371449c902d12dd239613187e88097012c52040538096014a471c04b1b9500be017804b1d9911ee017804b08f52386025802f18bd0db6017804b06d92366017804b11c50ff6017804b07f9030602580c08f97012c3e5431b809600bc18d48d5809600bc92d4837809600bc41b460d805e183227ac02f09e900a6017802891a3012c0178dd68b03012c2c04173805e05ca460c02f00963732003c02f000d1f2601787c88f9b00bc3e648bd805e012c51f47e9805e012c3f447e5809600bc3f247d1805e012c3e847e180961f823eec04b0fb922e60258a668fb3012c3ec46d5809600bc36a48b380962a32457c68710cd1a0e4c98683131d229e4948def126104c6098878881ab035467148a3914627da3b4c6e11e061da465a48a3930e26748fb8938878f0f1c4c3489f8ce2114244cc69509722952443c66f17251ac60c38553110e1ac21e0c3c118c122560bd80cf0209133e3db8ab5099d0a76132829c9123459c59290bc911728a44f8488789ca40ec5fe88838b6a16e410d42ff96b60b045664031830e3302017c2ff05ba22540178891116600c4453888705f20b94441888b0cde074484042ff9166230444c888305fe227c45c88af0cae228a45cc8950aaa00bc4488031114e0a643dd84e505be20fc0bf8cd510ff2fec30142ff9132220c45991670a860bfc43f4899918222cc32f88a2912b221c45988951132230432e88a2913322f4457802f112222644418031114e22cc17290831115226645e88af112a22cc33482f90ede393429f85391172227c4688898917b225444388b3117a227c33188c111aa22cc17c88830a9200bc44888b305ca0bec44586a510fd234601788910062229c31e85b71916133e267821a85ff22cc01888a70a6a0bfa017c02f110d0bfe44c853f0ac62252017c8b3005e234444188b305fe2c9445148d19166228c46888950cba30dc44348d5969a2262468c031114e074433788d111aa103446c887f061637e456d48d9913222cc1808c3091ab00c4453866f14552346018904d114d23365a3883f2091230667188b2917b2c9c459404d8aa22a6c02645638cde103c2a98d0c89470c241bd8dde886f194c36b423f8b92491a018c8b3025a00c2017c2f5025a00ba019c855045208fa018c0310066228c3238afa84cf19ac13343c19aaa1e144ea43a394d2252a045c2290442048408b846b00cd021e03e807f135a286a042c6711d5501b60bd80c70d3101ae65584b10e7901a61e0820b041a072c7fc404f90824a3c347404d8ef23eca025c8f5009a013c034806b00da012c93d88bd0cba235432388e9010a238421b88d9081e190c2a58d0d1de2128a042c04d009e01a4035806d009649ec45e865711e2191c474865d11aa190c1d1808b010a2304272808711a21eec16f883f0c6e05fc6988562810f23e4026804f00d201ac036804b24f622f432b808711e123263dd83cf0e7a05fc40248bd8116338a436c12d0d7e2b7c536486989ba34e42fd43a387462354045806d00d601a4027804b009a1fbc93d480589ba086a2cdc58d16b913f63dc84fc886f14d425143a38746238443688e9010a230455688d90a6a10dc54743a3874623c42cd88e487470214460886d11d219bc1d1883f0c750e8e43688e916a223f440287bb07462342402c085118221b44748b5111fa139404583a311a228c40bf8563917a459c298853d0c0616e446c40d38ce2139464f859905be1e6c14c86ed043605fc06980550c010e8e43488c901160d6c95040898f6a1d6465186ed0ac5021e43488c90116022404383a31b6e0d4c1ad88cd11fa1ed4651880490db022c4368ce294630a645184b3b80860c340c388591602059c0b284a1052608e2560c6bf05bd28c61868db480ef01dc03348c5861a395a436c64711c921a643488d10116231443688f890d30134027806900d601b4025927b1462238456088691676166c4784b3b8a6202144608307194222f42a2853d11aa236433884e5015a2eba434c04d009e01a4035806d009649ec045837b11fa2cec483886896770dec47e808b010a230484188f117f22c1a560c04d009e01a4035806d009649ec045808511821dbc5d88bf90cba23a447888d503a22e5c8048cba9463022c8b380851182) (ReplayFast.packedGroup 6 0x1664bb8083139100e60778535125e44cc03282350a62287c4ec8b3f008629cc02c89c90072277400786090106087c12989df01d6195c64142538086063411e8a991325087e00789dd00c201944ec8043043e0a544ec89db0c8e010c0968ce305ba0b9417a8db502ba25944c981b9086a3b1465d91a31669087e4ed86470c12320c075408393ba207c4978861025a190c338866f13be276c5498ca921ee3ff412981af0f12203c2bc857b117100e60778535143e29cc59f80390c8619c433789df13b634747fe8ce313260b74172896505160dec5a38b9b1e52086c934904b07da364201cc05900ca2cfc50f80430a6200e47ec844b19ae116201cc05900ca14c450f8b3f008604b404183ed01d6227435a86e10d7e467c4158d7d163a00e2041c531143e2cfc02180ef0a6a087c19a80b101050cd6030806503623efc44e8857048e03ac2498e850c6e081a041c531143e2cfc077853502ae087c02c9133103e018403289d9008629cc31f850b12ca0b9444e833501060e5651489de866b259459f80430a623a1414a84a90dc206dc19a8992843f01fc44e88870dc61bdc68e405980ca055c59f8a1f008614c44bb81eb00b236e46a240598a62287c59f815700ca25dc0f5800d105644cc53980ef0a6a2da423a821f072a347414a86b5095602c40d88faf222637c402c8348895727644ed864700c2010c31f849599c225921cac535103e01840218531025a142431f8965110e016401c8363170233da10fc0650086142c075844b01621ad420e821f0f8907ae0f58b6908f2323c1ef844a83d7010c47b8db9164215aa0abcb3f02ae0c340f54335905635f440c40838cde010c0c686df10ce020c7ec844a83d703bc29a89930aea29cc19a913282af15d459f8a1f008603bc29a853102ae07ac7ff8067139244cc1f8849514de116c33889d9186a277a0f5c5070a62287c59f815714e603bc29a8293072a12ac275897703d513ae0218923010210d40db44ab85260194021812d0cde1b1c12180eb12ca06e428282a305ca12aa1cac507167e287c02185310ce20e540c6823c872b03bc29a8507143e2cfc33889d9008613ac0d18a31037204b44ed86070c8e33644ed89d9072a112a283c531143e2cfc0ab80430a0e3a6a275c671052a083219ac81f1705055e05a81431a2103be59f8a1f0a6203bc539896105ca055c448892a82af258417289bb008619d44e28157016a13ac337844b08b6102426280b103960cd431d80670d7e13844e0865719f513ae38089ba82af271417289bb0e02142c02189b9025a19bc225845b11ee102424a84eb047a055c4c78de50c76271c35f85c11ec919d64b082e51376142433a896105ca26ec33f8701982e26f233fc67107da010c4dc8961025a06340ab823d131e37944e289c706b6170479d4675945227020abc1cf039619bc021818d0436031c08181570149063620684db08b1057e0ab815f021103be0778a7312560be459289ba81df287c0c689bb137219c44e080ef136e239c4e2463f8616041c74d8ba524d1063631f8b3f143e14c40c685d08c7f03bc4db8b3f143e14c405a8561030229cc4c789c50b8a3b2a2e8c043061610d410d81cd04160a3413491c91d35063659f8a1f00860c2c2988a7f019a2ea408489bd02f626ec4c78d6114e503be59f8a1f00860c2c29885d112ee063421a80ef0436176e0668a34886b010c185843500ce23dc1f682430392175e9348b1e84870824121820a886b0fc426a845a831b0734105826905a503be50f89770a622cfc2e88043061603bc10d8435031903be2988a1f167e0c2c0218005019a05ec083898f014e29cc07789c505ea3a720aecdb908aa11340ae81088ba3162c05a8561026e05dc2b78bf30899170688c85d717bd15861858d108abb19ac373826720c10e1e1c38fe28a4704ec52142e183560a8c17082b28a03442c26e84e31502086a27dc6cb1179007600e87d70fd111fe0dc8afa88c30da471d44518ebe2efa221c08100fa11320e1c7e91006070a20cc17d018e040a1dcce2318ea2abc33586e90ce90c5e03f807d083600640ef431182d23dd2187c0d71d3d08de04086ed0e8d07ae03285da827f14a409f8e5c834320644b8413587161d92098c54321a1000632680010ef61b143ad8f330f2900063ad8beb0c9a04c40d081550fa2208445e877b0d8a302433f8cf90f1204d411b847f0ac222e4000846083431dec362875b0f2d04c6362870d04a62f4208dc9150a7a26f208cc9130a7a26ea082c1350b010386108878a818725c44f7808781c227e2039c9ff12a20b944b5400580b20064092807d0236021c1b9800500e64802043c00d152e046c02c8019024a01fc3e0810502d2056c1c1856f249e2af40f585750a0e13ec65780c30a4e021c03787330f62282c18b85c1161a0a5406f8caa810f003465786410c7e4ac43358b451f26021a061c12500b2006408d810502d215bc27d8abd03d60e0c29380c2820b049403e8e7f064e480408c8350818701f402c801903be003454b811b024a05a40ad856f157a15d428384fb195e0414043c1310b81016654b8125001a0164061856f249e39fc110835302b605941c18373010e015412487ed0a0e13ec34790dd144a029429486bf034204142e08d2703eb2a0c5064105820a040c0fa830e820328344f8902513f5))) (q (q (ReplayFast.packedGroup 6 0x32ec2f889a512c6327449280f722ce14e4017481f9042275c383881e876b209441089d7076a207a412c82113ae1eec40f43b593a620844eb83b51cde1cf22f8c3710be120863dc8c5c8fff274c2618ce2876b0ed462e89d70ffe274c4a4881f0532139449688a722b9207e4e984c3160d1ffe1da89d30ffe130c4018c5d13ad200e58389d28fff1ffc134859913ae0a64496894913a62a144e547ff853224b41d983b513a6252430185311b851fe64e984eb19c51f5e4e5864713991f164e9865f13951d9635688b88df71ee43ff8dfd18ba1bec10d47558072434237bccd30f4113ae4e9894905ea0be417282fb125a243c27589631322274c37b85590106176c39789d10ba2190c33789cd139601044eb90d10072034457281e88ba3156404185db0ba11cbe2ac86710951176e0bd85da8def27244e989a50f22272a275c9d305f6243c172896305f224b417a899105ba0e8437b81870e5e13ac45687b9162d1cbe1d089b70aae061c4e9872f139a224c4d29281010619f44e589d100ce01041498b8513ad1cbe1d089b713a6074439589a5169a19744e5472b8aae061c021866f010619f412180668d4b198c5a644eb93a604b42c9859913ae1e543cc8353185627443628b9713990e862ab86a4873f220c3b1433185320eea094c12913a5041e2cc87c2815f055c192404d809a274c17a80519452272a026c9d3009a275c18a839b0e5e0cc417a83a122ce014470189ca80a3274c096804d13ae0c541cd872f020e0974626833105ea053c275839f11c2095c3fc880d005e09fc29e8051015d01364e8831513a60bd402684eb13921ed42db8599136e459c67185390c86269439584e5051e099c49687458caa2732026c9d1062a1d140b689d305ea459c671853109d6190c4e487b50c0613944d286530cd214e42a289cd125a26dc026890e8e8b0cc44e982f519c6190c1d2827b0e5626dc18a873309d62722399c7b50e5b15242db8ac31e9e149a395c9d305ea0a148b389c90a6214e429e87b5134a243c2728b630e7a1bbc2cc8f9f04351c06406827e89d713ac4e9897b05ea0e6c8b387db19c614fc48789a513a6272c3a286470ac62732275c9d3050a26da22ac3850dda1c4c22a816309d50e1e1c38d548def361c5f28fe28dcb191c4e5467f93a619d667182f51291195e4e5800d13e118fe4f0883313fd18ee01c91668c6f471c44246098dbe1ce22e0c16710b5168e0218207049e072c10d851381621062283c653184501ae373806a8a0b181c57d8261038502a605482b689d7051c79c82da870f3f8c6c387b50dc20e1a270cd3904350e9e2a7840f0cd62f8443b80d70a550dfe1be837f04360e9c02a8d4c89ab0df41bf821b0f6a1bb462e42cd89ca155490d8599105e180c14b817f059a086a255cc7d0a1512a621a81f90435127e1868d3a892b0a647d0449387921cac1e641eb83d61a4223fc2111a9d11461ad845084671d6c11985a30fc908be94f822e812f025c1634189843616d40c4446b8d1e3e3439d444b82fa03340844441994a249a1afcca3156a1de41af441d8eaa1de20ffc6fb0dfa07fc10d43959e1e04d21a4c7ad1f1e2a4210fcb09043d0cf62cb8f64866b0cf446842c9959a251a145cb6513f1094e0908326843f08cc13188bc83d711cc10d41c582d221ea0decfe70a1506ee13681bc82ef0e14435415782763242003c007038901ae14c866d00d618e20a5c2c315f504761bf8238820f373c6e0898a8207104466540f5816236fc0834083816a020a077cc75081e170c3964059823228a44404039801e29cc077853521722762007ca7301de14d459f8a1f0a6224bc0ab89d90072008402c83f100ce02d4041899305ea0e5433881eb139229bc899800f1495037e60b89da80b303bc29a8531143e24bc0ab89d900722cfc0218a730a1602d403380df13be0164412899280b303bc29a8531143e24bc0ab89d9167e010c01c850b016a019c06f89df0cae00844ee8a73025a44cc00786a114520b944b280590086112c47b83f5197630945cb89da81bf19c4270845a804300848994083861a1102010c03901de14d42988a1f125e055c4ec8b3f008629cc010850b016a019c04180df01ea276c337845b098a13844ef86a70cae398467f820a81eb276402180f509aa119c24f8d6b0d2e12fc550863481eb188c00c8043083a112c6b586711e92428c4ef8e970d4e18d206fc9d9039607244ed8a6312c9020e28580b500ce276409681b5016211ac1f08bf107ea10144ed864708fe27644ed86471cc2010c0968209010619c407684551a3a2ccc57e87b281070b5c24a4021807203bc29a8531143e24bc0ab89d914e62cfc1f883ed00ce02d401080830086037c08381031c260c2c0b68be3132625945d9897c81bf037c0b6818101ea2f8c4c9915705ea28a44ef81bb1b69037e2b08d11211a038c186814b02ca2f0c1a44083816a276402181b501be221c4ed864701062594172811d02ee34441868a3d132505de02180f5041228a433889de823b040c09b80a481070c2c93482d680432cfc01c8a1f07e2019c05a83ed01de14d4298892f13b2010c539808301be221c08e830b004104760ef8c430102110c13a811d14a9037e05a8177018e037a075c1df18861b943474083837214d409681cb0392276c4b2864705460b94164851315f5) (ReplayFast.packedGroup 6 0x49c2b38aa083a7162c0e943c58f8e24720e9c00d174e074c11489be83a70ebc3a58a0b025a16f44cf81d308e62b242b989c50b2616bc4f187c7123a02c470e80a483a716f44cf800d174e282c10d8a4303a50ebe0068ba708ea0ebc1e289c508ea00345d3874b141604b455e85930a4a05a419383dd14b1149655e800d174e218c38991811d8e2ddc110824d04ee0ca21e2c475001a2e9c1e285bd157a170c6a38227148642ec34a80550ba60ca21e2c475001a2e9c1d7c11f024a22bc1e2429f801a2e9c093811f1416112442b901b21a200345d3811f024e112442b88dd08ea04945058525138a0ebc7d591330a7245f476389b32182089c4bb81cd00860c2c34a844f053d149623a8a0b23de14944f188a10a7e0fb44d945bd801a2e9c2de800d174e282c2b8846d0f3a405c4cf911912ad0e065e989f88047089c1c080228ddf30c44e2423f8f7e08fc377821a8c07010c18584e50ab6166422586030bf6050c39746e58dce3c820a9c99d1212408c0a9434986f60d243d686e505a609d43bc471b8b3a236237ec00d11ce0132372c7a920321de21cac00d009907fe20e81ff072a1eca361c7610e6119fe566804c8ceb3f2c627894a8bdb08442d84521844e3acc11592d8837706ec29083288ba71be476f45bd8b123ffc80b8c1c86a305241a84157833e055c67745bba3c646f22d8cced0f16252c19f899289d73464033421f8eb6087a268d1670f2200e42a189b50ac6247a04cc8b909a1025e04c8096870f069c3e6405185521f32026c04d09d627344a489c913a60e1c4e580510cbe197449689a50ac61f6c4874387809a0e1a2aec353172d14460e88a570a0732ec5cb44ff80722942275c9d513a61b943fc44cf8f6e133c5e78778899f1edc6cd84ce88cf208c81c82270ef10e4e01c8bd2802b04ec00a438793aa13ac31d89d2809b01344e5408b8fca1f4c46a404d809a26944e9865d011619d44c841299df24092026c04d139501463fc89d4809b275427589d3009a305c4e6404d81162644026839313aa0e1c02888430a06292c4a4405193aa13ac4e5846713a501364e5808b1322274c4b182eb009a19ac094404d93a6022c4c8896305d6272c094804d09ca275402889d70f6a1b9c39a882f048e1cf2233cb2512590b3627287b50ab904a651489d080a3022c4b184ff00a2022c4e9899105d6013463a89b7025a459c2889257129101460458991139604a44e8838710310136045899113a604b42c98051059a26dc1c9804d13ae22b44ea84eb08ce16ec4e6866b139630c4629890f125a34c428d8ba90b6116ee4ea804d13ae13ac4e986e5160d119e4ea84eb13a60b343b789b6809b0b344db808b1322274c026896305d61dbc4e9859907261ed42728267139a31944968655011626440268a3d12c501361c987b50b7a16ec04589910e3625ec02689488727119c4e842cd910616dc4eb89d50726274427589d3160e2c8c517882505990e4e2db89d71fc2022c4c88593072620644b144c38e6e17b439c43938986220c028839313a641e416d892d03b21d121c9c4c30726149437e89ca8987275427589d30b6e2082139c9ad02af055c19640518726164c045899106a605a4261808104e609bc39d805113ae174c33f89631e461c9c36189cd21162952028c9d30116264439d89d109860e2c4b182eb00a11cee26189d30e761e941c589630fae26942728c6504ce24b48c289cc8faf274c261873b0b6e26dc4e5838b12c6022c4c882eb0c2b197430a476f9696269239dc9d313ae164c09683531fc21e6233fc08b1322274c096838104ba25ea261c1690726022c2cc88df072e12f426189d1139619fc37ec9d30cbe191c4968b371399130e4e98707103e130c41089d287270e4c4eb85990dde1bf44e689d113a6193433fc08b0cfe26421c9c9d30d7e164c0968fe10f290b364e889d30cca198c326892d134a2ab44e6408b903e0b344e889d301160e4c37d89d6876b0c2456d439393aa0b344e984c309d6200a166c3b513a61eec166871713aa13ac3b785750fae0e4c30089d70e762c1a3ebc3b50fae275c37785988faf0ed416689d50ede15d41c384eb13a621b439d8ce28f8b09dc0b484c104351dbe1c38b8705991cee1da89d302fe20fc3eb42cd8e7626943cd892d0f8a274c4a4873b134a1e6c49682f90f762c1c16689d68e7727544e989cb0cba13ac3dd83b513a61dbc583853913ae26dc2db86ed18d10ed623389d113aa0ed44e5882b0e7620cc4d2473b88ce274416f873b12591ebe3dd87af252e32d239dc73b13aa13ac23389d10f760ed44a489d31e362a144eb87bf196a26dc148853d0ffe0f3a415c46713a2274c32e865f134a0b7c496473b93aa119c4e883b50e7613944d2882b106713ac4e9876f160e14e44eb87bf136d20ae4a4846713a21cec27289a5076a274c334892d1856243c2a2916a8e770cbc39d86971396119c4e889d509d61eec1da89d3105624b4615829905be243c39e908f134920ae4ea84eb13a6252432f8e7a8fff061c487473b88ce27444ea84eb0f760ed44e987350e76190c1488cb51041119e3ff89d4811728bc4e64077844e0884045821b08ce3f5c03b47ff89d61c1c3ff4825939a073c4964821960e275a1dac3b5103f13ac4ea43b586a625242ea89d3025a20844eb8fe3076a207c4e884dd09ca)) (q (ReplayFast.packedGroup 6 0x17b20fac05b0252282c4f7895713f2191c0fa81d30f6e30dc4cf41f5941627bc02d812913f2191c1c2800d00c2055c7308074825302241c2800d0dce40e40b3841d088611340308157217d016e1c282db05aa0b7402d81d9025207d404486e720721de431d41f580b60e1416d812903a20b5416e81ee82530e1416d805b03a24bf450581f5024607ec81c82870d7e085c3dc8128842f281400681eb009907ee02d838505b6076450592fd03ea2814006804d0b3207aa0fac00d009a02240fa405b870a0b5416e82db00b60724118821680b707ec1c282d505ba0b6c0dc920103ba291402d877f020e285410d84bf098214bc8788ce3087507ee64a838505aa0b6c006808100fa074c1f5908904ea09b481c8325065a0ef409d83131a92005c05881fb088602242f385eb223628543288c830a1507ee0068c190a9a16dc20d8eef0b2210e428541f599da27820f7c12319c5074e03e8081070a00346a58ff504e209ca0a3d01b19c502be03f85c10a1613a42228447040d01869008061015d016e1c282d5148a0b6c0e481f503de3ca4044805b028e1de422a81d3089907d67458d17243d016e5228089070a0b6c0e8800d009a001481c85ed13de016c4fc41eb800a18fc50541d389661ce20bbca05238e341a094cf3f13fd0186900822d00c2324200ad09b0029021e878800d070a055c03a82dd0172459c006804d138623d462240339b7a489200ac325002a0cb2002c005140200346574005800a01343bb89ef010e001402687771fc600cc37889f914161b845178b88810f001402687771fc600cc37889f914161b845c4864d07821afc3a082dd010e25c47848074810f340c505405b8d7e04a45054037a02e0c9a019c0370d1a00147f183c1010e00cc53e87790b3212e4226838903a6021c0028fe3009a1ddc50587790b3200e41e08a6b13de00dc8688bd302ee1e4427b901b13f20b744d98a2d087e016a0e9c7ab1fc500ce002803700660f040c5c68f00ee1a32043c005010e1ecc7f14087800a00dc34683c10d1e089c7f18389043601343bb903912e2282c1ba899f05d612dc1a989ef0f52021c0bbc04d0eee282c7f18a2922ce2e243da9132810f1d343a08e350a5d00de00283c11fc600dc0bb83852072021c7928106810f00147f183c1009a1ddc4f78a0b0e822f945358957218242e484e8a450ef202e40434177800a01343bb8a0b006e406c4b88d03000a01343bb8ce314150546792821a820f1eac08387b2827b3c7c0838ce4806f0014026877713de282c1e08fe3006e0af41c290390eb204f44fc90c3004632341c9413d800a01343bb8a0b1e42430201bc005009a1ddc4f78a0b07823f8c4b88037011223bc535899f05d6459c3c891331c4626ca01bc005009a1ddc01b89ee82031f4441c4087941627140078c3e806f00140268777141627e4323897110ae0f047f19185127600dc3db8375068e0a643d785f6806f28f44cf4033800a01343bb8a0b07823f8c1148177012621ac4b88375133e00cc465885513de22ac86081fb010d00ce002804d0eee0f047f1817712e221ac55080190452295444c8093095e00147f183c106ea273c09e8be3009a1ddc505899f13de22ac00980330e4a08ac0434033800a01343bb8a0b1fc62ad463380390701004e3da8600800b00345d38005024a004c093822900661a5435c809314f211cc2f89245072d00ce0068ba7000a004c0938229006e159c0198692806f00345d38005024a1a1c5c481010026049c08f855f0e9200dc0a886970d0a15ac83a84c10be61c0c0d18a5e82a320ec0a88067043633d46d24101941a1dcc5054033801a2e9c00281250d0e1afc00981270516015488a877319ba092c19185d3198606e40eb8100802700340098a0d0abe00dc32c8a0f0646464c67140138ee600345d380051416047c145844910ae406c00c88dd053e11d409290d119c600cc16e82211dee13043e280131b324b6416c88ed05ca47a201bc9ef0ee6195a019c00d174e37ec0068ba7000a047c033853108ea006409285650892215c24d8d910026089c96c869500de44b43e28d9904d600cc3b9850b064a48440da90c11bc60c34102403388ea019c224849b1b22004c11386950f8a00345078323031500161d7800d174e001419582211ffe1e72002c0050ee607d400680050ee628341919192800b00cc002800d174e0d1480b846d15421262019c005001a2e9c0198a4307ba00dc052814509a6484418e838303d500de0068ba7000a0f745218a0b24d200dc06b891d043627148c5853d03a50f76550920d08e64912019c99f12ae0cbc002800d174e2f744b883dd093a00cc0a48403001a2e9c9069123150d12763a08ee101490f760a284d324220c743474005801a2e9c1ee84730d161a141969111000a086a0fac00d03e90f762b9800d174e0f745d184999ffe23e21eec2210656093434943af801a2e9c23a8abd0ae23ffc77b84c10442467c12683291d5209dc009428b801a2e9c08f85670516219c3d1428b801a2e9c14581270ace04941d7801304ee42ec24e805520150ebe0068ba70516049c50581250d0e406c4f78567023e1d2425f88a107c612640338c0d233d0a2e2b3800d174e049408f8a0f04522a843498687093a01545038067201627bc1259217037221ec95b828a83a70ebc0068ba703a6) (ReplayFast.packedGroup 6 0x30a0a9c93912360bf40ab4143891e0e3a061c6770ef249da043c0750dc2003406180931d66050c53d877920b6021c81c8813165d050e03a86e10186024c0c58eb302560124002800d0286041c724866d165e076c57a832f11e21b8403a812b0286041c32180490ea9050e03a80c31d661b84049812b00c20e6c00688310cd6365c5fb840911e63f646a48252820f08bc31c40c380ea04ac370868f0092018400680c3146609b40cf80651fb237fc6cb86430cda076c0a1910521a2003408341438ef23c343d940c3809201840068de51cca190c06181079416261c6de8aca81870e6c898409d8f2226ca03ac0610736012400686b500ea02743618725045639945198a9e813b0034026804900c21a5c03a809d020e00e40b8409d80ea215c35a86b30d2e012403086e1001a01340a980c3013a282a061c00d02ee14c406180d10a563f6434a8a33033a37a405a85c920e62c440a1850a833b102c09a82da81870034026809d018505de006804d02e3027444b415380ea1a5c0248061001a01340b88153078a282a0b8c09d13c5055e4f08a0b130e179448d415380ea1a5c0248061001a013404ecf3519da25f203ac85700c20124370800d02a6027453d835f00ea1c94043815702e214c42e48c590a4e14a46b688ff08222a846df41718dc229ec479815082af2e7c4b38bd312d1027604e80490d2e01841cd800d009a055c02481530072225a0abc0050b6102760a98049007201841cd86e1001a013444481570c720fd40b888f30f66164c04e884315ed027601c812d1a1202720b8c6e1001a012444481570c720fd40a980390d2e01841cd8005009a12f481c81710f1217142bb8acf12c905c64f18c511389055e370866d0e4a352c3d48a4f0f5605a425c8aa11039054e34b804902630034083c04d13c233b450540878a422ce410d4075a072119c291877880c301d40308a2d133901d603089ed133a01d44fb8607001a013426789c309de1b8476b90a7000a1322030c04900c204c44ca8157010e265c32381070eaa1b8481c8779004644c2083c647144a338a043c6e100c24aec006810702621fdc024899f132a00140a98087077220c43358d97111223cc80284090f6604840b382531e2a02920abc1311285054e5c38092826328b4030410780c20124516899280c3001409680490dc2003402680611dae133c03a813113b625944dc89d9020e25f2098c06100ea01242678039001a013444b81311ba216546d7413180ea012426780390dc21edc006804d0aee4344321900d05323e7203ac4cf0f6e01243708171106a40bc2264061809201844cb8075009201844cb800d13262654370804d0c86197431c898d07ea3ac4628898e80eb01244ca89930f2243444c68eb1007101864ca80610c8e338c3238623132601d4043c791131901d616e895d132601d4098890880eb1d540688c191bd2301c203877907d60c3a030c9950c8e338c15e813880931b843da87ab0112018402d87b500921b846198075132e018437087b504fa016c0248c3300ea25a44fb80870b32086c0ad8b9f13ee046c3a99202810f018437087b500b60124619807513ee25a417580610dc21ed413e89f713f20014888869722ce1e2408d92030aea054a03ac00d18ce05a42cc887b04de2cbc96c83df14a9018602d86e10f6a09f402490a70c460184479808709ca01d44b789c3133a261c4518e93015e246a03ac6e100921ed402d806111e6021c27280750c86191c39e89ef12fe259c4ca827b05d636da03ac04900b60184479807512b628f44ba40758dc201243da805b04fa09e437080490f6a016c1a9806111e6021c13e807482a713943da855b0c0a17ec0c1859910ae41f203ac4e50c4601d41558a3d132a054c2ad812914461102094c67108c901d6272895d19c6035403a80af8ce2010c2ad8efe810f09f4006804d000a429c05780871e26429c3b540af815e25bc4af89611e262d32057c005214e003402680af05d625d44ca898f020f0aac5ff40af801a013400290a7010f0f1c4e18bff13d901d6811896f059e2672030c6e11db5016e3da869e80b300143c640498f6a1da200ac05b070a0034043805900c2055c03a82dd025200341c2805b00b201840ab807505ba021c0bb81d302ee00341c2805b00b2018400a815700ea067410e80870092041c0f5830b015e3bd437f80dd09822f9c3e18286815f01d4185838503f60b748228b3102ce233c1438d4906a21f0c8b38531015d07ae16e83130462033482241d39e8607ba0bbc00d00b2021c02689ff140a05dc0f581478b323afa094c147141501660e9800d00b60e14040827304e240e409484430f7217ac2f3826d00ea088c04381fb0a160f8c02c926906160f6c0918e3315e207d4860405983a6003402d8385010209cc13890390252110c2f585e704da1ee40fd850b00ea0b7403e80871f56233c189832f1a920fcc10b81f5110a27bc4fc805917a5085e33792be83f7472435141f583a6003402d8385010209cc13890390252110c3dc826d00ea0b740438a1519c618da094c00d00b60e14040827304da01d416e82712072088c0e98087147616dc3e18f430462085a043c05b025202241c2800d000a07d40fd8061045a1bb410d80cd01b22cfc043422d801a00140fa8089009a3b5c2f641fb8112003402681d30f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x496092804c878b170c02643c18b6601321dec5af00990ed62d6804c875f161c026439d8b0a01321cbc58300990e3e239804c871b16fc026438988ea01321c2c46d00990e060028a4c86a3001468a433b800a2e0a19ac65b20210cce2ac8b3a80d30ef4034432d8eb629c2195c309154d0c6e920831a843f1df410f432386760cd2119c77d046503be0778de08643156421a430f8f7632e217ec315198d0bae33588cc85d30c1c36442d78ebe3012167c2f512090a7e3ad8718848b1ee4122428b977627da11ec66f0479093e337824e850f220c82c427d86ee3e1213cccbb0769020e2ac8082831b19ac0c642738cde321a138c7b716c109b63af854081a71edc06940ad8a9602b2135c055171907ce33781f284d31edc190423b8aaa19f2008c555002100d62ab8034846f36a45054077845201da08cc11913d9046e08d89f6845f107c6a84179805605e20d9c1b3138508b643c89f6845734bc4c342239aea255210ed25d1361085e8d089ec8417459450641fb89ee282a0fccd5b13d907d650e896e83d7289c4aa4003800624e20e2c1391b8e073416e904680df04e46e3894305f6242409a80df131e0734021805705ba411c8c982d306a609a4105806f0cfd015e4a182fb121204d46e3813905ba067c02b898c833f010c2ad844b033d015e16e81391b8e250c17d890915da0b7409c8dc712860bec4848057131e07140e9c83f1e410716352899a833f074402181ea826b371c09c82dd001a0bd417d8993121204d44cb819f133605dc593898c82ef010c3378176833f04e46e3800d05ea04d44cb81d105f6242409688431e42347c373883f0d06464c4cc8b130e2904d600682f5026a263432986d7132501d67fb81c500e9054e2b6804c826b371c09c800d05ea0bec4848c0700722f4c4ca400d9b8e04e416e89430602240c0e98039128e0e8c0a98135033e251402181eb001a21e20f5c66f158a05dc93385c683a7250c18089031296371c09c8c07128a250c18089031b8e04e416e80d1158a10dc43c419f929606763c8894c82a7143401c8dc70272074443c8153168225120a9cdc70272074443c89430602240c2868039001b00348d4413582720bd41808903019a0b7476a82d905ea04b409c83830fe900862b9804c801b1564000802b2326250c09681390042250400687f506b201342c98acd0e46251c3b1894a8043000401591931286021c0028dc7008619c40f0813905ba04d44a58c070042251c0ae8a6917162bcc35f839d0bbe0354199804c826b000401591930272371c33881f900860b7406f844b09ca34c409a894709062b7420284bd02a60d4c56687570099003600681391b8e19c40fc8043025a0b743fa85931bce0e8c2258d31090612dc739417783a21b1c1218f0b1989055e09a813912860004043802b0b3240e40ab895282e31a944a241579f6e25020a9c13905ba21ac2eb4135826a00044a18301120604e416e86f9071a32c209ac6bf0272371c4a183011206000406f8947000a04b48c987970f2a31343f383530b2625040268f910d0e23b206fc7631106073403a400192860c044818dc7025a04e416e8001026a037c3b185930b6e220c8c98fcb1e82173209ac001009a021c002812d027204d433a9192826b013406a8005002a47d206fc001128e21e44a183011206371c09c81531f962cb409a8893128900064a8808710f2003406f80012325054e4a38943010e21e46e38139009a1f9c4ac801522ae0c0448187e712b225442838945105a04d633881f90f6a180a000c9531f06000206fc95112860c0448188791b8e04e416e800d23263f2c06f8947026a054c283894482a701bc0218d3109ca156c77f844b0b5e12dc25f8add230215b42fe8137095104d64a391791295037e7808c07129610dc4a2408792ae282c17a899e80eb034418582d680c3338c8b38647177635d2024c207061a00b2019cae5013500ae006804900c20e6c002802b0066282a015c00d009a01240308087005601d4061c039018503564ab85771295030e8b38bd305ea253203ac00513b627e42bb8b83129d00ae03a802b01aa030c0248061073604e467181350c8e3c4c06f82e8826b0124030839b010e030c01580d50272459c03a89db129e2eec29f89ab01bf48cc0f4402b818600ac043804900c20e6c09a813901be27bc0a1cc1713f1037e1cd813901be0034639804c81bf037c4ec4135800a04d44f789f91ac2255a09ac00d009a04d42bb8d5913b635844a54135979a0e6c3e3813513ce253448982f5180e3c4c671413587361e445c18903180e251206ac02b0dc240e4011877881870184505800d009236f4002922280571b8406180d51e4a00340308087026a0e6c015805f12a900ae1cd8a77141626244f7802b127504d6006804d0092018404381350aee282c4c489ef127600ac4ab413593c224bc4a5900d1119035606180752221030e043806107361b843bc87b30186050c479813502a6190c06a888e82a71b84061807500c20e6c00681531fb20194245874682a71b8403a868c8287021c03a806107361b8420584b7096219dc3488739047608da061c6e10ef21ecc061814311e601d4030839b0dc21a3495d815682871b843bc87b300c20e6c0a186e10f66021c024806102a614ba0abc4af046d054e1a980d102a649cc11840c3810e) (q (ReplayFast.packedGroup 6 0x474121ce8d042d077e09c88e912de02dc13a82dd00da19c45188043053208340cd8243042e077c5c74275946219c414c8275036e1ba411e41df808619c456e84db047a077c4b44243808625bc2988039163603d20efcbd312dd051633882990102136c58c81b6823b25bc05b88e902720b740a282990ce228c43db811d16c63664680887b01463aaa0a2c96f016e0e544b7806d12ca063c4b888e7042d01b6474804312de04e416e81870ab60c4422c810b0906137c03689730f72093c1e68293028a405c1a7406d8f2601b44b7831111d2077c3fe91e883bf23a4021855b05ba04e40c3896f08b2137c085843d048602d4033406d91d204e416e896f0622116426c80430ab62d7c245821b019e01b424c8bc703bd01b647480430272156c4b7845909b20c44245821b091e19bc0e5845707da01b2247c96f062247a2245c1cf23d1116605b831111d204e42ad82dd0916082c22c848f039e4792247c0430ab62d7c0c3848f02ce220c580448f8ab6010c0c3810b091e47a424cc55b030e010c2b181cb081201b458044598ab6010c5af91cf12d219bc21684590a361caa245c0b702720e442cc8fbc8907156c16e88e9008604e40c38b5f02ca2c042b1896909162aa4241448b82721364245448f8ab6010c6138b9c891722fc241d1cf04150c4605b88e9027210349408303062228c223bc11f009911d617c800283d743440f5916b08de2452239c9ff140a23d45f5446f85f6294448c446d85f628ba005d1ff0015119e09383de87c310541f043af873a0ebc033400b8016086a232c17f107d115671789b088a71eec69b873f0be246c2224c12507820f7a223c4dd077a1802222c3690fc90b8e171891a8887149c2978551017231dc48d44418b260f7a03ccc971385012614c804900f110fe47a879883e707cc4f04437a1ba45041848c191bd241ac5a94419824e0132202cc4d130d0f161518987002a25ba1d9c45d07d50df61e2838d04350a560d181ab197a24e20ccc1a7037e0662138c2f71235092627789c283e72bcc4e141c593fe45e44fb415792aa289471f8f2112710036006894b02ae254c0448941005601ac4a1895704223cd20abc157129904f6971813c82af25540ab8a29000201ac4a1895505ba04e46e38301198a240c0f98d1f1f75055e6088954801b01ac4aa85d5026a3d7c03589550baa04d431d8001001a251403589550baa04d4207895522ce14c46868222801b255429f806b0baa04d48b3400192aa01ac4a180010056254c4a689570d4e071416e8139001a371c0ab8f411ed507164a680010056254c5148954800325544a7894d0c8e338c035800112a9051e30786d11561040e51b810280d7051c4a5806b12a60e5451c894c80d7051c4aa806b129a07148b38ce3164a088c53986471242158c4a741c580d61edc0e2895505ba02dc4748299008619c45b18df1171e3e9c12483ca80d71edc0e28147129625544a2853f086e459c4a7806b11d107160a3829512a625541be803921a2459c32181c5028e0a54138895286fb051c14a84cf12a5051e4aa837d06f60ecc4a98147172e091449086650902338a0a3c37d076607ac4aa814706fa2f941d989571f061ee459681eb12a60e544a887810f121c2c2ba84c50a9213b21d9c26906fb25541be83b3081a101420c892101a63e2a20cc95506fa0ecc20684050f7219a432a8945129e1394133859920bd103605b8c2b11d10ece1be87b912a63f14570841886fb255420680b7080a3f14321837d0b323e9c3dc802b0dda137439e873507660a5c5b38600881b0df42cc8fa70f7225540c3840d128a10fc26e860106fe125447489210cd2101221fcfa706fa16642068945030e25544a986630832154427e4419883210144aa83910b3223a405b87b9049e0a4c2504419928e10144aa83910b3202dc7d38171081b13642ad8fbc880b338c4aa439191d21ee41be828d049d051e4a390d10f72255429e8903030e091458b8146852b0dec3838955052a3f14868839119c50a564aa803912aa1c1c86882950c8619940f582dd06ab0d54490439184460b746ef4295a2ce2552127c2dd1d5a02da0e2c955026a110c16e87b7151602dc4748299023a13820d8c1d71491038e4c7899d0a6200e429e84e512120c0c021845b07e201bc7f38067030600d405a85610bfa059c28d80e3051e06d4127406f8606103402184e511760a542d1824b03621ce40588419107d015e4a181350272371c17d8909038a04d409c8dc700ae250c17d890900de0b742868391131a19c402183030ab6139477f84bf080a362456e83211fce334221dc55b064210e61cb8cd08723015c449899680df250c17d89091b8e04e409a806f038b037c4c7406f80ae265c037898d24d6266a037c9430272015c09a81c500de10e41c889a0887304b44cb899b0c9a26542cc8afd132a266c1c889a1207225d45e0899e8723265c4ca8aff1335071609c813512860bec484855b05ba371c021844b00ae0fd421c845309b2086c0e283908873015c4cb899507c6266c640899b0d4e021a1c8cab9134105d61c88174886b1654299432b86de0caa20fd1452295062e049818a883b157c2e740178abe005a201c55f08ed01362b8804c87d715ac02643df8ade0132093c12700990f76237804c87b7162402643c78b16013208fc11f0099) (ReplayFast.packedGroup 6 0x1534171838710ae01cc04886a1010210846f68c150bc615fc47140918a9a192421489f701220f865c8837d01950e1e031818107221e62171c2dd11d2013c00e813905320414158854d03e61c9410589e11362085c2c98597019627dc32482e307ea23fc0408857078e0faa171c54d0a4d032e68680cb0a510ac647a89c321ba0b7409c88e9009e0074009895505460a6408280ab13c226c410b83e507ce282c43980050d2e0ac40b6818123f6178c42b842900e638dc35087510fba13cc1c3861a856304e4027801d05ba282c10590dd11ea0ac47b68492856310fc10541f38416282c34b916305ba04e4474804f003a0a6400283d30796127c0bd835310ae01cc0f990e5044b19b459c92b28157013c00e83e305ba23a409c8299020a282c00285310d2e02ac42b80b5095504160218671171e092c10640ab8a62013c00e8139136244142158423099e0206027801d00e623a409c82dd041643743bd828113ee19b46868b3917221054065821b0a5222542c980b10f2a072c55f404f802602dc1718954803b1adc09c88e9009e127400e80ab21ba082c079848f1362255410b8013225a04144f08a050d2e078404041058a620892040c1050101089616e822484a316d463842259416061c1128a04810328144aa887307361334388800514160fa492083510f950076055849d21ba082c02780f3091e26c44aa8217002623a409c82dd0562153450289e1099a03940f0800514161adc89687bd084e020410d845904a2073c37a816d0c820fd421984a7182a0072040c081082e0f84293445984360a3422c442780fa033c29483e181220df2158ca05030e154435b8a0b225a089664d83cd0562445435e887d0922126c10d83e10a16089405842b1852609341e485f1035f2f044c34105800a1182055c139091e1274105839b11d20784009821712aa013c4e180f3136228144398697000a282c05f8104809721cc3f2804b01561f62082c3e9190a1e2c15883430c420f9c08288b917162f5440786cd035d02fe5058005140a21cc25785790af60fa43c587d905621884213861b017e1832213c8b9084e1b3436588271179109e67d842716b512be50584a9800a1e2224ec48f042e04e435b849d1932278224eca0b072a04264738a04809f123c16e813911d2013c084849793c20e54502821711ce282a084c043030e1ee42ad83c30d6e20f488a8108809f23a4247813905ba013c24e912c809f4374105848f002623a409c89e100860b7400286b7225a19bc2b189c311ea15643ca8b2915e61afc4c3835310d6013c10682930d7a125c24d845a891f085c009813911d20b74172818f001a123c4768563093a00e4746449d8ac6010c0c3855b10b22c0453f8167093a01545309114893b19bc2ff85fd00d2137c53086bc891f04e400982e511d2085c0c78fc5001a08740028957164e252c47682dd169a3a340d9853119360f3464d8187001a256434b8c850f1615d4197887d04360a343f683c88917032c6864483a2c60f2222cc9e1000a0f4c1e88055049a0d4c2f88799069e164c2cb813b07bd10fe34b9163141510f606785530d310f3624b84e887870a4c1268fa087572c144fb43a999361a944a3439186a60d8c1e49017130d0c7e2ea843e859f0e3c34641df820e22741d783ea823b0e3c036c3bd07d5004e036821d12de02dc474813905ba004c167818f023a082c0ef8187063e0d4c1e4828d23d2311c29881f506ff220c64d81d4863f25bc08e820b000a2c2c2c9896f059e063c10b89710d4e04748f481df0416004c05b812d127e04e47698073063e05342d481b3011e1544636895b0a4e14a46df84170be2337218fc96f059e063c08e820b000a24fc036821d042e25c41f4885111d2078409c839b025a1e5c3668ad50fca203445e86a70cba05d438884cb11720d0c3c541df92de0b3c0c7806d03be087208ec97112de0b3c0c78013042e01b410e80b7127e04e416e831f12ca061c3dc83cd06ea047419c895a863f14fc60842cf80da08744b780b705ba004c09c88e905320eec4b2824f8f22085a009c06d043a25bc10b865d127e02dc4748139065e093c1d5896d0cda0ea44b282cf0026082c00289711d4625bc0c3837f0b260c7c07c437f878625ba009c0b70272061c1c88599117e13741bf801287530ea44b443c386a62c2a1d5c32f023a085a127c32f12de085c22c8217049e25a44748139053201b410e896f0cba24fc05b812d000a0ea44b282cf030e1eec65b8353117e082c24590d10f3214c48f343a980da08744b7853f17a5093e4b780b711d204e416e824f030e05ec1e183a9077e259421e883f090e3404051424f842e093c4b2806d043a1e444b7424f842e25bc474813905ba120c14681cf040a068c420848f081a093c1d5818e891f01f404092b2875704e4474806d043a25bc32e83ab12e23ae435386bf0c421c2c21390d089070cbc4b782170272120c3dd8458890725bc05b88e90272120c2068299196e0d4c10d863d02d2082c508848b92de04b402a8971252a1cda241c06d12de02dc09c84830a6207d46868ad120d9120e4b7806d043a139c10b4459823a063a21ec96f031e01b4593821c83bf2c9c4b2410982121ca42ff411d800a333c4b8406d823a01b44b4411d83be047431191e880db25bc05b806d11d2158c01c81df031e))) (q (ReplayFast.packedGroup 6 0x15dc03283df02be086a05fc38f0be102ae055800f1416281409c82170d4e02fc64c8130817f003c5058a05042e02ac05f8139072a26c4039810f11ce2782087c3750df639b487d89f6817f02ac0078139017e282c4aa898706720e5488e900f195a278205fc00f141625544c380ab072a00144d88a05002621cc00e91b713ee193c05f92fd0d521aac34d810f03021afc347820f225d06064c383390546184c89791030426096c15f83610fd6145c45e41738c2618ac31481c107f9043e3278111021e044c45c87dd08f6184c3e6861107f218a205fc00f069902ae0078a0b140a004c4aa801d009e04e410580ab02e61afc07386c513ee03cc10b80bf0aa209440d780ff8aa23acc07f40bf9362282c50286a7138602fc0d9825e82e703cc86e820b001e282c502801312aa085c353870b14161a9c00289b110e6132c0b9878b068622e4230879500521e5a0b9ca0b000a31ba055d0dd0416003c0028a0500262554027813913c202ac0b9859f0b3a060423088bc8303003c4aa8a0b13c20014502887303e615fc2be818083e7003c4aa8a0b13c2001450288730f121aa435581d586a222e20b5c12502d506ce75980930d1a0e3c1c483850be2086c0c7d01704a505ce50289b113c21334505800510e60d442f0857d02e6060663788b882e728144f080c7800a031a0a2c6cd09f5031e2308c1509f61e52055c9e114160d444f08a0b140a03941cd80ab0b3e16740b986cd06d2349a055c9e1000a2814072839b08c230543ca86cb02e5003e00982e501560874007824f1295019637982ce80b719b43ea400f8156087400982e500ca250402d800f065e23a4027813905ba061c198818f0aae031c1e4828d028a0dfc0d9414585ba04e4474804f001e0cbc19880ab043a1a940c740c7875217c2055c01305ca01944a088e900b6003c197804f02720b74021866f0ac605144a581870ab621640558b01211a0ca442082090396126406383ed08ad051609c88e9009e007402d807d031e004c1728563128e003429a82428157010c2b1855b14fe2c0203ec23d00fe0512032c01305ca00344ac836300ca003c19782dd009e04e447482990776016c336801305ca00344ac80051616164c1d1854d0195019600982e5001a25641b1895700b600740278065129634ac5ac86bf1c4a164c03e85571936149c2948415019e3f746df407d809e004c17280651296155c09c8187031e0aac474800d12b20d8c02d812d05ba251c352821d0086216458080b902ce0b2c0dc872a80cb063c00982e512ae00344ac884d1e6e1c6c5ac405b80260b9400688ed00260b944a7805b0c8e085a02dc8e9001e0cbc16e804f02720a641dd807c801f004c172800d12b2003c055805b00ca389c03ec07d21a1019610b801305ca016c4a588e9009e02ac03285630ea904ee580816702ca08ec033833300d2298202dc01305ca016c10b801305ca063c0028ccf12ad03fe44181d48157003c35f864300260b9400e804f11d204e410b8fc50cba191c14c8739043a253c26d823c801f004c172800f0156085c7e2865d06220872055c00f000a004c172800d12b204b402787950b260e8c2a687670c86004c172804f042e3f145e980cb129d003e474801305ca003402781e121a202ac07f894b001e14fc10e856311d903fe009812d05ca255c0068959027602ac0c790d10a62001456f80fe827700345bd895881ff013c09c81870bfa131438586a7042d02ae00982e5001a25644ab90d1025a04e403e8d35081901f647481390532004c172804f03c2252c007853f043a19c451880830cce2c6c6f881b7033601f4040cdbf0162383a02dc1390fda103200ec04f002623a409c82dd0d2e007414c805b05ca00344ac89570102252c8b183ba8103016c4748139009e007410b82dd05320414032c7910439016e34b8a0b00b627840328ced0729019609c88e9009e007402d90dd041601944f08a0b05ba0a64082801301021acc42b8181016a0e4479d85930b2e0f1c5d583ea810304e4474804f003a016c86e820b00ca020450582dd053204144d88955000a085c34b801300e638dc01e8d790c3e190c32481a313ee081468681cb039e105482d80918162225201ec9e113620a8c43982dd138623d488281c50cda1d4430f83f709e600f2032c05b13c2020409c88e9009e007450582dd053204144d8801312aa0a8c4398005042e1a5c03287b70e4a082c86e854d138623d40488e370ea213c4279861f007b068c0d3820d1e761f2401e836906d610bc45e409185ba1acc42b818107220c7a032c05b13c204e4474804f003a282c4aa829900260b74032802b0d66215c10590dd0302127c1a3813b072201544c38f3b098e1102032c081027223a4027801d14160b7414c821700e602443ba80a301fe01945c786430cda0d2a048c05b13c2013c50583530a9a429c47a80910aee0e5479d820a8123282c0028b8680b704e4474804f003a0b7414c81050f7630ac1dd83c300aa061c3dd85570b36128430280670d76405c0b48717016a016c1cc850b04de4b92040c2dd11d2013c00e813905320f8c04087bb030e0eec2ab83c30b3601543f180668103282c002869713c20204675839481030b7409c88e9009e007400989550532041405589e11362085c1f38a0b10e60014072839b041643740f987250562) (q (ReplayFast.packedGroup 6 0x9be4dd90530fcd097e16e80571b8e2b1406681d281ef03dc41b425b8cda11aa128d28507bd093e5178b231265090e7be863911b6102429b415388f2054a06fc99d05e638fc48d80df127108f602b80df1b8d08e61da8526843b153c3218a15042f103c43742158c862bac50a401b881e006c4418e3c8427164c71e420f823e019a106ca430435082e1e0821a8413086c09283de8203040436e414b932a27a44f889eb0296259a028c2a700a108164fd920f169104463c2811106ad080e30387851ba907de1478caa800f214c003406988e201a20f9c38900d107b6454893883d30e14026801d803a049434341c1936a18544f84199928a1514481405780ae0c0444d4177861605da0c0c181145204648b3418192a62464440916a82f7338c5a68da282e70bd402b416b961e0b220b3c0f319c505865048359130901b61ee806c82970d6c76941398372230c3248bd082631fec74c89f68227061c2ab859a81d70dbc0c38c6b0aae397c2cd829718ae4962067c031165631aa045c12d0ea2186c1578ce2810b145466f40739fa6453454a406987da2fc2031c38f07d5016e1b781d705a60b6c18480dc803300644388aa100c6100a027c203040a19c4016401d823e0594438812680271afc50280e70d8a06cc4fb400f827223a4027801d001e01a414c805b138602141ca820b01162784009910500fa19c451881b713ee071c075917900e503161b18b3c8027003c02d808b11ea02141ca820b214e23a409c806905320074027801300fa19c451881b7038e00143ca80eb0ff5004e007805b011623d404283950416429c00986bf007b00143ca4013801e033c02d808b010a0e5410590a700d2004c4748139018a01cc97e829912aa282c4f689c305461dec4f088730ea213cc47a89b107ee00f4089851d07f6109430d81a70f9a3054472411385822bca062c069001e00744748139018a022c0428395001e04e403489b100b623d410590a713860074027801311d20ffc0988643042e052c28e40cf801e016c04588f5010a0e541058069003a013c4748139019e01f413a8a3113ee310c620868f13fd033e034800f003a23a409c82171c6e181c5be80c593ee11a4346408b810a0e5c007813900d20b74474804f0662061c04283951856031480b9155003a1e6c4d887bb0baa082c02d90a713861c1c072801303c2033c2438fcd13ee190c10b83ff15f6181c74c826105860a7c3fd816507e6022c29885ff0782142c7ee80b08117022c2d4851c819f04e403482dd11d2013c1988187010a0e5461580c5202e455400283530416016c85386bf04ee1e7c10d859302c20f7a062c7bb073a41dc22385f0810b003c505805b214e23a409c80690532004c0078955054600740278777010a082c0628987019e044c0b3807d0ce228c40db89f7038e183c07589fe82cf270c88282fe822701a4007801d009e23a409c82dd066230ac18e85f1097638da067c00f00262554151805b214e1ddc03c40c5801e016c4e1801312aa0a8c03490a70eee021410585a116b102160158e3700f1016e09c8069099e0214474813900d20a64009800f12aa0a8c00e804f05ba082c86e805b000a282c06789f702ce0cc4615832f06a6085c0b5910b09c6137480b80c502ca0ed420d8442818b26c4324860712aa261c1a9850d054603940898955130e0a7c439906903da044410781730d221b6c20187e907aa1fc445980c51f2d044e0898b1482d71544615833105321a1c371845f0b720dcc44a852d246a41dc54483170e3a08120b3c00f05ba04e4474804f003a01a4042805b019e27dc505800521ba082c4aa88730026278410b807124820d440af8c15117a0fa445c416587121a320afc36915d105760028a0b10e61e0c303924102ba1abc0d6861a82bb0a8c3038751098e1f843ee8c4f101613d436d8215033104c614c873905323e64098806309ae05744c38c0b0d7e219a0aec2990be2219c3438721047104c67cc917f0e421a32067c2990cda04c4064cdff03e23764304405ba1ba082c034800f003a013c474813905ba032409889e102ba282c02d815f0d7e20fc375833d019e0dcc1be816a82bf0b7409c88e9009e01a4064815d00b6003c505866d25fa082c14c8a530be2120a02dc17b00b5057600781f682770c644aa41318cda0a646158fcd061e20fc22f85b91dc50326105800f0ff627dc03990dd010a26c400989ed0ef6192465482bf0f2d0216474813900d20a64007801d009e004c16e86b100fa19c413a8a31010a27848db81b71be2310c0e391270f6e082c5058ff90d1e1fec19e8c0b130e0ca458d8126815705ec21e4069801e01a450680ab009e23a409c82dd0262061c3dc833303d20a340644131801e01a424b8a0c80d3003c50580ab009e23a409c82dd0f2601a4073912d0ac6270c0878b8b13c1043e2ac80830ac619bc021818702762162034c1310aea01a42c9800f0f26013c47480ab027244b42b189c311ea168442c908d07bd01a60078a05224a0014055804f11d201a42b183aa80d3003c3c9804f11d202ac021813905ba043c0c3855b10b22c040b28167026215d475085fd09be44b4337806914c2020c0334131801e282c5028e51001e3214505410f801e282c5028793009e23a40558043003a04e416e89e10ab2085c89686a70cde10b40ae8c850aea) (ReplayFast.packedGroup 6 0xcc40b341f5833e043e67181810c86043c079419f833e0e5c33690830f7608d40fa8153876a326c2a4828d10ee0d5c06585fb11f6138c0a941f58676459a0cfc397140e0fec0d44091803e02444f5819f0383338c45381b3877218ea0d0c697036608420cfc931072e0634734409183de02440cf916719c6197c453892f0cce150c480419f8c76024600f809103dd05e62fd8a110bfe1054271818507e639742854091872e0634029c8a719c5007e002805d00a6007c4f789f1012226540bc8ab313b105e64f581790a920a3418f4179932a04b44dd85a122ce04640bc8539135105e64f7819f0b56259a048c053003e27ac336809113b218ec077816985da26a2048c66d012226ec2a4801b1352459c2a289131856032c0b48224812302445a589a8812301f4042cc311225007e002805300ba007c50481790342024404289a0834313444f240918122271c00d80e38fde26d2048c005141e05e410882b5038231f41fd401f80a601740d08ce322ce1974048801f007207d42b180e3056107d64d388071319038e1dc8038803f02448b38ce30342014c00f80f3043a04b44e088810b4205dc7f98f3a803f001404891670a62338c32e81a100a6017400f801b051a0bbc4c6401f8122338c32e91670342014c096801f1346263429d85a11e760d4c1ad81f50616331200fc0050122459c67186430342014c02e84e501c6292c00281a100ba338c321809100a6459c071833f0d2e084435786ad0c2e182413d8783074a2aec15982bb0fba0aa4074801e8123338c32e864322ce0684029812d043200e404883cf81e6158c15840918a6203bc4d38d6d067a0c340658d0d0d7e12f420a8c5b0122107210cd1670a62338c32e8643043203cc1e4c10f0b960602087c30d01062164021810f085a0334190821a8433001429882990f7608d419d801b19360a343c584f9065e17c41e7817f107e34fc10d8d011d72086435d433b800a1eec3c4878b0aea0cbc1fd84950a750a3633688770dbe37fc9718c5b20b6220c7d1852881931a5c0648210846b19b434b82110dbe3f320d0c053140e08d44cf8ce322ce19744d981a10d02199c11b41a1800a006c4e285a10a7a24740cf81a0846b281c0298ce322ce19744d9807d123a08dc29e89c5003719b42aa84e51176217c1fe801a83531fbc4d9405380ba0a344f789f100a606a46a78994835327ac4f78ce3114e20041e489ee80a727ac4f788650d2e084433d8ce30c86229c758863b02d613944ca81a900a6122419d41a98c122654498823503520a6c5d68eb312fd014e002878300a50a3614683d1964a24f2146c05d051a430c67181230cbe229c1e883c907cf353c49343d199da24ba1e4cf9b03190f163dd929711050a3634b828d03f608446718123114e1b7c758916700720b3e1e8868e83f707ec671428d99c61a5c0fd8123114e0844758863b02d71eec335818d09ca2adc7f340d58cd61394167405d929a28a41e283c912b225344a9805d01aa338c32e894502d600144a1893f103231fc146416b8662251c1f3806f8aaa1394336804300de0c0c22d83f100ce10e401a8b910a3503564a6895719c619740b58c8512a6251403e857507f603520b5c953129a338c32e894500fa1a5c3cd80d58446459a02ec9530792253406a8ce30cba25140028943127e256402e816a81ab0f144ac894d12ae0fe4671865d128a035464243fd955e3e8c41f40d58aea03541fdcccd08ca0b7a17ac4dd030a0bd21fcc3c50cda25344ab869704221b7c7e68ce30cba25141578a7322cd0f161e2894c87ef02c428543c9929a28a44a689530792250c671865f0cba24844a283f712961f1c8b389031bee29ca1fbc3a7033e251c1f3cc3112050f46272866b0c590f264a9894d21060f165928920831b19ac2aa8031228e011441f818d19920a46148821a878700142ee43b3a02227fa1d7c4b50dfd0de6007827308e9041637b908480fb09cc082807c862f0c5c01681d103a60de438a43ab875a24520d9c6df03650dae3dd836a87530a6416f87bb060e0bfc02781cd1b32220c72743a3820a1e6a1cec7bb06de1e6c16f8299060e2dc413582ff10d236621ccc2a507890e461b78986870f00143a8410585320c340824341868206b473b43738fbe0dca1bfc0052455047e00692a7054a00544bf401d823e215c00e4373876a153c27292830bfa0f7c3dd928486d7061c50c839e86c3153c27292830c0a1c3c44142e792de282c173899c84cf1ed4373802b0cd6156c27282670e7a1cd42cc824716ce17ea1abc3b50a51067e1858273033d0cce18e893886630ed471e42f5868e0bd2194c7bb0dbe19ac2728cc910ea0a841488067075e0614463844704150c7e002899505de27ba18ec7bb05320c1c17f81d2862f0a643368b788623039c385430f8bea0f3a184c64b0cc227dc1dc89b08603203c0f341c1801e070450642c18582254217fc17f06f20f4217ac5f1079d0b8e0dc826c85a72ee44d842cf8aaa116a165ccbb00150b2633785d0858732ec56d42c185f6245a104c37d00c7018c10442bf8cde2baa158c9190a86277a157c66f01dd0aae2408002843b087407942a78fe60bec48f8187162e0e7a0c8cbeb0322164c1d9413f9936152463a813e853f0454226428d9286252c5348f8884eb47744c0894f106e2a740cac2570329)))) (q (q (ReplayFast.packedGroup 6 0xdbc66d8407175d034e0db81c701e9019600f8065001a305c059800513f200ac10880d31496265a069c4d501fe034c61589ab013e315448a40ff805627cc4fc871f1265019600f80b3182e019207bc6870045019609580ff00ca007c4a789fb132e338c8b38643013e14c427280f7072e046c1da85fd02da2c0c1b9920e82370e5c2728531132e046c09483bd087617f4907816d160503de002801f025603fc4fd8ce3013e190c0968997129e0cfc1e191670e0e019409e847f0cf609d40658969241e0a8c07b413d89ca14c44fd89bd023616840218129040a0c846dc858f19a104ae0b08959027a04fc03287bb176214c40a589c701f626d4369891f07421254615814312e6285c197835302550586483813c82b70c1c65d8a75079504f609f8065003e338c09e80fb013d05662a488570b1e06141a383c51f49050e3dd814282a7139416f8bed113d052e29e8539123e0e8c4da4143892a044c80b413f982e001400f89f313f6019414c87bb01fe04b46718643013e332435f87950b263dfc702413d803e338c8b3809f0746046a095ccf7017233cc81a410f81f60a6418383a1020e013c47f81a31082212455241078a92149c441870f162d04062a4823881ff007c0a140fb8f760d8480e879a81c7155416f91470d0d036e3dd86870e6a1cdc26e82908197152445a8ac7245e086a048c5931c09023e1b08fe70b1a1ad414b808f0bea2174343408f89ca1e9c1b0406fa50200c40678fe719761ad414b8c4880cb007c118405d807e0c02029c1b91bc900962aa866b09ca06340b58fe7049a091c39e883f02fe21fa00fc01f00ba019401586f1004a338c07982bf0c750096029801f004a0196002801f072a014c4f7805d13b215dc3d8405d80a6007c02e802b0de227ac0128ce322ce190c06d82150a62046462d8639110e010c2048512804b00ac01289ea80bb014c00f800d00ba27ac0128ce301b60244087831e80bb459c2988ce30c8601744d485390a8a26ec48985b70195017613380910231014e514801f072a014c02e8ce300ca277c67680f304221bc410a863a80cb019400f405d80ba014c00f800d19c6190c03780f3011e001437d8b7e812316dc63a408f872a1a5c108812b195a1bc49718887253e04f431c859902b6102411d840280df007c0298ce30cba017401580890422001427c878b01a6455a02ec053003e0174671812300cb00141ca802b042217b467688ef0c69017600f8ce30246229c37d82cc80a7007c50386e72186014c671865d13660a0c340916680a7014c67191670cba14f44d982671239014e3da872d1389007e00f888b003e014c671864301b603bc31d405380a6024400f80e301f6338c06d806f12fe019402e406f872e040202ec06f011e0172032c00501b60e5c34b8709153a01948e18273114903ee514801e81c7007c04880531452338c06d8331003e1c1c0968181021e05dc0a54091803e02440378025145227642bb8597183e26a4157863a8123007c383809102cd03864bc802712c1035664d884f01aa0f342f88f2511d621f410d40d599363acc07f868f110604fc11081bc813b21dc9718883043614a47d182292135024600f855500a619bc5148091042e001400f8707137616840c081772201024600f80530cde155438383c880df007c51489ee80a7007c012c10d19c5007e012801f13ca27c4268802507a227c200fc02513e2038c00f802514120cc44e3805300de1232029c01f072e00944f88a09141e017449e818d1342014c6cf4025803e01740488153013a27ac06a89d902d2009206ac9ef025a03544d491670cda14c429c85451376244c245835681ab03ec0ac409d82a6027410c80d502cd019622480651769035600f83970122266c0a9805d0c460cc44e080d50cf60384080c449110d0386002812d130a05846268ad50eba065408040d5800a281c02e809113360cfc89c409d82a6024400f809d01aa1f0407040ed8e6a3e6434640e1836619b431d91670a6235b468680cb082e0df437581f681ab19b402e839701c2112441f80fb01da03540d88857020e11da076c21122ce14c40cf83b5193603b20cfc005149617a44c640fb872e112441f866d00de155427281a9077a086c0e7828f0e72067c07d8b73251d0386336812d22ae056407088430dbe15a40d88ad903bd06c62a4828c81c30014070415980de155427281590ad22b640d4c39704a217f20acc55509ca0e5c0e881d3078205642fe409d812201740d489e3013a278c4cf83b9050a27120d4c01f02a606c40d440ed86ae21dc07641b180de0ee4377891c833f0e5c22481d282a70014048805d02a627bc4f58995149627bc0cf87c102c9067e4f782110d2e24c407e88a71119054e0f7809102a607020b2c69704221b7c347868d01f219ac7cc8c2f08d503e634782a10e6e099414d40ed872e119c1ef83eb024a1f3c2f7850b01e203b407c415380ba07ec0298ce30cbe0f9a029c6970422014c07ec6df059d035636f806502ca3acc049820b08cd02c6335855509ca22ec06a850b008a03f40d880b08123007c048819f13d6054c4ec81f502d30ee40b441f593d618ec0a9d0830cda0e5c3dd8153072e0fec4d48b4b1375067e048801f033e07d410cc63b19c60f3c8b341f5833e19b40fa83b922ce14c41f08d6c83eb18ec0cfc19f03ea) (q (ReplayFast.packedGroup 6 0x282c50286a719da32142ba80e9065e0584439924106a222e418a839b018e04040ca803d02ba06044b7835306da1afc842814d1e4a049c031821b19e23642030ca051386450450689e1130e3af4720815d00c222f204cc02f006a270c8a088f5141a27844f68099031e261c50589ed248225540d080ef13fe1a8443983510fb204fc4b790830397404449c41a194161a5c97e81a10dbe15dc0c5810100b20d4c78b418f941a031404d908312dd02664aa8a0b13ee020404c80ef01eb45e44ff40ef990a33b42ba80be8133282c35686af25fa21cc1a887d9013225bc0028071027a1f9204cc35106de00de38380371096026201ac02f006a44b407a864301de03ca07ac02f13da00d4502912d12aa063c49c92131416283450286a713c201744c380f50dea0dc4792418f93da2784896805d130e282c50286a7141a009c86e818f13fe039c5f5859318ea0b4a0c7ca0b0d4e28344f080c901eb32146768575041103260e786f506e2089c75b405d94162f045024035805e27b402e8035061224e201ac02f13da017401a89f713c2283406480f5130e063c4ff8955210643744b78a0b10e6058492083510fb204fe09f86d5007a04642ce8444831f190c36f8dff01562ce41848ae30be2006449c829925c607c40c7905a81eb00bc09d40c993da282c97e8eb10612032449c4035941a27844aa86490c9626c449c854b006a4bf44ff834d1362282c439816124820d4445c807118822ef42cf80f5117a0da44b7403592aa282c01a834d19da02aa0e0c0b303fa136c056414f981618941364125967a03141a981fd12dd00d63248a0b10e600d44c380ab141621cc3838351013102ce522827d24bd026602f85970aee1ab4357875b00e2065404c88bd029e178201ac6ad0d5e1d6c01a805f00e23af446888bd0db6046202ec02f13c227b405989f700ba4bf44ff81c1005e27b44aa8a0b172a33b42ba8bef034606ac49c866d077201240e781cb06fa0f7c1f58467024a4b720e0c02f0699017601789ed016627dc4f08a0b00ba02ac0e08cec838f2f2c30d86190fba069c1f284f500a20e1a0e0c9e1141615dc36f8eb10d2e03240498eb3031606ec1978058837742140dd864114ae422c82d85f104a5017601789ed016627dc7588a0d12aa282c4c3833900ba39dc14a809b0cda420c732815f85c625ba02ec02f141625544c389b113da02cc4fb87070736278435780c91272026c0d584371236018402e40c9853219b40644005800a057a0dec005160901e600280788117001404541b7800a1e0a0d9c0050b7506a600287b0833f00142424175800a05d20cdc005065901c6002807082df00140b74195800a098a0c6c0052355060600291e282db00145094169800a30e20b3c0051c85053e002814e82c300141f4415d800a2b4a0a5c005149504fe0028c14827b00145eb412b800a2bca08fc005103104660028796820700143cf4101800a1e62074c0050f15032e002878e816728344f08a0b0c4602cc97e89ff0ff61d6c19e8607172a15d4620859307d6117495740b3941a27844aa8a0b010202ac676800514161a5c4f085770cf628343ad86230f1a0cbc0ae896f06de3c148428cdd064a334c11387a103ba0b6c83d80d70d0e040c10d40ab806e00742f8838d01550206002875b0c0e25545058873130e0ce4196837f1d7a22f43c5835100bd01860028a0b12aa261c19c8873006a1e2c02fc6af0ec900d600283390afe1e32017c01f00c2279c0178a2f13d500be0028061129a27bc017802b042200d45258994806b0014030802f0056007c64a811f072a04b401a8c97137500d6267802f800a018401789bb010202cc4f8801f13ce04b4583805f22ce3c4c298811909ca0c0c021812907ea01fc25e84b7013e168427791010a3e1cbc05c8034813f0e5c1f5402f80c202044a6831f000a143403089ef01022b5c4ca80b30baa27c400f89e7129a04b4583916706ba0f0c789822f005e08cc4148547013e032c4b3835b08a2189454e409f932a27bc4bf91c3054a3a740748b02805f001428685d5072e0ed401783df003a470a040c06113e2007c040809f04de02cc03089f1003e279c583900d1e26034e3cd901d01c5027e05987bb00c227c400f89e7013e414c4f48b070c864034789879b09ca02b45de8c4106a6164c0fe8e05105e297487a409f8166007c03089e7013e403407d8f12810b05642a488b50d0e024c3dd808f02b2152445a828701b6008c33b40818166018400f89e7018626ec040900d1e260e8c04240bf803a00dc05f804c81870e5c3dd854902020ed42ff85fb142238140c284dd1622106c631850a816701844f780b315ae265400f89e7018627c44f38081201a3c4c002899513b227bc8b381f9180e259c880835b0bb102ce059863a806f03fc00e80368167018400f89e7013e190c8068f13016607e48b340b38a960a64021830d1462174458d80d2813f0184040cb0713e1019607f801d24b10186002801f00ca01841ca8c1713f2276c2bb8a2913ea00ac3d84061803e02cc0028065003e020460b89f913b6253c4fd89970c760cfc671900d013e01846038969241e176440c4081982e020208dcf05123d03fe1ed86b303d102ae1c780208103019400f89fb0c7601845838231061a190c04f82991b6a2c6c05580831be2066c04040f5860e) (ReplayFast.packedGroup 6 0x19c08b85f881531a9c73b834306821f64062861b01521832062c6a70e9d02fe50589ed140a1a9c1a08873004e25bc25785790af602ee45c80818fce04f40a24051872e112408e85f9043617c47924045805e282c4f68955141a006401481af140900fe1cb811d0a0500a601789c3073600844aa89ed14161c1c3dd80290dbe01142d08051008e261c95d8fe7012a24e40128d63035626c473b832f017625bc04082a3141606ac73b8343068221cc45c880f1802079c15b83e3007e029c5b7891a817726c43dd836f01d6421448d88d3007e2d3c16d40958dbe1eec14c866d090e1cf417a8856808f255450580c51e7625bc023833280a31b7c3dd89ed14161a5c11a816b127206ac45889871d661a342808e4904f61b7c0f28640808b0084017895513da282c1948045130e0ce40288e77034606ac49c866d2106057c024405193da282c11a8062805300840178955141600a418c8987008a0144040c5790951014601789ed12aa27dc01486cf005e270c01089ed12aa1eec4fb80290632261c02285a114160d0443981430532025448d8857025e06141a380bb07a60c1c4b74045872e02fa014c02f13da27dc30389c30042255450586970d5e1ab401485a109de020404a8387127206ac5058873054625bc1b780ab008a01440db87dc81571eec7f38297068a0c3a04ac02f138613bc01081430f36023e22a891a808b0f54022860b136101163dd85551c0a13946669147006236240c28687008a004490e40818b42282c4398987203e2c742bd8acd0db22342014c02f13da282c4aa8021072e02fc4c383390d5a1abc2ea805912aa261c43981330b0100661cd802f141a25544f68a0b10e6006497e89ff06820204502912d01ce2fac769870d19f6164c252815504aa00a463a87e51362203434e8175117206ac1a18e76810300bc4aa802113da282c4ff92fd1c6e02040e58021005e02144aa887313da282c1a0801b1362071c1a180e8810b1eec2a48397076a0cc411c817906ad02064ff854913ee0a0462083f519b50066010802f141a25544f68a0b10e6023c1a08019225a326c04285f1013a24e40d58e77065e337425480ab010215242bc857b0fb2324c306809510ee19143198f2503b502ae2a488b5050e17e4792409d99361524064809d110619bc293863101a902165028955035e282a040cc9b0a920e5c1da809f06620d5c1ef83850f9e13a4285929101e1006604780210a9200bc4aa87bb01020c644c38159010a326c0d886df003102164f68319130e282c1a089f7010a25bc2548987141621cc2ba85790af602ac05d891a81571eec0898a11202e0f12047c0210a9200bc4aa89ed14161a5c3538a050f7602040478c9b03621b7c49c88b1130e0066759801903164aec441850103763f9c1df85fe811f00840178a0b13da1a9c50280810d5a1abc34b89550156407c042896f0f76023c4fb89ed141621cc0db8059065e0f1405d891b028628442508677052e114a05dc7d9000a0a8c30380ba815727b44fb860714161a9c50286ad0d5e21cc3c3857b00be1f640558987010a25bc151800505c224e40a1891b017702ec0cd87e48157181c0cd837f11a222f42d28b3c81031eec2a48397076a02ac2ff83df18f214a2031c8b1127100860098395005e27844f68a0b021200bc4f08a0b00260e542bb802b0351004e017895513da282c009899d004201861c08a048043004c0178a0b133a28344aa89ed00c200848a0914500c60532010c02f13da283400987c100c20084505899d12aa020447a811f04ba00f44b789870d7e03b2040c99d141a27843e08a0b12aa14340b740638c46190c73283090372230c228896e804327dc505899d13c22554439802111ea00da026c0ff003a134c73f832700ce0524031804d07120e3c14f4021933a27844fb8a0b238e25540a5850d0102261c505887325fa185c01b85930b2e03fc00e83df00420f1c1c782b300ce0a8c73f914d12dd0186009802f1416267450689e112aa27b4439806111ea450401b89f71386450447a87c1133a28344f08a0b171604ac12e86bf2276261c076c14b0d2e4bf407688430cd603e2030c0130f8200bc505899d13c22554030819521ba05940e7c843029905964ce8a0b02ca052a0cac02f13c2004c3e080610a1a26745068955141605be0408987029a26745058eb101da1a5c0a540ed8dbe3acc34680ed1f32096a040c16f14160a94626835904ba12b470d8e9d034a025c4604061805e282c4ce8a0d12aa27b44fb9145010201840a6d2fd029501864aa899d141a282c43980370b26165c00e8eed07bd00de0b78071234a00d606388bc802700bc506803511ea45040308037225a048c079805b130e11cc896914111ea28344f0814d020200f40c0835300250536505813f821227b2009c6bf0d72004c0f9868911d61062063c1612482075202dca0b018a3cec2ae896e806f00bc01a895500c200dc8a08a0d11ea00f435f8a0b13c2270c0c7898712aa068407789ff0c8627b443986d5029a04f44b7908300b624e43308243136100de4e18a0d13c227b44fb80f5018e261c4e1914111ea28344f08a0b10e603bc080835306a200da063d14111ea28344f08a0b10e60266038831b020101860178035138628344f0895513da02645028061018e31ec4ff40c79386450447a8a0d13c2))) (q (q (ReplayFast.packedGroup 6 0x6e3da90f1236e152471688b5047e0dec1c580848017001c01789ed12aa282c010914121ba28348a2801b133a002c4c383591dba09ec0f68549116a20fc64d821b03b2422c1d3866d1a3e316c01680d7040e14a494784c28037001c86e8021228a45041d3802f141a27b43dd831700760122003c02f13da25540108007003626740228089130e07b40448987133a1b944b78053194d01160178a0b0036471c003802b25fa255401087b513da27dc5518939008a192402f89b0808b00bc003802b1c6e25541cc80210f6a0e54022802f141625544f68007004200ac71b92fd13ee2a8c49c801b238e26744ff839500c226c40a3873313860ffc30c8c4b0c3609840cf83e5035a069c088804a80c300ac97e87b51416017e33884e50aaa327c2cc85fb0aea032a022c98706be01e200dc02f000e00ac4aa8e3707320e541c384cf0491001e0038707000a190c0178a0d004225544f68a0b003626748e3807d130e017c02289390cc226c40a684e50aaa22ec36f8e651efa4aec07e81d711b63f9c42b80b10a12045202fca0b141a26744b78073029901160178a0b12aa006c0e7899c8037008401789ed14161eec01d8235210625bc00d8987012a050c03180451236270c25480bd0aea14641fd853a803700bc841896f00421eec036801b138500ee3dd8939004a19844d8401d9b3200a2003c02f13ee00145068955000e25bc00e899d227611443128118803b00bc506800513ee001c4b7814f130e00844f686491362192c49c87bb05be1e6c35f801d13fe00f45de859306a6494c417401d8f361a5c50580e30aea12a2003c021005e00144f689f70c9226c42aa864b1272190c50689551416001c4c38019238e080450591c7133a255450689390aaa001c4c389f710e6024400e89c30b420294054807f029500662aa839c800f13943838a0b067201f44ce87bb05be1e6c18386bf007a04642c9835304d617ea002c02f12aa27b45058019133a018400c802f1416471c4ce8a0d12aa27b443980050c46017c4b7913b05ce0a8c228803b12723a0c33681a7012e01cc97e8e370c320b5c1ec800680e7078c228405f800a00bc50589ed12aa283400c899d238e1c1c03e89870042002c02f89390356052c34b92fd0dbe1a3495d80fd1c921f3c7f389b10c8206e4039850b0aae30a448d4073814e2fd202fc02f0032282c4aa899d039e0012005c549193601cc45a914d0016086c5c88312800b00bc00c899d141a25544f68a0b10e627dc30380051386017c4b7913b0546189c27884010181017e0178a0d003221cc50589ed12aa26748e3870700fa024c00289c313ee261c010801d0b42052c02c857b00bd0296505857500b101fe272801d0d2e02ac03f83830b821a8c28583ed07e2100c74b8121014902ae33884e50d2e40dc343821b015604bc02fc05f043d02ee05d8383019a05f483984d302c6062c39085fc81771a1c07b821b0d1a02ac3e787e281574aec27540a989ca19c40218129064236e4668408f938600742778a0d0b4227dc05580a90aae155404740ab9fce202435a82210d7e1a3a054c9c3003a13bc2d089f7141602a448d845509ca39d4302813702823db419340a9815202ec07b80aa81770e0c066817d20e617fc0b184d281571a1c10d84dd0c0a17ec0c184b910cd02a627283031c0a12f4094401d872e0072049c02f24310076224801d023a0832002c02f13ee282c4f68955141a00644ce91c70e0e01f44c380210a92001445a814b0d2e4bf4343809324660a1a048c549116a1a1c07b88832156086c29384b7154100164ce8a0d141621cc4b7913b05ce0a8c00284510c4e3a0c0df81ad24ae02e404884f5102209fc76e40918a920d5a042c805031101f61528359167a3b7408c8e830786238412b81ab035a1c02036c02f12aa3b0c48d802100fa01b2024c021005e25544f68a0b0092261c03189390766152464d85f102b202ac75988830109018e64d85f10a92420c0a18063010a14a47f388fb1cfd018e3368299110602445b54049805e25544f68a0b00c6006e01780210a9219b4841801b12de376c13680b9037214a402488831a662dd4947409189c60f5a042cb550bfe17ec0c2817f09c6086c80b8a5a809f152414c83a1060e00b4293804f110616d41bb8e2902b606d203bc1b9021d01160178021008a270c1cb8955053219b484183fb12de01b44c38449107e34fc680873d0d76137412085f11d72086a036c2a30cda0a641b182c5058e3a440dc80b9123601242ab81131f422a2481a4047889207340e4821b240201b40934045810a030a014c299060e32ec635804f05b20f2c17f80dd1ff100661cd802f141a25544f68a0b0032270c01492fd13fe0d040228a0501ce2fac0ae870d0b52059c3f2880d16da05d2022c02f12aa00844f68a0b13fe01142d087e70d7e1fec0238077130d011601087bb005e25544f68a0b13fe4bf41cb80450276261c224883f00ef072c01087bb005e25540a182990cda420c243891b1a0225bc35d8c21202e09041a98eb9119101164ff89f70262310404889b0805300bc00c89c3141a00844aa89ed141621cc0148a05225a1a9c1a0804500a202fc49c81ab1cee0d0c03b896f095e15e405d4077941627b450286a7017e24e40d58e77065e21cc1b79085064a088414e80771df6246c054847d116e) (ReplayFast.packedGroup 6 0x14c46b68063213a2f22014c02b005201aa015c00d000e00ac4a782232351008e14582ab004500ae0038983001a00a417d9286805300a40068a2f051500a6006800713be1f6c48c401988ea24da006c019001a0a22011c007126d003600c800d00d611d4251863a801b006409680070136003423a894f12a6250478284fe801b0034003898300322d5c517841e80330064007802e803300648488022804b294450340238072001c68d4019800e260c68e8a1521a200e429f861d14410036782863a8017083c92c4007800e003c0058623001a00640118955133a055c71f82f30d7e1b9c41f86eb1272230c48d8a0d073e1c548a083830809008e0038019001e097c0054019801a002c003800f063a000c00c801d890209c44aa4019800e003c005800d063a1eec16e8187143200942ab81131ac6042c22580b5107e086c03384dd052e396c3028055077500360058623000e003c0068135010e26740ab895505e20bcc373883f1272230c48d8a0d0e2a347c1a9914111ea3cea006c007001e0034505895513c200641ca802b002a012a00cc00d141a001c005800f2106000c4aa82f71236278450582bd05ba27b40d284370356063c4c38279202a40c437481d724d2068420980ef0c7227fc3218bee801b001c005800f210611d44a582ab05d606744a2400b800e003c00583950056003400c87b5003a05cc116899d073227fc179860f123638b48788078803b0064005800704d2003a00cc007001e002c0158015072a006409a8087238e403c4f04019800e003c00587b705ba0d22005c02300622554003803312360bcc4ce82f71272002c4e189f7141a45144f68607003226c429d813113da270c1ff86490f76001c0078c8915f60e5c0dc811d005100664aa800712360bcc4ce87bb05ee24e414c89c3001e034c16f85550ce200644ff822b054a0074434839709de3ba200ec00705ba1eec007829905fe0072019c03112aa001c0198e3f1272002c4e18a0d0046003c4f6803b136204c401889f70016270c003800f004625540198e3f127200ec4d883ff13da19242ab8a0b238e26745069145057a00d44c3808f014a3bf405d40358aae0d6412e8acd0b2616a42d38397013e14143e7838903260fda019c023030e00cc0058031138628348a28007001e0b744f68557006a26c46b186770262112c08580db016a215a01ac7bb019e4a0402483530b261fec08140318062002c01a8947120614f47e44031800e00c46e380350016251c011800f1f6a05ec01dc557007619c4190858f015100c601a894d129e001c01189570016251c0078893128a00c402485751ed101263dd806e806b008c0059145000e0bec23a81730066245448f800705f611d40b98033121a1eec4898647006a0b442c985a1072e381201ac2d1158200f2019c7bb0532001c0078c2b092a061c65d84dd0aae0cdc30280552215008e0059145006a28344f089c311ea008c48d8955000e27dc00789ed05e626744398a0b01320122011c0e5001600d447a89c313c227dc506895510e6282c8a28007001e27b43038033136219241ff81c5148e1afc01b804f1c7e267449c843504ba261c0118007001e04040c083530099013e4f08007001e0af41cd830503c2026c4c3884b00c900de0638816806727b447a89c313c228344aa8873141600cc01b899c806727b44f08a0d12aa282c003800f0066026c024c98701ea181c032857709de01641568386806b002c01a894f0726253201ac00708ea0bec0058039026a003c01a8033075500d601c80a0806719c42e8400ba28a001c007800b0066255450680df12aa001c16e800f06d6246c17b89390f7627dc4f680531362192401a89ff05022f441fa81b9009d00d6003800f05ba0dac4aa891b05ee24e402989b113ee27b432480488067002c0038033006a253c00382dd001e0dac155894d00a606645e940538a92139407d879b00c60ea444f849b04961aea01ac007001600cc00787bb054e0b741b582fb123a245415591451226181c3238bd3006a242c02982c108620d2a029c00705ba003c019836b05560bec48a89130c8e01263dd829905fe1a1c08383f500ee2bea01ac54905321eec8a280fb05be1e6c56381530e0a09dc24d80a2806708f4007401b801e11d41d081728017014c4f089f7141a2554003800f228a0b744f6803312360bdc1798939133a002c2cb803500be26c400d80b3202a012409c806113fd017e33880630a9602b4555852709b6017a01ac1fd024a0e42005c955000e246c179899d05ee24e44f088731416003c03689b1006a261c1b780b3001607f41c683dd202e0f6c1f540358c9201c41bf803480db018c2a5852704fa0df2019c2dd1bd2306425e80331f1e1072019cde9183212f48a2837d006638fc03a8938806703447828033130d018e203840b197607f2030c68708e2219c1a3800a80bf036420e405380a6017c4a6894b129e235c481405f80a6001c09a914505f6244c48f8911122a017c6b683ac80bf001c155800f0ce2017c1b781c080bf0bec422891d04562f6c03880359d7a00d2029c007026a003c16e877080974bf44c385771879012606c838305a90116151838680771394057401b941615dc8c4400b86de3c140824007804200bc4aa89ed000e002c044898700361bec4ce81ed00361ed4372872d214d)) (q (ReplayFast.packedGroup 6 0xc144c3881502ba390401187e480230014007800d00120b7400c400d800627dc0048005001e0b740038a05225a0dec5f289ff001a007449c8b9b002226c4339802d108e113c4e181cd0b6e152445a90aa802300140078003000e44b4006801d127200245f289ff140a27dc50a801121e229940dc8f42802316dc008400d8006282c002800f0012001c8968a0513ee2f944ff86c10f720dec4f686a7142a33f46354009800627840038a05141627b437e8003000a003c0048a0d001a450447a8013003a24e4013805b130d004e001800d138645045068a0b000e27b4002800f0012278416e895507360394009847317161afc00a867921a618e41b78af904f221ac2099268802b0af44398a0b03c200dc1824013800600348a089ed000a003c004800705ba28144aa8a0b059224e48698335202a2be413c89ff03ae01a4934400d800628345058007140a27b4353800913c20014007800d136203cc2668013003a24e42888310802700240038005001e000c21b8d1f1e0a434a006c005001e000c8268df7003a24e2004c00313c2282c0068395000e04fa002c00500121bec0104009800a004c87891b700120082009c00313ee001c01089ed142a001c0018a05000a25540098987002a25bc3038395004a270c27780448027181c1ca82a500f216dc41e85490a4e48fc4ff4005800a451486e8007000628144aa8a0b13da1a9c0098987004e24e40918742802701744f64005801a004c0038003141a001407980170036039c3f3803d0426270a00dc0170006282c0038a05000a04340098a0d001a2554079827312de27b45e089870d4e02744e184af0af615e44398a0b0102058445c40178006282c0038a0500262834006895513da2f044c3839700a206444ff400d8006002e003912c8007002c00b86fb0016001c0018957140e003416e800f06f2006c4d986a51389000e003800b003e003400189591412271c1bc86a51369000e006800f003e00ac4a38031000e254c00186650066253400b82ab030e001c4a9884d0016003c16e803512822be480a82790656075c80b926907e2118c5f840358016005c16e800f006a1a9c0ae8acd000e0bf40748579064500d61cb82c3077a13645ce4031928e001c7e2803100672d344a2403184e6002a015c00d001e007c00b800b025a0de423a8027005600c401f85a10aba3cea018c00701e62d34003911b09f100ae003800b00560af40708bc1137500ae07989c1169a26ba014c171128d007e00682dd001e006e00580170033326c16540178016005c007801e802f002c00b806b06f600645cb84748033002c00b81ff0c75005e003801b12a6006400782dd002e00e400590d10c8619941aa401b8032003c0058475002e00e48688643190d006631d8017825a005c04d800d001e11d48ce82aa802f001c005800d001e347c8268d6d00f5003600f800b800e002c50389f912ae0034236891c8023153c0318526801b001c0058a0712ae003423a824e801b002c00889c5061a00340c3802f001e00643dc8b85162e0a4c00b401993f227bc0038a070c9a04b450781bd21a2143c57f4011801a001c0058a0713f20e840078a2e80170034003802f05ba003c00d894f08ea0bec48a8187001627ec3dc8be506f62e1400a88c5162e0a4c2cc8cb5075e0d3a005c01b001a00bc007894f08ea0bec48a83a1137a0b74005812d000e28544f3802b0032004435289aa8023155c1d089bd030e001c42c80430ac2020c2ed801080330dbc1d082bd07360e5c00c839708920c5435389bd13fa1c340ae8029031a059c2d4836c8057002c00d89e7129e2f044c0401b8036000400388ec8037002c017800f001a0bec015801b006200cc00a89c709de27c432686070d4e022a00acbe5002900ce012811a8063002c326802f08ea00ac00d80310d8a001c3f3876c806300bc007836f001a02cc0fe85b508220ec200dc00d001600bc007801b08ea206c4c58bc113e1006e017800b001a01043c982fb05f2003c15e80071226006c018402b801a00bc007802b08ea0dbc16e83970066011c80a4033872e00667a0801880570e54005802b13162f0432b402b872a00bc17c800b001e0af4003802b00631b14326812d21da0edc868816906ca008c0ae850f0c5e18a40cb81c2805711d4007800d000e0ed43b181eb0a6208e403188ff013d00961ba8e6c8033112408e821a8017001c0058d1a802f1664250400b800e254c4fa8019000e254c006802f001e002c5f2911b002a2b9a005c007001a00bc007895305f6246400d89c10a7226bc04181870a6215842ed8859008627d44f5812d1412002c10190cf002313bc2d080b90a3e06cc1fa82590022005c92c400b800e28240068953005e0bec48c8187001e14c400d89c10a7226bc2b080a70106176c021876705ca0b74012836f0056164c11d901714c2002a015c02f001e0dbc298800712a60bec48c800d0036270429c89af0bb604b4014c39702da00f408e86bf02a100960038a09135e27d44f5860712a60034096928b011a0a942008bdb004600940d382b8804b0e5c0f089f50a0a070c1fa90ad002204741748066804716a41b38b3c801b001c006802313f208dc0124023801a008c05b802880470034015806b004600ac035800d000e00a417d891500622cfc237403186f6003400381fd03d6) (ReplayFast.packedGroup 3 0xe00045028a0b0006267400689548003000400380030012254c017800f1b8e015c0bb8d1f005100060058005000e28145058003133a0004006c38113d900160058003000a0002005c00b000e23b4004c003000b05cc0174003800e000c002800f001200340088b991272091400e40118006001c0068005001e28144aa8a0b13da004400e8939004e06ba008c0112282001c002800f001a002416e800301ca061c00990d3065609e480a8af9202e075c93483ef08c630ea009c003000e281400889c3228228340068005001e0af41cd81e1004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312411 : (runProg 6 (evenMask 217) (s2312411,get4 s2312411 0) p2312411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  intro h64 h106 h122 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2312411 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z995,(R Z4160 u126 126),Z995,Z995⟩,Z1763,Z2485⟩,⟨⟨(R u71 Z313 71),Z3944,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,(R u6 Z1918 6),(R Z2725 u181 181)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1394,(R u122 (R u106 Z2159 106) 122),Z2856⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,Z1571,(R Z2351 u42 42),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3670,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1800,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3964,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1214,Z1958,Z2760⟩,⟨⟨Z618,(R Z4032 u90 90),Z618,Z618⟩,Z1462,Z2203,Z2893⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4101,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1610 u64 64) u160 160),Z2394,Z3245⟩⟩,⟨⟨⟨Z162,Z3898,Z162,Z162⟩,(R u70 Z1093 70),Z1833,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z493,Z3981,Z493,Z493⟩,Z1328,(R u71 Z2004 71),Z2807⟩,⟨⟨(R u70 Z673 70),(R Z4049 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,Z2241,(R u57 Z2919 57)⟩,⟨⟨Z916,Z4128,Z916,Z916⟩,Z1628,Z2420,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3923,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R Z1874 u5 5),Z2663⟩,⟨⟨Z525,Z3999,Z525,Z525⟩,Z1377,Z2049,Z2834⟩,⟨⟨(R u71 Z726 71),Z4067,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1546,Z2278,(R u57 Z3013 57)⟩,⟨⟨Z951,(R Z4144 u124 124),Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2459 u64 64) u176 176),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z4164,Z1001,Z1001⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3948 u90 90),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,(R u6 Z1925 6),Z2736⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,Z1407,(R u122 (R u106 Z2163 106) 122),Z2860⟩,⟨⟨Z786,(R Z4088 u126 126),Z786,Z786⟩,Z1576,(R u106 Z2360 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3725,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,Z1811,(R Z2615 u179 179)⟩,⟨⟨Z424,Z3968,Z424,Z424⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2767⟩,⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2899⟩,⟨⟨Z856,(R Z4106 u114 114),Z856,Z856⟩,Z1616,Z2401,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3905,Z190,Z190⟩,(R u70 Z1100 70),Z1839,Z2650⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R Z1346 u155 155),Z2022,Z2813⟩,⟨⟨(R u70 Z679 70),(R Z4054 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1529 u90 90) u126 126),(R u106 Z2250 106),(R u57 Z2923 57)⟩,⟨⟨Z926,Z4132,Z926,Z926⟩,Z1634,Z2425,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3927,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),Z1883,Z2667⟩,⟨⟨Z540,Z4003,Z540,Z540⟩,Z1381,Z2060,Z2838⟩,⟨⟨(R u71 Z732 71),Z4071,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2317,(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z977 u148 148),(R Z4148 u114 114),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1718 u42 42),Z2466,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),Z1783,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3953,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,(R (R Z1424 u90 90) u124 124),Z2177,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z791,Z4093,Z791,Z791⟩,Z1582,(R Z2379 u126 126),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3773,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1055 u69 69),(R Z1823 u164 164),Z2626⟩,⟨⟨(R u106 Z451 106),Z3972,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1280,(R u71 Z1991 71),Z2776⟩,⟨⟨(R u6 Z647 6),(R Z4041 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2223,Z2903⟩,⟨⟨Z872,(R Z4110 u124 124),Z872,Z872⟩,Z1620,Z2411,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3909,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1846,Z2654⟩,⟨⟨Z510,Z3989,Z510,Z510⟩,Z1365,Z2034,Z2818⟩,⟨⟨(R u7 Z695 7),(R Z4058 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1533 u90 90) u126 126),Z2256,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,Z1638,Z2433,Z3328⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),Z1890,Z2692⟩,⟨⟨Z556,Z4007,Z556,Z556⟩,Z1386,(R u57 Z2078 57),Z2843⟩,⟨⟨Z758,(R Z4075 u126 126),Z758,Z758⟩,Z1562,(R (R Z2327 u105 105) u125 125),(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z983,(R Z4152 u114 114),Z983,Z983⟩,(R u106 Z1730 106),Z2471,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1794,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),Z3959,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1207,(R u70 Z1949 70),Z2754⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,(R Z1451 u157 157),(R Z2193 u171 171),Z2889⟩,⟨⟨(R Z814 u145 145),Z4097,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1586,Z2387,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),Z1829,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u70 Z664 70),(R Z4045 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2231,Z2908⟩,⟨⟨Z898,Z4124,Z898,Z898⟩,Z1624,Z2415,Z3300⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3916,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),Z1850,Z2659⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,(R Z1373 u123 123),Z2042,Z2823⟩,⟨⟨(R u71 Z717 71),(R Z4062 u90 90),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,(R u106 Z2264 106),(R u57 Z3003 57)⟩,⟨⟨Z942,(R Z4140 u114 114),Z942,Z942⟩,(R u1 Z1649 1),Z2439,Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3937,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R Z1901 u69 69),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z562,(R Z4011 u126 126),Z562,Z562⟩,Z1390,(R u106 Z2154 106),Z2847⟩,⟨⟨Z769,Z4080,Z769,Z769⟩,Z1566,Z2337,(R u57 Z3112 57)⟩,⟨⟨Z987,(R Z4156 u126 126),Z987,Z987⟩,Z1749,Z2480,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,Z4161,Z998,Z998⟩,Z1768,Z2486⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1187,(R u6 Z1921 6),(R Z2726 u181 181)⟩,⟨⟨Z575,(R Z4016 u90 90),Z575,Z575⟩,Z1395,(R u122 (R u106 Z2160 106) 122),Z2857⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,Z1572,(R u106 Z2356 106),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,Z1801,Z2594⟩,⟨⟨(R u65 Z405 65),(R Z3965 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R u7 Z1965 7),Z2761⟩,⟨⟨Z619,Z4033,Z619,Z619⟩,Z1468,Z2205,Z2894⟩,⟨⟨Z845,Z4103,Z845,Z845⟩,(R (R Z1612 u64 64) u160 160),Z2396,Z3246⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,(R u70 Z1095 70),Z1835,Z2647⟩,⟨⟨Z495,Z3982,Z495,Z495⟩,Z1330,Z2005,Z2808⟩,⟨⟨(R u70 Z674 70),(R Z4050 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,Z2242,(R u57 Z2920 57)⟩,⟨⟨Z919,(R Z4129 u124 124),Z919,Z919⟩,Z1629,Z2421,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3924,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),Z1879,Z2664⟩,⟨⟨Z526,Z4000,Z526,Z526⟩,Z1378,Z2051,Z2835⟩,⟨⟨(R u71 Z727 71),Z4068,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2304,(R u57 Z3014 57)⟩,⟨⟨(R Z972 u148 148),(R Z4145 u126 126),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1693,(R (R Z2460 u64 64) u176 176),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z4165 u124 124) u126 126),Z1002,Z1002⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3949,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,(R u70 Z1935 70),Z2742⟩,⟨⟨Z579,Z4020,Z579,Z579⟩,Z1409,(R u106 (R Z2165 u105 105) 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z787,Z4089,Z787,Z787⟩,Z1578,(R u106 Z2362 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3746,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),Z1813,(R Z2616 u179 179)⟩,⟨⟨Z427,Z3969,Z427,Z427⟩,(R u57 Z1229 57),(R u7 Z1977 7),Z2768⟩,⟨⟨(R Z628 u69 69),Z4038,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2900⟩,⟨⟨Z860,Z4107,Z860,Z860⟩,Z1617,Z2404,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3906,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1841,Z2651⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R Z1348 u155 155),Z2023,Z2814⟩,⟨⟨Z682,(R Z4055 u90 90),Z682,Z682⟩,(R (R Z1530 u90 90) u126 126),(R u106 Z2251 106),(R u57 Z2924 57)⟩,⟨⟨Z928,(R Z4133 u114 114),Z928,Z928⟩,Z1635,Z2427,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3928,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),Z1884,Z2679⟩,⟨⟨(R Z553 u140 140),Z4004,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1382,Z2061,Z2839⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,Z1553,(R (R Z2323 u105 105) u125 125),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z979,(R Z4149 u114 114),Z979,Z979⟩,Z1720,Z2467,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1027 u5 5),Z1784,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3954,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z599,(R Z4025 u114 114),Z599,Z599⟩,(R (R Z1427 u90 90) u124 124),Z2179,Z2886⟩,⟨⟨Z792,Z4094,Z792,Z792⟩,Z1583,Z2382,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3817,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1056 u69 69),(R Z1824 u164 164),Z2627⟩,⟨⟨(R u106 Z454 106),(R Z3973 u124 124),(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u6 Z651 6),Z4042,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2228,Z2905⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4111 u126 126),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1621,Z2412,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),Z1847,Z2655⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,(R (R Z1370 u89 89) u123 123),Z2035,Z2819⟩,⟨⟨(R u7 Z704 7),(R Z4059 u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2258,(R u57 Z3000 57)⟩,⟨⟨Z935,(R Z4137 u124 124),Z935,Z935⟩,Z1639,Z2434,Z3351⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3933 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),Z1892,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,Z1387,(R u57 Z2080 57),Z2844⟩,⟨⟨Z760,Z4076,Z760,Z760⟩,Z1563,(R (R Z2328 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨Z984,Z4153,Z984,Z984⟩,(R Z1742 u114 114),Z2475,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,Z1795,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z3960,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1210,(R u70 Z1950 70),Z2755⟩,⟨⟨Z612,(R Z4029 u124 124),Z612,Z612⟩,(R Z1453 u157 157),(R Z2194 u171 171),Z2890⟩,⟨⟨(R u65 Z821 65),Z4098,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2388,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z1830,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z3978,Z480,Z480⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u70 Z667 70),(R Z4046 u126 126),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2232,Z2909⟩,⟨⟨Z905,(R Z4125 u114 114),Z905,Z905⟩,Z1625,Z2416,Z3310⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3919,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),Z1851,Z2660⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,(R (R Z1374 u89 89) u123 123),Z2043,Z2824⟩,⟨⟨(R u71 Z720 71),Z4063,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1541,Z2267,(R u57 Z3010 57)⟩,⟨⟨Z945,Z4141,Z945,Z945⟩,(R u65 Z1670 65),Z2440,Z3373⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3938,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R Z1902 u69 69),Z2700⟩,⟨⟨Z564,(R Z4012 u126 126),Z564,Z564⟩,Z1391,(R u122 (R u106 Z2155 106) 122),Z2849⟩,⟨⟨Z771,Z4081,Z771,Z771⟩,Z1567,Z2339,(R u57 Z3116 57)⟩,⟨⟨Z991,Z4157,Z991,Z991⟩,Z1751,Z2482,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,(R Z4162 u124 124),Z999,Z999⟩,Z1773,Z2487⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1189,(R u6 Z1923 6),Z2729⟩,⟨⟨Z576,Z4017,Z576,Z576⟩,Z1400,(R u106 Z2161 106),Z2858⟩,⟨⟨Z781,Z4086,Z781,Z781⟩,Z1573,Z2357,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1043,Z1802,Z2601⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3966 u114 114),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),(R u7 Z1967 7),Z2762⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2896⟩,⟨⟨Z847,Z4104,Z847,Z847⟩,(R (R Z1613 u64 64) u160 160),Z2398,Z3247⟩⟩,⟨⟨⟨Z188,Z3903,Z188,Z188⟩,(R u70 Z1097 70),Z1837,Z2648⟩,⟨⟨Z496,(R Z3983 u90 90),Z496,Z496⟩,(R Z1344 u155 155),Z2011,Z2811⟩,⟨⟨(R u70 Z676 70),(R Z4051 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2243,(R u57 Z2921 57)⟩,⟨⟨Z921,(R Z4130 u126 126),Z921,Z921⟩,Z1632,Z2422,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3925 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),Z1880,Z2665⟩,⟨⟨Z527,(R Z4001 u114 114),Z527,Z527⟩,Z1379,Z2054,Z2836⟩,⟨⟨(R u71 Z729 71),Z4069,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,Z2306,(R u57 Z3015 57)⟩,⟨⟨(R Z973 u148 148),Z4146,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1696,(R (R Z2461 u64 64) u176 176),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z4166 u124 124),Z1003,Z1003⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3950,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1418,Z2170,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z789,Z4090,Z789,Z789⟩,Z1579,(R u106 Z2366 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),(R Z1820 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,Z1270,(R u7 Z1978 7),Z2770⟩,⟨⟨(R Z632 u69 69),Z4039,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z2901⟩,⟨⟨Z863,Z4108,Z863,Z863⟩,Z1618,Z2409,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3907 u90 90),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),Z1842,Z2652⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,Z1353,Z2028,Z2815⟩,⟨⟨Z686,(R (R Z4056 u90 90) u114 114),Z686,Z686⟩,(R Z1531 u126 126),(R u106 Z2253 106),(R u57 Z2925 57)⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1636,Z2430,Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3929,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),Z1886,Z2680⟩,⟨⟨Z554,Z4005,Z554,Z554⟩,Z1384,Z2062,Z2840⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,Z1555,(R Z2324 u105 105),(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z981,(R (R Z4150 u114 114) u124 124),Z981,Z981⟩,(R u106 Z1721 106),Z2469,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1028 u5 5),Z1786,Z2511⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,Z1202,(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z607,Z4026,Z607,Z607⟩,Z1428,Z2183,Z2887⟩,⟨⟨(R u1 Z804 1),(R Z4095 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1584,Z2383,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1826,Z2630⟩,⟨⟨(R u106 Z460 106),(R Z3974 u124 124),(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u6 Z653 6),Z4043,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2229,Z2906⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z4112,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1622,Z2413,Z3298⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3912,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),Z1848,Z2656⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2820⟩,⟨⟨(R u7 Z706 7),(R (R Z4060 u90 90) u124 124),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1535,(R u106 Z2260 106),(R u57 Z3001 57)⟩,⟨⟨Z937,(R Z4138 u126 126),Z937,Z937⟩,Z1640,Z2435,Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3934 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),Z1895,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z559,(R Z4009 u124 124),Z559,Z559⟩,Z1388,(R u57 Z2081 57),Z2845⟩,⟨⟨Z761,Z4077,Z761,Z761⟩,Z1564,Z2329,(R u57 Z3110 57)⟩,⟨⟨Z985,Z4154,Z985,Z985⟩,Z1746,Z2476,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3635,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,Z1798,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z383 1),Z3962,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1212,(R u70 Z1951 70),Z2756⟩,⟨⟨Z613,(R Z4030 u126 126),Z613,Z613⟩,Z1456,(R Z2195 u171 171),Z2891⟩,⟨⟨(R u65 Z824 65),(R Z4099 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1593,Z2390,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R u70 Z1089 70),Z1831,(R Z2643 u113 113)⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,Z1322,(R u71 Z2002 71),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2233,Z2910⟩,⟨⟨Z907,Z4126,Z907,Z907⟩,Z1626,Z2418,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3920,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),Z1852,Z2661⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,Z1375,Z2045,Z2829⟩,⟨⟨(R u71 Z721 71),Z4064,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1543,(R Z2274 u124 124),(R u57 Z3011 57)⟩,⟨⟨Z947,Z4142,Z947,Z947⟩,(R u65 Z1673 65),(R (R Z2456 u64 64) u176 176),Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,Z1905,(R Z2721 u181 181)⟩,⟨⟨Z567,Z4013,Z567,Z567⟩,Z1392,(R u106 Z2156 106),Z2850⟩,⟨⟨Z772,Z4082,Z772,Z772⟩,Z1569,Z2343,(R u57 Z3117 57)⟩,⟨⟨Z992,Z4158,Z992,Z992⟩,Z1752,Z2483,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,(R Z4163 u126 126),Z1000,Z1000⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3947 u90 90),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1190,(R u6 Z1924 6),Z2730⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,Z1406,(R u122 (R u106 Z2162 106) 122),Z2859⟩,⟨⟨Z784,(R Z4087 u124 124),Z784,Z784⟩,Z1575,Z2359,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,Z1810,Z2607⟩,⟨⟨Z421,Z3967,Z421,Z421⟩,(R u57 Z1225 57),(R u7 Z1968 7),Z2764⟩,⟨⟨Z625,Z4035,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2897⟩,⟨⟨Z854,Z4105,Z854,Z854⟩,Z1615,Z2399,Z3257⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,(R u70 Z1099 70),Z1838,Z2649⟩,⟨⟨Z501,(R Z3984 u90 90),Z501,Z501⟩,(R Z1345 u155 155),Z2016,Z2812⟩,⟨⟨(R u70 Z677 70),(R Z4053 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R Z2245 u42 42),(R u57 Z2922 57)⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,Z1633,Z2424,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3926 u114 114),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),Z1881,Z2666⟩,⟨⟨Z532,(R Z4002 u114 114),Z532,Z532⟩,Z1380,Z2059,Z2837⟩,⟨⟨(R u71 Z730 71),(R Z4070 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2311,Z3072⟩,⟨⟨(R Z975 u148 148),(R Z4147 u114 114),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1705,Z2464,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4167 u126 126),Z1004,Z1004⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,(R (R Z1423 u90 90) u124 124),Z2175,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,Z1581,(R u106 Z2368 106),(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1054 u69 69),(R Z1821 u164 164),(R Z2619 u179 179)⟩,⟨⟨(R Z443 u42 42),Z3971,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1271,(R u71 Z1988 71),Z2771⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2902⟩,⟨⟨Z868,Z4109,Z868,Z868⟩,Z1619,Z2410,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3908 u90 90),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,Z1843,Z2653⟩,⟨⟨Z507,Z3988,Z507,Z507⟩,Z1354,Z2033,Z2817⟩,⟨⟨(R u7 Z694 7),(R Z4057 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1532 u90 90) u126 126),Z2254,(R u57 Z2927 57)⟩,⟨⟨Z931,Z4135,Z931,Z931⟩,Z1637,Z2432,Z3325⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),Z1889,Z2683⟩,⟨⟨Z555,Z4006,Z555,Z555⟩,Z1385,(R u57 Z2076 57),Z2841⟩,⟨⟨Z751,(R Z4074 u124 124),Z751,Z751⟩,Z1561,(R (R Z2325 u105 105) u125 125),(R (R Z3076 u58 58) u188 188)⟩,⟨⟨Z982,(R (R Z4151 u114 114) u126 126),Z982,Z982⟩,(R u106 Z1724 106),Z2470,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z1789,Z2554⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u70 Z1947 70),Z2753⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,(R Z1450 u157 157),(R Z2191 u171 171),Z2888⟩,⟨⟨(R u1 Z808 1),Z4096,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1585,Z2385,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1065 6),Z1828,Z2639⟩,⟨⟨(R Z468 u90 90),(R Z3976 u126 126),(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2230,Z2907⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4123,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1623,Z2414,Z3299⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3914,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),Z1849,Z2658⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R (R Z1372 u89 89) u123 123),Z2040,Z2821⟩,⟨⟨(R u71 Z714 71),(R (R Z4061 u90 90) u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,(R u106 Z2262 106),(R u57 Z3002 57)⟩,⟨⟨Z939,Z4139,Z939,Z939⟩,(R u1 Z1644 1),Z2436,Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3936 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R Z1900 u69 69),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z560,(R Z4010 u124 124),Z560,Z560⟩,Z1389,(R u57 Z2083 57),Z2846⟩,⟨⟨Z766,Z4078,Z766,Z766⟩,Z1565,Z2332,(R u57 Z3111 57)⟩,⟨⟨Z986,(R Z4155 u124 124),Z986,Z986⟩,Z1748,Z2479,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3651,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,Z1799,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3963,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1213,Z1952,Z2758⟩,⟨⟨Z616,Z4031,Z616,Z616⟩,Z1457,(R Z2196 u171 171),Z2892⟩,⟨⟨(R u65 Z830 65),(R Z4100 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1609 u64 64) u160 160),Z2392,(R Z3237 u191 191)⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u70 Z1091 70),Z1832,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z490,Z3980,Z490,Z490⟩,Z1327,(R u71 Z2003 71),Z2806⟩,⟨⟨(R u70 Z670 70),(R Z4048 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2240,Z2911⟩,⟨⟨Z913,Z4127,Z913,Z913⟩,Z1627,Z2419,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3922,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),Z1864,Z2662⟩,⟨⟨Z524,Z3998,Z524,Z524⟩,Z1376,Z2048,Z2833⟩,⟨⟨(R u71 Z723 71),Z4065,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1544,Z2276,(R u57 Z3012 57)⟩,⟨⟨Z950,Z4143,Z950,Z950⟩,(R u65 Z1679 65),(R (R Z2458 u64 64) u176 176),Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3943,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,(R u6 Z1914 6),(R Z2722 u181 181)⟩,⟨⟨Z571,Z4014,Z571,Z571⟩,Z1393,(R u122 (R u106 Z2157 106) 122),Z2855⟩,⟨⟨Z775,(R Z4083 u114 114),Z775,Z775⟩,Z1570,Z2345,(R u57 Z3118 57)⟩,⟨⟨Z993,(R Z4159 u124 124),Z993,Z993⟩,Z1754,Z2484,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312411 ok2312411)
