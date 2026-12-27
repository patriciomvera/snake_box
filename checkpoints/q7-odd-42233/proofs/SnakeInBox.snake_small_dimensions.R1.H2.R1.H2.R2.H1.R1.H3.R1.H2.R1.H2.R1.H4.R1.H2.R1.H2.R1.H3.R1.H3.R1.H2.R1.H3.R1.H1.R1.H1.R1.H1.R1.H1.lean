import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1095330 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 31339638497305) (lf 1826911) (lf 3391829)) (node (lf 29138736029715) (lf 9371810785588751548590) (lf 1612345848116068390) (lf 13422878792)) (node (lf 14966595743) (lf 128106595147973) (lf 13577380161131920359472) (lf 109963645616186)) (node (lf 483363) (lf 1540282755513507862) (lf 70927023743041) (lf 483363))) (node (node (lf 73735) (lf 105015911276699) (lf 140202833862875) (lf 3359079)) (node (lf 84023517546408279781031942) (lf 869299194305052832) (lf 62129454243881) (lf 92369177608216)) (node (lf 8264866511433774596240) (lf 745551) (lf 991317) (lf 138551351017536)) (node (lf 16040452263) (lf 66526426882133) (lf 3547567) (lf 16040452263))) (node (node (lf 1417349) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3449251)) (node (lf 7969822190145161560200) (lf 125907840344261) (lf 132506789388489) (lf 109962437656616)) (node (lf 56627600613411) (lf 14966989007) (lf 136904768684216) (lf 16107044948)) (node (lf 12550856883) (lf 136904298930329) (lf 3490073) (lf 12550856883))) (node (node (lf 139273) (lf 69823216672799) (lf 15504007331) (lf 1089588)) (node (lf 12684861595) (lf 118211393167559) (lf 1135039063399170220) (lf 15033172020)) (node (lf 8486322021408760414342) (lf 132506252353737) (lf 210015311880286) (lf 136354475212896)) (node (lf 105015642841239) (lf 1810525) (lf 3375425) (lf 105015642841239)))) (node (node (node (lf 1204359) (lf 66524816023577) (lf 53332690034719) (lf 3424599)) (node (lf 46732801155093) (lf 9371806279240076607646) (lf 131407143297191) (lf 15033491552)) (node (lf 12819095703) (lf 128106595147913) (lf 1085498367919587504) (lf 125356808634426)) (node (lf 15906250925) (lf 122610110881991) (lf 70926889394241) (lf 15906250925))) (node (node (lf 1122439) (lf 1126003273486450842) (lf 140202833862815) (lf 3506535)) (node (lf 118209782210711) (lf 581699) (lf 57731139051561) (lf 105563317338136)) (node (lf 12013838499) (lf 761933) (lf 1024053) (lf 123158724870216)) (node (lf 62125695672361) (lf 53332287348761) (lf 3178765) (lf 62125695672361))) (node (node (lf 918828892453732484) (lf 1135012671898615964) (lf 123710025212121) (lf 3416479)) (node (lf 50029859659795) (lf 1026932878649892996) (lf 136905372803273) (lf 125355600674856)) (node (lf 56628540203047) (lf 16040845519) (lf 17114816731) (lf 119861129461846)) (node (lf 12550824083) (lf 1558297154291458074) (lf 3424553) (lf 12550824083))) (node (node (lf 1319057) (lf 106115691372719) (lf 125909316706469) (lf 1089620)) (node (lf 14832378013) (lf 127008023044291) (lf 140203907735759) (lf 16643981364)) (node (lf 89464347826477860678565896) (lf 8855446076609772716176) (lf 1720445434923302974) (lf 131956697071716)) (node (lf 855785096552431766) (lf 51133398294557) (lf 3506497) (lf 855785096552431766)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 69825364451415) (lf 3391835)) (node (lf 1237015) (lf 96718788228421268288241696) (lf 1071984270166769830) (lf 16644104312)) (node (lf 35736342749209) (lf 128106595131529) (lf 1085497268139327664) (lf 109964048269376)) (node (lf 1062952877965025444) (lf 999917878962176198) (lf 3187075) (lf 1062952877965025444))) (node (node (lf 40134926082057) (lf 35738222026797) (lf 140202699612367) (lf 3441009)) (node (lf 18143619768341) (lf 15235342531) (lf 136904835916005) (lf 123155503644696)) (node (lf 29139809902627) (lf 14832738501) (lf 13724936103171109584948) (lf 136352864600136)) (node (lf 106114751783085) (lf 53332287332377) (lf 3211535) (lf 106114751783085))) (node (node (lf 1695889) (lf 69823350956091) (lf 1013431976714764496) (lf 3441023)) (node (lf 120409073885339) (lf 47834058006599) (lf 139104396091621) (lf 139649252048936)) (node (lf 100617059377319) (lf 62128917192783) (lf 139105067049149) (lf 136353804124246)) (node (lf 1499191) (lf 121510733439131) (lf 3359031) (lf 1499191))) (node (node (lf 1812127763) (lf 105015911309487) (lf 1062977070778040484) (lf 16107217008)) (node (lf 1302559) (lf 8486466157489704943750) (lf 1144046262788341966) (lf 105565330604086)) (node (lf 101716168335497) (lf 14698569923) (lf 140204511576254) (lf 138553901154406)) (node (lf 31339772813337) (lf 139103053766861) (lf 3260741) (lf 31339772813337)))) (node (node (node (lf 1122437) (lf 864792845495894168) (lf 69825364418639) (lf 3473761)) (node (lf 30238650343447) (lf 106115691421873) (lf 57731273498697) (lf 1187892)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 1859763) (lf 125357211287616)) (node (lf 11879702695) (lf 999917328870719638) (lf 3350935) (lf 11879702695))) (node (node (lf 6198790635083801870468) (lf 35738221977645) (lf 8265145767599913156766) (lf 3539313)) (node (lf 84628054252200188107194376) (lf 55531042054213) (lf 136904835915977) (lf 11274715176)) (node (lf 774711505958748292) (lf 663631) (lf 16712007896) (lf 14630469716)) (node (lf 7084346957107568115856) (lf 136904298930391) (lf 3162391) (lf 7084346957107568115856))) (node (node (lf 1433759) (lf 69823350956063) (lf 15504023779) (lf 1106053)) (node (lf 981871590655615122) (lf 56630687948871) (lf 139104396091565) (lf 13422362676)) (node (lf 127005338427555) (lf 62128917192777) (lf 139104999932092) (lf 139652607492186)) (node (lf 1396146674501730326) (lf 9224371956933029675162) (lf 3506487) (lf 1396146674501730326))) (node (node (lf 12013723795) (lf 140200551866527) (lf 1892455) (lf 11275395112)) (node (lf 4228112407) (lf 99135754527523827993837576) (lf 1974385) (lf 125356540198966)) (node (lf 8560118005452542083208) (lf 5704818709) (lf 70927023841345) (lf 139654083887216)) (node (lf 31339772715033) (lf 1135030266232520908) (lf 3424585) (lf 31339772715033))))) (node (node (node (node (lf 1204357) (lf 66524279119913) (lf 53332690034775) (lf 3424597)) (node (lf 46731190509587) (lf 9371810785588751548574) (lf 131407277777123) (lf 688135)) (node (lf 10671579287) (lf 110514274869385) (lf 13577380161131920359472) (lf 12482936890)) (node (lf 3288703013) (lf 1540279456911376406) (lf 70927023611969) (lf 3288703013))) (node (node (lf 188423) (lf 1126004373065261234) (lf 123710025195679) (lf 3408231)) (node (lf 118207768879251) (lf 869298094524989600) (lf 57731273269289) (lf 10200973336)) (node (lf 8265006124671624773776) (lf 745539) (lf 991285) (lf 139650862661696)) (node (lf 16040583343) (lf 48934106603545) (lf 3383707) (lf 16040583343))) (node (node (lf 1417373) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3473785)) (node (lf 1269787) (lf 918844288368394372) (lf 136904835899593) (lf 11274977320)) (node (lf 56628003282983) (lf 16040730831) (lf 17114833147) (lf 16643981396)) (node (lf 12282388643) (lf 136903761928345) (lf 3522841) (lf 12282388643))) (node (node (lf 401425) (lf 106115691405495) (lf 1035953273856082082) (lf 12885991488)) (node (lf 14832345243) (lf 127007486189767) (lf 140203907735783) (lf 15301640244)) (node (lf 1384489) (lf 8265082710607389065360) (lf 210015311880254) (lf 138553498501216)) (node (lf 855785096552530086) (lf 53332555817045) (lf 3408193) (lf 855785096552530086)))) (node (node (node (lf 1335431) (lf 136902151184567) (lf 69825498701911) (lf 3473751)) (node (lf 83572884127876) (lf 1581121) (lf 1071984270166999238) (lf 15301640199)) (node (lf 14966579351) (lf 119311039013061) (lf 8892402629997261095088) (lf 126456320278586)) (node (lf 12684992677) (lf 122610110881943) (lf 70926621089889) (lf 12684992677))) (node (node (lf 1237127) (lf 1126004372998078618) (lf 122610245099727) (lf 3539303)) (node (lf 6715326495144419672198) (lf 13356277955) (lf 66528037642281) (lf 109961363914776)) (node (lf 12013854883) (lf 14027432133) (lf 827477) (lf 125357748158536)) (node (lf 62126769446957) (lf 48934106505241) (lf 3195149) (lf 62126769446957))) (node (node (lf 9961593105864873607174) (lf 1564735) (lf 123710025179345) (lf 3359103)) (node (lf 50031738740763) (lf 1630279) (lf 136905372803241) (lf 126455112319016)) (node (lf 96218610196643) (lf 1071978771065200838) (lf 17114816699) (lf 123159664394326)) (node (lf 837769598262853778) (lf 122610379350227) (lf 3457321) (lf 837769598262853778))) (node (node (lf 1450129) (lf 140200686117047) (lf 130307766132933) (lf 15033475168)) (node (lf 12684861589) (lf 127008023109831) (lf 140203907735727) (lf 16912449588)) (node (lf 97318121824421) (lf 14698602707) (lf 210015244501054) (lf 138553766936676)) (node (lf 855784546461073558) (lf 53332555767837) (lf 3522881) (lf 855784546461073558)))) (node (node (node (lf 1597603) (lf 136902151184553) (lf 52232909938719) (lf 3375457)) (node (lf 17044108140563) (lf 96718788228421268019740704) (lf 1071983720075411622) (lf 16912539772)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 2056419) (lf 12885590080)) (node (lf 1433647) (lf 999917878962176150) (lf 3195139) (lf 1433647))) (node (node (lf 79791760533807327459983364) (lf 35738222026781) (lf 140202699612319) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 1017928977795809475) (lf 128108608659657) (lf 125354526933016)) (node (lf 125905424130211) (lf 15906480325) (lf 2039929) (lf 138551887888456)) (node (lf 106114751766697) (lf 48933972287513) (lf 3326223) (lf 106114751766697))) (node (node (lf 1302663) (lf 35738356211743) (lf 1013431976714764448) (lf 3473791)) (node (lf 120409073901723) (lf 56630151028807) (lf 132507057823949) (lf 12214255668)) (node (lf 127005338443943) (lf 53331750395977) (lf 139104127525053) (lf 138552827412566)) (node (lf 34638307581975) (lf 122610245066907) (lf 3408183) (lf 34638307581975))) (node (node (lf 1234000593027235859) (lf 105015911309471) (lf 1044961022799544484) (lf 16912523388)) (node (lf 2214846487) (lf 1646665) (lf 1144046262788341934) (lf 109963377180726)) (node (lf 101716705222821) (lf 14698569875) (lf 1148555359906676926) (lf 139653412798566)) (node (lf 35737953558569) (lf 139103053766813) (lf 3342661) (lf 35737953558569)))) (node (node (node (lf 1220741) (lf 1531963) (lf 69825364418591) (lf 3490145)) (node (lf 47830836387863) (lf 106115557171377) (lf 57731273498665) (lf 688145)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 1728691) (lf 126456722931776)) (node (lf 12819243183) (lf 1777753) (lf 3449251) (lf 12819243183))) (node (node (lf 7379382255801213173892) (lf 35738221977629) (lf 9371954918370892693662) (lf 3277173)) (node (lf 7969714099905612644488) (lf 97926681115943859833552900) (lf 136904835915945) (lf 100066832859176)) (node (lf 1026913085091496068) (lf 5436465223) (lf 16712007864) (lf 15033172052)) (node (lf 8855234388183685070992) (lf 136903762043081) (lf 3375385) (lf 8855234388183685070992))) (node (node (lf 1695903) (lf 34638576148527) (lf 15369789635) (lf 10201636888)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 139104127590605) (lf 688180)) (node (lf 127005875298467) (lf 101553901283135817486237712) (lf 1139548160517701820) (lf 125359358771296)) (node (lf 101717107957927) (lf 1126021967399051418) (lf 3522871) (lf 101717107957927))) (node (node (lf 12013756563) (lf 140200551833775) (lf 196819561537606) (lf 425991)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877768) (lf 62129454063665) (lf 131953610063926)) (node (lf 8560118009301034123400) (lf 12544200349672429617172) (lf 70927023808625) (lf 138555109113976)) (node (lf 35737953542185) (lf 1008927827197264028) (lf 3457353) (lf 35737953542185))))) (node (node (node (node (lf 1335429) (lf 35737953443865) (lf 53332690034767) (lf 3359063)) (node (lf 29139004497941) (lf 9371810785588751483038) (lf 131407277777095) (lf 1106004)) (node (lf 12819095707) (lf 128107132035271) (lf 132507192074449) (lf 117660227125306)) (node (lf 11879686309) (lf 12617996333166656798742) (lf 70926889525345) (lf 11879686309))) (node (node (lf 319495) (lf 9224227824150620029082) (lf 140202833862871) (lf 3424615)) (node (lf 118209782161559) (lf 4765294659) (lf 62129454227529) (lf 100065759117336)) (node (lf 8265006124671624741008) (lf 1679437) (lf 1024101) (lf 13422461000)) (node (lf 1071961176731410598) (lf 53332287348809) (lf 3178761) (lf 1071961176731410598))) (node (node (lf 1679517) (lf 139101174472861) (lf 106390194929471083827036192) (lf 3187075)) (node (lf 32437539397651) (lf 1026930679425286276) (lf 136904835899561) (lf 117659019165736)) (node (lf 56628540153895) (lf 14966972615) (lf 16980599003) (lf 16912449620)) (node (lf 12282388627) (lf 1008925627905540248) (lf 3244315) (lf 12282388627))) (node (node (lf 663569) (lf 106115691405487) (lf 1876069) (lf 13422862408)) (node (lf 10805813397) (lf 127008023060679) (lf 132507192058063) (lf 15435874356)) (node (lf 89464347826474012186542088) (lf 8855378520966094717072) (lf 1720445434923302974) (lf 139653010145376)) (node (lf 855785096552530070) (lf 53332555817037) (lf 3440961) (lf 855785096552530070)))) (node (node (node (lf 1597575) (lf 101717107875993) (lf 53332690001951) (lf 3490135)) (node (lf 85771907383428) (lf 35737953509409) (lf 1071984270166999206) (lf 15301927012)) (node (lf 14966841503) (lf 128107132035269) (lf 1085498367919390896) (lf 136351925076026)) (node (lf 15906218149) (lf 119311441649815) (lf 70926084087873) (lf 15906218149))) (node (node (lf 1368199) (lf 1548349) (lf 140202699612375) (lf 3285391)) (node (lf 7895918115861830975622) (lf 14161584323) (lf 62129453998121) (lf 10201235480)) (node (lf 15235080355) (lf 14832771277) (lf 827445) (lf 126457259802696)) (node (lf 62126769446953) (lf 53332287332425) (lf 3326221) (lf 62126769446953))) (node (node (lf 1302673) (lf 35738356244535) (lf 123709890961617) (lf 3383707)) (node (lf 50031738707987) (lf 47833655337027) (lf 136904835670185) (lf 131952670539816)) (node (lf 100616656707747) (lf 1712209) (lf 16846119099) (lf 125358687682646)) (node (lf 4094074917) (lf 138003676373211) (lf 3522857) (lf 4094074917))) (node (node (lf 1712273) (lf 140200686117039) (lf 128108474179749) (lf 15301640197)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 140203773452495) (lf 17046683700)) (node (lf 101716168335525) (lf 14430134467) (lf 140204511707358) (lf 139653278580836)) (node (lf 1515577) (lf 139103322218715) (lf 3547567) (lf 1515577)))) (node (node (node (lf 873787397950718084) (lf 136902151184537) (lf 69825364451407) (lf 3408225)) (node (lf 30238247673875) (lf 96718788228420168508112928) (lf 1908841) (lf 17046757502)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 2056403) (lf 117660629778496)) (node (lf 4228259887) (lf 972895731106496662) (lf 3219847) (lf 4228259887))) (node (node (lf 79791760605864921497911300) (lf 33539064504365) (lf 140202699579599) (lf 3482023)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 128108608659625) (lf 131951596797976)) (node (lf 125905692565667) (lf 15906611405) (lf 13872528070709319761976) (lf 139651399532616)) (node (lf 132504104607917) (lf 53332287234073) (lf 3358995) (lf 132504104607917))) (node (node (lf 1433735) (lf 69823350956087) (lf 1013431976714698912) (lf 3506559)) (node (lf 120409073868947) (lf 56630687899719) (lf 132507057823917) (lf 12482723892)) (node (lf 127005875314855) (lf 62127843418185) (lf 139105000063196) (lf 139652339056726)) (node (lf 1396149973103861798) (lf 1126021967399051474) (lf 3424567) (lf 1396149973103861798))) (node (node (lf 14161191059) (lf 140200551866551) (lf 1062975421309026468) (lf 17046741118)) (node (lf 4228128799) (lf 40136939708425) (lf 1080995317645164718) (lf 12214501430)) (node (lf 128104984289445) (lf 981902380672499858) (lf 70927023841393) (lf 136355548954736)) (node (lf 35737953558553) (lf 139103322218701) (lf 3227975) (lf 35737953558553)))) (node (node (node (lf 1351813) (lf 1414164371881811994) (lf 123710025195735) (lf 3514795)) (node (lf 47832447000599) (lf 869299194305118384) (lf 66528037642343) (lf 1187924)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 137454121795762) (lf 131954281152576)) (node (lf 16040468655) (lf 53332287348821) (lf 3482023) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 139101174472891) (lf 1843297) (lf 3252619)) (node (lf 7969822186296669536392) (lf 125907571876035) (lf 128108608430249) (lf 102265856147496)) (node (lf 1368103) (lf 6375989319) (lf 16711876792) (lf 15301640276)) (node (lf 8855301943827497320592) (lf 136903762043033) (lf 3424537) (lf 8855301943827497320592))) (node (node (lf 1695919) (lf 34638576148511) (lf 15369789603) (lf 11275378728)) (node (lf 6241394717) (lf 113812943986883) (lf 139104127590573) (lf 14362001460)) (node (lf 6715398561535624495238) (lf 132505178579145) (lf 139104060407996) (lf 126458870415456)) (node (lf 105015777091751) (lf 1126020867820241050) (lf 3391803) (lf 105015777091751))) (node (node (lf 14161240211) (lf 140200551833759) (lf 196819561537574) (lf 1105972)) (node (lf 10805829787) (lf 99135754527527676485861384) (lf 1657395039200673872) (lf 139650191573046)) (node (lf 483373) (lf 1761367) (lf 70927023808577) (lf 139654620758136)) (node (lf 35737953542169) (lf 1135030266232520860) (lf 3490121) (lf 35737953542169))))) (node (node (node (node (lf 1597573) (lf 66524816023593) (lf 69825498701915) (lf 3408215)) (node (lf 46731190542357) (lf 9371810785588483047582) (lf 131407277777063) (lf 14362402902)) (node (lf 14966579355) (lf 128107668906183) (lf 1085498367919587536) (lf 123157785346106)) (node (lf 12685025453) (lf 1540282755446259734) (lf 70926889525313) (lf 12685025453))) (node (node (lf 581639) (lf 1126004373065261210) (lf 140202833862863) (lf 3457383)) (node (lf 118209782145171) (lf 565315) (lf 62129454227497) (lf 102264782405656)) (node (lf 11208532131) (lf 663629) (lf 1024085) (lf 117661166649416)) (node (lf 62126769446959) (lf 66526963769431) (lf 3227913) (lf 62126769446959))) (node (node (lf 1679533) (lf 864795044787617948) (lf 106390194929469984315408416) (lf 3219847)) (node (lf 50031738724379) (lf 1026932878448541828) (lf 128108474212521) (lf 123156577386536)) (node (lf 56628003266595) (lf 16040714439) (lf 16980598971) (lf 17046683732)) (node (lf 12550824099) (lf 52233044189211) (lf 3408159) (lf 12550824099))) (node (node (lf 1187977) (lf 140200686117051) (lf 128108474425541) (lf 688133)) (node (lf 12684894365) (lf 127007486173379) (lf 132507192058031) (lf 16107044916)) (node (lf 89464347826477860678582280) (lf 8855446076609906966672) (lf 1720445434923302974) (lf 126459138850916)) (node (lf 828762948696850582) (lf 53332555816989) (lf 3473729) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 52232909938767) (lf 3539287)) (node (lf 85772108734596) (lf 96718788228421268288241712) (lf 1044962122311188646) (lf 16107233392)) (node (lf 1318945) (lf 128107668906181) (lf 1085498367650955440) (lf 139650460008506)) (node (lf 15906349229) (lf 122609976533143) (lf 3162371) (lf 15906349229))) (node (node (lf 1630343) (lf 35738222026805) (lf 122610245099679) (lf 3375473)) (node (lf 1253401) (lf 15235326147) (lf 132506789404901) (lf 117657945423896)) (node (lf 1017911383462019235) (lf 15906513101) (lf 696373) (lf 131954818023496)) (node (lf 91882494649641645491191824) (lf 66526963769429) (lf 3162383) (lf 91882494649641645491191824))) (node (node (lf 1433745) (lf 35738356244511) (lf 123709890961569) (lf 3408255)) (node (lf 10404224882845128286226) (lf 56629748359235) (lf 8855486620552901755048) (lf 136350717116456)) (node (lf 127004935774371) (lf 53331750412361) (lf 139105067180253) (lf 131955757547606)) (node (lf 3557072917) (lf 122610379350171) (lf 3178801) (lf 3557072917))) (node (node (lf 1543675923) (lf 140200686117023) (lf 1062977070778040516) (lf 15301910628)) (node (lf 8117414157133615939732) (lf 8486430125394151096454) (lf 140203773452463) (lf 102266795671606)) (node (lf 92919941079177) (lf 14430134419) (lf 140204511707326) (lf 131956831289446)) (node (lf 35737953558581) (lf 123709890977949) (lf 3178821) (lf 35737953558581)))) (node (node (node (lf 73733) (lf 136901614182553) (lf 69825364451359) (lf 3440993)) (node (lf 47830433718291) (lf 106115691421881) (lf 62129454243941) (lf 426001)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 1859795) (lf 123158187999296)) (node (lf 4228243495) (lf 999917878962077846) (lf 3326211) (lf 4228243495))) (node (node (lf 110512261243017) (lf 33539064504349) (lf 140202699579551) (lf 3506545)) (node (lf 84628054252200188107210760) (lf 46734143692867) (lf 136905372803303) (lf 139648178307096)) (node (lf 125905692598437) (lf 1695823) (lf 136904835801273) (lf 14362001492)) (node (lf 132504104607913) (lf 66526963769369) (lf 3522835) (lf 132504104607913))) (node (node (lf 1695879) (lf 69823350956079) (lf 1013431976446263456) (lf 3539327)) (node (lf 837756402579759250) (lf 56630687883331) (lf 139104396091597) (lf 12885426228)) (node (lf 100617059360931) (lf 62128917192781) (lf 139105000063164) (lf 123159932829786)) (node (lf 1396149973103861782) (lf 999920078253867162) (lf 3473719) (lf 1396149973103861782))) (node (node (lf 10403111059) (lf 140200551866543) (lf 1062977070777794724) (lf 10201653272)) (node (lf 2080595991) (lf 99135754527527676485877828) (lf 1144046262788145326) (lf 123157516910646)) (node (lf 101716705222793) (lf 6241820693) (lf 70927023841377) (lf 138554572243056)) (node (lf 66524816023607) (lf 139103322218653) (lf 3375433) (lf 66524816023607)))) (node (node (node (lf 1613957) (lf 103916399648923) (lf 123710025195727) (lf 3539297)) (node (lf 47832447049751) (lf 869299194305118368) (lf 62129454243913) (lf 15302008932)) (node (lf 7084274890716363292816) (lf 745549) (lf 991333) (lf 136352327729216)) (node (lf 12819226791) (lf 48934106603593) (lf 3514795) (lf 12819226791))) (node (node (lf 9887797121271134814212) (lf 139100906021037) (lf 106390194929471084095537232) (lf 3424633)) (node (lf 7969822190145161576584) (lf 125907840311491) (lf 136905372803301) (lf 105564391079976)) (node (lf 30239321546787) (lf 14027448519) (lf 136904768684216) (lf 15435874388)) (node (lf 8855301943827363070096) (lf 136904298930377) (lf 3473689) (lf 8855301943827363070096))) (node (node (lf 927837191354318982) (lf 69823216705591) (lf 15504007363) (lf 425989)) (node (lf 10805813403) (lf 127007083520195) (lf 1080994217999302828) (lf 14630469684)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 2089087) (lf 131956428636256)) (node (lf 105015777091735) (lf 1126021967331868826) (lf 3350935) (lf 105015777091735))) (node (node (lf 7748434236364146507923) (lf 7084410014100092207262) (lf 1612345848116068390) (lf 12886007872)) (node (lf 12819112095) (lf 119310502125765) (lf 1657395039200673840) (lf 105565599039546)) (node (lf 483375) (lf 1540282755513507910) (lf 70927023743073) (lf 139654889193596)) (node (lf 66524816023605) (lf 1135030266232406172) (lf 3244369) (lf 66524816023605))))))
set_option maxRecDepth 524288 in
private def p1095330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdac2b8887f0d0e1e54275805f04fa04244454041848a150c29684e90016003432c868d097e134429d85390aaa20bc1dc80ed1026010411f83fb11520cb409c81730a2113a63ea86410a861ef43ea86410f2a13a2271c7d50c82150c271888f0f4a12dc2b78437071212443ecc02d0fb1227e27582770add1f562a184350f2513a61228041114620ba122c3bb0fa9010612284eb09d219042a1837d008210b41b585710d0e017c182c10507bd0106453855301da150c320824509d213ac27188a1008e01040c58305001a227c346881311510c1602f84370ae203fc084830507f5228645380ed048a13ac2748641048e228421b88a4915312fc23b48a18a86190427484eb0ae20a5c137853b00be12fc45048a7905a134444c48a389a2226a122c6410a8615b42b78425086a10dc12288a30a7614e41de83bb114e083c13f819b09af142428784d706c5229e10c827b114b017c2978684914712fc44d48a18d1a227e2958684853314b439e42458a8609b412182450532017c32c87ef00921554196850c8d231a4402f488b91160e6244ec17f0b5516be32285ae9133226444dc52d0d3d226637188978a561b6a3b5c76b0a561d1244ac40310d11a7e371852f0e79190634f869c8c07190430148778382147234fc8770d3d16f632085bc8c4f189c32945f98c8217e22edc5ed0bb5224e03b83de912301ec06b488f89c621fa446c78b0c15222e177801100260ac4444c1cb0a39221e43e85e6910b210c2b24845874a2112441c8430ac12206203885690ff150c2b6487d8c6a18ca43dc49f0fd921e616a835905ed21de268806d00d612fc288487584a2158a439c2d50f571eac2b04871813a07d441c825510df21040eb486d801e004c1ba486b85aa21a61bf860b0c4f18d4313847a90cf101c2b048658c1a187432a856090c71f6c221461b8c3a186a430c51d10bf08841ef485d823a20e4221885b8c0a184a42cc14503b1215e2b0885589fa192e32588538c9a18ba428c211017d167641f851c88ff11fc313859d0bae0752427c2e509720eec18d484d877614fa425c11d088521260a2847c908f0eb4422c359087d166e2c082550b361fea2eac6410ba9210e32886258c821892420c60d0c3a176241fc00f0022118a41ec1ad02cd1a7e295869e907714bc34e4839813a0e0241bc1ad09fd20d61b980d69067083c0f348318a8a0fb42ac482f8a86155a416c5430aa917ae32b82910b4316842f5482b8a9615ba414c3590a05209e04e824d03ad209625b853a8ba3174432685ba8c8f15141ea4085822e021405945938c8e164a2d5c5ab0095208e04e81d8904304541298292903f08bc14845a98c4e02742ce85d703b116462d4803e8b1f16442c7481d84a2159a03cc07901551eee12287ba90370cbc195846e9033139c0ac848c902b205440bc3f509b6155240ac7c90aaa155c1fb87ba8fff15b42b8826f0f2d0bae17587fe90270cc4161481180260ba4245848f09ce0572254c331058d129625484a50d82129c39544a5895a12943644801900219e436686c100be127c27686ca9003204425684a30d1e20043b748118d021cbc02f84a109da1cb2343c02b005e0e6434344a989521da2406c80909b61374406480f88b211ca26cc80909b2135c406c5b10092202e1228558901315542ab82430b6112a639784a90d9916c61f985b0900f09ac402c5430ae1200e171848a900313b402f47d781d20cd43eb45fb8c6a17ea3ffc4e509151ff60c580488ff709542b247f988161f9c3d5c7ab06fd182632086088c0b193430245b3877a14f22ccc04b0b3216ca3fbc6210c9a17da3fac40b0ac11fce06a83de8fe3035411544d389a601222e6c5a10b99172632085c88fdf135c3eb47ed85aa11ea3f5c49708f91fa616a837e8f97098c3e547e7881615923f2c4350fc713b42b647e185ca122a3efc4430fbb15843edc7b50c251ef62b787bd0ae11f660cf805e8faf136402445c18c3a17023eac4c90a711f4e2b1859b8ca2166c2ea81d48bc3174432685e08c7f166c31f47d18c7e19042f247cf84aa07523e6c1c1047a08923e5c1c103c9172e2ce85ca8f93137402447c789761ee23e2c4590962122a182c3b9084a115c1c9839706da0cfc29c830505dd1f0e258853e8f830eec29c47bf841e14ea3dec43709d6017a3ddc24300911ee6109853a8c03192430047b7877214e22d1c5a30c96158a3dac64d0c951e0e2d187828f6710b41cc47b1841614ea3d7c20b0a7917f625885388b3f167c2fe47ad8ad61eae30486410ca11ea6172848e8beb18f42fa47a78cbe14bc33347a5896e14e23d1c2e509720eec247851707291e8616c847a8f3f0f0429e479d88e611c419982c28f2f0d1c3cb479b89de0d1c02f4799829e12ec24747978346017a3cac27904ee017a3c9c4e90ad91e460ea878f88fa1e362eb878b8c6a189a3a8c75100011e2604e81d68f0f05140ea45b187e201222d5c5b10b2b00fc2ca85aa8b1f163c0004785800200fc2c786450b511e0e310847a8f03097c2b142dd85ba0aca3a8c04b0b26191c2d8449d8b62012a1d7c36d06de00521d3c155091d07de0fb85210e2507de1d786fb03ee14d429083a6875f0ebc0fb85210de90ebe29a849d0a421cfa1d3c73f093a1d021d0c75107421cdc1d3873a87430ebc1d0874a8ea31d0c3a8839d0ec1) (q (ReplayFast.packedGroup 6 0x232e25f87b0919301c41c047ff86d60ef43ff448189461202463c087017123162a285590aae13742d848c388160e02011c071004523061e18892916b1c8c12686fc91630ef434248098a8a2022455c3bb0cfd224e2618538901715141f9880a8b6708542d9488f878619fa426c22f022a0a4240dc00d001200b217ec03105f9206622c84af08e1204e2ab818b027120461ac83b5087d1ffe05283928fab050c0a087508f0b11cc237818d02711d6640d81be8eaf02940f24749835a1912350c0ed07f51a5634a873b073e1ca234ac39d074a1c92349c5a10cad1a3e12f87868d1b06b40fd828e8d13097c0eb4687868e0bb2342c2110a791a0606687848cff12e429c467d835a18f2000c0010be519e6108853a840f0acc19983310aa9080e36f84030db907fe101820703fe1ae2101c6bf04061b5a33bc6770cf21d5c208874a8cf3101c20587488cef1d943aa84030eb119d61a0834506350d5e33882b107290d461ab83510b5519ce0ac84928ce300bc01583948cd70d1417846658cca19aa337c25104be1bc2332c5650cca1f52335c6ff0ff61bba332c25f0ac9198e02c843a80cf117c245403b80ce00ea330c65d0d7607d4350465d840a07cc35241cb839600ac01681e88cb700bc01684928c9b1a8c10886d28c93130c29f4645823a081414a463d849a07cc0a281d50c671784147401783e605140b38017075220e2281c6330a0518ee22f86868c5b15343e644d98a8a136230ec49708f5005633880148c2319a431e460d8cc618ea2f8c6730c5917b6335861c8bbf19d430845dd8cca18321b4c6610be1018632d85ec80bf19bc2ef403d8cba1772014c26306d1006600c80288077006401e4039803200e201ac0190075005e03080168043018401a40178042005a01ac02100690036006805e8017002c02f40098012017a00ac68f002918f634280148c7719fc00a462d8d26005230ec6890029184634a80148c1b1a0400a45f18cfa00522f6c6770029177e34680148bbb19e400a405580aa0052029c053002900be0178014805b00b400a40298052005202bc057002900ae0158014807f177c01f40018bbe00022e3c62d0be1169e31e85a68b7319142dc45c38c9218422dbc6490bb9165e326859680e717b403945b58bda170a2d6c61d0c1914c631d853081f7171c07d40738b6e01ca2cbc5b500e500fe2d6803e8003165c0004687801a20422cec02f0d0d01ee03d859c8fe70dcc44947cd86e61fca3dec02f0ffd1e6e2c284e2810b07f404247998a8e15622a0c2170a811e5e0e187bc8d3b085c45544a988c220621b4c5470f9906be017879a8143018c0d740238046028216dc02705b50d9e2a18792806711843cc4017802e00ca1adc06506b500d600b803486cb130c426401f803e204a1b1c01f095101e6015807885e300bc17842ed805e0bb2177c02f05dd0b1600f82c4807b00a401e406d80da0da20dfc06d06c506ee0368366811701b41b2401b8036022a046c01b011901ae03581ba837301ac0dc411f80d606fa034c069023d04960348124807300a401c403b805200ea164c02f0f2d02ae01580aa815b00ac056415d805a0572161c01f0585023e00d808e837b01ac0de412380d2048a0b0c02d02c1057e016815e858f007c163413b803e0b2200ec01d027504e600e813881bf01a406f4635898a14fa2d7c11d03fa0a42124c0ed07fe011c124444f911e1f1c45a844f036e1a7433486350e8a151c11e85af054521be28483430a21113e43782670e8e1a743348741116215ec2ba857f0e861d1439d8213089d22c639f8741111e084c46088b10e49230610988a30e7a21bc34e866911821cec31a8745089f151c11e88b30a7a15641fa844f03120a8a460c49704ce1d1c125835909fa168e2d1862e9167151c45948bf83e21e2245ec2ab091d22ee01b80c08faf084c45145af8aae1f5c2ac404b8b5e012a45cc4250ae10aee17d82fd054a0aea437c86f111d18d629486da8c6718cc31a8618916f18d431984fc90df084c451873d0cd21a744378547047a155c2ac829d053e062419a80e9009122d6109888e8b27164c00048b3847a155a2a0c4cd07861502458c4cd0a7522be0958222915b192c27f48ab806e0f0c05f48a7813a1ab2090c36b0a39037e07e80df0241223e4478742914b132c29d48a3898a14ea429c89b0db5188642986209107220c23e48a1899a14fa447c5230db5222e160846e89ab012c2d785a489a71354269459d80fa1672437c5250e89129e253883690ab1e042b187d584a21bc23dec15b03d51e76022804309bd0a0e04e886f0f210a06141805905011e5642a87808f2302741d583828c4f189c2b1468785da0cfc1a3850a87eb0fd41fb80488cb3011402382468c83043414244e386b2127c27e43af8f3a007c2394041808219f41d744d783e609340ea43af8faa19042a187bd0a86190412287d500820ebc275819b0ada109426b8791097e1b8a1d7c6410faa092c02084e3048a017c21b826f04fa042432c836d05de0e5c1de8791075e1e5424a84bf0e321be43b386b30d0e1b223cac041075e086429d43af8a2e132c33086e3075e134409984708f23010444b4687840a05143c84659886e04242a1827d0c821f543ca84e3048a222a274c52b0e7d11fe0a2847e8083138c3ea82450c82150c1be8041085a) (ReplayFast.packedGroup 6 0x88c06f80fd03920fb406c4189866a153c0c4891f009106ce109829d053e06cc0748048930b101c1d488709307084410780389303150c45c497f8a8e14724bec58d035a2332343c48d0d0e123a4bdc4ef0add25e6259880292ef090411f8048925715642aa82410f910136026892a926701344994929809a24a2492c04d12491f2602687c88ffb01343fe48c5809a2312404c04d1011002e026800a80130134004400d809a0032269c04d09a50fd602683f491c3013447047ef809a1fba400c04d10012036026880c902b013440a47bd809a1ef23ddc04d0f75136602684d88b6301342d841af809a06ba01cc04d007100d60268034859301341644049809a01224bac2e3092125ce026805100120034005802f092125c620187e88d23013421884330d2125be200857092db1bdc0a2875c92d709540eb4453893e189a045c45308ae0cb4045403d88be118401e4313809a12e418b8313078600e23d9c36b07be1ecc1ea896981c601da17dc2d3069e0bea033c519091e019c4b3c1a102b922161d287e88fd722143f5488b809a134444587fc92cb149c36d488d842614f2240c6290b5a0e9420587e8870b051424040c5911a0e12041c46f08ee0c7422e8037027101ce2ca85930106031403947a9897a1ea21b4c1c9038e0da2081c4ef0ae501de08180768a1309f413d869884db09bc136869886bf01342848507036a0d7c1fa87bb0ab922ee10b88ba92c70e74201843e8d7707bc0fd86ba92c3010c1ff407780ee035a3a8c04d0ae21d442b644998932125c3974003809a0024001495f8e7e250e29786e491cb0f7c1ea80e306620ffa0f1c15103c502ce04481fd01650bde34e80370246039405e42b9873a125c16a82b906b20bdc3f447f5834613d22f8c04d0016003400485f08fab066c0bd475182120b22279c1a100a3013402844f183ea250a1fec57f0fe90fe6278805d09e501161fc804507f9009e0138750804b00943ea45f78b0617da46bc58311ad0d5e28b83568ce71184339489f8a96227a011c0f7004520ee03b88e49007200c40dc04d00120034005865a8fb301343ec40518016206a027c2110c090136028804f009a20ea3ccc23d0f3123fe04e840b11fe230a4aec4c30f81256e0d6887d09fd04862a28120917b22f4161428d851a11124acc1c70a3905a6018820502d120ee41d869892af0dac1ea495584aa0faa4a9c12b02b91ece1b587b292a305340f1494f8a8e21da4a6c36b10ed230e1ce88c2893707cc24d894b828a11f431585db0f9d168e2d184a69293160c20387fa91ff09542c1860911fd06ae20887e8834f069c0d5494784d615c24a2c2870455106e04d841b07010f661b980d50a9a0f624a1c2550f110e9e25a83a6928314bc34c493f855a1472177c2b105dd24f606a822890c70474431493b855e0b1a49cc0d507b924be24f892e926f14b434c4935915e0572473c31b11ce0c720f3c4cb0f7d00160f3800503c903be06880ee92670f1401c8316926314bc369492f875621aa496c45d08e924ae19a80ed009124a6492854707ee0fd43f78927847e155a492c5470ab2155412087ee924706dc2884921891a122c16f815b005d0fae0f781d48237046c1f58442923b1b64373891d0db918f635c86e50da61b9c36b86d50dc206b42c6863c8f570c3c00f41ab835616aa001c0030f551f2600187c88ffb000c3fe48c580062312404c0031011206e001881a80ab000c02a40538006014a015c0030055072e00181ca80af000c02b402d800600b2338c0030ce100be001802e8cb7000c32d435780060d5a269c00309a50fd600183f491c3000c47047ef80061fba406c0031019205600188148f77000c3dd44d9800613622d8c0030b6101260018048923f03b40718226923b127c435491b81c2035a48cc05f0a56184248bc14308f92456160831692270efc29c467f877e19fa334c4110ac1067e177839882bf10441c040b3823a02ca003c403070100160cf815e8007001c00180050cd11fde3fb847a922321041c1490f897e14e2486c1ad1051027e0f78253013e075a087c10f0175207e0f7824d103d242e29e8539098a08622e8c0b50ba20762484c15d09250986130809903ad241e28a856c920b0da4426c52f0c2101ae0ce806a8833093c42642d188320b42481c4210ae12406201884491ff19442b248fd821a041c11348fb884e0d9a47cc3bd11ef085c29e48f5882221c242dc7e910b6211a479c43f116f22dc30c466986d214bc33448f18a32076c29b848e91df12e417648ed8202048a422c58d10891fde3fb82fa8ea30b5c16c87508ffb155c2aa847101da1ff2475c24b044923a606883dc91cf0aac17848e5820602aa0cbc1d7032e07623d5c00b001a00aa168c2d10f55238e1fb855891270efc44947c989b61f22470c54510191f8622c87e0919b081408e82928283050423e45f784a2233217bc5f705ed237e06183de91bb06540b34605878619221a8c47108ea130c16141a9835213fa032c06506a117de30285f690a302941de885091b70944346c22f0d1923661ac82fc91a323441ea48d387ce234a46bc25111ab08bc2d740dd874a0d6442280dd08890d561aa84fc91a7031c1e4432986520f22468c10707b9233e10e85b70bc51f8625987e0919b047414846998d320024006800b06d103d607c80f5016d))) (q (q (ReplayFast.packedGroup 6 0x1c7e27487668e3b212436045898b121c8234ac6950e4e26cc39b470d8a92240a367c1450f1e135e0a284d682af0dcc0ab465b916a1c3a321c2550dfd03f621183d701fa115231fc0e1112117e63ae87ed0e51162e36c86e110f21b920abc51b03d601440ab802c8afb1ab436187490e25055e28d815703d5148e39f87370e762214392451f8e7e1bd442c86c2862326a436a414b82961bd2180c81b0ce6196a0a5c24d0e2504be0a5812e8337097c37a41918d2617da03cc00901ad00764cf80790a9a147c1b882af0602007423688770622066c0c88287116626e20c8c191047e26e20cdc5b11371007603c854d0a3e0dc418082af0336267c198813b099a0dc418885230a9a1dac43b88b3047e0a1c0c8801d0a39148e2d8876a86230dc42a6831110c1147e4cf83310336147c233846d06a1147e1b1899e833701e44cf81e10a3d06460cd8190862309dc218800c86030434182401d838e0072142c42d13410a062d8823f045109a6084800283c31dec2d881bd847e2312060c6ed0dce1b9436c89c30db901e60f08467133e0ad406083cd06020aac15e8311037a01e413483ed137109a6258810d08760174142880d0e6501e626284bf021a0f341e5840107c2092c215841d001a26e403c828107360ef413485230af715ec2be875f0b021c5a2bec57f0b061c722bdc7650ef216343914523892a131c2b286510caa17e430d85230e4a1cec3a0857590221ab2291c9a30a5e1ae436c86e111b21a8a263c747061b14bc37641bd86220784060810d133e0f340de877b07da10ec02e880d050906f618881e106020af4060810d133e0f3420083e1049610ac20e800d061a1dec1408269037a131c2c585230eea15fc3b045238afa15ec38e44c783ee1d0c3be87310eea1d842b287db108d0e86086842b0fb200340d18492862307841808013002203044cf83cd0796119c4e54301933e0784236846706620d440ff4281901a0a02060c99f018200441b889c913820f7a162c57513610a261e086848413158c3a340e581ca1b9a091c1a30ad903060f0846d08ce267c198824b092a007c3d5835106220c0425984c7098203043bd854507da2684406812283ff08240fbc5231311048e1d089a50ee2158c32886570c7e16840ff870d0d9e1dd438f868d0dd10306198835113420b141f680c101be26941d0820903ee1484321873f0d861bd43c5884881bf152440640c187da0fcc2a4827d04d609ec091828906e62694046824b0182037a4d2c9790a421d843ba858d0e3d25e63a0873b0b1a1c4a06fc0df041326943a140df8a421d0439d86c30d5a1c4c10480de858b0cc41a8877a85130a24162851c837b068c0de430f801217c40058978858b070c0e2805685130c1400489c907bd07864cf8331058a0d8c49d813b00220dc418789c90ed615141f683df021a273428f80790876017414287af051101e61ca851d03c201e42d98280939b15141b880130022272e21883b711112726071810501ad26d61b589b4938f15341ea49398a9a0dcc49c494d8a9a25324cfc99f13710e461cc8391077a20ea4b2c9650be1271627b881a8d8f27143a345798eba1bdc42486c68aeb15e42ba85870e45271639a839f0ea9270e16a845290d71cd43aa886b0ee527062a289b8937f15241ea49bd8e2a1c4438d887b0e3926ee117821c818302ec0ef80c0937325943a2852f0dd525962948964936f017413f49b588560034004867093230aac176458993221c742c4875e861b0c3419581be921312ec48449b3875a1d2a2c5c7790eca162c3be477787aa1d8e1b8837300ad1c863bb87210b1a1d8a3bfc37106e601522bbc5770efe1ddc2bf8762858b0c0415582c493631dfc3bb85810e4126be13b8279001515d62ba8578935b1b243b386f90ac6210c424449b8dea1c4c39e873f09361b0a4d5c52f0e8526a629787028a2b043408283d787ae14541ed49a784fa09ec0054733897e1ccc29484818dca1b7437086ed0dce1b6424080e58dca1b7443d86d8817f1b2c385871b0d1a1b9205ec0bd017e039404649a58a5e1ba24d1c52f0dcd25b64b686c693430dac1c8499f8a8a15524c9c8830e7d14d62a4843107b507fe0ff85348ee31df429186ec8ea7051444147338e661d4c3bb474d93261d323a9c77f0ea61d8c3b8848110f526763a7899b8ede161443449998ef2220c3b745858ede0b54397418983121db22bbc5850ef215dc3af45858aea16143b245798ef215e438e49978a5214bc3a2499588c214724c9c40b0eb5263e23089588ed7263c3b549918b0e161438b498f8a4a149c39e498d931a263c35683a90e75263e1ce83a30d6126363a5873707621aba4c5c7690a561d023bdc98b0a521dec290874493171ba44c4c5210db5147e44d86e90a3e1b8a4c3c30b06560b0a4bcc52500bd238e0608635007509760e4822a84b7096c12e849c902b238c40a49758a2e11641ca8393068a0bba463c4590916124c25a815c8fa3116425a8133075d1a0606386808a9f11644bc450d820e070411544bd805a07aa255c4eb0add0ede13d827d00190e9e25e84ed12e90a7e174802e841b083401d80ba853b11641d341bd833614320c4c52b0e8d045e08b88c682f7029c1b7839881bf0edc25580df12f905e60bd8179030a06f206fc7d10a6903662a7818905420a740748215044e) (ReplayFast.packedGroup 6 0x14d200ec1ff1132130c25f807909b61a544dc88c5098a037c00e854510fe12542d88553031624b423a8835036214640e88721000a08443ed865d0c7a19f6297873e8c7b14bc34a87250d861cdc07186ad05aa18f232ec6e50d721b7436c86e10c9a0b541ac863d80621fda29bc6d70b1a1b8203dc07b0a6d035e1b1837101ad14de1b983de8a2b15142b885550f3a145203cc9b90a8a226403c83ed1062155426ec7c907b703841ed4079937215140ff8899101a131425f801d092a15ec38b836b09ba14dc1de88c50c8e08b41f985b10aa6062c49684750a32116c03c87830c7a19f432e87db10f21c2a32ec57b0cfa18f43ed88790d7a1bbc37f865d129521e642a852f0cae1cec2d0857c8f07029c00247178a8a203425f857b098a130c24a87db12be131c22987050d7a1c0438386ff05aa0d64317c1ad0f0618bc28044538d2a202c22986dd0a5e1cda229c87305aa102c22982510e2d202e428872481fb20c41f6854510161eec19780fd0b9d214629786d8908b0f0c342483f8e8e1cec2c187128a5b14b444b45158a2a173a319c52b0e25166e0f9859a87d718cc1f5405f8012017a03cc05300ae015403c48358ae215b43d987f48f2b1bd40718794860f002418343ab873e0eac356481d824e00b23fcc2d50ff113761b587210725066e0cd870289b7152426e856c8903136c240472187aa25a41ef44dd8e421fd42b8413589ba04d423a4809841a1c4a3c9c3ed0f2604ec40483731062246c1eb480987da26fa0d8c37306e21d8c0d847b380b626da06bc05b0022035c1ef479387da241c323474992621bd2390c549068e1eca07fc0ff04fd07560b081d50de90c1e005800d00bd09a621687210a920dac3378307084615c427582688e4f1cfc39b87ed0e4901e603c83de8e4315241b5842d0cde108c2b884eb033e10b4367c549060919be2a4842d0ad9196e13c89af001a002430845eb8bd6158a12bc25700c9173e1ea883507b5162641f81c90a39070e0e189508aef1b5440e86d68a07061c0dc41a58a9a06920c8c19110e913d604880b689030fc42aa446d81c613f21e6c4d107990c1e1cc8307072511ae040802488cf050c46e401d88d60072211c4310f250fbe11f85b0879b0fb42aa427384e609c400541a5838e08ac0d280d300150f2e0e4893c85bb0dc41ea42c585ba015a0cfc00d0006067a0bdc17b0589028602585cf01410d460238960858b01dc1cc42af8382088a03bc45b08ba00aa035c371001a012606983de803b2264035801d137215142b882af13720fb40248749057a01ac1b882ab03fe0fcc2a283df00ee0e6419888ad10120f8415a82c50902131c281852f0e76102c39b41e18cde196a0dec54d0a360f4411541b180aa13d2071c73b06b21c92024c54d08da119c03582af066206c41a8837107be038c02481bd137106c60f082ae82c31b0c0a286f48277016c02c84f480d70abc19881ff018a0584216806a818b12c425c813a80d70abc19881ff115a06c41e6801d02c21c34062813b099a01ac4048979058e262c2c6820d8a5e1b5a062c161086210cc00e82af079a06c40ff856f09e61c3419888ad079e0f2c200849508ce11b426284c306a21a54008801300d616c41f988090ebe23b44bc808d11122674106809107de163438a8711018a1c6a1f7c74b0e5203143ae420d83d214dc10682c70b1a1c5438886a9125e1c6a163c52f0dc101ae1ff8589008603a4076806a82c30abc19881ff115a06c400e82c507de04ec16384cd02c10fbe0ff81b1055e0cc445682c5003a119c23684c502c20d42162c577101215ea0b0c01307da11241f78423058a01241fc8160836307fc0d886c7898622622c5c91f07fd06c60d8842d083a07fc45a82af079e0f34200833107c2007424a813b0962131401d89b90b620fcc404875f11da162c42884c70ac2195430d87db0aea14bc37086d910221a8a2bac73b0aea1c922c5c58b0d8b1b1c3b9458b8b16158432886550baa189430d88910af2211c361873f0dea05144c9458b8d9a1dbc37d8145133106c645a81ff055e0f3420083e1003a0ad40d8870d1372202439088790a062262291c52b0ed1140e24a84c509861a54281858b0a4614bc2fcc91d0dc9162e34a899b0c1618242fd878b0c2e162c4de85f90a5e211439245038e9e1cdc3a587270d8a1c544238359035a140a062c7ed05aa03120d8c1b111311b1e39186d10e1e1b3c37e41b1855e26e41f688b503fe100424a84b109861b1c2b086510c121204297852282c306c43d78161034922d60ff82af066222b625f84c90275224638086c10e5a1bcc26b871090f310c4219897b00191d7e11f8226855f1d7c0088371055e26e4150c5450ab60f74468851d043e246a035c2a100d615ba435c42b085e003242cc34909ed108e20f84230019208e37a88230d59206e16a839f10d11f6e373852f0e811b1e363886a8f5722b42b04493868a0d24249477d838e1dee02a805700a62712097c51b0a2e04ba3bac6f90e3209544d6412f825e002a3b8c0d304551d86069842307ad1d7e3a4875f0a8a0d8c2aa466380ba198a187c05500ae014c187475f8ed61d264dc854503fe130c00f85548cfb1c3c3b987790da21c8c33e86fc8e671ae442486d28e631ae436b84d70da51c864dc854903fe15542ab833106c616c40c5846706a1)) (q (ReplayFast.packedGroup 6 0x8e411d825904ad0b6636181fb0dea05843e74017913214cc00b82d913710e7627f888705290b664628299890225da0f2c27f1371072e08c8442838b0704419418f8a9a15541f7855680bf09dc4d78279001a017a0b7c2770cb501262a68048806f226401b810191c226e201bc0370da902fe1df8648806f1b5c03d84210dda0944200889913720f342b586510c4a224c0724017802e04043744017802e26e44708898802f040437281010daa04040c780bf0dba01ec00b82990af6100437380370dda1b8436b86b904a215dc22988990cae013c2d0897d0d4500de14c801700f61b9c2bd86630c82083c0e184010dda1b8436b82510aee0e941ce86510caa1b64304861b006e1334461837f0d460244165811d03d20794222813d0a3207141a687eb03961a7c15e831702de11ca0f0c6510c12230a05fc1010dba040403d818f0532005c0f0857b08021bb437086d70dce1b4c1d2839d10e21b643518037017d005e14c807b08ea1b741db8401086210cc00b865f0d2e1b8436b86e7073a247438788450d721a8c25081ad10d20b6416b8899118a08b432285e50c1218941c0847d01360ae604b8024802f0edc36e86e1073a1a5c33d86d70dce1a643698193002e1ae425586a30a821c5c36c82b90dc512ae41c88410a6911d629386ea802f12840d684d703e6175c2ec85d50b961e2c2d685e50f42005c41084d4853326e413f8898852f09ec255418f8db604064d580e78cfa26a43778101084210044cb82970a8a0fb42aa8559031e091c07380eb0a5214bc38987370e8e1d04128856b0ca2195c2ea86250b420e84361829910f61c9214cc4750e1e108a080c67d0202265c14bc8e11135042e004800d0e2104064d482990a5e0a5a01bc3c3006e133433a843b0216040434e42978e8225e439b8713052e226c46080e30e4a0b5424f87170c5e1b0a38bc21711451c460058610852f1c4c117873b052e1c44361857d0bcf12844ad85e68e23083c38783c50a791c3e26687be853314bc14c452984fe226a14cc5290e8a0a6413fc4bf04fe14e2349c4cb0d250a5e0a582968e130cbc0dd470780ca1112377c07b135515462a886ee8143003c05046a783921a9a382c42f13691436086850c81b3036445944c18982222a1d0c58111b50b762a682dc85d30ba41d046ff902a205c3dd4017910a005a377c97711110fae0f783ea874b0e943fc46c5875a216a050c1c50f05018e03180a08d7707ec4a546a78a321df22a9c60511c503662a980d88c7f082c49842c58ec60b12035c54d00d50e8622f83a082af0dc40ab45e180261f42059c3b10165019e00980668a2f0f8c4b1439f873e1fa20bdc51702f516462a3875e85170e944b841e1843607820fac28b03e904d622e81348903151424043cd8a8a0f321e5c54d0795087e10f863e809b063c02641478b2a164424e81470b1d103620681150885051e0a3847c8b9f1ca438886d911ae1aaa29bc51706e20eba28ac7730d8a128436844eb8a5e1b7226fc97d0d71137629786a288471cdc38986ad0a6a1bd21edc52b0e110c462958718832314ac3ad40e18fb602fe18881e110aa194432b85d50b4202fc070852f0e61038638986db0d76075206fc3bd0a7d01ee03d84231372151400e80fd01be1ec433c853b0a7207b40c885550ab2063c0708246832315ec2a283f107e616c444c88c50f9208b40c587fd08ee116c00f83bb098e0c4432e852f058e1a8c0c886d685e309442f540fd8a8a0fb44188555031e03f41ed824681bf26e42a280df0aaa156426e89b9003a191c29c853b0a8a15542ac818f06e20dac211879d09be0ccc19785cf00b60bc432c8215042624ca06fc07b084626e42a2801d07e20fcc2d88899101a23143e4857b045a062c3fe847708b614ec29c801f03da0eec1e180df03c2197429782c70d461b5c27586ec89b714ac3b644239372007429c889904ff151446284d10fce155422d85b10316061c45489870a2106fe288886f037d038607083d681bf1c0c38387050dfe1c3c35388ff0ddd035e37086d70b061bb203dc9b90a8a15c443f807b04fa0b2400e853b1306083c33c88070a7209fc26d87930fea0f141a1831701ae231424080df045a154c3fe87db0a2e0f7c0618311084625e426cc52f076d108e2a285710496108c29786e10d461b5c35c88cf12f9035e2a2851507e6035a211c5450ae2092c39d871310a61b6c35688d5118a120406f85e30aa616dc3fe89bb0a2e237a1dbc5370dcd0a5e37a873b0e6e1c4c36d86ad11aa178445f407b9372007429c827f09b614ec2a2857110fe1e4c41a87f511c2084c10a87bd052e0d0c01c83c50ab20c5c03d89c906c60dc41ef427f937221fc2a285710346108c13f8509076e09f44d38009109909fe4dc84d9003a21fc2a28571034609fc08287170a2e22643f3c545090213443fe4721914e1cda38bc54507bd13ae08e85ea836315242b68571084613ac0d846c18d82128c24f86cc8d831cbc25086c08e1712844244475878622ea0fac47503ea1a8a354c24b0d191a4e10b853a8cbb1cec39b87130e8e1b6c356825111ae1a4c3f343058a9204ec18285728c7b085c302453583ea209a23ac1ef03e21aa20d8c54906d60eec182819e80f314ac37c401d937207fc03c8899097e037c1f6801c81bf1514462857110fe15543e487f501c2) (ReplayFast.packedGroup 6 0x14401d819080a31d043ca8702807715ec18885230ac2194432a861b0ca621f42ea83db0d1214ac39583ad06b20a3418e4035800601ec2008017006a00ec1dd8051098e023c04181ed0c922262041c57b10121f6c04186ad0db61c0c08e822f05e1020e2bd89430ac2194c32b887d0b42020c128852f09be1a8a041c2570d7901461dd836b014a084406f805106120e5201dc035002e000c03d840100760ef4041403b806a00ec001807b0802005c028808380da15ec04187470e461d943bc86d10d6e1cd43768031023a0ec4044890d0c7216d40fd80b881072024041808f858e1cea041c57b0fb6020c35680e30e4a04741da80a2810701b42bd85610ca6195c43e85a10106173c297890d0d71020e380890d0d7901460528211014202f201ac017006a0eec0414035841e005c001807b085e10ac04783bd071600d402884c51131014602881510faa07a2028c05102f1023e107853c8107083c450407f8422037a036c6c10ede1b2c256872c803709543e94005841e228a001c9b90a9a15ec00b836b0036162400281890006005c1dd83bd073601b4200807e800715ec00d801706d615342c480050776062438f83bd07360fe40e0894f000612944298083080210ac1c58883027a07ac139827110d6118a041c01706d61c7c29584a50e321d6c3b486c90d661cac018811d040a0d6448687f70c620b2c2de84f5073101fe03f86330a561cec3a086ad01c60474051407f8e321d6c3b486b30e5604741ac80a280db005c1dd836b0a9a16244ab83f100fe25dc165806c80ff01e403f863309d2126412a862680f301e437a407f8ece1c643b486f90e56095424f807e80db0ef41c8839901560424113400386d6253c107808f00da000c215842f071601440e2406d87760e3417782b1038a053402b4003841e023c1b583bb0a9a0e64054800307aa0d2c1f8806c800b006c2a6801706d6001404184d5080210bc0558395059615ec0c485610ca2195432b86250c361684059873f0e7a18743a040b38a561d9c336868b0e321d6c3b486e30d6611ec1d881fc814f125423d871e8107001400d83f9002e0dac0e0894f010602ec053827101de0e3c00b842b00720dac4a780b3031e1c2418a8333127503be1ab812d03d503ae252875b0ed21cac36485610c96243205dc36b129e07042a689a1056219c409680b305c209cc0d28223030e047a059c4cf0a71020e00b836b129e006c2bd820f0a7e125404780a713420b2c15886710386092c041873f0c4e1d1a041c57b0106136a053c42b085e002c382408f838209c40f1408386d6268416582b10ce2070c125852b00ff189c3b34005803615ec00b807f0e7e1c4c39e87410e8e125c00286f50936095410b820901be194c266887d08d9001600287ff014a11dc108842f05ed01fe00d801711ee00142bd83a480c307bc0eb401b8a9a15ec00b836b0036146422d845d00c219c4047873f0e261b6c3a38083080210ac2178561021619442ea84fb00fe0b62030c01b08ba116c00b836b07360ef41dd806112720fc44bb83ca80c315ec2f680150bbe183402b805500a601842ee819f023a0d6420080a38fba1112047c01b08ba116c28c854d0af6005c1b5867101061004215842f001213ec03f808f0432192429f8975092a024405186ed0ee61c8c3b286fd0da21cd435b81ef028a0eb401880890ba1028e2b086510b7a175404680bb04aa19840eb408f88b60dac22e8671014623044ba407f81aa15341b58005014e09c403f822501d6023a046c6d30de21bdc05986a481070dac3f98392803715342bd801706d6253c00d873f0cce1a0c39d87130db61d043a386f504aa07bc2b187d30ca6195432b816110fa186c2d084c509f613fc1cd83bd0776255c35680e3080207f427e401b802e0dac4bf81c9038e253c2a6836901060ef41dd801b0a5210bc092808d0f920fcc077408d880215ec15083e10b620f3c2c8824b061a15a404686550d82186c3ae876f108e1cb2041c369002e0dac4a7897f0392071c2a6857b0a5210042a883e10b620f3c2c8808304960864324853f092a0c34046c5690ca21954312861b0af224c405d8535108e1c743964083802e15341b5894f12fe071c0e48529085615441f987c907e206ec338808d09860af4041455186d625fc0e4854d054223a43e445358ede1b9c35d86cc81771c6c3a986be811b0da401d801706d625fc0e481c70a9a253c29484010af60f841f883f30aa20f3c04688ed044e154c05d824b03da024429a87650dee25b43e945358a6a15a43b987230ef21bf436887350d82075c486887d0bad14d632886550baa186c0eb86fb108e1bca294c36b07aa0fc42a888c486d3005c1b5897f0392153426284fb077a006c1b484ff12ae10bc09285010f9203be12080ee8a0311bc2ad82bf12ed13fe1f985b10f9204dc23843698a5e0da227dc4c50a7113561b5839310760f7a002c1c10ffe02941088757085609cc0024477877a0dac3ff80a5129a10ac177839488eb099c229c0d90f310fbe10a83c484b3153412c43cd8e261cf43a087470b461b0a1d2c52b0ece1da43b686c909421dd218ec49f105104d634a804f1319020e041846f08ee0c740c5813508b60f2c00c42d786b2069c280429585ae11ea12cc43304f215c212bc4a1106d07f62c681fd023a111427d82950526)))) (q (q (q (ReplayFast.packedGroup 6 0x47a055c003137201ac055854d137200ac07080c511a20fc44bb88fc818b000c2a6802b00d625fc099877b02f610ec14f82e9018a16442d883dc818b000c03583cf05420acc19980c482f715340bd4133826605ee1f68831043e0f720abc00b045603440d184b905da19ca099c43b053e01da084c44b0a7103ae224853881c300ac2a6800300ba124c1a28349091612ec07580e112fe21dc4a940eb80ba016c2a6851b0ec60f4c0ad894481c3000c0158349068a1f143b540bd90461cda024c44d0a7100ae05e80890a9a000c0248133137203840e3897f00561e641e88066805700ac0708003038e0484024805d00b6092c143815b029a12ec25884b9031215ec1e683110a5603aa033c1c70a9a0a02024c0490c5a055a024c06700060124258876a809300ac070801300ce000c068804906d614e4073812d091a0bb417f8127101e1daa070c00301c20dc41b9877a81c300ac2a6886081a301dc3ec82c90919019e001806708b20422033c02b0a9a000c03580670026071c09080e701c212e4176830101a60342070c02b0006039c24687d901a60382073c1a309ed0386001802b00ce071c2a680d1845225dc1f883d680cf01ac03380ab86e21dea033c54d00cd01ae1b981c912fd019e42f897e805715340018067096e18b4055836b00560bac4c7806a8157019c041862d000612dc2a680e10156016c02e84e5029a200c24582e7067e015c0e3814f115e08ac06880e70a1e0a6c29d40e7896e039c2ce84d30ed5038622f846108b20c3a055c003096e153403581c709521dc4005406b810618b400184b70a9a00b41b889c700d60f7c27380d1091a0ffc0cc8335065a142a016c02d005e123a033c54d0006019c229862d02ae0384055876a82f30b8c189415985ce0aca055c351096202ac23783310b15055e001815188b201e2070c0e100cd00ae22f8461005504ce22f84610f9a015a097c1f50035019e033889881d71d34075412d891e122c0d084f6824b153424681590ee225ca08fc54d0ee20c02084c62d00f3118422f891880ef123c279848a80cf1534001845900ce0dac4a680a10a3a072414f807880cf000c2588459023e18b429d806700ba053403b82e311820424019815b043101de00184b10bfa15341e281510e2e19e4124893480cf000c258853b0c5a153403388c1024a086431684b108b201dc490805909ed049608f80030a9a18b403384b108b204941a880ab08e211bc09982bd0ef504962a683d701a6259409283d480cf000c25885fd08b20f1438b8679025a004c1b887850a3a0afc033412d88b20bb409683ae823f000c25884590a9a047c02d805d029a04bc171854f068605e40ab831307b20b040848977115d05e622c84ff029e1dda097c05d08b204bc0a881578a9a0fc44bb81bd10ee24d20a8c54d07b20f541b8881d0a6d05362468347091d04be22c854d0bc213fc3bb411f8006047c2588459025e16c405d81bd057a1a9c4bf412f8a9a0f5c06887c908de156c1608976823f000c258811f025e000c25884590a9a0fc42d881bd10ee25fc05d806785862644033412f88b215341ec83d701a21f24238846f0a022644096c81d091d047e00184b108b2178427f83d905ba0bb4016848e81bf14ac183407b87be0354110811f0a3900de13c82770d3214bc0b74003800600dc20e80bd00f500de001853301be00da080c54d0201049602c805d0efe04cc09740df9132000c06f89b8823f116c22e805682130b1415e8056820307243f840df87da037a077c937060d039e0dc8187044502b6009878480ef15343168077015a055a01bc0e7006d03863cc89b881bf153414c8558817b005c4dc40778142070443b845b00ee12f205dc473031a11ba059c2170c69005e1f68831031e1e641208977065e11542288761078201a2001c01706d6000c216854901660eec1428751072502ce00b8003085a02cc13481b10a7102ce00b8003085a01ec05d80b30ed502ee2a4842d10fe15c412c8275059201e2059c017000610b403d80b306d6152418280bb0cde0d1c03c40bb8a9210b41b5819f04ee15c2059c36b0a92028421688770c5a05ec22d802e80072264080800281570cd4270402b805e00ac1cc40a99282042a053c2131149029622989b8814311744ac408f865a02362888507033a06e2044c9b90107063c49283f30fdd000e001889880f30dac1c883de807700ec39283b10d5500ee1d683b50d59000e0f28002806b0c6c18c832b0375000e01d8035000601e42bd8003006a00ec07040798a2a1de201dc035000601ec200857b002e0dac01d83bb099a01e43ed84c70cca194432b85bd0baa18942d0808f01061a7c04481ed0a7d020e0018035002e00ec03c84c700f610bc215840106ca07b404140898112250c30e82cb072a024404681d70d12190a041c08f0af6199432b85a10caa186c32887db010602260cd87130d5a1b6c46a87028107020c1d884dc810717543d3852f0cf61b5436b86a30d321b4c041811b023a064c13082310e0d020e36a85f70d4501e62668051842e037a01dc03b006a000c03d8401011e1f6c2bd84c70ac2195c2d080510e261ab437a86db0e06047440f40518ac2194c43e894309c6214201dc00300f600d4200857b002e0dac1de821701be18d424a81890ac201e4328871f0c4a029c16583950122) (ReplayFast.packedGroup 6 0x199c34d86830e4a15d424f86170c32187c2ea887d0b42018418e83550b5e026411d81a6810f03a400b80450a8e0f8420080870d061b6c34d86670e261cec39c8405080e102420187470e6e15c40b7816b11f201043f2824b0e4a1ab43a089790e7e127c0bd86190c3e21f42d0800b047616ba043c40101d2005c022854707c205d443f804d0ae2068c13c80a9066e13b41b38087058e14bc101408782d603bc47c80870c0218540c3c52f024905ee2c6817a824b1b9c35186e1076e1b5c0bd86d8810f1d24297867b0cbe1a5c37286e70d461b8436f83b70dae1b6424f8359081207d409286170c3216f4312887d08f6002c08b808705ea0dea0bac175061905ee1ac812482eb005c0ae8407058d03be0b5839b11ee03ba0b5c4cd0f8103a600b844f01d2057629786de81d3113c1638017008a113c4598335047a06cc13380e9080e0c32074c44f02ba005c1f0804511660cd411e81b30496099c131821307f603a415181b702d619442b5830c82d70ec4304852f0e9220e437686e7111a1b742bf85670776195436c861b1021057622784dd089e005c02287c711660cd411e81b30496099c10983fb01d20a8c0db89430a8216cc34a867702ba19440ba817b0c161e2c0b5856b10f61de20b5c73502d61cba0bdc37f051616140b5873482eb1d543a7816b8afe15a20aec6090a5e056636c839f0db9034e0ba80d282af0f043d24155882215aa093c12702b903fe21b8435015100360a985431302109400686ff0f66022e07f808a82a7151c07587c907ee09042ac4151882221a20a7c411103504ce238846f02da0cc445e40498a0a012208dc7b30ade0d242b840cf82360f8c28b840d0792110c19d80cf055204742e286b50bea240416d4125823a0ed42234123884a003205dc4b5017503ee3e48241044502ee22c848e8137032c088824f0826026c05d80fa8243057c2088864823f082c13581e880d311643e28967091d016e473805b0cea114422b80e900d1043623d847d05a60b3c012849d019a0ca42ca410b835a0d6408e84470c3221f418e41098d5e1d2c4258714807b1fec12a803d0ca1001e04e83a9000d0416289805d037e157429d818502e60a6c0dc410382aa1ea2080c3e7039503be01d872907661ac2075c5470aae155411f83f481cf12ec29d40e184de034206fc2df057a0c5a06ac439001210ea069c16b091d01ee22c84b308dd0176044846f00ba067403d8506811311bc437851100f70c2c3ac404d84ea15c2006c123117100264dc81ff000600242a48571001a041444c84b108b2231424083d7009a1ff2006c08903fe000c00485490fc6003403d80ee811307fc001800910fe15243f18571035e121404481050a720f7c1b882ed05fe226402b85b107ad031639b87030dea1c844888422817716dc4dd40ab88b212bc24540a5856a0dea044c36b0d9d020e39d87130db62354356405f8fc6017c2b840798e8220141b3805f84fa042a017c461029e0532006c1ff0012000c2a484ef0ad9002e1aa82d6801310c4219805f02160034004800b005e01e400180df00f712c422c807680f3017c219843102161484348405f83fe2264001843308621524258845901a225ea02cc0e30e81015e25984590175006622f8018808f09ec4bd400d886210cc006402d85aa0e140a281f90b5100ae1d787850272011c1614017802a096400a8017000600ac25884310a9a015a015c015002e10c4001802d0056002413b8100805b11840e3800b135e13bc092402b802a005c2188003005611640168077001a06bc155848d02a61e1202bc0ef04ee25ea015c015002e10c400180ef09de09dc4154017802a1534001805f0c5a00ac258801700b2002a00bc003096218b42a6801500be005c22f84830c22015c43f85270be1005e00b862d0006153400a805f01de00542a6800309da1d8c02b815910fe239202fc277020500ae001802b08c200542a6800b09da05342b98803024e017c29b807a80bf00ac0058003002a0166276887f0ed5015639d857d0e8100ae00a854d000600ac22f84590c22015402b80de805700b400c80d10206003200cc4ed05ce122a00bc0150a9a000c210870d0fc605bc00b84b10a56017a00bc0150e1a153400184210fc609dc00b85f1135e0034004802d08b2149402f40158a9a000c015805908be118400a80d3021a014a00ac0150006016422c80830ed5005600a800300b205444dc823d07950056001805908b2005403c80d50a321534114800300b2116403c876b047e006449c403d8baa018200cc5b1049100560158003003212ec24a805908020054001805908b21dac1f68938802b118422f803d002a177c30681ad0b021eaa00cc02b003202241a2843b071214e2044c00300b2118422f851900561534044805d0692015c24880d504560a1c0ee853a8033000c02c846108be00ac20e841f00320bb4044c0890fb2039c2484089814a02244b940a590b2022608080548033000c0158059021203ac230845f077e006449c802e80330c6c49c801880b3022402c405384ba014a033c3ef0a7501660158067021a029402c406780b200ac00189b908a61e641318265079e271442c8067068a2424035405981120162035c3450692122a02cc02b0a9a000c07089b900d602ac00981c7132a04841e9815700b2043427b812511de)) (q (ReplayFast.packedGroup 6 0xb43a084a104ae18c431c86250b4201e429c889913721b6c261854302a61c9c38186a91171010601e86c3005a1d04389873f0e8e1604020863104ad010601687410e261d1c2c0803d0d8606b439f84a100061ce42e48625137201bc0208079877e0ee4393406f805a1d043898581007a1b0c0d6873f094214e434288990db6130c356872502d207342f387410e26160436180550742018e0a9870280831cec20387aa805b00b44878898805b000c39c802d07721cec03189b900821d1c203806f0f16194c051406f805a0ee439d80030e72018c4dc80410e8e101c01e86c3013e1c941de86ad00621cfc251839b0cce1a6c23d847d05a60b3c05186510caa195c2de861b0b4201e4389883f040a047405b80b9088601bc1f08025124a1b6c20c870281471d1c2b0883f00f3232c44c4063807a1b0c39f809f0e4a128c37a8849007a1b0c01683bd0d5a1bd40fc873f02c2027c392803107721cec251839b09f21a0c314862b0b3e17342ed82fb02ce05943c381d9032a060c12580f900c609343e787030e8e227c2a580ff0ae100b604f8725007a1b0c00187390e7e1cdc16a80790dea00b41c286ad0c520f04056407980061ce41cd8737007a1b0c39f809f0e4a128c16a81510e8e26e403c88950e7501e627c854311f60a5c054842900f1027e1cd84f9007a000c39c873f077e0f0c1dd84c90e7600e439b840300b61ec444c89b909a2027c3a38543105a0a5c03c882f098203b422d83fb0cd60d7448a409f8e761ab4389811d13722264268855f0b06028c32e834d0e0602342a3892680b71ab407386c2807b00f444c40598e4a1cfc3a080030e72027c39b83b90e760164440403d800a03ac053803d137203ac2a0824509a21bd426280030e721c4c08383bf06c202fc288817700b5041e35687370e762634201898509561d1c3818019105903ae01e8541007a041c075816b1319042619081a6820f131448940eb807a18f44dc803d0fae25e439d86f50e26000c39c86ad01d205ac39b40e98806261442e84ab0e8e0f843818543125500f64dc84c50e7e1c5c0748737007a1edc39d803b0fae1c4c392873f0e82127c35680030e721cec02c8979023a03ac3a385430d5a1c4c39d811d12f21d0437a86db03e2199c34d8683020e05ec22283e107ce0f9420484050ab2069c116839c820f25e445b874081d7101c051403d8e7e1c9438b89b90dea1b6c35681f101d21cdc26280030e72199c34d86830f6e029c020890b0e7620fc38987470736101c08e812f04aa00f405181490bd602641a78353047208ec2d540e98d5a1c944dc86f506fa0b541d587910c161e2c43d874109a2029c48580c501d60f12073c1610dea07e405ec6f50d5a1cdc05e8841000d035e36d871304a221d432b85a10742020c31e86c280a312ec02840cf885202a2056c5ad05161cea04fc7ed108619a2043c24b03da11fa033c14d091e1a1c4c880ac801f004c007881d090e11c2030c4b100ce17f202bc4b3101e015c22c87d711c21474455886d027101161b7836d1209008609e883c8033027c163809f002e0f8402280e9010e006403084cb03ce058c0678931041a13ac00b81f5131a13e41f0852f0d461b7c04e8007023a183c30485390b6a185c1e280b708820bcc01085a70bfe0c9c190835a819f1a4c00c409f802e0f8402280e9010e006403084cb03ce058c36d87130dea1a4c39b81ef0e761a6c341898d0d5a1c8441c811d0c1e182429c85b50bb6185c1e280b7013e065c22082f30042169419c804a80c3132c0f388f9008214e41cd80610e261cec39c86f50d5a20fc3a388631291018626585390736010447c81e7058e083449880610a5e035a030c4c70ff6195430d8443023a137200cc0610032033c1078930819f228c44c401980c2021c07483e10032033c2a088f9058e14bc37286e7076e1b6436286dc819f006403080e907c2033c0b582c701bf14bc37286e7076e1b640928359093e22da067c061010e03a41f0898d058e1374275802f89b2042200cc1d100c2021c0748017008a151c1f084790976039c29c8217073605bc1e280cf003220ac2b884ed01aa041c01781c700a721b44ca402f808a151c029822b08be0b7c28d848f040e05c41fd89770376037c3ce8556803309e413b80a909da00bc1d387e3068a0d0400c88c702e20d8c18b41098a5e217436b40cf802e086c2bd84c702ba0b1c40487fb0ca2193c32a86090b86186c1e481091192033c1bf416f802e0114073821700c2021c074854707c205ac01b857b098e05bc12a820c82df159432a861b030d00de3f2803701df1f940774061810e03a400b80450a8e0f84389873b0e721d044bc817500c212ec0738539041e085c37a83c50aea184c3da89490e8e1f940b780ef8ae225ec21b80a880c31cfc0748979010e0f8403080ef0de9018600b8045010e03a438989790e7e0184125874102ea1c9424f873b0cce1a6c36d86830a8e0f8412a82530e8e15c441583490276035447c891f0d5a00ec2ba83fb0c2e186419285bd0c4a21f423e847b063a074c1698085034d05d639d83e10a821c3c0b586ad131a1bd442e873680c31d0439c83e101de1bd4190806081df1d0439d870f041e1c9402c853d0736127c47940618db6018435687171131018639d83e1015e01840b58737131a2172030c0af0e76) (ReplayFast.packedGroup 6 0x5c29c839b00121ce401187130e2e001435680e90de900b639b8743002e002c3a3853b03da1b6c29c839b1132002439c80230e26199c34d86830e0608bc01686c30e2e001435686f5018a108c0a5809b013a12ac19e85d90baa17042f28085051e0c7c0d3402d80461c4c36d822f0e6e002c3a387431372005c29c839b0a86000444c845900121ce427c86670d06058c0d6817f005a19e402386ad00be026c200806b015210a439d8055023a178c2f485c30c36234c222817d00c900b638986db045e1d0c000853b1132116437a821902960fac447813d00cd005e3a1802d0001002e011871300021d0c2c0803b0ca621f400584b109761cf425386c2801722643a189b90002002c3db873b0076195430d80230e26160422c801700a21ab401f87250f52040c09e812f0de900fe08e858105e60ed41ac817b0bc211141f080450802101c3238738802f1d0c4dc800100161edc39d803b0cae1684329887d0ca2175401187130b021b0c00b86f504aa07cc4b587d3012204f43d18725003712b4486401780fe1b0c3db873b0e261604356857d12fa08b412582510e06151c157400b937200ec32b85a10ca2175401187130e86226436d800b0a72054c1e0870308460e8400286c28017000444c84590db61cdc4dc803b0cae168432886090baa008c38985810e86157c27c873b0816002c06b8703002e00fc36181ad03f6006c16582df06fe0e1c353839b026a2634048897f0dea21b41ba82550f0a01d41498303021d006e36d80230e2600ec32885d50c122264005803f0d8607ec3a185810002035c38180171372151c39d84590cae16842af84f90f8a04b4247834302f204f415e82c100361a9c4bb86f512fe013c1ba86ad00fa23ac4be403f8e6e1cec205874300021504356898d09e20dfc37a82cb0539002e39b873b0816000444c84590db600ec32a861b0ca621f432886090baa008c38985810cce1a6c34187250d2a038c16880dd06fe11141658115091e002c09e84ad0d860a744aa86f48077008c38985810e86000443a85610e06005c39c8411080e1cdc39d87b7005b12c444c40238e8600040118747005a1cdc44c84b100760ff439d87b1137223840a987390336055201dc74300022264258803b007b085429d403b8ca218243a18001113212c4016873700461d1c4dc88e10bfa1ec439c839b0dea1c840af402d913226e401187470e86000425887b70e7615fc47087c711561ce4361872501c6101c256885680471d0c000889908b212c44dc8543004603bc3f280e0804700043a18023004f01844dc85430dfd008e00487390e8600043e384b90cfe223c01287b10a761cec0f68899137202f422c8543027a123c17f880f0f0a04a402b40018e86000c39f8739007a00b401380410e7600040118747004a0eec1e1805b0f6209ac261806f0ed5009636385388047010439d873f007a1b0c01687410942000c39c857f080e220c0b0820b00460d9444c40238e7e00b401e86c30e82010439d857f0942000c39c84070ac2194c43e81a91106058439b857f080e158432886250f420a5418f86550c361824333869b0d061ebc422839b0d5a0484080841b012e051a000c7430e7e000c39c803d005a1d0401380410e76038c00087250d861284333869b0d0614ec29e84cf07361194011847b08fa245c0a0872705a60b3c09e81610b661ab436d8031040200942f7803b007e024408f87470afe016201fc201016e02d4089846a807716fc2fd831f05750096025858f0226024c04080c9016e165c2dd40238e8600b401e873f00061ce43a0802700821cec07180010a76133c232853d07361c9436184a10cce1a6c34186230c5218ac31285b70b82167c2d685cd0bb618c418f828b0f361cdc2d986ad00620bf43fb82fb05760a942f785f30b8e16e429882010076018c01180b5016e02040e78113004a0592011c1d10cce1a6c04880230f961c0c10e8237046a00fa031c46701ea166201dc6c30e7e1a6c34186f50a3e1e1c04c84670095000639286c30942199c34181ed042a082c356803b0a5a1b6c37a816100621fdc38582cf0c5218ac2cf85cd0bb60c7c0b281d9057604c404a800080831cfc01e86c3005a1d0425080030e7201043a389b91132054c449872500c614f43d781ed0dea066c385878d03a9018e39f839b00f20ee431487370b5a06aa020c9b90a861bfc44c40278e8600b43a0803d0d861cfc38980270dea1c2c31586250bb618c426b8703008222640a989b880831c4c39f897900e1009e4dc8743005a1c4c020806312f21cec39f803d0d861d042508543004e22c4356803900e218c431b86390c4a186c2d0847b0afa25f4165822d049615644b7857111320f842ba84350776130c01a407184ae1d02013c54300c600b4051870300de092c00187390e761cdc201873f007a1b0c01687410942199c34d88990db604d4117817f0d1a21a42f285e30c1218942db83810282087407b8071004d01be2a1806f0ae1028e13a804d00df15bc09d834901a9018e0168741051201bc2c38745013e22640318737007a1b0c35682050e7e00b43a084a100061ce4333869b11321b6c449872500621c9c16a892f0756026c20786290c56167c2d685cd05f20e0c41e8097054e009204fc54311720ee4212827d0a7a21fc0ef82c9072d01be39f803d0d86))) (q (q (ReplayFast.packedGroup 6 0x944466402b8dba080c20580090dd90066000852f00221ae436e80230d460e8c32f86971372003c27c80190012150c36f86ff0dae081401584010826103c43f8571005e125425884c30dca039440582d50c5218ac018802c805f068c000852f0d721a8c36b82050dba0e8c32f8697001e13e429d853904320efc284827d101613b440080310dca039416a86290c5600b62cf85ad0b9a0be41c1883d056e0ae2015c0010a5e26e400c85430dfe1b5c00881530daa1b7401186a30746003c27c84ab0da6008429d8539077e2474372845900ce056c0ed802b127e1e12010c0010a5e1b7401186a30746003c27c802c803326e40a980010a5e1b74376802f000214bc36e80230d460e8c00886b91372054c36a86ed00321b4c00784f9004200b625884c30bf10086000852f0dda26e40a986d500221ae401186a3001e13e43d8853b0a721b5c0f683bf0b02004c128880b01821944256803108b2019c2e48020803302740fc883910821a22008c0010a5e1b7401186a3074626e400286d3005a054c36a80110dda097c00c802f8802104407e86de8023000429789b9005a054c36a80050da6131436e80230d460e8c00784f90a8614e445187d7077e07b436b811b101612ac1268401050621fc2b882cb0fea02ec019845902da0ebc2398011055a2222016c0010a5e1b7401186a3000a1b4c04e83a3001e13e437080270dda002436f82030fae0f8c017402783c20ff2011c0010a5e008c38b86b8804702bc000852f0dba003c01186d30c9a0a2402786e10d2a202c01386ed0afe102c43986e5096214ea013c0010a5e008c369804f05121a54370800f09f200241018679096217e2011c163000214bc4dc800f03a2230440584ad00461bb40048543005a1b9422c84b100ce009c020812b00a500b629780090dbe150c36e82d5070a18a42d68159051610043708571010e1e7a011c00f000214bc36e88c1101612b401186e50006053c36f4023800214bc36e88c102c6003c22c84b100ce04f42fe83c10dc2102c2cd803d0dad007e1dd84c3109e0b943f08343006900663d688388027160443a400f800214bc373889913720004290852f09a21ba425f800f1182012428984710a7214ec34983c10112017410a8046801f0004290852f0dd209fc25f84d10d46004c122800f03ce1b4c00c82c11126000429786a30dba0e8c29086e90dc2007c10185430f720c3443886d6803312fc26888a908de04dc2898539014e15542ab83bf003203b4123400f89a20004290852f0dd21a8c00984bf1126003c454846f0a261174409400f80260b04000852f0a421ba412286dd074609fc25f84d10dc2080c00f8513001e11c200fc5550d42155a007c4bf09a214e418585110a7607b435c800f0dca091436e8469030a130404685430a8e1ec437686d50da6097c41c88410f0d003e25f8459103201ec3d2867f06160bfc0448507091e034c0c2800f0271004e000852f0a421ba413f86df097e134440580490a260114238846f0a76008c0258331003e04cc009802d0272010c1fd404b8092008c25f853b0a721344289846f08e2151c2ae8659020a0b0c01682ab02da02ea011c4bf0a7614e4268851308de1ec401187b900c2022431d829b003e1572024c4bf09a215542ab80490f76090c198832d115211bc491845d0271012626885570aaa12fc0248929047e25dc00c808e809313442aa80ed097e196412387fd0316116c00f88a8808b14bc37283b30a421ba425f84d10a26150c2a384710a7214ec37686d5008a1b5c02486b903ce05cc36980890f6e23d436e40498a4214bc37484bf0a72134423881630946053c36e87b701120174023c1850371011629d81ed0f62029c36986b904be05143c384a30f1d005e1028031022e245c00b803b82fa043200bc111019602e41bb83c8800307dc000400b89da122418f807702fe05f419080f10b5500064dc87430002002c3a084b70f4a209400b80a70f62226422c84d108de11c4011808900ba06d414d812702721574247801306620bfc161402388b212dc26884710f62029c1af87b70cfe139c0938066802f1d0c000800b0e82005c3d2839b104a12dc01187b702ae226422c84d108e200b40f3816d018a0b2c05d402d88b212dc268847108de055c33f87b7104a0864033815b005604e4155818b030a02ac2ae80490a21008e000800b0e821d0c41287a5096e226422c84d101120174238818502e606e200bc7a5096e24a449285470032226422c84d1011222cc2ab805d0a05002e00084f900461c4c0058747002e161c4bc87450a8600ec0168153113100ee023805f084e033a016c4f90046005c4bc87430e0600ec1e0839b0002002c3a387130b0e1d1401687370cfe1c9400487390cce1a6c34180c50846052c16685d30b6e0c7c36d89bb030200fe0be868080771d0c00085fd113100b62a1867f13020ee42128123006e1f9404f808a802f002c3a380090e72008c38987430002005c4dc86db0a8614e41cd802d0f6e22ac01b80ef077a1cec39280e30e06092c3568083023a178c2f485b70c3626ec22283c702f500b600587471372150c3a180011132116400b8009004600b40a9803b007e0104026806b0a1a0352020c4590f0a14ec10c888f00d200ac1738990807f21b4050403b9372226400587470e8600b40a9873b0e6e) (ReplayFast.packedGroup 5 0x2384009c6d500261b5a001c00f0afe0004297800310ce1b7a00bc6570c56001c4dc800f000214bc0a987b707721b5424a84b1098a14f437287330026082c36b400b800214bc37680071372003c2ed800b0b0215fc36b86e10fae054c3db83b90d721b54258853d0f5e1b940f6868f0da5002e2d08011000214bc37680071372003c0058401002e1b8420386df000615141b5802d08b212c435c84ff07a9005e2008007000214bc32f86970cf626e400781530f6e0ee42fe86d5092a130c262801d0dca202c35c86df082e105400b80130f021b5c3d786d2802f00043288625028211ec48b817d063e0b2c167849d072e02440394011800e000429783b107661b8440584c30f6d002e2d080010a5e1bb400389b9001e13e400586df002a000c470845909621b5c2bb87b70caa1b8430d802d023a1ae4222835910160d9400f81710f51002e2da80010a5e1bb4003865f0d2e19ec4dc800b06ee0f8c1f486e102a61edc1dc86d5092a12c426184c50a7a1b9440586b903da158401886510c9e02e405a88830c4a170c07981430075002e2ed80af000214bc37680071372003c00587d70d7200e42b0864f0caa170c30d83c90642030c00886d50f32054c06c80290dc2092c369843f102207e43c3834d1016213c3724011863e0004297865f0d2e19ec0be80cb018e2272005c5b5000214bc37680070cbe1a5c33d89b90dae002c0a987b70daa15dc24a84b109861314328864f0dca202c35c86250b86005a005c0010a5e1b5c37686e1023a1f7a003c0010a5e0064370802b0dba008c35183a3001e13e4010802700121b7c29d83e30016187c30780070c7e1b5c1db884a8017009c000852f00321b840158021137214ec0f680090dbe0f8c00886b90dba008c35183a30cbe1a5c33d800f09f2176c00583b7041611d436986d5013a20e40ec8607027e170c1e48323063e00fa005c5a10bb6009c000852f00321b840158021137214ec0f680090dbe0f8c00886b90dba008c35183a30cbe1a5c33d800b0c0e18242e186170792110c1918321023a1b5c23a863f0daa02743c481d904b6033409f85928017000429780190dc2009c00486df005600844dc85390a76150c00886b90dba008c35183a30cbe1a5c33d800f09f2001c1c0837f0da6024416587b10dae06b44be8645049608b4037856f0f2e15642ab8459091e23c43c2833107f603ec06d800b0da9009e000852f00321b8401580210046004401c86b90dba1a8c1d189b9001e1bb42bf83fd004e194432a86570c06182430d85a106fe0b2c01686df07c6145c4088443069a202c05880a5062d00b6376857f002a238436a86d7035a)) (q (ReplayFast.packedGroup 4 0x1ebc105826b086e10d41c581e909e615ba00bc0070776009200ac0ef0fca09b2009c031001e12b41ac81f9000214bc32f86970cf61b9438587f70c5218ac16985c10b3e176c18f817d05fa1e1c1bc825b017204642ca400d8f6e0ee404f84c300190016000852f0dae002c351800300121b7c4dc8543000e197c34b867b001e13e421e83e30b1a04740028459096203bc01b87e5115614ec12580d10daa04940f680f10c3e168418f8293052208cc0844005800214bc36b800f0b1a000c00486df07c6002c3518011000e1b9400980050d72042c4ae880a80270004297800f0006002436f83e3087a002c00384f912160eec06f400b9372000c003800f09f2000429783bd0b6623044588717001a17f436b880b0d721b841db86e500da006c31087328007001c4dc80010a5e00542ed800b0d460ef405986b90b661b5c00186e102a60a242fe86d50da6135c3724003801e000429786ed0afe000c329887d000e005400586a3077a02cc35c85db0036202c02786050da607b412a896b0fa61e1c048813d0f461b92001c007000214bc00a800b0d460ef4376800f00261b842bf80030ac61f0c10a864d04aa1b5a009c0010a5e005400586a30dda001c4dc800f02a616cc0094015801e000429786ed002e1b842bf86571372158420386df002a) (ReplayFast.packedGroup 1 0x7fc44c800f09f2000429789b9000e000c00485430dbe002c3518011001a1b8400287d708ea1ae436a8015002e202c00986d3128e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095330 : (runProg 6 (evenMask 217) (s1095330,get4 s1095330 0) p1095330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h90 h106 h123 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1095330 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1389,Z2382,Z3708⟩,⟨Z424,Z1582,(R (R Z2619 u55 55) u59 59),Z3956⟩,⟨(R u71 Z721 71),Z1828,(R Z2884 u55 55),Z4078⟩,⟨(R u53 (R u21 Z1022 21) 53),(R (R Z2193 u41 41) u59 59),Z3273,(R u53 (R u21 Z1022 21) 53)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1466,Z2411,Z3784⟩,⟨Z500,(R Z1637 u128 128),Z2654,Z4015⟩,⟨Z787,(R u53 (R u37 Z1866 37) 53),(R u58 (R u57 Z2949 57) 58),Z4100⟩,⟨(R u71 Z1155 71),Z2226,Z3339,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z275 70),Z1517,Z2457,Z3861⟩,⟨Z579,Z1731,Z2685,Z4036⟩,⟨Z902,(R u71 Z1993 71),(R (R Z3104 u122 122) u128 128),(R Z4119 u106 106)⟩,⟨(R u121 Z1255 121),Z2268,Z3437,(R u121 Z1255 121)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1553,(R u121 Z2529 121),(R Z3908 u90 90)⟩,⟨(R u70 Z667 70),Z1777,(R Z2803 u117 117),(R Z4055 u90 90)⟩,⟨Z948,Z2054,(R (R (R Z3232 u55 55) u59 59) u61 61),Z4144⟩,⟨Z1360,Z2329,Z3614,Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1394,Z2386,Z3719⟩,⟨Z437,Z1586,Z2639,Z3964⟩,⟨(R u71 Z729 71),Z1835,(R Z2907 u128 128),Z4083⟩,⟨(R u70 Z1099 70),Z2201,Z3280,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1479 u85 85),Z2418,Z3791⟩,⟨Z519,(R u37 (R u1 Z1653 1) 37),Z2663,Z4019⟩,⟨(R u65 Z826 65),(R u37 (R u6 Z1914 6) 37),(R u58 (R u57 Z2953 57) 58),Z4105⟩,⟨Z1176,Z2230,Z3372,Z1176⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1533 u90 90),Z2462,Z3875⟩,⟨Z593,(R Z1745 u106 106),Z2690,Z4041⟩,⟨Z916,(R u71 Z2004 71),(R u121 Z3143 121),Z4123⟩,⟨(R u121 Z1261 121),(R (R Z2299 u41 41) u61 61),Z3510,(R u121 Z1261 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1565,Z2577,(R Z3918 u106 106)⟩,⟨(R u70 Z674 70),Z1786,Z2840,(R Z4060 u90 90)⟩,⟨Z977,Z2063,(R (R Z3236 u55 55) u59 59),Z4149⟩,⟨(R Z1373 u123 123),Z2336,Z3618,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1411,Z2394,Z3735⟩,⟨Z474,Z1610,(R Z2645 u123 123),Z3974⟩,⟨Z745,Z1841,(R Z2911 u128 128),Z4090⟩,⟨(R Z1105 u85 85),(R Z2217 u123 123),Z3318,(R Z1105 u85 85)⟩⟩,⟨⟨Z161,Z1483,Z2422,Z3828⟩,⟨Z528,(R u65 Z1682 65),Z2675,Z4024⟩,⟨Z847,(R u70 Z1949 70),(R u58 Z2972 58),Z4110⟩,⟨Z1191,Z2236,Z3384,Z1191⟩⟩,⟨⟨(R u71 Z303 71),Z1538,(R Z2482 u128 128),Z3883⟩,⟨Z616,Z1751,Z2790,Z4047⟩,⟨Z929,Z2019,Z3194,Z4129⟩,⟨Z1322,Z2309,Z3572,Z1322⟩⟩,⟨⟨(R u1 Z379 1),Z1571,(R Z2589 u122 122),Z3932⟩,⟨Z686,Z1798,(R Z2853 u117 117),Z4064⟩,⟨Z985,(R u121 Z2107 121),(R (R Z3260 u123 123) u128 128),Z4156⟩,⟨Z1378,Z2363,Z3637,Z1378⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1422 u90 90),Z2399,Z3761⟩,⟨Z480,Z1615,Z2650,(R Z3984 u90 90)⟩,⟨Z752,Z1849,(R u121 Z2943 121),Z4095⟩,⟨(R u71 Z1142 71),(R Z2222 u123 123),Z3328,(R u71 Z1142 71)⟩⟩,⟨⟨Z188,Z1492,Z2430,Z3832⟩,⟨Z553,Z1707,Z2681,(R Z4032 u90 90)⟩,⟨(R Z892 u90 90),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4114 u106 106)⟩,⟨Z1210,Z2255,Z3422,Z1210⟩⟩,⟨⟨(R u71 Z311 71),Z1544,(R u121 Z2516 121),Z3898⟩,⟨(R Z628 u69 69),Z1763,Z2794,(R Z4051 u90 90)⟩,⟨Z937,Z2028,(R (R Z3207 u122 122) u128 128),Z4139⟩,⟨(R (R Z1346 u25 25) u59 59),Z2325,Z3578,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z408 65),Z1576,Z2594,Z3946⟩,⟨(R u7 Z703 7),Z1823,Z2859,Z4070⟩,⟨Z1001,(R u58 Z2137 58),Z3268,Z4164⟩,⟨Z1383,(R Z2376 u106 106),Z3654,Z1383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1390,Z2383,Z3710⟩,⟨Z428,Z1583,Z2621,(R Z3957 u106 106)⟩,⟨(R u71 Z723 71),Z1829,(R Z2885 u54 54),(R Z4079 u106 106)⟩,⟨(R u6 Z1069 6),(R (R Z2194 u41 41) u59 59),Z3274,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1476 u85 85),Z2412,Z3786⟩,⟨Z504,(R Z1639 u128 128),Z2657,(R Z4016 u90 90)⟩,⟨Z789,(R u53 (R u37 Z1869 37) 53),(R u58 (R u57 Z2950 57) 58),Z4101⟩,⟨(R u71 Z1156 71),Z2227,Z3341,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1522,Z2458,Z3862⟩,⟨Z580,(R Z1741 u106 106),Z2687,(R Z4037 u106 106)⟩,⟨Z905,(R u71 Z1994 71),(R u121 Z3132 121),(R Z4120 u106 106)⟩,⟨(R u121 Z1257 121),Z2269,Z3439,(R u121 Z1257 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1561,(R Z2537 u117 117),Z3914⟩,⟨(R u70 Z668 70),Z1778,Z2837,(R Z4056 u90 90)⟩,⟨Z951,Z2059,(R (R (R Z3233 u55 55) u59 59) u61 61),Z4145⟩,⟨(R Z1370 u123 123),Z2330,Z3615,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1408,Z2388,Z3721⟩,⟨(R (R Z471 u90 90) u106 106),Z1587,(R Z2641 u123 123),Z3965⟩,⟨(R u71 Z730 71),Z1836,Z2908,Z4084⟩,⟨(R u70 Z1100 70),Z2203,Z3281,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1480 u85 85),Z2419,Z3792⟩,⟨Z521,(R u65 Z1670 65),Z2665,Z4020⟩,⟨(R u65 Z832 65),(R u70 Z1944 70),(R u58 (R u57 Z2954 57) 58),Z4106⟩,⟨Z1178,Z2232,Z3373,Z1178⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1534,Z2466,Z3880⟩,⟨Z596,Z1746,Z2691,Z4042⟩,⟨Z925,(R Z2005 u101 101),(R u121 Z3144 121),Z4124⟩,⟨(R Z1263 u90 90),Z2303,Z3512,(R Z1263 u90 90)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1567,Z2579,Z3924⟩,⟨(R u70 Z676 70),Z1789,Z2841,(R Z4061 u90 90)⟩,⟨Z978,(R u121 Z2102 121),(R (R (R Z3237 u55 55) u59 59) u61 61),Z4151⟩,⟨(R Z1374 u123 123),Z2342,Z3619,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1419,Z2395,Z3758⟩,⟨Z475,Z1612,(R Z2646 u123 123),Z3976⟩,⟨Z746,Z1846,(R u121 Z2939 121),(R Z4091 u106 106)⟩,⟨Z1110,(R Z2219 u123 123),Z3319,Z1110⟩⟩,⟨⟨Z163,Z1484,Z2424,Z3829⟩,⟨Z550,(R Z1687 u101 101),Z2676,Z4025⟩,⟨Z875,(R u70 Z1950 70),Z3052,Z4111⟩,⟨Z1200,Z2238,Z3390,Z1200⟩⟩,⟨⟨(R u71 Z308 71),Z1540,(R Z2484 u128 128),Z3884⟩,⟨Z622,Z1752,Z2791,(R Z4048 u90 90)⟩,⟨Z931,Z2022,Z3204,Z4130⟩,⟨Z1339,Z2315,Z3574,Z1339⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1572,(R Z2591 u122 122),Z3936⟩,⟨(R u7 Z691 7),Z1799,(R Z2854 u117 117),Z4065⟩,⟨Z988,(R u121 Z2109 121),(R Z3263 u123 123),Z4157⟩,⟨Z1380,Z2365,Z3641,Z1380⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1428,Z2401,Z3762⟩,⟨Z481,Z1624,Z2651,(R Z3993 u106 106)⟩,⟨Z755,Z1850,(R u121 Z2944 121),Z4096⟩,⟨(R u71 Z1144 71),Z2223,Z3333,(R u71 Z1144 71)⟩⟩,⟨⟨Z189,Z1493,Z2433,Z3847⟩,⟨Z575,Z1718,Z2682,Z4033⟩,⟨(R Z895 u90 90),(R u7 Z1965 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4115 u106 106)⟩,⟨Z1212,Z2257,Z3432,Z1212⟩⟩,⟨⟨(R u71 Z312 71),Z1545,(R u121 Z2522 121),Z3904⟩,⟨Z633,Z1769,Z2796,(R (R Z4052 u90 90) u106 106)⟩,⟨Z939,Z2034,(R Z3209 u122 122),Z4140⟩,⟨Z1350,(R Z2326 u101 101),Z3579,Z1350⟩⟩,⟨⟨(R u65 Z411 65),Z1578,(R (R (R Z2615 u49 49) u55 55) u59 59),(R Z3947 u90 90)⟩,⟨Z709,Z1824,Z2878,Z4073⟩,⟨Z1002,(R Z2139 u41 41),Z3269,Z4165⟩,⟨Z1386,(R Z2377 u106 106),Z3656,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1392,Z2384,Z3716⟩,⟨Z433,Z1584,Z2626,(R Z3958 u106 106)⟩,⟨(R u71 Z726 71),Z1831,Z2891,Z4080⟩,⟨(R u70 Z1095 70),(R Z2195 u59 59),Z3278,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1477,Z2414,Z3787⟩,⟨Z510,(R u1 Z1644 1),Z2659,Z4017⟩,⟨Z790,Z1905,(R u58 (R u57 Z2951 57) 58),(R Z4102 u106 106)⟩,⟨(R Z1158 u85 85),Z2228,Z3351,(R Z1158 u85 85)⟩⟩,⟨⟨(R u70 Z278 70),Z1523,Z2460,Z3866⟩,⟨Z586,(R Z1743 u106 106),Z2688,Z4038⟩,⟨Z907,(R u71 Z2002 71),(R u121 Z3137 121),(R Z4121 u106 106)⟩,⟨(R u121 Z1258 121),(R Z2271 u106 106),Z3445,(R u121 Z1258 121)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1562,Z2541,Z3916⟩,⟨(R u70 Z670 70),Z1780,Z2838,(R Z4057 u90 90)⟩,⟨Z975,Z2060,(R (R Z3234 u59 59) u61 61),Z4146⟩,⟨(R Z1371 u123 123),Z2331,Z3616,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1409,Z2389,Z3722⟩,⟨(R (R Z472 u90 90) u106 106),Z1604,(R Z2642 u123 123),Z3966⟩,⟨(R u71 Z732 71),Z1837,(R Z2909 u128 128),Z4087⟩,⟨(R u70 Z1102 70),Z2205,Z3284,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1481,Z2420,Z3823⟩,⟨Z522,(R u65 Z1675 65),Z2666,(R Z4021 u106 106)⟩,⟨(R u65 Z834 65),(R u70 Z1946 70),(R u58 (R u57 Z2955 57) 58),Z4107⟩,⟨Z1181,Z2234,Z3380,Z1181⟩⟩,⟨⟨(R u71 Z301 71),Z1535,Z2472,Z3881⟩,⟨Z599,Z1748,Z2693,Z4044⟩,⟨Z926,Z2011,(R u121 Z3150 121),Z4125⟩,⟨(R u58 Z1287 58),Z2305,Z3515,(R u58 Z1287 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1569,Z2583,Z3925⟩,⟨(R u70 Z679 70),Z1794,Z2849,(R Z4062 u90 90)⟩,⟨Z979,(R u121 Z2104 121),(R (R Z3258 u123 123) u128 128),Z4152⟩,⟨Z1375,Z2358,Z3620,Z1375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1420,Z2396,Z3759⟩,⟨Z477,Z1613,Z2647,Z3978⟩,⟨Z749,Z1847,(R u121 Z2940 121),Z4092⟩,⟨(R u7 Z1118 7),(R Z2220 u123 123),Z3320,(R u7 Z1118 7)⟩⟩,⟨⟨Z164,Z1486,Z2425,Z3830⟩,⟨Z551,Z1693,Z2677,Z4028⟩,⟨Z878,(R u70 Z1951 70),(R Z3077 u59 59),Z4112⟩,⟨Z1204,Z2241,Z3401,Z1204⟩⟩,⟨⟨(R u71 Z309 71),Z1541,(R Z2485 u128 128),Z3885⟩,⟨Z625,Z1754,Z2792,(R Z4049 u90 90)⟩,⟨Z933,Z2023,(R (R Z3205 u122 122) u128 128),Z4131⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z2323 u101 101),Z3575,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z403 65),Z1573,(R Z2592 u122 122),Z3938⟩,⟨(R u7 Z694 7),Z1803,(R Z2855 u117 117),(R Z4066 u106 106)⟩,⟨Z990,(R Z2112 u106 106),Z3266,Z4162⟩,⟨Z1381,Z2369,Z3645,Z1381⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1451 u25 25) u61 61),Z2409,Z3763⟩,⟨Z484,(R Z1635 u128 128),Z2652,(R Z3994 u106 106)⟩,⟨Z758,Z1851,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4098⟩,⟨(R u71 Z1146 71),Z2224,Z3335,(R u71 Z1146 71)⟩⟩,⟨⟨Z190,Z1511,Z2435,Z3854⟩,⟨Z577,Z1722,Z2683,Z4034⟩,⟨Z898,(R u7 Z1976 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4116 u106 106)⟩,⟨Z1213,Z2259,Z3434,Z1213⟩⟩,⟨⟨(R u71 Z313 71),Z1546,(R u121 Z2523 121),Z3906⟩,⟨(R u6 Z648 6),Z1773,Z2797,(R Z4053 u90 90)⟩,⟨Z945,Z2049,(R (R Z3210 u122 122) u128 128),Z4141⟩,⟨Z1353,(R Z2327 u101 101),Z3591,Z1353⟩⟩,⟨⟨(R u65 Z412 65),Z1579,(R (R (R Z2616 u49 49) u55 55) u59 59),(R Z3948 u90 90)⟩,⟨(R u71 Z714 71),Z1825,(R (R Z2880 u54 54) u55 55),Z4076⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2170,Z3271,Z4166⟩,⟨Z1387,(R Z2378 u106 106),Z3658,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1393,Z2385,Z3718⟩,⟨Z434,Z1585,Z2627,Z3960⟩,⟨(R u71 Z727 71),Z1833,(R Z2906 u128 128),Z4082⟩,⟨(R u70 Z1097 70),(R (R Z2196 u41 41) u59 59),Z3279,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1478 u85 85),Z2416,Z3789⟩,⟨Z516,(R u37 (R u1 Z1647 1) 37),Z2660,Z4018⟩,⟨(R u65 Z821 65),(R u37 (R u6 Z1909 6) 37),(R u58 (R u57 Z2952 57) 58),Z4103⟩,⟨Z1172,Z2229,Z3353,Z1172⟩⟩,⟨⟨(R u70 Z279 70),(R Z1528 u90 90),Z2461,Z3868⟩,⟨Z590,(R Z1744 u106 106),Z2689,Z4040⟩,⟨Z911,(R u71 Z2003 71),(R u121 Z3138 121),(R Z4122 u106 106)⟩,⟨(R u121 Z1260 121),Z2280,Z3462,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1564,Z2570,(R Z3917 u106 106)⟩,⟨(R u70 Z673 70),Z1784,Z2839,(R Z4059 u90 90)⟩,⟨Z976,Z2061,(R (R Z3235 u55 55) u61 61),Z4147⟩,⟨(R Z1372 u123 123),Z2333,Z3617,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1410,Z2393,Z3724⟩,⟨(R (R Z473 u90 90) u106 106),Z1609,(R Z2644 u123 123),Z3972⟩,⟨Z739,Z1839,(R Z2910 u128 128),Z4089⟩,⟨(R u70 Z1103 70),Z2214,Z3317,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1482,Z2421,Z3826⟩,⟨Z527,(R u65 Z1676 65),Z2674,Z4022⟩,⟨(R Z840 u85 85),(R u70 Z1947 70),(R u58 (R u57 Z2956 57) 58),Z4109⟩,⟨Z1187,Z2235,Z3382,Z1187⟩⟩,⟨⟨(R u71 Z302 71),Z1537,Z2474,Z3882⟩,⟨(R Z601 u5 5),Z1749,Z2696,Z4045⟩,⟨Z928,Z2016,Z3192,Z4128⟩,⟨(R u58 Z1289 58),Z2306,Z3545,(R u58 Z1289 58)⟩⟩,⟨⟨(R u1 Z370 1),Z1570,(R Z2588 u122 122),Z3926⟩,⟨Z682,Z1795,Z2850,Z4063⟩,⟨Z980,(R u121 Z2106 121),(R (R Z3259 u123 123) u128 128),Z4154⟩,⟨Z1376,Z2359,Z3632,Z1376⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1421,Z2398,Z3760⟩,⟨Z478,Z1614,Z2648,(R Z3983 u90 90)⟩,⟨Z751,Z1848,(R u121 Z2942 121),Z4094⟩,⟨(R u7 Z1127 7),(R Z2221 u123 123),Z3327,(R u7 Z1127 7)⟩⟩,⟨⟨Z187,Z1487,Z2427,Z3831⟩,⟨Z552,Z1695,Z2678,Z4031⟩,⟨Z884,Z1958,Z3098,(R Z4113 u106 106)⟩,⟨Z1207,Z2242,Z3410,Z1207⟩⟩,⟨⟨(R u71 Z310 71),Z1543,(R Z2486 u128 128),Z3886⟩,⟨(R Z627 u69 69),Z1760,Z2793,(R Z4050 u90 90)⟩,⟨Z935,Z2025,(R (R Z3206 u122 122) u128 128),Z4132⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z2324 u101 101),Z3577,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z405 65),Z1575,(R Z2593 u122 122),Z3944⟩,⟨(R u7 Z697 7),Z1820,(R Z2856 u117 117),Z4069⟩,⟨Z994,(R u58 Z2136 58),Z3267,Z4163⟩,⟨Z1382,Z2371,Z3652,Z1382⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1460,Z2410,Z3764⟩,⟨Z493,(R Z1636 u128 128),Z2653,Z4002⟩,⟨Z786,(R u53 (R u37 Z1860 37) 53),(R u58 (R u57 Z2948 57) 58),Z4099⟩,⟨(R u71 Z1153 71),Z2225,Z3337,(R u71 Z1153 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1516,Z2456,Z3860⟩,⟨Z578,Z1725,Z2684,Z4035⟩,⟨Z900,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123),(R Z4117 u106 106)⟩,⟨Z1215,Z2266,Z3436,Z1215⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1547,(R u121 Z2528 121),(R Z3907 u90 90)⟩,⟨(R u70 Z661 70),Z1775,(R Z2802 u117 117),(R Z4054 u90 90)⟩,⟨Z947,Z2051,Z3211,Z4143⟩,⟨Z1354,(R Z2328 u101 101),Z3613,Z1354⟩⟩,⟨⟨Z417,Z1581,(R (R Z2618 u49 49) u59 59),Z3954⟩,⟨(R u71 Z720 71),Z1827,(R (R Z2881 u54 54) u55 55),Z4077⟩,⟨(R u53 (R u21 Z1019 21) 53),(R (R Z2191 u41 41) u59 59),Z3272,Z4167⟩,⟨Z1388,(R Z2381 u106 106),Z3691,Z1388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095330 ok1095330)
