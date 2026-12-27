import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2398691 : Store4 := (node (node (node (node (node (lf 286739) (lf 103916399665309) (lf 2072811) (lf 14630469704)) (node (lf 118209782210711) (lf 50032947060803) (lf 3293453) (lf 118209782210711)) (node (lf 1368103) (lf 8120967241) (lf 3375481) (lf 1368103)) (node (lf 93089501971846011145191444) (lf 1941701) (lf 17046683665) (lf 93089501971846011145191444))) (node (node (lf 73735) (lf 69823350956091) (lf 2089087) (lf 128657222615126)) (node (lf 1946378261) (lf 7449862223) (lf 3162407) (lf 1946378261)) (node (lf 129204361715875) (lf 1810525) (lf 3383707) (lf 129204361715875)) (node (lf 105015642742935) (lf 1941613) (lf 12080021544) (lf 105015642742935))) (node (node (lf 1695879) (lf 140200686117039) (lf 70927023808609) (lf 16912449648)) (node (lf 1302559) (lf 114912791199888) (lf 3424567) (lf 1302559)) (node (lf 15906349229) (lf 123709890928797) (lf 15033475168) (lf 15906349229)) (node (lf 66524816023605) (lf 13503521126143666798638) (lf 128654940913716) (lf 66524816023605))) (node (node (lf 10403111059) (lf 7121298999747529801888) (lf 141304291885248) (lf 10403111059)) (node (lf 123708011454621) (lf 14899929238) (lf 3318163) (lf 123708011454621)) (node (lf 8781505959783715651750) (lf 122610245099727) (lf 917511) (lf 8781505959783715651750)) (node (lf 855787295844155546) (lf 679987) (lf 117660227125306) (lf 855787295844155546)))) (node (node (node (lf 1597573) (lf 139101174472877) (lf 2089179) (lf 983112)) (node (lf 3825410069) (lf 1053955576194228418) (lf 3244303) (lf 3825410069)) (node (lf 12282290339) (lf 1794139) (lf 3473785) (lf 12282290339)) (node (lf 93091568025196665124454420) (lf 1958055) (lf 12482723864) (lf 93091568025196665124454420))) (node (node (lf 1630343) (lf 69823216705591) (lf 14093889002893308837950) (lf 139652339056726)) (node (lf 6241394717) (lf 13893198023) (lf 3424553) (lf 6241394717)) (node (lf 3020251173) (lf 68725718605909) (lf 3506559) (lf 3020251173)) (node (lf 104465886920854) (lf 68726792478765) (lf 14227767336) (lf 104465886920854))) (node (node (lf 927837191354318982) (lf 9371810785588751548574) (lf 70926889590897) (lf 139654889193596)) (node (lf 6375596059) (lf 6107586579) (lf 3522875) (lf 6375596059)) (node (lf 7449485359) (lf 1826911) (lf 1089656) (lf 7449485359)) (node (lf 66524816023593) (lf 17114718383) (lf 139650057355316) (lf 66524816023593))) (node (node (lf 46732801122323) (lf 13356277955) (lf 3195139) (lf 46732801122323)) (node (lf 2885984291) (lf 6510272597) (lf 3391851) (lf 2885984291)) (node (lf 62125695672361) (lf 9371954918370892693662) (lf 1187864) (lf 62125695672361)) (node (lf 68723839311931) (lf 8121131061) (lf 138550948364346) (lf 68723839311931)))) (node (node (node (lf 1335443) (lf 7084401006900703232156) (lf 1794235) (lf 119860995244116)) (node (lf 50031738740763) (lf 7315628109) (lf 3277077) (lf 50031738740763)) (node (lf 58827831877675) (lf 12765570287955625001034) (lf 3375485) (lf 58827831877675)) (node (lf 103366442524820) (lf 1925227) (lf 14362001432) (lf 103366442524820))) (node (node (lf 1679517) (lf 69823216672799) (lf 17114718399) (lf 15033368672)) (node (lf 10537361557) (lf 16040714439) (lf 3244331) (lf 10537361557)) (node (lf 7315234853) (lf 68725718556701) (lf 327685) (lf 7315234853)) (node (lf 66524279136309) (lf 16980484301) (lf 16912449576) (lf 66524279136309))) (node (node (lf 663569) (lf 96718788228421268288241712) (lf 70926889525313) (lf 663569)) (node (lf 10805829783) (lf 121510330671253) (lf 3408193) (lf 10805829783)) (node (lf 4228243495) (lf 69825364451359) (lf 327687) (lf 4228243495)) (node (lf 12416630964) (lf 13577380161132323242032) (lf 128655075131446) (lf 12416630964))) (node (node (lf 83418980732527781374738436) (lf 13758931139) (lf 3449251) (lf 83418980732527781374738436)) (node (lf 11476983971) (lf 6510272537) (lf 3375473) (lf 11476983971)) (node (lf 97318457409680) (lf 1153045214564942032) (lf 14227767313) (lf 97318457409680)) (node (lf 68723570860077) (lf 13724936103172250435636) (lf 117660629778496) (lf 68723570860077)))) (node (node (node (lf 172037) (lf 1564735) (lf 14020102025498824900668) (lf 14228062292)) (node (lf 120407194820755) (lf 14832771277) (lf 3277089) (lf 120407194820755)) (node (lf 102816082665643) (lf 14967087323) (lf 3473789) (lf 102816082665643)) (node (lf 93696104730989123407855654) (lf 13355938164705535475786) (lf 917528) (lf 93696104730989123407855654))) (node (node (lf 647215) (lf 106115691405471) (lf 70927023841401) (lf 15704457322)) (node (lf 14832378013) (lf 62127843434569) (lf 3391797) (lf 14832378013)) (node (lf 15906218155) (lf 121510733455565) (lf 1089608) (lf 15906218155)) (node (lf 66524279136297) (lf 69826572574827) (lf 105565196386356) (lf 66524279136297))) (node (node (lf 1812111379) (lf 141300197744801) (lf 141304359002337) (lf 1812111379)) (node (lf 14966579351) (lf 120960574849172) (lf 3490125) (lf 14966579351)) (node (lf 16040452267) (lf 123710025162959) (lf 14228185172) (lf 16040452267)) (node (lf 11584834534455804051498) (lf 958563) (lf 139650191573046) (lf 11584834534455804051498))) (node (node (lf 810733704834072708) (lf 14430036163) (lf 3178765) (lf 810733704834072708)) (node (lf 29140078370853) (lf 8120967253) (lf 3391859) (lf 29140078370853)) (node (lf 3959873587) (lf 1153045214564843680) (lf 15704342545) (lf 3959873587)) (node (lf 68723570810909) (lf 8523800663) (lf 138551351017536) (lf 68723570810909))))) (node (node (node (node (lf 9518817198302440767492) (lf 139100906021045) (lf 2072795) (lf 15033172040)) (node (lf 819742003734659206) (lf 58829979623499) (lf 3326221) (lf 819742003734659206)) (node (lf 10846892702916925472774) (lf 6510157849) (lf 3408249) (lf 10846892702916925472774)) (node (lf 93091568025198314593337380) (lf 1941669) (lf 327704) (lf 93091568025198314593337380))) (node (node (lf 319495) (lf 69823350956087) (lf 69826438225983) (lf 14362214486)) (node (lf 6241361947) (lf 14027448523) (lf 3211559) (lf 6241361947)) (node (lf 1053944579064430763) (lf 68725987057755) (lf 3408255) (lf 1053944579064430763)) (node (lf 104465954168998) (lf 68727060930667) (lf 12214255656) (lf 104465954168998))) (node (node (lf 1433759) (lf 140200551833775) (lf 70927023808577) (lf 17046683760)) (node (lf 4228128799) (lf 123159329734800) (lf 3359035) (lf 4228128799)) (node (lf 8707709976289488486564) (lf 139103322218653) (lf 15704563818) (lf 8707709976289488486564)) (node (lf 31339638497305) (lf 16040943823) (lf 12080513076) (lf 31339638497305))) (node (node (lf 84672462880915) (lf 9445602264933595545776) (lf 141304157438144) (lf 84672462880915)) (node (lf 864779649745649808) (lf 14430027926) (lf 3375457) (lf 864779649745649808)) (node (lf 1450033) (lf 122610245099679) (lf 983047) (lf 1450033)) (node (lf 1548349) (lf 13651122103079349665842) (lf 128655343566906) (lf 1548349)))) (node (node (node (lf 1204359) (lf 139101174472861) (lf 2089147) (lf 16912449608)) (node (lf 2214797321) (lf 1053962173398221003) (lf 3260687) (lf 2214797321)) (node (lf 12282355879) (lf 52233044189211) (lf 3539321) (lf 12282355879)) (node (lf 93091568025198314593222676) (lf 1630375) (lf 12885426200) (lf 93091568025198314593222676))) (node (node (lf 40134926082057) (lf 69823216705583) (lf 14093889002892771967038) (lf 128657491050586)) (node (lf 6241361941) (lf 14966972619) (lf 3457321) (lf 6241361941)) (node (lf 7315234859) (lf 68725718605901) (lf 3539327) (lf 7315234859)) (node (lf 1515577) (lf 68727060930637) (lf 14362001448) (lf 1515577))) (node (node (lf 139273) (lf 9371810785588751483038) (lf 70926889590881) (lf 139273)) (node (lf 6375596055) (lf 1744981) (lf 3277119) (lf 6375596055)) (node (lf 3154468903) (lf 69825498701915) (lf 17046683653) (lf 3154468903)) (node (lf 66524816023577) (lf 1144045712696787118) (lf 102266795671606) (lf 66524816023577))) (node (node (lf 29139004497941) (lf 13624713411) (lf 3219847) (lf 29139004497941)) (node (lf 6644080675) (lf 5839167561) (lf 3457387) (lf 6644080675)) (node (lf 62126769446957) (lf 1843297) (lf 327697) (lf 62126769446957)) (node (lf 33539064504365) (lf 8389566549) (lf 139650460008506) (lf 33539064504365)))) (node (node (node (lf 1597587) (lf 9298023808194401697964) (lf 1144052859522465978) (lf 123159530176596)) (node (lf 50031738707987) (lf 100344827939109294114947140) (lf 3162395) (lf 50031738707987)) (node (lf 58827831894059) (lf 12765570287955625000986) (lf 3391869) (lf 58827831894059)) (node (lf 101167217803412) (lf 59930565173291) (lf 14630469656) (lf 101167217803412))) (node (node (lf 1679533) (lf 96111964126363120197550110) (lf 17114587327) (lf 138553498501216)) (node (lf 12684861595) (lf 16040845519) (lf 3309867) (lf 12684861595)) (node (lf 90673421238059478307651620) (lf 105180088500219139439820828) (lf 12080021509) (lf 90673421238059478307651620)) (node (lf 35737953558569) (lf 16980484269) (lf 17046683688) (lf 35737953558569))) (node (node (lf 1319057) (lf 96718788228421268288241696) (lf 70926621089889) (lf 1319057)) (node (lf 10671579287) (lf 14765695172) (lf 3440961) (lf 10671579287)) (node (lf 7449468967) (lf 123710025195735) (lf 589831) (lf 7449468967)) (node (lf 12886417590) (lf 13577380161132323012656) (lf 12214730806) (lf 12886417590))) (node (node (lf 117108525670547) (lf 14295802051) (lf 3482023) (lf 117108525670547)) (node (lf 93469629776035) (lf 8120885321) (lf 3408241) (lf 93469629776035)) (node (lf 105564995960976) (lf 1013431976714698912) (lf 14362001425) (lf 105564995960976)) (node (lf 68723570860061) (lf 8523817079) (lf 128655746220096) (lf 68723570860061)))) (node (node (node (lf 303109) (lf 35738356244535) (lf 14020102025498824769596) (lf 138552693194836)) (node (lf 837756402579759250) (lf 14832738501) (lf 3178789) (lf 837756402579759250)) (node (lf 102815948431523) (lf 14967070875) (lf 3506557) (lf 102815948431523)) (node (lf 93696104730989123407855638) (lf 13355938164705535475754) (lf 983064) (lf 93696104730989123407855638))) (node (node (lf 9961593105864873607174) (lf 106115691372719) (lf 70927023841393) (lf 138554169589866)) (node (lf 12684861589) (lf 62127843418185) (lf 3424565) (lf 12684861589)) (node (lf 11879686309) (lf 139103053766869) (lf 14227767301) (lf 11879686309)) (node (lf 66524279136281) (lf 62129856929871) (lf 12080185396) (lf 66524279136281))) (node (node (lf 5570256915) (lf 106115557171361) (lf 141304358772929) (lf 5570256915)) (node (lf 14966841503) (lf 120960574849172) (lf 3211601) (lf 14966841503)) (node (lf 12819226791) (lf 140202833862871) (lf 14362001415) (lf 12819226791)) (node (lf 11584834534455804051482) (lf 958515) (lf 105565599039546) (lf 11584834534455804051482))) (node (node (lf 954848892909928580) (lf 14430101703) (lf 3195149) (lf 954848892909928580)) (node (lf 10773096719422698307588) (lf 8120868937) (lf 3424627) (lf 10773096719422698307588)) (node (lf 3959840803) (lf 1153045214430625952) (lf 917521) (lf 3959840803)) (node (lf 106115557187757) (lf 8523800631) (lf 139650862661696) (lf 106115557187757))))) (node (node (node (node (lf 1204357) (lf 106115557138605) (lf 2072763) (lf 15704342600)) (node (lf 963857191810515078) (lf 58829979639883) (lf 3162383) (lf 963857191810515078)) (node (lf 10846928735012479320070) (lf 8120967193) (lf 3424633) (lf 10846928735012479320070)) (node (lf 93091568025198314593337364) (lf 1613989) (lf 12080021528) (lf 93091568025198314593337364))) (node (node (lf 1237127) (lf 69823350956079) (lf 14093889002893308969054) (lf 14362280022)) (node (lf 2214830101) (lf 14027448519) (lf 3227943) (lf 2214830101)) (node (lf 1053944579064422562) (lf 53332555816989) (lf 3441023) (lf 1053944579064422562)) (node (lf 104465954168982) (lf 62129722712141) (lf 12885426216) (lf 104465954168982))) (node (node (lf 1695903) (lf 140200551833759) (lf 70927023743073) (lf 16912449656)) (node (lf 6375612447) (lf 6107603027) (lf 3391803) (lf 6375612447)) (node (lf 1433647) (lf 139103053717709) (lf 917509) (lf 1433647)) (node (lf 66524279119913) (lf 16040943791) (lf 12080578612) (lf 66524279119913))) (node (node (lf 1220629) (lf 9445602264933595480224) (lf 3162371) (lf 1220629)) (node (lf 1335331) (lf 122060220711062) (lf 3490145) (lf 1335331)) (node (lf 62125695688745) (lf 140202699579599) (lf 1106040) (lf 62125695688745)) (node (lf 35738222026805) (lf 8389599349) (lf 12483166266) (lf 35738222026805)))) (node (node (node (lf 1335431) (lf 139100905971885) (lf 1925339) (lf 17046683720)) (node (lf 1269787) (lf 7315497035) (lf 3293455) (lf 1269787)) (node (lf 10920724719606218145800) (lf 51133398278171) (lf 3187075) (lf 10920724719606218145800)) (node (lf 103915996881045) (lf 16040648871) (lf 589848) (lf 103915996881045))) (node (node (lf 9887797121271134814212) (lf 69823216705567) (lf 17249067231) (lf 14630715482)) (node (lf 6241624093) (lf 16040714443) (lf 3162411) (lf 6241624093)) (node (lf 4094042157) (lf 68725718605853) (lf 196613) (lf 4094042157)) (node (lf 35737953558581) (lf 68727060930605) (lf 917544) (lf 35737953558581))) (node (node (lf 270353) (lf 9371806279240076607646) (lf 70926889590849) (lf 270353)) (node (lf 6375858207) (lf 51132995624981) (lf 3350935) (lf 6375858207)) (node (lf 4228243499) (lf 69825364451415) (lf 196615) (lf 4228243499)) (node (lf 66524279021593) (lf 62129856946225) (lf 105565330604086) (lf 66524279021593))) (node (node (lf 46732801155093) (lf 111063963566275) (lf 3227907) (lf 46732801155093)) (node (lf 2886000675) (lf 8120885333) (lf 3285391) (lf 2886000675)) (node (lf 62126769446953) (lf 106390194929471084095471648) (lf 589841) (lf 62126769446953)) (node (lf 33539064504349) (lf 8389566517) (lf 12885491776) (lf 33539064504349)))) (node (node (node (lf 1597603) (lf 9298023808194401697948) (lf 2072701) (lf 128657088397396)) (node (lf 10404368998033204142098) (lf 13758980293) (lf 3195163) (lf 10404368998033204142098)) (node (lf 10994736874783114616866) (lf 12765570287955624935450) (lf 3416479) (lf 10994736874783114616866)) (node (lf 103366241058964) (lf 59930564976683) (lf 15033171992) (lf 103366241058964))) (node (node (lf 918828892453732484) (lf 106115691405495) (lf 1153061708313116862) (lf 139653010145376)) (node (lf 10805813397) (lf 8781650092566125297862) (lf 3522861) (lf 10805813397)) (node (lf 11879686315) (lf 123709890978005) (lf 12214255621) (lf 11879686315)) (node (lf 35737953558553) (lf 1135037413930401964) (lf 100067638165556) (lf 35737953558553))) (node (node (lf 1450129) (lf 96718788228420168508112928) (lf 70926621089857) (lf 1450129)) (node (lf 12819095707) (lf 14765695124) (lf 3522881) (lf 12819095707)) (node (lf 11879702695) (lf 123710025195727) (lf 1105992) (lf 11879702695)) (node (lf 12886417588) (lf 13577380161132188794928) (lf 12214796342) (lf 12886417588))) (node (node (lf 117110136283283) (lf 14295867589) (lf 3547567) (lf 117110136283283)) (node (lf 1351717) (lf 5839069209) (lf 3457393) (lf 1351717)) (node (lf 3691421747) (lf 1153045214564941984) (lf 14630469649) (lf 3691421747)) (node (lf 68723839311925) (lf 8121147479) (lf 12885819456) (lf 68723839311925)))) (node (node (node (lf 1220741) (lf 35738356244527) (lf 14020088509751603462204) (lf 139652204838996)) (node (lf 981871590655615122) (lf 15906611405) (lf 3227941) (lf 981871590655615122)) (node (lf 129204227498147) (lf 14698504347) (lf 3539325) (lf 129204227498147)) (node (lf 105015777091735) (lf 13355938164705535279146) (lf 16912449560) (lf 105015777091735))) (node (node (lf 1302663) (lf 106115691372703) (lf 70927023841345) (lf 139653681234026)) (node (lf 14832345237) (lf 62128917192777) (lf 3522869) (lf 14832345237)) (node (lf 12684992677) (lf 123709890928845) (lf 14228168788) (lf 12684992677)) (node (lf 35737953542185) (lf 69826572574799) (lf 116560312827956) (lf 35737953542185))) (node (node (lf 10134659219) (lf 141300197728441) (lf 141304224555201) (lf 10134659219)) (node (lf 87045020344130017658339344) (lf 122609976533143) (lf 3391835) (lf 87045020344130017658339344)) (node (lf 16040452263) (lf 123710025162911) (lf 14362402902) (lf 16040452263)) (node (lf 11584825526706189451290) (lf 974947) (lf 12482838586) (lf 11584825526706189451290))) (node (node (lf 118208171532435) (lf 963883583311200390) (lf 3244301) (lf 118208171532435)) (node (lf 12148056227) (lf 5704851481) (lf 3342709) (lf 12148056227)) (node (lf 3959840787) (lf 7181459523) (lf 983057) (lf 3959840787)) (node (lf 106115557187741) (lf 13872528070710259515448) (lf 14227767368) (lf 106115557187741))))) (node (node (node (node (lf 1335429) (lf 106115557138589) (lf 2089195) (lf 917576)) (node (lf 18143619768341) (lf 58829979607107) (lf 3211535) (lf 18143619768341)) (node (lf 11745419427) (lf 8120770585) (lf 3449251) (lf 11745419427)) (node (lf 93091568007182266614972436) (lf 15839297700) (lf 12214255640) (lf 93091568007182266614972436))) (node (node (lf 1368199) (lf 69823350956063) (lf 14093889002893308969022) (lf 138552827412566)) (node (lf 4093911069) (lf 14966989007) (lf 3309863) (lf 4093911069)) (node (lf 1417261) (lf 51133398294605) (lf 3473791) (lf 1417261)) (node (lf 101167352037526) (lf 62129722712109) (lf 589864) (lf 101167352037526))) (node (node (lf 1695919) (lf 9371810785588751548590) (lf 70927023743041) (lf 17046683768)) (node (lf 4228112411) (lf 6107586627) (lf 3440955) (lf 4228112411)) (node (lf 3288719399) (lf 139103053717661) (lf 983045) (lf 3288719399)) (node (lf 66524279119897) (lf 17114718415) (lf 138550545711156) (lf 66524279119897))) (node (node (lf 29138736029715) (lf 9445602264933327044768) (lf 3187075) (lf 29138736029715)) (node (lf 2617548835) (lf 122060220711062) (lf 3514795) (lf 2617548835)) (node (lf 62126769446959) (lf 140202699579551) (lf 196625) (lf 62126769446959)) (node (lf 35738222026781) (lf 8121131093) (lf 12483231802) (lf 35738222026781)))) (node (node (node (lf 1597575) (lf 139100905971869) (lf 1925307) (lf 117661971955796)) (node (lf 50031738724379) (lf 6241787981) (lf 3326223) (lf 50031738724379)) (node (lf 10920724719606218129416) (lf 51133398212635) (lf 3219847) (lf 10920724719606218129416)) (node (lf 103366442524836) (lf 15973531814) (lf 14227767320) (lf 103366442524836))) (node (node (lf 1417373) (lf 69823216672815) (lf 17114718431) (lf 15033303136)) (node (lf 10805813403) (lf 14966972615) (lf 3195179) (lf 10805813403)) (node (lf 7315267629) (lf 68725718556749) (lf 1089560) (lf 7315267629)) (node (lf 31339772813337) (lf 15906726061) (lf 983080) (lf 31339772813337))) (node (node (lf 401425) (lf 1581121) (lf 70926889525345) (lf 401425)) (node (lf 10805829787) (lf 6241820693) (lf 3375425) (lf 10805829787)) (node (lf 7449468971) (lf 69825364451407) (lf 1105944) (lf 7449468971)) (node (lf 106115288719541) (lf 13577380161132323242064) (lf 12214403126) (lf 106115288719541))) (node (node (lf 46732801187861) (lf 42336097181763) (lf 3350935) (lf 46732801187861)) (node (lf 6644129827) (lf 8120967255) (lf 3342703) (lf 6644129827)) (node (lf 106114751783085) (lf 141302345490593) (lf 1187912) (lf 106114751783085)) (node (lf 68723570860085) (lf 7852433461) (lf 116561118134336) (lf 68723570860085)))) (node (node (node (lf 873787397950718084) (lf 9298023808194401632412) (lf 14020102025498824900700) (lf 14227996756)) (node (lf 120407194837147) (lf 14027432133) (lf 3277083) (lf 120407194837147)) (node (lf 96218878664867) (lf 12765570287405265141786) (lf 3441021) (lf 96218878664867)) (node (lf 1499191) (lf 58830516477995) (lf 15704342552) (lf 1499191))) (node (node (lf 385055) (lf 106115691405487) (lf 2105473) (lf 15704391786)) (node (lf 12684894365) (lf 1712209) (lf 3375413) (lf 12684894365)) (node (lf 12684992683) (lf 139103322218715) (lf 589829) (lf 12684992683)) (node (lf 66524816023607) (lf 1957999) (lf 102266661453876) (lf 66524816023607))) (node (node (lf 1712273) (lf 106115691421881) (lf 70926084087873) (lf 1712273)) (node (lf 14966579355) (lf 14295793812) (lf 3547567) (lf 14966579355)) (node (lf 12819226795) (lf 123710025195679) (lf 14227767303) (lf 12819226795)) (node (lf 1531963) (lf 974965) (lf 138550679928886) (lf 1531963))) (node (node (lf 117110136348821) (lf 954875284410613892) (lf 3383707) (lf 117110136348821)) (node (lf 29139809902627) (lf 8120885273) (lf 3482023) (lf 29139809902627)) (node (lf 3959857203) (lf 9445746397716005126304) (lf 15033573472) (lf 3959857203)) (node (lf 68723570810925) (lf 8121147447) (lf 12885884992) (lf 68723570810925)))) (node (node (node (lf 1613957) (lf 35738356244511) (lf 1153060608667254972) (lf 123159664394326)) (node (lf 981886983952629915) (lf 6376005711) (lf 3309861) (lf 981886983952629915)) (node (lf 102816082649251) (lf 999920078253801626) (lf 3359103) (lf 102816082649251)) (node (lf 101717107859607) (lf 13355938164155175485482) (lf 17046683672) (lf 101717107859607))) (node (node (lf 1433735) (lf 140200686117047) (lf 70927023808625) (lf 983152)) (node (lf 14832607389) (lf 101553310987325458780586000) (lf 3359031) (lf 14832607389)) (node (lf 15906218149) (lf 139103322218709) (lf 14362386518) (lf 15906218149)) (node (lf 35737953542169) (lf 69826572574767) (lf 117659824472116) (lf 35737953542169))) (node (node (lf 10403094675) (lf 141300197695649) (lf 141304291885280) (lf 10403094675)) (node (lf 123708011454623) (lf 14899929286) (lf 3277149) (lf 123708011454623)) (node (lf 16040583343) (lf 140202833862863) (lf 15033491552) (lf 16040583343)) (node (lf 11584834533905444192282) (lf 974931) (lf 116560715481146) (lf 11584834533905444192282))) (node (node (lf 118209782145171) (lf 1663051) (lf 3260685) (lf 118209782145171)) (node (lf 12148121765) (lf 8120868889) (lf 3252619) (lf 12148121765)) (node (lf 1482805) (lf 7181459491) (lf 1187960) (lf 1482805)) (node (lf 103916399665325) (lf 2089213) (lf 14362001480) (lf 103916399665325))))))
set_option maxRecDepth 524288 in
private def p2398691 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b36058805f00f11a9e0bb81ed0d4d1b2e148846a895f12bc08a447982ee07b423c46c9845a08ac32546c78a061404245866303b60c2c21446658cca1362362c6bb0cb91b0e32e832105a91b0606386ae8d7f05dc2e544c382ee07bc32e84190522130c35e80a30156076c0c284bb098d1af6199846d09bd1aee28b847109b11ae625e850b09b11ade24581da898705dc26146b5838e160a1c9c39302291ace16a86188d6309cc16946af82ee197c0c2846d00b2125c04a464f82ee07bc23f8485092e193c32e8419065e0cc423284c38cbe04ac26184b68c9f05dc28b8511097611dc0ed81770c9e061403480948d5b04540ee468b8386167a340c1c50cf3070c2cd46778cc204241738361004d1986084827b004d197e0f580f90305193e0bb81ed00de0612301c49d01f5009e007800b004d14e613c8538851b0e6c146839e892b1254257811503ba016404a43af875e0e1a2e5c18500ca0b522d2c4830a55000e16480028b4708840e4868a8b2b0df416384b48acb19941fe455f8b5e14fc31f455d82da09422acc2d3083e09d41044555821e043407381048a9f006400d81868a8311d4295453f82da06f4128453984e609b2297c22d045611ea24cc0930ca90136026846d093114561ff8626838314540e481c10b4114562d281c50b7106e628a81b9038a16d228ac5a10362168a287c6770c6113e60bc819889db13b427c450d8c620c8c316450786ca0d9c007419180ee081c0c8415d82b2057407944ff820e0e3a27ec029004a0b8a276c42909da193a27dc4ed0ba619f42e844f98bb6123c2e544ed87f608a4214430185e213b418083070b2913b630183050b190bc6318859b06061822177c2ef05e1139e2a4857f0069138616b80bd05a50bc6318862505e2166a26ec029004e0e3a0d9c21b0366094226cc3e50cbd005e29f801689af14f426c44cd8a82135a264c5490999131629c84c8809314bc262400f801e0122006c00d0091002e0058048802f157400b44d98ab2005a26bc55f002d13362b280168993155400b44c58a9e005a01fc03f002d00f601e8016805300a400b4027804e005a020c041002d00960128016805b1334016403b89c200ea23fc4ed08fd11b6276846c800713fc001449d89fe1272257c50f095d12b628684ac8943143425043e38a0e0f8a25ac51509f1123628a84dc89171454262413389ae04ca241c4d709910a4e273829287e313f41f843e389f60f8a149c4d9052504ce25a81328077123401d447f891600ea016c483005911f623e802c88db11fc016400388da000a043c1af010d01ae1f6806a8cbf0fcc32f465d87da1a021a1c45d0685040e1f6866081bb00a432e404d809a0372038c01900e103ee00d80fa8047008c08141058046041215fc051057d19d600f86788587114c33a427d805209f2160c057058505c602b82c080f3007403c407b803a01ea02ac05502e105ce02a817281c7014c07142b180520ac2041c02501050216012808484ef007c13b468f852a1a3a27bc27b071d13ae27b84ea8977141c25d44e98a2a13a2242c48500751aae1af84348d5307e420d406b80d607e40c246a781560612352c6a50bf9120601684e109011a96183858e8d470e8c20c46a18cfa132c341446988d2000a34fc51f07a1183e30782f70b1d1a761e884190d37144c279464f84421732124c1090351091e1248043048d1486290864e8d330d1c1a280348d2f064c0c780bb00f51a5610d819889f313e41f1466f804e19ba349c01d003e0b5a348c17702ea172a242c50d09091a3e1358288830705dc0c143d582da0f52332c66508491a2e34584288adf15fc2b483070add1a360fa83ed08351a2e33283fc8d13018417046878a4e0f4c27ac4f709e91a1611084268913122401d44e589ce1392341c3a3082d1a060f7841a8a430f3c28fc51f0a4213c233fc0750329130628384c08cfb0ee421244d582120e3a23ac47509a919ee15e83ce88d3143c234447b88f600ea23cc06b0309119e0e0817703ca1942232c479005908562338464842701b40c2420b842a00bc1094209841608221a1c0e106860dd204bc097063d19e614d82768cef0ffc2018647069618b233ac44f088a19141ff86468ce7105c265c6630a21123e1fd8223085108ce01d8233091613b4265446f807611bc247467183de076a254c507095108fe11f86688c27184c25d44e3884a198c271466f82b6012225cc515097114161a982e088e311c428244938a1a124a150c4290542109a24ac50f092912ae0f4841a88e711cc255466d883619ae28185138a2a144a334c1cf0349199e1ad82e0894b129425544bd88ea12f2104c2090069199628086638a42147a252c4f70a11062e27f84a4830306041ed818a8987076423bc4770985195e32b84b88cc305dc0f781828cbf10e41fe465b840a00d2043c1750a3e149423b8471096e133c260818504a6021c0cd42b18562196a32ec3c90562012232dc15f009119661f681f5087a106232bc5150a05121e16f82e888f7121c235c02d08d611ea232c46500051956001802d08ca143423c44bf8a4212fa329c3b3006919461f481828c9f0fec11484268c9b07d420c464b890e00ea309c4710a2d0bbe177861f060217fa177c2ef05e6180a174c2e90c96183c17786128c970be4176861e85d3186431282e90c61) (ReplayFast.packedGroup 6 0x1544298856b03de197420c81f10cca0eac1de852f00cf136432b86a6809f07bc0bb85130916197420c81f1009e076c1d580a30d79012e16781848073017403c402b8d7a0d3c2974021803a0c040108169009619e401c8169009615f42b1854703de05dc015834f06a2013c28b8511097611dc33181030cbe0764162842701ee12ba027c351069e07bc0bb865d03e20c2c195832d03b611ac241864b0a560b12015c169009615f42b1854703de05dc316802b0a2e144425d804f030a18640328132805705a4025857d0ac6151c0f7817706d6130c02784b70055013e0f7817708ee198c0ed82c505420324327403982d2012c33c8169009615f42b1854703de00e425e851d0cba10640f883a3009e18b41a78326809f103431c40398096108c2be856303de0dac027851909ea00e41a786c90afa151c2cd84790756182415d83ce807305dc0c280650c5a04cc01c404f8cbe15f42b1854703de05dc32e84190d4e0eac236852f09be0d3c0158332809707bc0bb81c507fa140c28485010a2612e424584f50cc6197420c81f10dba194416286a707560e8c07b804b03b2076c21386c701921abc2bc857480971a9c0bb81ef0dba108c1a184650d8212b418586ac80731864015c2130b35008600e81ef02ee0c041b582db004210a42928523095212ec23885130916197420c81f103b2076c1d583a30d02028c0bb81ef0dba040c0c283fd01ee15f4235846508da136c2568491022a00dc01c81650782052c35782bf021a0ca4015809280431a0411581ef02ee0c442a781850cbe019401085250a4611c4289848b07fa197420c857d06421a9c1d583a30d820ca4359402182ee07bc188818500ca08ac114822d084a19f4010857d00960ff4082804f0a0500861de817703de0614032810301ee153c01085630d9218242cd806d00ce11e430c846907560aec137813308320b54316851b06420a041494021877a197c0bb854f045608a40f783fd0a06142428984730cba106435383ab079a11f4297818b00421552193c32b065a14ba082c57d0ae20ff419486d48097040c07b865f0afa012c1fe81050a060c9c251439789061472193c17703de0614289848b0cba1a9c24a431183de12dc25e86630a3a142c21484250cfa197420c81f107fa0ef431c83ab0a8e158c2be852f065a1034316404f8a261b0a025c04b009e15f41fe84a50219024e049808f00e10b6e31f85610a8a15ec16d8617062212dc25e86630a3a10a4212865d06620cbc17f86db07510c460f781770426166216dc1c503de05dc16d818500ca0b5419086c485b7071435c42a782ce0942099c33505a9043e1ba837b054e05c2050c1bd0dd5007600e85af0b4e0c1c2c1405386b20b7a00fc2ed0b51007600e86e102ee028200ec10f02d21b8c180801f069200742a4857f0c1204cc30c82fd0b3500760e283fd0a02198c28484f500a60ee4213822d003a0d0c16d86d1064e100c188434380a2013c1e94327869e07141fe85010cc60b1428184b902ee153c17d85570c9611e42c7431185f6184216dc5fd05fe163200ec2cb003a0d242b7813280a70d24029840100af181417d861480a70cfc16d805300ae0dda16dc4010a8604ca162c22b03d70efc213413385b60d0c07cc3b10ca5007e180801f0c12100431c867d0a5603e42008639077219f429384f50da2100c31681770a461654246848b0a4a15f42b1854706220c9c30c82c507c60dfc0f5813308ca14bc1cb82150126077a193c57f0a920cfc0a782db07420ec41d983cf09ce0adc05a837a862315fc2a484030c5a100431c857d0ac6151c15c8285079e0e8416d8619058a04cc1bf83e285b70cfc2ac41eb82ee07b404781dd072e0c5a00fc401038a0ff428086630cfa18141838596803b007400f853d067e0b6a0b4c63f02a7181c1838598829f0cfc16a4133862e0c44049808f064e195207cc1eb01f205a408883a70265043e0bb83010dca1b84050c6e70142043c0a785630afa17dc110855c829f0ff428584750db21a1a087c0a10dc205dc0a785630afa17dc304822103ca05b4015846f09a6134426784a90976122c331810f021a197c0ed81d90542109c07b8153019212ba0a7c3fd0a1611d40a784ef0bd9053e11085ec81431b840bb863f0ac215142bd85f5044207941fe85030a0212e424586630cbe119c0c281db03b20a8421380f701920164050814f007611fc32584690966125c08a859501291b9e37086e70dd617dc374858a8dd70884277854108511ba62d185ed860e17b2373c63f0b4617d2372c45d0dc7182c32283070b391b860e281bd0bed1a1e277858a8abf0bb42f7455d88de079426984d1099e12ec24586630cbe060c0ed86e103b113be0f2855c88df17dc0f2855e87830efc0b2868683e307c41d6c3ad08310ea6115822d08de14bc27781f107820ea420c46878d0e109a0e6c1cd0b090e4e07783928d83120425981ef02ee1b02370c2a1084e03dc064814f095f192c1dc84ae8427070c10946138c26061236dc3bd0b311b0608186c10db51b7e0b483ad07a11b7600c801b031115e61df81150966120420685788db7077407b81148db308842c54479838611e432f846a8a7f08840f2853e8daf088421446d58cd61972369c4ad02290c4e19283128da30aec1d283ce8627023c18940d781ae018a367c10b071d)) (q (ReplayFast.packedGroup 6 0x90c218810d071d07de17d85fe805309e4014414b8102052a0f4c0c503520ecc0a581e9004901b617f806c818b091406241e984f20e3a0e5c37b06b205c20c8c4490c8504ee1f9803a804f0fcc013803b8076167a094c109071e0acc094824901b20c4407e815c82530acc06d815f0019039e03f82e681830f141e18310811717ec22a864280770c1c3064027804e022c01d40b7893a11f2045c36705b501561b38081071a0b9a01dc3f50a2a009c12283f5007617c433481cf01a2068c045820500aa081c133408b84c2015409d818e80770fd401385ab0182102c203862107ea17842c881cb089a02dc10e81e90ab615cc311844d03960fdc1eb86a3074605b428b851d0d3a12a423a83bb04aa00ec04584a70aa902de2f081e907ae188c351816d04021472013c3f503ee039c0138243016e0d6c08182e5021b09e413d800b0051040e084800d078e13da073c0e705dd005e007800b001a005a073c0b7004e090c086810105620f1c0738102821b009c121836508f2040e081830500910406173827b0615009e05b83f50352040421b810d0216009c1e3843506ca04a430f410d886e042c01383c70d55040605b81a5035606a4080823f07ea0f5c149810b004e0f1c1af840b086a101c06485e108b218842c885f10b56189c31183a303d205b416285170a3a12a423a819102190a4e05b81a90526042c013836505dd0a4e05b81a905de0326085829305cd02de0dd807f029603241c7827904f60b7401283110816126c12181cf086a0ffc07e80f308c6045c05b8195094a02f41e0807a894b112c03d84a3806a128613a82d2889700c405a83c8816f085c01880b7017e0f260b88372819306ec03f810b01920a4c1b282de840f116c17741f78b220c1c2ff41bb87ea17fc1fa83070b21055633584aa82970f1c1e483108253112c28a40e788f20b9a011c0e7029604a4011414989c60db202ac15500a903b610382050069008e01180ed01f502a60fa843d09a6145c29281f704a61964346812f029202a436541b78376162c0db85868377072c0dd85cc8937090c24ac10b0345001e10d8006824304840064489808e057413e838e890707f40fd803488f70a0c23d447f83a6063a15fc56f057d00162b78004820b15bc08240c98ade032207cc56f01f10a4e2b78292850315bc140400d8ade0032005c56f0015003e2b7800e88f315bc28342578ade095a104c56f041103762b780dc856315bc15840358ade00d209fc13f032911ce15782b309a90ed62b78257076911be32182230be9108e1f6801c800f06dc003429986ea0de414c8170800f11441f283f7000e0ff20ffc56f03fd0f8e34d83ce879b112422685f48107017404143c18ade0cf41a08034876701fc0d4432781a60c9a1d6c0b501c50ea6194841681db128424d40078a1611d428084bf0a06122c28981e902f212ac16281f109f2076c0ec829101460e8c232800701da1b4a1c9c07d00790cce2db81790b690c9e030809a862315bc00580c885b7020417040278ade009a0a8c45102a106ce22882da81df0fb40d9405180a203ba095c12b072503de03080f6861715bc005800f001a08a217ec56f0cdd009e006802685b707a40b442cf87da07bc20c416b844605aa163c07f00c5059e198841a81d7059c07542c583d21062128c07b0329080623a825083ff07fc100803483e7105c20d83ab03e6119215fc29d017e00d2001c2c7000502be18f8411019e02bc04d42a181b2020a0a4c4270542030c0a4864a853f10e422685fa833317e42f486950bad01262b4800d001e002c024416b82ea06b40cc40eb82d611ea002c00501d5041600281048193001406440f9800a03e2149c0050cc1009e00280268503001433b403f800a00fa01ec00500790096002802480830014020426f800a13f2014c0050051095e00286988463001434b4209800a082201ac005006902ce059809a8453001426e40ef853e03ba0c8c08b04a9031604081a88187030c0628428800b00142a4415187da05b40fa869c828f07540d1400981be0dca003c151028e0942002c009000e001402482ff0321084e1f583290835083e0b682bd07a507de0fa843d04a1066e1dc842681970fec118819b019610a20d9c1f70759064634984d68317064c12b819482d305b40d9413387da1932082c20d041e00d2081c577001a002c26640f781a6020a077c0cd0c9503ae0c8865a81930034007802480db0bec2c6404f85fa1822025c40d0d1e0c7a015c30705ea189200ec301003a00842d6802b0b5e013c2a8856b03de05dc036804b0a2e144425d84770cc607640ed82c5054203aa025c5510a6215ac0f781770cba07c4197833108d6032425d86b500950326263852503b60b1415080c90c95024e32b818480db013c298856b03de05dc21485250a4612ec289848b0cba07c40ec832f0662120424f8092809f013c2d7406781d204a408a404f8aa214c42b5836b00ce10a4027850300d903ae0648489093a024e35a865101d204a407d406d8d6a1362033c1ef02ee149429184bb0a26122c32e841903e207640ed83ab014611b424086bd0922127c18683e301de03ec3288189038e024a015c5af00da16b435a802b05fe160a015c6bb0aa214c42b581ef06d6197420c81f10756019c015406d8b5e16b435a806c80f303ac07d406d8d76) (ReplayFast.packedGroup 6 0x1034004809704ea0264160806302461a3c1b48361063e042c244806180c20092031c249033a05cc1b08125008206a40a1838b0712018c18e831b05690266204804b070a1034004809704ea02640698123805e017416a40d388c2025c0b882f88133012c1c28409081a002404b8275049206740b98361024a082c02040978132025c0ad81cf0cd210b40c98369055e04a402e409784ee0a5c018829504fa036c04d8097064e0c7c1a4835506ce0d84085838f076e068c0d581cf058a15940864097833a025c1b08355034a033e12f8372813309dc230821705de09dc14b8031052a025c193831f06aa0d9c1b0810b071e0564079805d032a051a04bc19d06c20d541b8404381b2010a004c40d008a1a3c0258409001209d41c28123026a0d8c18f80970132034c01a803d05ce14141c5845f019e04dc079413585de011413a830a824710242068009008a1a3c13a817108c204d41778363063e034c170404381a60c7a004c0450d1e0e1413b8297008600241804043808600cc0918461026a0ba41b1831f0132034c01e81bb05cd04d61ab82fd063d033e18f80970132033c01a803d04ca04d407943198cfa1792185c17100110bf6067837685f30b541d6837a800f17ec00385d880130d5c00442eb83b2031c04a412f87a604bc1e742ad83fe07dc307411583ba076c0a68114853f153c299427d855a0f9c3224229861613fc114409387d2024c1fe405d80ba009212ec0270ac9096e11484ff053e0d5c1aa800c84b3064c0ca821704ba096c1bd425183de0772126c05f0329086e10d85d6848f1a44199419183560642118c59105e616320cec10b035104ee2f182210be5012e208840d0095039e221843f0be9012e02583190096039c009826904e6100c2048385053604ec0ce421985fa0e3a0cec2df02b709f40c5809b01b60b14086815b07ea00742de82eb0b75062e04d83f882770c8405f813b0316091a09dc2190512094409d82e7033a08c209dc13b0297186c30582eb0c4d04ee156814b0a22198c09d81ff8c32189417586088277036c1d9805703ee04ec1dc8616831701ec0c5415b8bbe177417585e0817f02f405f819481cf012c0738157866a0c02073c6750095032606483cd0c7e11442fb40c98bf2191422a8640816316bc31f85c5019217da025c40d009502360ff819480971044201808d04ea09cc204825901620e140ab82190136012c1268207007e0ac406a80e70692056c0f142678bce18e4322863f05f21712073c259011a055c20480b100960934023868f0719012e058804b04760d84133835505dd012e11d827301620d8402080e700960bba086c60d05e618a2073c10d01cd0ac6076867e800b073c002818e84fb09f430d83ef0b8d09f61f683eb0b79078e10382b10589056e28185010a26198c21485eb0c9217241f982ce811b055c12c840903c60234058824d008e056c0af838f04d209f416e850506010236058824d008e1a3c0ad815f070a086418f805f031602341c786890051081e01382e50c8d078e12c823b081202c40ab820704ce078c1b0c3cb06150b162f38647058a16ba133c23b06c1081e12c840901620e1410c842d04ce023606d80d5052a0c7c046809b0766081c217c42f0bd1081e10383f505e60bb42fe43b38766187204dc09b0c92191421f8640885f00742e3426784b2055c11d8266852b0a541358276840f179c31c863f0b8a05dc1d18206885b0a240e782950326017c18f42678162099a1fcc5e90c9219142d885c7004e00821fbc0ed0329082e16a814380ea01cc105814300690fd62f084230b7d0ece30682eb0c51096605884090496056c0af8047076609641a9830087cf0f9c1f2861a82a30d240a881f70bbe17bc2d185a884b302c412c43f38c7a0e8c32140b1808a1a3c05842598812055c125804702be056c347831f04b2018417083b386ce0e3a1cbc17703ca076a12cc24b02b6057c01f8269071d012e025838d0d1e0a8c12c438d863e017c16a436186c2003c005826e80970114025436784d209f21b2c061010907de17681f686bf110431742fb8c8618d4229864681b7009c17d86468137036c323843b0c7d017e02f809a85f70fe4312429f815e0dca10bc0310066085a0c8c47107f9055e14f804b001a055c17e838501e5036e21c819081ab03541f283ed0b89035632283e90b8d012e06d80d500950be61d182ce85cb009c1fd85d4836f06dc1fe42c580421712158c1b907f90ab61f283eb0c3105460a8861c8163036c06a831e813702c404d429f808a10440238409049a0e14017c047008a0044206810901e611cc091802f01360c7c15482ad09a90a4e0bb867084b30dc412c8372851303b40e7818e802b0054008831f013600c413b413b8276109a0f1c35505d106ee1c580f2825b04b435e41a182e20dcc14480ae82a30be4176863506a618a2013c02707ee04020a5c1e301da106c09dc29f0bee10f43234103811e1262080c5cf060e161a064c3a302a1009e0dd813b004e07a402a8243048a10c408081030342031202ac435029606a402a80c883d30d9c1b28433085e07a2013c13b004e0ac4149849b03aa116c18042b1827610b416d4293827610b40818267821a0b7a0f4c30b021606a40f482dd09fd08fe0d0838e840f07bc167839703b508162dd8201860e1612062c0c503d2))) (q (q (ReplayFast.packedGroup 6 0xd7416d40c3844e030a087c32d0d51036611d823d0015032e0d88175019503061df8225084d010e2828353066a010c1c6409f81b2030200bc3a307720d2c00b867b07ae027a029c171054a014a075c2df05c209ec030805d07260b54005833d0782046424181e081af115c075409987d6026204ec3e501ad01d622b820e804b0fb4012400d80ea003203fc07f00190046008809c810b004404240b586820b5405a812081c3038408740f381fa03ca092c0270c7d047608e85870b6a06fc2e640bb817604f40c6821081bf011406f835d0531048e26881508243072c1ba411d824a048c2dc4115850a11ea083c6b50b4103c622e841e815f111c34240ad87b20e9c088839a813f147c33e407d841e147c342407387ae0f6405640478a2e11c4096402b808a011c125402980e60032004c00b020e04841e28160800f001c312859b05ea1822002c0050b36013c1808609031e00ac062803301fe01f404f82d7070e002403a8028813f013c13980050b361824015807d0602063c06280ff0066062c057407d809e0c040c780c501fe00cc03e4005809e0c04003818f018a00cc07f800500fb103420783af04e603c403a82b100fa064c0e9809f058d03c6006811d032103161e084a2800b04540278007060200cc07f8387000a09cc057c0af029e0fdc0468193032a104c0e981370cce067c07980c4815f00cc027830100ea0b44006819101e2045c057827b02e2002c068c35d05c203441b940af85be0e3c1ad80ae822b013c003838107060454169800900ea04d414e802982720644006802904da0b7c155828a832303cc084838b05c60a8416f411585aa045409a418f80ee0d0416a406d8b3e0ee42cb404f80da166c027861882b30f0c1e2800a809308e40054041877218fa01fc619065218b201ec5ed0b15005e15e844f06460432007c24500150036020803f007a002e0ac800f001a002c137801705ea01220bcc1990bd205e42eb40b986e20de405c80e281af19b4096407d80fa035c170408381b2020a01ac0ff006902ce059863f058618c2059c0b305f50556274839c813307c404c8154827f008c0ec40eb8da203aa08ac115027d061e1f4818683170e04002415d87da05720b9c607077218120afc15f079502b61cc80ad084d059e13d82de8187030c129408181020c420aec6130835056e002838681d70af407583d282b3002c007800d0989055e10f839682ab07c40f9402588a200920a8c4470a7d012e210804a8297009c0db4093804e024a0a3c0d5031502f605e844a817f0fb405f414387d60ea20a0c17704a104d614e83b4825b009c1fe4125849e049208ac141057d016602c81148253088434285a5072d049609181b50b09048e0d681af0b1504361f1841681db18dc224863a81cf090421a40d38b6e1b5c2dc400980120c0205fc1f902cd01b603686a4815b13ac293409986620cbc232407b83de05dc0ec4063838a073200fc0ad0c8d004e339842680130cd416940058812018c002833b066e026414d827704d2121a002c09900c61044002801305360c841c282730136007c06d815b03fe02fc004807b07ed007e13482de803b17dc0fa85c4801309f40a5801f003a0022067c21b0bd102ce21f835e815f0acc1e5406380c60264057826905be0bba057c26b08220c7c00980af04d209cc13880b3008a0f22059c38501660b7c201840902b502ce059824c8133018c180827306a60ab2045c08b0c8e18fc22385f68117039c045404b8852026433e804a815b175411185f6813317cc24785d0812f19f41dc869e80c71044002405f823603ca02bc64107721922025c46f0ba500be274839a804b07d43514005800a055c33a401d82aa007200fc5df05da178200ec3fd0392007c2d5400588060012004c55f0be1001e118802b05ee17fa002c009081a10240028007003a0c041a9838d0d1e0aa416f401d800e0c0413b8031052a0d4c18f832705c100561d183d0800f00541778275000e081c04d8385003a179c31c86450c8e18fc2ea842307720e8c2e285210562009415b84c906aa0034347836702ba096a00ec10d005e0dac13a82cb040e026c184801d01da00941a4804b0a4a06440c7401d840e026c12381e3031606e4092801d0a0614241dc8513097213d414f83430159009613a82b101da0e3401281a105460dcc12f818e802b07fc177836b04fa081c04d8309076600541a4804b0a46149c28984f503ee015c2b8853b0c3602b430b404b89f60c642f14015870a09dc14b8295063e017c12c815a800f005413a804b000e0bba025c2070136179c31c85af0c8a191c31f85f70baa0ee434285410365001e003802f87ca189c179860a800f001c103809b005e0d24276852508e206da017c461004b0dc40678170800f16042a585eb0c86001c324401584ee0a5c0ff82e904fa1184103809b02a20dc2002c009081a102400283850096018c03f8025005e1a3c1b0815d04520b741c6801480c7067414081a8800b0c0420684090136036c02583850012025c13a8063000a0354162810d0132048c069401d8bca00742e140ad87461a8c34183b907a20f3c056828f025904962f1801d0b81034e06d809b0d1e0d9c1b0810b071e068c1db81ab0aca0d941a4831e813306740d2836106aa0264067c2a3071902661aa80cf06e1018e02583850812) (ReplayFast.packedGroup 6 0x30203cc3fb02d500f601e85f680e7041c2d74071816218e202fc403005d0126204802e80871034017403f882200ba01ac01900360602019c0cd017d00be017862c805b08dc024402984f608fc1734003800601ca00bc22f03d5000e03880030c72100403c4003800e000c1ff80788007023c0388647077216bc304827f009e0f5c001862d08061044021818b0c8a035404d85e70c62138416983a300fa0af419c85f7012a00d42ea400380e2191c027827f0a72182404783910612000c32280d50826026c00b8631031e031401980ff011a003402f838b02120b8c04182de80070c2404780710c8e0ee430483d7005218c428780b3057a19f42918527000613d41ca83ce805301c420285e7082a0a0c04783b90b5e013c13f85390a8e0b2c1eb833f05a609d41c08029018a049c04485f7044202bc291852b091611d401f815103ce00b2044c20901e100a6027814f00e210142f383ff05060a1c1c88077016a00a42e2845d01ca0222047c0710c7d00fe038854707b6076c0ec808f0122044c088803e805b00b41f84099801a0b5204ac4450a4102262fb863f0c72151c1eb86470116008434281290a4602a427480ac80730b8405e80388047008c0c04035806a0a22007c243001d01e600280d480e30fa4002820480d302ec1c3404181a61722017c601060e164a010c0410c71000e03483ff0c8e10142f3836b0a1e18b42a3848b091a13a41cd828d073e18241d38287050a000c017817b0a4e14a427a84e500420c94187809903bd008615e830306da01c4048808f016e0082038c1dd03be029c04c406987fe191c1b5850f07ba0df41bf867d0a4612340018608805f13a4246842508560f741ef822d04560e7c189803e800718b431882c3057a00bc32283ff0c8e01a400186d1074a0a0c0aa84f280d30e9c09784f309e213a4331839b07ba1092017c3a30a1a04341e783d9005e13ca001c2c30a8e10141ff85e70c8e02a4001828500d20c9418983df07c20b2433e8149012a148c053809f0d6d01a60348099011210ac0be85230916077a001c317062a000c1928070809b01e403440218042013201fc021007e045205fc03f004208ca05bc03f0042035a054c03f0042040a051c021007e02a2001c03f0005014601f8050813f00fc01086c88133008401f852e812b00fc2344089807e085203dc03f0042192a03cc021007e1212016c021005901c6010847c80d70084235406980421192033c3c105a9016e1ac835d001501661ac8166807f158c2a683070aa500de13c838f05be027c17140218ada15f41838566800301c401080010c85008601b801b000201c40ad84b90a2607bc1f6841502ee049404d863f0ac2166401082cf083600fc0e382ff00d604c414883050d7900fe01b8513059e04c41f681ef08360a4400d815b01da04d201bc00103de0fb425c8183032618fa000c07102b6122c25c851303de0fb420a817701360b3c20d86a301de0a4400082cb006e0cb401f8183031200642368481092212cc0448058807f000428983ed03de01c420a809b08360c8425c8177007e009c16a8065027a061201fc0370916144c1f681ef00e2105404d86a301de106c167829102b60cb400d84810966019c186849f00020c8425c8177096a01e401081710b9500de00082cb0a260fb40f78071082a026c20d82cf052203bc0ad84b900b601ec00d8037038a0c04353836b0d7900de02d807b03ae05fc20a851300e2026c1f681ef083600fc07786a3091600da02dc4150a2601c404d82cf07420fb40f7841b0642000416584b902ee18b407a86b2807f026c013805a8003144c0388415013605fc0eb803f0002016e316840d04cd000601f851300e2105404d80ef07da07bc351841b0916009c03d80010c3a008401bc0370146050403380e90c0612c201bc01b0a2601c420a809b059e0fb40f7841b052203bc351815b091605dc2368481016e125c24f84b3096a03ec033805b00d1000603d801b004e144c038841501360b3c1f681ef08360a4407786a302b6122c25c8177017e02642408493095a127c0338037030a071407d800100d303a417540378a2602fc1f681ef08360b3c2458177059a01a425a8095018e00da03dc3ed03de12e40bf8183038a041a01bc07b052600dc095403f8a260fb40f78071082a026c20d82cf052203bc351815b091612e40bb830904260cb401f861d0a76155c236848108fa009c24884b3004203b40c18189038e0162076c51307da07bc20d832d059e0a440ad848b02ee0634076406783de05dc0ed8141029a019a076c0b7096901c603880ed027b166c0e185ae81db12e40f783ed02ee061403280710c7e102428980ed0746107419082d5007d03b60c88071897207bc1f681770a2601c40ca818500ca102420a840701da106c19082d5027906560e384070b2d064e0e3859880e30fb40f7851300e2054a0c8c4070c710636186800301d2050205bc131016e01e201bc0370129056e0c6857c81eb01940c480f502b506360c88321032606342b884b903de0fb435f41918a26064432e4193838e159a0c8c4490af506362be82ff0acd011e023841682e31a2c2d941618996050a09ec62b06521852038c4490d450166038800100b104e61de834f04b904de12b820d04ae03fc0ca825701fe0d1c07c82d1070d04d6196847c8243)) (q (ReplayFast.packedGroup 6 0x17dc055863f0b8a0004268800d09e6002432380490a8e0294304800b014e18e405485170a2212ec23b801f0b5e01c40b683d50cbe0eec12a82bb00f6008c035400b800e002420386468013001c2d780090016103c2f3400b800e18fc00185f70b8a021c00081228013001c0438003004201c2003c0a10012001c005840b00d100260038009011205d400181c1014a02ac039812d0a1611d428084bf0a06122c25c8085004e014c056809303ca05a409f84668017001c00480890006070405280ab00e604b42808663010a009c21082230336022c20780988013000c0e080a50156001c032812d0a02198c28484f5004e00c4001800900d2003c02a81d501060164040400980ca01cc0018085015610840488009081e022c02d80570cfa05b403a83d3069201bc15b81210171002600180ab0119001e0038003038202ac052800902a6002c281812c8017000c0558513000204cc012800b0816103c1f9400b8bd6101c2f140098012054c00381f50006070401380ab014a04b404e85030a02142c19685130972198c23a80ef006a030c03e801a8013000c0e0803f0092001c0fa802701560294096850308e212e4000804b006a17942f583a30146010c09d4007807a000e001801700c616ba001c0190602001c06d82070006013c11a8059005e103c090802b0016042c0d4804d07820cf41a08119012a078429c801100c1000e02780070602036c103802f00060164090800b021603640ac80370d9e06a403f82dd001200e40b78066800f001c00b85af0076075c02283010136191c31f85c50a8e021c12780a50c12011c0168619065200cc20780a70c7202bc0a1810d00260d3c1a8851909ea1b7c00a816500a202fc0358175008100ce1d582bb021900b600b8609010e0164207802b005a029c31c8033032e074402e834900720b7c170806704f203dc075811b03c1017600b863f010e029435080970642058c16a826104c60dbc01c403380b200b401581d7002e18fc043824f014a1754090800b028a042c0d4804d0642043400986a1057200ca026c2d50d62027c08f805c808f005c323803b081e0082022c03f0077026c00b80a5058900c6179805e802f005c00cc301000e116c1ad805905be037c00580dd01cd005e00b8065060e01da00bc007008a08140238153009a026c01d80a5020205d4013812d0062140c28085130972198c25f80ef0032005c065801a809b0814023830102a6026c0528059024204b40058503028a144c00080ef021e0134183809b014a183429b85dd0036103c1a8817304b90136296859f0b12006c207835100da0972023c301009e00be017808f00720b5200dc139008e013200cc019003601e429a406380c619e42e240af82c2109204fc1e10d9a0b52001c003013d02b600180ce80af000c02b408d80060232055c0030191026e001809a8153000c13340a58006035204cc003028d024e00181788123000c230408b800618ea044c0030bad021e0018644810b000c2fc40838006118a03bc0030b3901ce001864080df000c319406980061922032c0030c15017e001862680b7000c2d84053800617a2025c5130002106422685da808f0eac1958046808307e4198806f02b900c60fc809d0156024a001c301009e000c22e833f05a600c413a8040808b018c039404181f2022201cc059007100a60df859a8007013c1ff808b0005008e0bb81ed014a0612001c0030601007e0488156801b0874153400387fe001c0a7833f05a6000c090800d075a014c1b9840100b60d6408581d5034e068c16e804480070ffc103800d0052007c3238007029e010420085c50b3617542fb86390046012c0108003010d010600685c50bee079402f402988020cfc00382d3001a053c032820700521014123803d00a603441d68373069201dc2808663009601a4020407782960fa4102406980d217aa025c04b00b20d2401c406983ca024a006c00d020a0d14034400d826e0c040038083029e01dc09082d301c6014c1b9805b0d620264084800c80a70a5c02940838602053c03b80c501fe11fa034c10504060ec413a806905b101e60ba8186808b057c10c4029808a06e401485c480bf10142f3404583721752015c1fb03fa0312011c3a105e2008c053864500f218641ff8647067e18fc202805f0bce02a431280db069a02b402285af05a6053c3588275011217dc01580830b8a00340428248815b02a42d783ff01b6191c19f863f05a6053c358827506ce02242fb80830b8a003408484d501320f2a054c3ff0c8e008419f863f00b2053c090800b05a61ac4032810b04ea02242fb80990b8a07940bb85af037a054426984cf0976198c0c283d7015d0266006818f01e6045c0624081892a02040d240798596013a011c04f01520bc40538645067e1ac416982750046041404c80fd08fd008e05480a70c8a0bc431c83ff0c8e18fc103801f0116066c29284bb0baa17dc260852b08ea148c24585c5023a05d403c814f00ca10142f381e502a2008c0ec40a985e20e840538645067e12840444029835e166a007c00f078e07a401440a78c720e8c31f40a18b7608042e2409f8612104a008c30900210256184828a805f0d4c017408f866a00ba046c0d5085d012e172804a8107111c050404787ca011a018c03101c1014e02982c080ab07a402a407d888e) (ReplayFast.packedGroup 0 0x28003000e17142fb8029000e0024323840b000e021c001801d0bce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398691 : (runProg 5 (evenMask 217) (s2398691,get4 s2398691 0) p2398691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h76 h114 h115 h116 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u115 (R u114 Z2674 114) 115) 116)
  have u124 := (R u116 (R u115 (R u114 Z2675 114) 115) 116)
  have u100 := (R u116 (R u115 (R u114 Z2676 114) 115) 116)
  have u84 := (R u116 (R u115 (R u114 Z2677 114) 115) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398691 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1513,(R u125 (R u121 Z3136 121) 125),(R Z4104 u100 100)⟩,⟨Z519,Z1857,Z3378,Z519⟩,⟨Z898,(R u44 Z2240 44),Z3858,Z898⟩,⟨Z1290,(R u116 (R u114 Z2579 114) 116),Z4013,Z1290⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1538,Z3211,Z4127⟩,⟨(R u6 Z638 6),(R u7 Z1978 7),Z3498,(R u6 Z638 6)⟩,⟨Z1043,Z2329,Z3881,Z1043⟩,⟨Z1365,Z2753,(R Z4032 u84 84),Z1365⟩⟩,⟨⟨(R u71 Z310 71),Z1569,Z3270,(R Z4163 u120 120)⟩,⟨Z686,(R (R Z2060 u100 100) u120 120),Z3575,Z686⟩,⟨(R u70 Z1103 70),Z2368,Z3924,(R u70 Z1103 70)⟩,⟨Z1388,(R Z2829 u51 51),Z4058,Z1388⟩⟩,⟨⟨(R u65 Z405 65),Z1634,(R (R Z3312 u120 120) u124 124),(R u65 Z405 65)⟩,⟨Z781,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3756,Z781⟩,⟨Z1158,Z2419,(R Z3971 u120 120),Z1158⟩,⟨(R Z1475 u89 89),(R u57 Z2928 57),Z4080,(R Z1475 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1522,(R u125 (R u121 Z3143 121) 125),(R (R Z4110 u100 100) u124 124)⟩,⟨(R u44 Z543 44),(R Z1901 u69 69),Z3385,(R u44 Z543 44)⟩,⟨(R u115 Z939 115),Z2276,Z3862,(R u115 Z939 115)⟩,⟨Z1294,(R u116 (R u115 Z2627 115) 116),(R Z4018 u76 76),Z1294⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1547,(R Z3234 u61 61),Z4131⟩,⟨(R u6 Z648 6),(R u71 Z1997 71),Z3510,(R u6 Z648 6)⟩,⟨(R u6 Z1063 6),Z2335,Z3885,(R u6 Z1063 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2762,(R Z4037 u84 84),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1583,Z3275,Z4167⟩,⟨(R u7 Z701 7),(R u57 Z2083 57),Z3596,(R u7 Z701 7)⟩,⟨(R u7 Z1120 7),Z2382,(R Z3934 u124 124),(R u7 Z1120 7)⟩,⟨Z1393,(R u115 Z2850 115),Z4062,Z1393⟩⟩,⟨⟨Z431,(R u65 Z1670 65),Z3319,Z431⟩,⟨(R u1 Z798 1),(R u44 Z2224 44),Z3803,(R u1 Z798 1)⟩,⟨Z1176,Z2433,(R Z3980 u76 76),Z1176⟩,⟨Z1485,(R u57 Z2950 57),Z4088,Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1528,(R u125 (R u121 Z3150 121) 125),Z4114⟩,⟨Z596,(R u6 Z1925 6),Z3417,Z596⟩,⟨Z1013,(R Z2297 u61 61),Z3873,Z1013⟩,⟨(R (R Z1318 u89 89) u122 122),Z2700,(R Z4022 u76 76),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z278 70),Z1553,(R u125 Z3252 125),(R Z4144 u124 124)⟩,⟨(R u70 Z664 70),(R u71 Z2003 71),Z3521,(R u70 Z664 70)⟩,⟨(R u6 Z1076 6),Z2348,(R Z3905 u84 84),(R u6 Z1076 6)⟩,⟨Z1379,(R u114 Z2796 114),(R Z4046 u84 84),Z1379⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1609,Z3279,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z717 71),Z2161,Z3615,(R u71 Z717 71)⟩,⟨(R u7 Z1127 7),Z2398,(R Z3945 u84 84),(R u7 Z1127 7)⟩,⟨(R (R (R Z1425 u76 76) u84 84) u124 124),(R Z2881 u52 52),Z4072,(R (R (R Z1425 u76 76) u84 84) u124 124)⟩⟩,⟨⟨Z443,(R u114 Z1725 114),Z3333,Z443⟩,⟨(R u65 Z830 65),(R u44 Z2230 44),Z3826,(R u65 Z830 65)⟩,⟨(R (R Z1212 u84 84) u120 120),(R Z2482 u108 108),Z3993,(R (R Z1212 u84 84) u120 120)⟩,⟨Z1490,(R Z2972 u50 50),Z4092,Z1490⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1534,(R Z3180 u61 61),(R Z4120 u124 124)⟩,⟨Z619,(R u70 Z1946 70),Z3472,Z619⟩,⟨Z1032,(R u125 Z2305 125),Z3877,Z1032⟩,⟨Z1344,(R Z2721 u61 61),(R (R Z4028 u76 76) u120 120),Z1344⟩⟩,⟨⟨(R u7 Z297 7),Z1563,Z3265,(R Z4159 u124 124)⟩,⟨(R u70 Z674 70),Z2017,Z3564,(R u70 Z674 70)⟩,⟨(R u70 Z1093 70),Z2360,(R Z3916 u100 100),(R u70 Z1093 70)⟩,⟨Z1384,Z2808,Z4050,Z1384⟩⟩,⟨⟨(R u1 Z373 1),Z1623,Z3293,(R u1 Z373 1)⟩,⟨(R u71 Z730 71),(R (R Z2168 u105 105) u122 122),Z3677,(R u71 Z730 71)⟩,⟨(R u71 Z1152 71),Z2413,Z3958,(R u71 Z1152 71)⟩,⟨(R Z1450 u61 61),(R u57 Z2916 57),Z4076,(R Z1450 u61 61)⟩⟩,⟨⟨(R Z468 u76 76),(R u115 Z1786 115),Z3372,(R Z468 u76 76)⟩,⟨Z856,(R u44 Z2235 44),Z3835,Z856⟩,⟨(R u57 Z1229 57),(R Z2486 u108 108),Z4005,(R u57 Z1229 57)⟩,⟨Z1500,(R u57 Z3011 57),Z4100,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1514,(R u125 (R u121 Z3137 121) 125),(R Z4105 u100 100)⟩,⟨(R Z521 u76 76),Z1860,Z3380,(R Z521 u76 76)⟩,⟨(R Z921 u51 51),(R u44 Z2241 44),Z3859,(R Z921 u51 51)⟩,⟨Z1291,(R u116 (R u114 Z2580 114) 116),(R (R Z4015 u76 76) u84 84),Z1291⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1541,Z3231,(R Z4128 u120 120)⟩,⟨(R u6 Z642 6),(R u71 Z1988 71),Z3500,(R u6 Z642 6)⟩,⟨(R Z1054 u69 69),Z2332,Z3882,(R Z1054 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2755,(R Z4033 u84 84),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z311 71),Z1578,Z3271,(R Z4164 u120 120)⟩,⟨(R u7 Z694 7),(R (R Z2063 u100 100) u120 120),Z3589,(R u7 Z694 7)⟩,⟨Z1105,Z2371,Z3930,Z1105⟩,⟨Z1389,(R u115 Z2844 115),(R Z4059 u120 120),Z1389⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1635,(R (R Z3316 u120 120) u124 124),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z786 u76 76),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3758,(R Z786 u76 76)⟩,⟨Z1163,Z2421,(R Z3973 u124 124),Z1163⟩,⟨Z1481,(R (R u57 Z2929 57) u61 61),Z4085,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1523,(R u125 (R u121 Z3144 121) 125),(R Z4111 u100 100)⟩,⟨(R u44 Z545 44),(R Z1902 u69 69),Z3386,(R u44 Z545 44)⟩,⟨(R u115 Z942 115),Z2280,Z3864,(R u115 Z942 115)⟩,⟨Z1295,(R u116 (R u115 Z2630 115) 116),(R Z4019 u76 76),Z1295⟩⟩,⟨⟨Z161,Z1549,(R Z3235 u61 61),Z4135⟩,⟨(R u6 Z651 6),(R u71 Z1999 71),Z3512,(R u6 Z651 6)⟩,⟨(R u6 Z1067 6),Z2337,Z3886,(R u6 Z1067 6)⟩,⟨Z1375,Z2767,(R Z4038 u84 84),Z1375⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1584,Z3276,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z704 7),Z2117,Z3610,(R u7 Z704 7)⟩,⟨(R u7 Z1122 7),Z2385,Z3937,(R u7 Z1122 7)⟩,⟨Z1394,(R Z2856 u120 120),Z4063,Z1394⟩⟩,⟨⟨Z433,(R u65 Z1673 65),Z3320,Z433⟩,⟨(R u1 Z802 1),(R u44 Z2225 44),Z3806,(R u1 Z802 1)⟩,⟨Z1178,Z2435,(R Z3981 u84 84),Z1178⟩,⟨Z1486,(R u57 Z2952 57),Z4089,Z1486⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1529,(R u125 Z3155 125),Z4115⟩,⟨Z599,Z1926,Z3441,Z599⟩,⟨Z1019,(R Z2299 u61 61),Z3874,Z1019⟩,⟨(R (R Z1319 u89 89) u122 122),Z2707,(R Z4023 u76 76),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z279 70),Z1555,(R u125 Z3253 125),Z4145⟩,⟨(R u70 Z667 70),(R u71 Z2004 71),Z3524,(R u70 Z667 70)⟩,⟨Z1079,Z2351,Z3907,Z1079⟩,⟨Z1380,(R u114 Z2797 114),(R Z4047 u84 84),Z1380⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1610,Z3281,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z723 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3616,(R u71 Z723 71)⟩,⟨(R u7 Z1129 7),Z2409,(R Z3955 u100 100),(R u7 Z1129 7)⟩,⟨(R (R (R Z1426 u76 76) u84 84) u124 124),(R Z2884 u52 52),(R Z4073 u120 120),(R (R (R Z1426 u76 76) u84 84) u124 124)⟩⟩,⟨⟨Z454,(R u114 Z1727 114),Z3335,Z454⟩,⟨(R (R Z840 u89 89) u113 113),(R u44 Z2231 44),Z3827,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1214 u84 84) u120 120),(R Z2483 u108 108),Z3995,(R (R Z1214 u84 84) u120 120)⟩,⟨Z1491,(R u57 Z3000 57),Z4097,Z1491⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1535,(R Z3181 u61 61),Z4121⟩,⟨(R Z627 u69 69),(R u70 Z1949 70),Z3488,(R Z627 u69 69)⟩,⟨Z1035,(R u125 Z2318 125),Z3878,Z1035⟩,⟨Z1345,(R Z2722 u61 61),(R (R Z4029 u76 76) u124 124),Z1345⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1565,Z3266,Z4160⟩,⟨(R u70 Z676 70),Z2023,Z3566,(R u70 Z676 70)⟩,⟨(R u70 Z1095 70),Z2361,Z3917,(R u70 Z1095 70)⟩,⟨Z1385,Z2809,(R Z4051 u100 100),Z1385⟩⟩,⟨⟨(R u1 Z386 1),Z1625,Z3300,(R u1 Z386 1)⟩,⟨(R u71 Z732 71),(R (R Z2169 u108 108) u122 122),Z3690,(R u71 Z732 71)⟩,⟨(R u71 Z1153 71),Z2414,Z3959,(R u71 Z1153 71)⟩,⟨(R Z1451 u61 61),(R u57 Z2918 57),Z4077,(R Z1451 u61 61)⟩⟩,⟨⟨(R Z469 u76 76),(R u115 Z1789 115),Z3373,(R Z469 u76 76)⟩,⟨(R Z868 u50 50),(R u44 Z2237 44),Z3837,(R Z868 u50 50)⟩,⟨(R u57 Z1234 57),(R Z2487 u108 108),(R Z4007 u120 120),(R u57 Z1234 57)⟩,⟨Z1509,(R u57 Z3012 57),Z4101,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1518,(R u125 (R u121 Z3138 121) 125),(R Z4108 u100 100)⟩,⟨(R Z522 u76 76),Z1866,Z3382,(R Z522 u76 76)⟩,⟨(R Z924 u51 51),(R u44 Z2242 44),Z3860,(R Z924 u51 51)⟩,⟨Z1292,(R u116 (R u114 Z2583 114) 116),(R Z4016 u76 76),Z1292⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1543,(R Z3232 u61 61),(R Z4129 u124 124)⟩,⟨(R u6 Z644 6),(R u71 Z1991 71),Z3501,(R u6 Z644 6)⟩,⟨(R Z1056 u69 69),Z2333,Z3883,(R Z1056 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2756,(R Z4035 u84 84),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z312 71),Z1579,Z3272,(R Z4165 u124 124)⟩,⟨(R u7 Z695 7),(R u57 Z2070 57),Z3591,(R u7 Z695 7)⟩,⟨Z1110,Z2372,(R Z3931 u120 120),Z1110⟩,⟨Z1390,(R u115 Z2845 115),(R Z4060 u124 124),Z1390⟩⟩,⟨⟨Z421,Z1637,Z3317,Z421⟩,⟨Z792,(R (R Z2221 u108 108) u123 123),Z3762,Z792⟩,⟨Z1170,Z2425,(R Z3974 u124 124),Z1170⟩,⟨Z1482,(R u57 Z2947 57),(R Z4086 u120 120),Z1482⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1525,(R u125 (R u121 Z3148 121) 125),(R Z4112 u100 100)⟩,⟨Z580,(R u6 Z1915 6),Z3388,Z580⟩,⟨(R Z976 u52 52),Z2283,Z3866,(R Z976 u52 52)⟩,⟨Z1312,(R u115 Z2639 115),(R (R Z4020 u76 76) u100 100),Z1312⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1550,(R u125 Z3240 125),(R Z4137 u124 124)⟩,⟨(R u6 Z653 6),(R u71 Z2000 71),Z3517,(R u6 Z653 6)⟩,⟨(R u6 Z1071 6),Z2339,(R Z3903 u76 76),(R u6 Z1071 6)⟩,⟨Z1376,Z2768,(R (R Z4044 u84 84) u120 120),Z1376⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1586,Z3277,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z706 7),Z2124,Z3613,(R u7 Z706 7)⟩,⟨(R u7 Z1124 7),Z2394,(R Z3943 u76 76),(R u7 Z1124 7)⟩,⟨Z1395,Z2863,Z4064,Z1395⟩⟩,⟨⟨Z437,(R (R Z1687 u105 105) u113 113),Z3321,Z437⟩,⟨(R u1 Z804 1),(R u44 Z2226 44),Z3823,(R u1 Z804 1)⟩,⟨Z1181,Z2459,(R Z3991 u100 100),Z1181⟩,⟨Z1487,(R u57 Z2953 57),(R Z4090 u100 100),Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1530,Z3158,Z4118⟩,⟨(R Z602 u5 5),(R u70 Z1938 70),Z3443,(R Z602 u5 5)⟩,⟨(R Z1027 u5 5),(R Z2300 u61 61),Z3875,(R Z1027 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2710,(R Z4024 u76 76),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1561,(R Z3262 u123 123),Z4146⟩,⟨(R u70 Z670 70),Z2005,Z3534,(R u70 Z670 70)⟩,⟨(R u70 Z1086 70),Z2356,Z3909,(R u70 Z1086 70)⟩,⟨Z1381,(R Z2803 u120 120),Z4048,Z1381⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1613,Z3282,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z726 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3619,(R u71 Z726 71)⟩,⟨(R u71 Z1142 71),Z2410,(R Z3956 u100 100),(R u71 Z1142 71)⟩,⟨(R (R (R Z1427 u76 76) u84 84) u124 124),(R Z2885 u52 52),(R Z4074 u124 124),(R (R (R Z1427 u76 76) u84 84) u124 124)⟩⟩,⟨⟨Z457,(R u114 Z1736 114),Z3339,Z457⟩,⟨Z845,(R u44 Z2232 44),Z3829,Z845⟩,⟨(R u57 Z1220 57),(R Z2484 u108 108),Z3997,(R u57 Z1220 57)⟩,⟨Z1494,(R u57 Z3002 57),(R Z4098 u120 120),Z1494⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1536,(R Z3183 u61 61),Z4122⟩,⟨(R Z628 u69 69),(R u70 Z1951 70),Z3491,(R Z628 u69 69)⟩,⟨Z1037,(R u125 Z2322 125),Z3879,Z1037⟩,⟨Z1354,(R Z2724 u61 61),(R Z4030 u76 76),Z1354⟩⟩,⟨⟨(R u71 Z308 71),Z1566,Z3268,Z4161⟩,⟨(R u70 Z677 70),Z2028,Z3570,(R u70 Z677 70)⟩,⟨(R u70 Z1100 70),Z2366,Z3918,(R u70 Z1100 70)⟩,⟨Z1386,Z2814,Z4052,Z1386⟩⟩,⟨⟨(R u65 Z396 65),Z1626,Z3306,(R u65 Z396 65)⟩,⟨Z760,Z2214,Z3735,Z760⟩,⟨(R u71 Z1155 71),Z2415,Z3960,(R u71 Z1155 71)⟩,⟨(R Z1453 u61 61),(R u57 Z2920 57),(R Z4078 u100 100),(R Z1453 u61 61)⟩⟩,⟨⟨Z513,(R Z1794 u100 100),Z3375,Z513⟩,⟨(R u114 Z880 114),(R u44 Z2238 44),Z3849,(R u114 Z880 114)⟩,⟨(R u57 Z1235 57),(R u57 Z2505 57),(R Z4009 u124 124),(R u57 Z1235 57)⟩,⟨Z1510,(R Z3074 u52 52),(R Z4102 u100 100),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1519,(R u125 (R u121 Z3142 121) 125),(R (R Z4109 u100 100) u120 120)⟩,⟨Z528,Z1869,Z3384,Z528⟩,⟨(R u115 Z937 115),(R u44 Z2243 44),Z3861,(R u115 Z937 115)⟩,⟨Z1293,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z4017 u76 76),Z1293⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1544,(R Z3233 u61 61),Z4130⟩,⟨(R u6 Z647 6),(R u71 Z1993 71),Z3505,(R u6 Z647 6)⟩,⟨Z1057,Z2334,Z3884,Z1057⟩,⟨(R (R Z1372 u89 89) u123 123),Z2757,(R (R Z4036 u84 84) u100 100),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z313 71),Z1582,Z3273,(R Z4166 u124 124)⟩,⟨(R u7 Z700 7),(R u57 Z2081 57),Z3593,(R u7 Z700 7)⟩,⟨(R u7 Z1116 7),Z2374,(R Z3933 u124 124),(R u7 Z1116 7)⟩,⟨Z1391,(R u115 Z2849 115),Z4061,Z1391⟩⟩,⟨⟨Z424,Z1638,Z3318,Z424⟩,⟨(R u1 Z795 1),(R (R Z2222 u105 105) u123 123),Z3763,(R u1 Z795 1)⟩,⟨Z1172,Z2427,(R Z3979 u76 76),Z1172⟩,⟨Z1484,(R u57 Z2949 57),(R Z4087 u124 124),Z1484⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1526,(R u125 (R u121 Z3149 121) 125),Z4113⟩,⟨Z590,(R u6 Z1920 6),Z3390,Z590⟩,⟨(R Z977 u52 52),Z2285,Z3868,(R Z977 u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R u115 (R Z2646 u113 113) 115) u123 123),(R Z4021 u76 76),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z277 70),Z1552,(R u125 Z3251 125),(R Z4143 u120 120)⟩,⟨(R u70 Z661 70),(R u71 Z2002 71),Z3519,(R u70 Z661 70)⟩,⟨(R u6 Z1073 6),Z2346,(R Z3904 u76 76),(R u6 Z1073 6)⟩,⟨Z1378,(R u114 Z2786 114),(R (R Z4045 u84 84) u124 124),Z1378⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1587,Z3278,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z714 71),(R u44 Z2130 44),Z3614,(R u71 Z714 71)⟩,⟨(R u7 Z1126 7),Z2396,(R Z3944 u76 76),(R u7 Z1126 7)⟩,⟨Z1402,(R Z2880 u52 52),(R Z4065 u100 100),Z1402⟩⟩,⟨⟨Z440,Z1694,Z3328,Z440⟩,⟨(R u1 Z811 1),(R u44 Z2229 44),Z3825,(R u1 Z811 1)⟩,⟨Z1191,Z2471,(R Z3992 u100 100),Z1191⟩,⟨Z1488,(R u57 Z2956 57),Z4091,Z1488⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1531,(R Z3179 u61 61),(R Z4119 u120 120)⟩,⟨Z610,(R u70 Z1944 70),Z3446,Z610⟩,⟨Z1031,(R Z2302 u61 61),Z3876,Z1031⟩,⟨Z1322,Z2719,(R Z4027 u76 76),Z1322⟩⟩,⟨⟨(R u7 Z295 7),Z1562,Z3264,(R Z4158 u120 120)⟩,⟨(R u70 Z673 70),Z2011,Z3563,(R u70 Z673 70)⟩,⟨(R u70 Z1091 70),Z2358,(R Z3915 u100 100),(R u70 Z1091 70)⟩,⟨Z1382,Z2806,Z4049,Z1382⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1614,Z3284,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z727 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3620,(R u71 Z727 71)⟩,⟨(R u71 Z1150 71),Z2412,Z3957,(R u71 Z1150 71)⟩,⟨Z1428,(R u57 Z2914 57),Z4075,Z1428⟩⟩,⟨⟨Z466,(R Z1741 u100 100),Z3341,Z466⟩,⟨Z847,(R u44 Z2233 44),Z3830,Z847⟩,⟨(R u57 Z1223 57),Z2485,Z4000,(R u57 Z1223 57)⟩,⟨Z1499,(R u57 Z3003 57),(R Z4099 u124 124),Z1499⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1537,(R Z3210 u122 122),Z4124⟩,⟨(R Z630 u69 69),(R u7 Z1967 7),Z3495,(R Z630 u69 69)⟩,⟨Z1041,(R Z2324 u105 105),Z3880,Z1041⟩,⟨Z1356,(R Z2726 u61 61),(R Z4031 u76 76),Z1356⟩⟩,⟨⟨(R u71 Z309 71),Z1567,Z3269,(R (R Z4162 u120 120) u124 124)⟩,⟨(R u70 Z679 70),Z2033,Z3572,(R u70 Z679 70)⟩,⟨(R u70 Z1102 70),Z2367,Z3920,(R u70 Z1102 70)⟩,⟨Z1387,Z2815,Z4053,Z1387⟩⟩,⟨⟨(R u65 Z399 65),Z1632,(R (R Z3311 u120 120) u124 124),(R u65 Z399 65)⟩,⟨Z775,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3746,Z775⟩,⟨(R u71 Z1156 71),Z2416,Z3964,(R u71 Z1156 71)⟩,⟨(R Z1454 u61 61),(R u57 Z2921 57),Z4079,(R Z1454 u61 61)⟩⟩,⟨⟨Z516,Z1852,Z3376,Z516⟩,⟨(R u114 Z889 114),(R u44 Z2239 44),Z3854,(R u114 Z889 114)⟩,⟨Z1269,(R u57 Z2506 57),(R Z4010 u124 124),Z1269⟩,⟨Z1512,(R u125 (R u121 Z3132 121) 125),(R Z4103 u100 100),Z1512⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2398691 ok2398691)
