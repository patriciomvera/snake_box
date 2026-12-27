import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1091938 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139650460008506) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446957) (lf 132506252353743) (lf 16712007896)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 1810525) (lf 3522841)) (node (lf 10805829787) (lf 140200551833775) (lf 1013430876934635680) (lf 3539303)) (node (lf 8486322024707295297670) (lf 48933166964805) (lf 1080994218401956012) (lf 92369177608216))) (node (node (node (lf 188423) (lf 13422592072) (lf 188423) (lf 188423)) (lf 12550824099) (lf 1540282755513507910) (lf 14093889002892771967038)) (node (lf 100615985504407) (lf 1548349) (lf 1008927827197264028) (lf 3424567)) (node (lf 106113677893785) (lf 869299194305052832) (lf 1071984270166999238) (lf 3416479)) (node (lf 58827831877675) (lf 8560262142083443753096) (lf 140203907735783) (lf 105564391079976))) (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 105015777091735) (lf 48934106603593) (lf 70926889394241)) (node (lf 119307280490633) (lf 106115557138589) (lf 69825364418591) (lf 3211591)) (node (lf 55528088969251) (lf 46734412161093) (lf 136905372803303) (lf 819205)) (node (lf 7315267629) (lf 14027432139) (lf 1974385) (lf 117659824472116))) (node (node (node (lf 1319057) (lf 138553498501216) (lf 1319057) (lf 1319057)) (lf 101717107974313) (lf 1794139) (lf 3178761)) (node (lf 981871590655615122) (lf 69823350956063) (lf 9371954918370892693662) (lf 3391835)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 1071986469458493610) (lf 15033491552)) (node (lf 91277957943850287122169894) (lf 14027448523) (lf 1085498367919390896) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 8855378520966094717072) (lf 136904768684216)) (node (lf 810733704834072708) (lf 1414164371881811994) (lf 53332555816989) (lf 3178789)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 15772442819) (lf 3285391)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 69826572574827) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 138551887888456) (lf 1237127) (lf 1237127)) (lf 103916265447573) (lf 122610110881991) (lf 17114710238)) (node (lf 118209782210711) (lf 35738221977645) (lf 53332690034767) (lf 3391803)) (node (lf 8265006124671624773776) (lf 5033730115) (lf 1071983720075411622) (lf 3441023)) (node (lf 129204361732267) (lf 58829979607107) (lf 140203773485287) (lf 123156577386536))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 828762948696850582) (lf 48934106505241) (lf 70926084087873)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 123710025195679) (lf 3408201)) (node (lf 99517413499043) (lf 109964384813188) (lf 136905372803241) (lf 16107217008)) (node (lf 11611234469) (lf 14027432133) (lf 62129454063665) (lf 128654940913716))) (node (node (node (lf 1812127763) (lf 16107044964) (lf 1812127763) (lf 1812127763)) (lf 101717107875993) (lf 122610379350171) (lf 3195149)) (node (lf 10805813403) (lf 106115691405487) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 100616656707747) (lf 118211393167559) (lf 62129722712165) (lf 15704580202)) (node (lf 16040468655) (lf 13893198023) (lf 1859763) (lf 139650191573046)))) (node (node (node (node (lf 73733) (lf 131954281152576) (lf 73733) (lf 73733)) (lf 8855301943827363070096) (lf 14698602707) (lf 16980476092)) (node (lf 47830433718291) (lf 105015911276715) (lf 53332555767837) (lf 3457321)) (node (lf 14966841503) (lf 70922862469153) (lf 13134568226422339960868) (lf 3457393)) (node (lf 128104984289445) (lf 128107668906183) (lf 62129856897103) (lf 10201366552))) (node (node (node (lf 79790579942186610048679940) (lf 15033172052) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 828761849185206420) (lf 122609976533143) (lf 70927023841393)) (node (lf 7896026205551422750854) (lf 106115557187741) (lf 69825498701903) (lf 3408193)) (node (lf 15235063971) (lf 15235326147) (lf 57731273498665) (lf 11275378728)) (node (lf 102816082649251) (lf 129207314784459) (lf 140203773485231) (lf 131952670539816))) (node (node (node (lf 1695903) (lf 14630551642) (lf 1695903) (lf 1695903)) (lf 35737953558581) (lf 53332287234073) (lf 3219847)) (node (lf 50031738724379) (lf 1564735) (lf 122610245099727) (lf 3195211)) (node (lf 810742502000967812) (lf 43435608825923) (lf 61030211084363) (lf 11275395112)) (node (lf 12685025453) (lf 15906480325) (lf 111225898279995991730552880) (lf 102266795671606))) (node (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (lf 106115288703129) (lf 122610245066907) (lf 3162383)) (node (lf 10805813397) (lf 140200686117047) (lf 106390194929469984315408416) (lf 3539297)) (node (lf 127005875314855) (lf 127007486173379) (lf 59930565189677) (lf 17046757502)) (node (lf 12819226791) (lf 16040845519) (lf 991317) (lf 117660227125306)))) (node (node (node (node (lf 1220741) (lf 13422461000) (lf 1220741) (lf 1220741)) (lf 12148170899) (lf 14698569875) (lf 2089087)) (node (lf 47832446984211) (lf 855787295844221082) (lf 139103053766861) (lf 3522863)) (node (lf 53328528777241) (lf 96718788228420168508112928) (lf 1612345848116068390) (lf 3252619)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 69826438324327) (lf 139648178307096))) (node (node (node (lf 7379382255801213173892) (lf 16107044948) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396149973103861798) (lf 999917878962077846) (lf 70927023743041)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 52232909938719) (lf 3522881)) (node (lf 15235113123) (lf 15235375299) (lf 62129454227529) (lf 688133)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 9372026984762366017710) (lf 102266661453876))) (node (node (node (lf 270353) (lf 126458870415456) (lf 270353) (lf 270353)) (lf 35737953542185) (lf 136904298930377) (lf 3449251)) (node (lf 120409073885339) (lf 35738356211759) (lf 140202699612319) (lf 3408215)) (node (lf 30239321546787) (lf 56630151028807) (lf 130307900137643) (lf 13422878792)) (node (lf 15906349229) (lf 5302214727) (lf 132507057856721) (lf 117659958689846))) (node (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 136901614280857) (lf 999920078253867162) (lf 3178773)) (node (lf 14832345237) (lf 105015911309471) (lf 1013431976714764496) (lf 3408231)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 139104127639757) (lf 1187924)) (node (lf 62125695688745) (lf 62128917192783) (lf 827477) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 123709085556937) (lf 16712007864)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084382990303170461848) (lf 53332555817045) (lf 3244315)) (node (lf 12819112095) (lf 140200551833759) (lf 15772475619) (lf 3359083)) (node (lf 1384489) (lf 40136939708425) (lf 1135039063399170220) (lf 98966247473176))) (node (node (node (lf 319495) (lf 126457259802696) (lf 319495) (lf 319495)) (lf 12550824083) (lf 1540282755513507862) (lf 14093889002892771967038)) (node (lf 118209782161559) (lf 35738222026805) (lf 1135030266232406172) (lf 3473719)) (node (lf 123708011454617) (lf 869299194036617376) (lf 1071984270166999206) (lf 3359103)) (node (lf 58827831894059) (lf 1663051) (lf 132507192058031) (lf 109962437656616))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 101717107859607) (lf 48934106603545) (lf 70926621089889)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 123710025195735) (lf 3227975)) (node (lf 55528357437477) (lf 55530505183301) (lf 136904835915977) (lf 1089636)) (node (lf 4094009381) (lf 13758980293) (lf 70926084202605) (lf 123157382692916))) (node (node (node (lf 1450129) (lf 139653010145376) (lf 1450129) (lf 1450129)) (lf 101717107974297) (lf 52233044189259) (lf 3211529)) (node (lf 1286173) (lf 69823216705591) (lf 9371950412022486253726) (lf 3490139)) (node (lf 56628003266595) (lf 113812943986883) (lf 1062978719843958954) (lf 819207)) (node (lf 11879702699) (lf 14027448519) (lf 1085498367650955440) (lf 128655075131446)))) (node (node (node (node (lf 1597587) (lf 12885721152) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 8855446076609906966672) (lf 2072701)) (node (lf 810733705035423876) (lf 105016045559963) (lf 68725718605909) (lf 3195173)) (node (lf 14966579355) (lf 1581121) (lf 15772442787) (lf 3375473)) (node (lf 128104447402149) (lf 99135754527527676485861384) (lf 62129856929871) (lf 10201235480))) (node (node (node (lf 1368199) (lf 139651399532616) (lf 1368199) (lf 1368199)) (lf 103915996881045) (lf 122610110881943) (lf 17114710206)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 69825498701915) (lf 3522875)) (node (lf 8265006124671490523280) (lf 1450199766641705027) (lf 1908841) (lf 3473791)) (node (lf 102815948431523) (lf 12175328513094859710530) (lf 131407411994831) (lf 11275108392))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 855785096552431766) (lf 53332287332425) (lf 3162371)) (node (lf 1269787) (lf 139100905971869) (lf 140202833862871) (lf 3424585)) (node (lf 99517413531813) (lf 112163408068740) (lf 136904835670185) (lf 16644087928)) (node (lf 12684992683) (lf 14832771277) (lf 111225898279995991999184976) (lf 131953475846196))) (node (node (node (lf 10134659219) (lf 16643981412) (lf 10134659219) (lf 10134659219)) (lf 136901614297257) (lf 121510733439179) (lf 3244301)) (node (lf 10537361557) (lf 140200686117051) (lf 106389051217826615441096736) (lf 3473761)) (node (lf 127004935774371) (lf 127007486189767) (lf 68727060930667) (lf 16107233392)) (node (lf 11745452199) (lf 16040714443) (lf 1728691) (lf 105565599039546)))) (node (node (node (node (lf 172037) (lf 136352327729216) (lf 172037) (lf 172037)) (lf 12282405043) (lf 14430134467) (lf 16980345020)) (node (lf 30238650343447) (lf 105015911276699) (lf 123709890977997) (lf 3522857)) (node (lf 1318945) (lf 96718788228421268288241712) (lf 1892455) (lf 3482023)) (node (lf 128104447385737) (lf 119310502125705) (lf 62129856897071) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 819284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 846776247694688404) (lf 999917878962176198) (lf 70927023841377)) (node (lf 1253401) (lf 139101174472891) (lf 69825498701855) (lf 3440961)) (node (lf 11476983971) (lf 13624729795) (lf 62129454243913) (lf 12080685108)) (node (lf 129204361715875) (lf 120410416439491) (lf 140203773452495) (lf 138549740404776))) (node (node (node (lf 1695919) (lf 138553095848026) (lf 1695919) (lf 1695919)) (lf 35737953558569) (lf 136904298930391) (lf 3227907)) (node (lf 50031738740763) (lf 35738356244535) (lf 140202699612375) (lf 3391821)) (node (lf 810742502202318980) (lf 47833655337027) (lf 61030211084331) (lf 12080021511)) (node (lf 15906250925) (lf 15906611405) (lf 111225898279994892218925104) (lf 105565330604086))) (node (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 122610245001371) (lf 3211535)) (node (lf 12684894365) (lf 140200686117039) (lf 123710025212065) (lf 3375461)) (node (lf 100617059360931) (lf 127008023044291) (lf 62129722662957) (lf 12080021521)) (node (lf 16040452263) (lf 8781650092566125297862) (lf 1024101) (lf 119859250413626)))) (node (node (node (node (lf 1351813) (lf 117661166649416) (lf 1351813) (lf 1351813)) (lf 12550856883) (lf 981902380672499858) (lf 1720445434923434078)) (node (lf 47832447049751) (lf 855787295844155546) (lf 139103053766813) (lf 3178801)) (node (lf 53330676293661) (lf 106115691421857) (lf 128108608643239) (lf 3449251)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 61030076833839) (lf 98967321215016))) (node (node (node (lf 7379454313395251101828) (lf 16643981396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1396149973103861782) (lf 999917328870719638) (lf 70927023611969)) (node (lf 84628054252200188107194376) (lf 139100906021037) (lf 69825364451407) (lf 3547567)) (node (lf 8338730055520019054755) (lf 8338874188302428700867) (lf 62129454227497) (lf 1089620)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 8855513644349823500462) (lf 105565196386356))) (node (node (node (lf 401425) (lf 128657893703776) (lf 401425) (lf 401425)) (lf 35737953542169) (lf 136904298930329) (lf 3482023)) (node (lf 120409073901723) (lf 35738356211743) (lf 140202699579599) (lf 3424599)) (node (lf 56627600613411) (lf 56630687899719) (lf 129207851638955) (lf 688135)) (node (lf 8707709976289488486564) (lf 7449731147) (lf 132507057856689) (lf 119858981978166))) (node (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 106115288604825) (lf 999920078253801626) (lf 3326231)) (node (lf 14832607389) (lf 140200551866551) (lf 1013431976714764448) (lf 3424615)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 139104127639725) (lf 15033573472)) (node (lf 62126769446959) (lf 53331750395977) (lf 827445) (lf 128655343566906))))) (node (node (node (node (node (lf 1335431) (lf 12885590080) (lf 1335431) (lf 1335431)) (lf 91882494649641645491191824) (lf 132506252353737) (lf 16711876792)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 53332555817037) (lf 3277083)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 15504007363) (lf 3391851)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877828) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 581639) (lf 128656283091016) (lf 581639) (lf 581639)) (lf 6863008549520194945170) (lf 1540279456911376406) (lf 1720444884026638398)) (node (lf 100615985488019) (lf 35738222026797) (lf 1826911) (lf 3506487)) (node (lf 7084274890716363292816) (lf 869298094524989600) (lf 1044962122311188646) (lf 3383707)) (node (lf 58827831861283) (lf 58829979623499) (lf 140203907735759) (lf 11274977320))) (node (node (node (lf 918828892453732484) (lf 14362116182) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552530086) (lf 53332287348809) (lf 70926621089857)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 123710025195727) (lf 3342663)) (node (lf 88255274414894044026257412) (lf 55531042054213) (lf 136904835915945) (lf 15436128358)) (node (lf 90673421238059478307651620) (lf 14832738507) (lf 62129856946225) (lf 12080414772))) (node (node (node (lf 1712273) (lf 15435874404) (lf 1712273) (lf 1712273)) (lf 136901614297269) (lf 1558297154291458122) (lf 3227913)) (node (lf 4093911069) (lf 69823216672799) (lf 1843297) (lf 3375457)) (node (lf 56628540137507) (lf 118210990497987) (lf 1071985919098699946) (lf 1106020)) (node (lf 11879702695) (lf 14966989007) (lf 1085497268139327664) (lf 131953610063926)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 139104127525053)) (node (lf 1237015) (lf 103916399648923) (lf 53332555767885) (lf 3375401)) (node (lf 12819095703) (lf 35738222010401) (lf 1053968771877191842) (lf 3408241)) (node (lf 128105521160359) (lf 119311039013063) (lf 62129856929839) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 14362001492) (lf 1630343) (lf 1630343)) (lf 846777897163571364) (lf 119311441649815) (lf 17114579134)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 53332690034719) (lf 3350935)) (node (lf 11208532131) (lf 13356277955) (lf 62129454243941) (lf 3506559)) (node (lf 129204227498147) (lf 120410416455883) (lf 131407411994799) (lf 126455112319016))) (node (node (node (lf 1695879) (lf 139652339056726) (lf 1695879) (lf 1695879)) (lf 855784546461073558) (lf 53332287332377) (lf 3187075)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 140202833862863) (lf 3457353)) (node (lf 774711505958748292) (lf 112163609419908) (lf 1080992019110232232) (lf 16912523388)) (node (lf 15906218155) (lf 15906513101) (lf 111225898279995991999184944) (lf 138550545711156))) (node (node (node (lf 10403094675) (lf 16912449636) (lf 10403094675) (lf 10403094675)) (lf 136901614297241) (lf 121510733439131) (lf 3260685)) (node (lf 12684861595) (lf 106115691372719) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 100617059377319) (lf 127008023060679) (lf 62129722712141) (lf 16644104312)) (node (lf 12819226795) (lf 14966972615) (lf 15168323762) (lf 109963645616186)))) (node (node (node (node (lf 303109) (lf 138551351017536) (lf 303109) (lf 303109)) (lf 12550840499) (lf 14430134419) (lf 139104060407996)) (node (lf 47830836387863) (lf 102816351084699) (lf 139103322218715) (lf 3457325)) (node (lf 53330676293663) (lf 96718788228421268288241696) (lf 1612349146718330950) (lf 3506545)) (node (lf 128104984289417) (lf 128106595147913) (lf 69826572574799) (lf 128653061865496))) (node (node (node (lf 110512261243017) (lf 15435874388) (lf 110512261243017) (lf 110512261243017)) (lf 846777897163456660) (lf 999917878962176150) (lf 70927023841345)) (node (lf 84628054144109948558278664) (lf 103916399665325) (lf 52232909938767) (lf 3473729)) (node (lf 12013854883) (lf 15235342531) (lf 62129454243881) (lf 12885991488)) (node (lf 129205167055019) (lf 129207314800843) (lf 140203773452463) (lf 139649252048936))) (node (node (node (lf 927837191354318982) (lf 139652607492186) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558553) (lf 136903762043081) (lf 3326211)) (node (lf 50031738707987) (lf 35738356244511) (lf 122610245099679) (lf 3391829)) (node (lf 1368103) (lf 56629748359235) (lf 1630363545496281162) (lf 12080701492)) (node (lf 12684992677) (lf 8707854109071898132676) (lf 132507192107241) (lf 109963377180726))) (node (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 101716973658265) (lf 120410684874907) (lf 3260687)) (node (lf 14832378013) (lf 140200686117023) (lf 123710025179297) (lf 3424613)) (node (lf 127005338427555) (lf 127008023109831) (lf 110016824868412175078228012) (lf 12080783412)) (node (lf 16040583343) (lf 1712209) (lf 1024085) (lf 123157785346106)))) (node (node (node (node (lf 1613957) (lf 119860189937736) (lf 1613957) (lf 1613957)) (lf 12282388643) (lf 12544200349672429617172) (lf 1720445434923434046)) (node (lf 84023517546408279781031942) (lf 846779546229620890) (lf 139103322218701) (lf 3359031)) (node (lf 53330676293657) (lf 869299194305118384) (lf 131407277777095) (lf 3187075)) (node (lf 1400875) (lf 8560262138234951729288) (lf 69826438291535) (lf 100066832859176))) (node (node (node (lf 9887797121271134814212) (lf 16912449620) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1396146674501730326) (lf 1777753) (lf 70926889525345)) (node (lf 119307280507029) (lf 139100906021021) (lf 69825364451359) (lf 3391811)) (node (lf 1351717) (lf 46734143692867) (lf 57731139051561) (lf 14362386518)) (node (lf 1053944579064430763) (lf 1679437) (lf 9372026984762365821102) (lf 109963242962996))) (node (node (node (lf 663569) (lf 131956428636256) (lf 663569) (lf 663569)) (lf 35737953443865) (lf 136903761928345) (lf 3514795)) (node (lf 120409073868947) (lf 69823350956087) (lf 140202699579551) (lf 3473751)) (node (lf 30239724216359) (lf 56630687883331) (lf 1071986469458690250) (lf 1106004)) (node (lf 1433647) (lf 6375989319) (lf 132506789224625) (lf 123157516910646))) (node (node (node (lf 7748434236364146507923) (lf 139653681234026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184553) (lf 990912328639266970) (lf 3424537)) (node (lf 2214846487) (lf 140200551866543) (lf 1013431976714698912) (lf 3457383)) (node (lf 8486285992611741450374) (lf 1646665) (lf 139104396091597) (lf 819217)) (node (lf 35737416605737) (lf 62128917192781) (lf 696373) (lf 131953878499386))))) (node (node (node (node (node (lf 1597575) (lf 117660629778496) (lf 1597575) (lf 1597575)) (lf 106114751783085) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 702645114753925252) (lf 139654889193596) (lf 702645114753925252) (lf 702645114753925252)) (lf 1414164371881812010) (lf 68725987057755) (lf 3277089)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 15504007331) (lf 3342701)) (node (lf 89464347826477860678582280) (lf 99135754527523827993837576) (lf 62129856929895) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 103916265447603) (lf 12617996333166656798742) (lf 140203773386943)) (node (lf 118209782145171) (lf 35738222026781) (lf 53332690034775) (lf 3522871)) (node (lf 8264866511433774596240) (lf 4765294659) (lf 1071984270166769830) (lf 3408255)) (node (lf 102816082665643) (lf 58829979639883) (lf 140203907735727) (lf 117659019165736))) (node (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552530070) (lf 53332287348761) (lf 70926620958785)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 140202833862875) (lf 3375433)) (node (lf 99517145063587) (lf 97926681115943859833552900) (lf 136905372803273) (lf 15704563818)) (node (lf 11879686315) (lf 15906480331) (lf 62129722695729) (lf 126455917625396))) (node (node (node (lf 1543675923) (lf 15704342628) (lf 1543675923) (lf 1543675923)) (lf 136902151184567) (lf 1558297154291458074) (lf 3178765)) (node (lf 6241394717) (lf 106115691405495) (lf 53332555735073) (lf 3408225)) (node (lf 56628540203047) (lf 127007083520195) (lf 1941613) (lf 15436144742)) (node (lf 12819243183) (lf 16040730831) (lf 1859795) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 128655746220096) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497320592) (lf 8855446076609772716176) (lf 16980476124)) (node (lf 30238247673875) (lf 103916399583387) (lf 68725987057749) (lf 3424553)) (node (lf 14966579351) (lf 35737953509409) (lf 59930162274341) (lf 3441009)) (node (lf 128104447402121) (lf 128107132035271) (lf 69826572574823) (lf 123155503644696))) (node (node (node (lf 40134926082057) (lf 14630469716) (lf 40134926082057) (lf 40134926082057)) (lf 846777897163571348) (lf 122609976631447) (lf 140203706269886)) (node (lf 7896026205551489900678) (lf 106115557187757) (lf 69825498701911) (lf 3375425)) (node (lf 11476967587) (lf 13624713411) (lf 57731273498697) (lf 3539327)) (node (lf 129205167038635) (lf 120410282221763) (lf 140203773485263) (lf 128654135607336))) (node (node (node (lf 1433759) (lf 123159932829786) (lf 1433759) (lf 1433759)) (lf 1515577) (lf 48933972287513) (lf 3195139)) (node (lf 50029725442067) (lf 9298023808193998979228) (lf 140202833862815) (lf 3490121)) (node (lf 810740302977712260) (lf 1630279) (lf 1925227) (lf 17046741118)) (node (lf 11879686309) (lf 14832738501) (lf 111225898279995991998988336) (lf 139650057355316))) (node (node (node (lf 12013707411) (lf 17046683748) (lf 12013707411) (lf 12013707411)) (lf 106115288703145) (lf 121510733373595) (lf 3326221)) (node (lf 14832345243) (lf 106115691372703) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 127005338443943) (lf 118211393151171) (lf 62129722712109) (lf 16912539772)) (node (lf 16040452267) (lf 16040714439) (lf 991333) (lf 12482936890)))) (node (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (lf 12148170915) (lf 14698569923) (lf 139104060407996)) (node (lf 47832447000599) (lf 855787295844221098) (lf 123709890977949) (lf 3522861)) (node (lf 35736342732825) (lf 96718788228421268019740704) (lf 1612349146718330918) (lf 3539313)) (node (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 69826572574767) (lf 138548666662936))) (node (node (node (lf 6198790635083801870468) (lf 15704342612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 972895731106496662) (lf 70927023743073)) (node (lf 84628054252200188107210772) (lf 103916399665309) (lf 69825364451415) (lf 3506497)) (node (lf 15235080355) (lf 14161633475) (lf 57731273269289) (lf 13422862408)) (node (lf 129205167022243) (lf 129207314768067) (lf 9372026984762366017742) (lf 100067638165556))) (node (node (node (lf 139273) (lf 15033204832) (lf 139273) (lf 139273)) (lf 31339772715033) (lf 136903762043033) (lf 3350935)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 140202699612367) (lf 3359063)) (node (lf 25841275035683) (lf 47834058006599) (lf 1630363545496281130) (lf 12886007872)) (node (lf 15906218149) (lf 5436465223) (lf 132507192107217) (lf 12214501430))) (node (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 136901614280873) (lf 999920078253867210) (lf 3326223)) (node (lf 12684861589) (lf 105015911309487) (lf 123709890961569) (lf 3359079)) (node (lf 127005875298467) (lf 7896134315035445444742) (lf 139104396091627) (lf 688145)) (node (lf 8781505959783715651750) (lf 53331750412361) (lf 1024053) (lf 12483067962)))) (node (node (node (node (lf 73735) (lf 123158724870216) (lf 73735) (lf 73735)) (lf 12282388627) (lf 1761367) (lf 1720445434923302974)) (node (lf 118207768879251) (lf 855786745484361882) (lf 139103322218653) (lf 3408183)) (node (lf 87045020344130017658339344) (lf 869299194305118368) (lf 131407143526599) (lf 3219847)) (node (lf 32438613270563) (lf 8560262142083443769480) (lf 140203907735787) (lf 102265856147496))) (node (node (node (lf 1417373) (lf 17046683732) (lf 1417373) (lf 1417373)) (lf 105015777091751) (lf 53332287348821) (lf 70926889525313)) (node (lf 101715631349911) (lf 106115557138605) (lf 69825364418639) (lf 3342661)) (node (lf 29139809902627) (lf 55530236715075) (lf 62129453998121) (lf 15033475168)) (node (lf 3288703013) (lf 100344827939109294114947140) (lf 9372026984762097385646) (lf 12080283700))) (node (node (node (lf 1187977) (lf 136354475212896) (lf 1187977) (lf 1187977)) (lf 106115288719541) (lf 1008925627905540248) (lf 3547567)) (node (lf 837756402579759250) (lf 69823350956079) (lf 8265145767599913156766) (lf 3490135)) (node (lf 56628003282983) (lf 56630687948871) (lf 1071986469458690218) (lf 14362402902)) (node (lf 4228259887) (lf 7449862223) (lf 1085498367919587504) (lf 12214632502))) (node (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184537) (lf 999919527894007962) (lf 3490073)) (node (lf 4228112407) (lf 140200551866527) (lf 1013431976446263456) (lf 3506535)) (node (lf 8486322024707362447494) (lf 44535120453701) (lf 139104396091565) (lf 1187940)) (node (lf 62125695672361) (lf 62128917192777) (lf 136904835801273) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p1091938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c314858506060bd4168894b0bf2201441a87d70f161e942eac25d02c222a2105c6110bca0b24105422789ba18a42c2810d06060bd43bc89e50b4a0b444f489e3137610d421d8457069e0de419a85ed0baa184411386030a56152432d880b0f221eac12e89e08cb727bc4f589f10bf220143eb825d0cb527c63c2878704a6196a2eac5850baa180c127827713c2252c4f589ed0cb627be2fc883493db17e43eb49eb8bf21e924f0c7df10ca20843d585370cb7058432d851492a727943bc841f09a6104431686291276254c2d380550212043423c847f087612644f049e993ca1de42d089bf118a150431584dd0852149c482c02b1209279e2d382fd0c55279626d816693c7115447d49e186660eea4ebc3030c59175e2eb89d693bf177c2f1857d080d27763b285f90eb9276e2fe85fb106527662ec89d7880e0f2c30749d58606137431649bb937610ea38ec47908f60cdc1dd46718e3a19c24e9c32f0775249e3a189270f89274643685f91079273e30786130f7e1cec49349cd8f8a17f441949cb8406174a4e4c21b0bd91bd638d86f48cfb1c6c33e49a393461caa2adc55b08fd1b2e38d86ca938f1a8411d46a78d761a9a4e2c55b053d270e03c80de938301cc14c49bf8b4218a24dec8a50db926ee1bc800b001a0cd4112c2250bd926e638886b4936f14b448c89870c3d262e222898a936b26744bc47118e261c424d9c3ff070926c616b861c935f163c1ad89ad9266186a4d5c09704aa25f416e8981047526a6004800d0835269e1ad89a588421b744d1c7130dfa14521d5c9790755239e48384ec8ddb1bbc37648998016037447342958bd60edc44c829508fd268608e897d09da267e36b86e4933b172c391c72313371c94385499984da031a4cbc5870a291a7634e86f70472145c16885850c5526564bf85ec8cb71bf432d86a30471264e22b89308cb31bec32c87290c35264622a8606931f058428b498d8896262e1ff84e891f318e416e88f9126d262639486a18e361a824c3c729130b1c6c37d49838a0615724c0c6df0dde1a924bfc009001614323bfc203030d1de63bc85f90efd25f604b842292f7080c2e649798b12186a4bbc41901bd25d6135824892e70a8430a497184ee180a4b7c4950c25239e1dd847e8d730b5c473465f8cbe1ae24b6c35b12d7166428a49698c920ffc2e943878b32145a19fc33f06a60e1a4b3c09712cb0b4c11d49638a82180a334c669008d225604b823c8ccf172c385872511290b6e08a82db062d1936333803c8c97193432548eb882223aa4b0c1a1034a119c232895f81a203541d483a5112d188631c82d70c41257619783c30695090e0968243046101d603a80aa91bb0b1c46e495b8c5218b417a88b292b3215c229884492af0f3c1a5494d929a255c3d1853b1041255e29f85390f55168e2d185e292ab2114296884692a700a4016843b0ebd25364a6886892a30b1c309494f8c1e1844162889c929b209c29e87b09297252c411853d0f59252e29785310f45227624d889c92930bc43164947858608ba4a2c36b0a41250e0b482488d9b1c4c366494185ba187249fc2790c0524f60aa82489277167c31449398ace173a49bc2dd0c3d24d625789111267232c21046db8e361b6a498c2790c091b5e39286d6925f080c0c4492d8afe24ae1648610924f0b2c164892692530d6c28a49278afa011233bc215055a08b232bc0470cae19da492c6f70e4a1b1a491c68d030923fe20888fe92430994303491f81ba0a7a48ec2c30c251a4e32f86928d1f1c6c347491b822207c418348fd8afa23f248cc58f0a29245e1ad8518922b163c296851692270d6c2104911895e187a487c4db121b16cc314490b86da1482484c61b120f234c37248df8c56237c316490583e20152481c155118d2406139860491ff130c21a48fd8afe011233fc6ef0cfd230646086e491f7151c30048f98e52196435082388d5f1a7439286ae91ef152c46b48f585ba08e2479c4cb0c5923c610a829891df0edc23e48ed8426099412346918cb61a42475c4d1076a11fa470c54511c10f8e1328604871f114c26584ff086a10e420983e30c020e3c1bc48e988aa1802473c4ab0c3d2396109825f048d238e135860291c309f430148df89ba169c02a48dd858a011246dc21304c2092246cc7410bf21ce236ac7210da9235e13b860691ab114c30048d38e4a1c8a468c4d30875233e13386028d9f099c302465d8cba1b3a1efc35f08420f7c28a48cd8c4a232e36d871b0e51232613986028d871c6436148c78426099412448c58a821802461c2c30c21230639286f6917f0f3c02248bd88b61812457c3c5115d22ce1f788b2917716d41f78054917306dc2b248b78ad2155a45ac16b0a8a1492381c7250e0522ce0fa805491630f1c23e48af878e183a456c5eb051a11e2455c1a70535169617f82fd00a9059e2d286288137026c04c8166915308e428b88a78d46229638986fc82cf05940b3864f8c9e0002451c0dd08f1228604b823a913f058411c489d89320112339c2bd112519a63398651807a1944334489b8b0e145a325c64b0001226628483b70ac5225e000803d0c961c7433348958dee1452449c57b0af20112448c215055a0a62447c2e30c390d8e1b183b30675193e023864f0e3e19ca446c673008d222e2098415001d22262f785f11065) (ReplayFast.packedGroup 6 0x1d5c3ac884f096e210a3acc4ab095e21023abc863109a129c42a41a9835215821f2c3e507da0e7a3aac74b066a10da1fec7a10a7620421fcc3fd07f219a23a8c105024d1d3e0f781f302751d360ba85288e9700b401484368e8f17543a3474985ae0b8c3e945d58c3e1d142ea47478fd624dc3e8474585c6187a39fc04f09c11cf628582170bd91cde026804909c11cd608780ac8e67043c058405f845e08d410b814c8073017c01c4731805a00ac2944721846208bc0ea814c8e3f150c303471985a6094c1894713876e0cea384c11d04ba0c62377c2d304a6058411c86af06251b8e1298161030e007c223897c8dc314b448c400f8e92003a36fc73d0e251b4e39d87088da31cd437746bd8e9a1b8a35dc73f0dc11ab63a586de8d571d3c36946a98e8e1b420a8c7370d79018e39986ba80af1d1435640558e861aaa013c7310d51005e00b80268037006c0a8403b83c6018a01cc017007500de00b80368067005c01c401f80ae007a018c0570061007e00f80328063007c0184007800e0152002c00500a9000e0018054801f1dac00747138ebe003a384c75d001d1bbe3ab800e8dc71dbc00746e18ec2003a36fc76d001d1b4e3b8800e8da31da400746bd8eb2003a35dc755001d1ab63b3800e8d571d9400746a98ea2003a025c04b001d0126024800e805b00b4007402b8056003a013c027001d0136026800e805300a4007403d8d5a00f2000c6ad000119ee356867a808f1c2402346538e12194a04dc7190135199638c86648d331c7c368468b8e3e1a2a1dfc721077d0cae390832a8d2f1c8437046958e421aa20f0c6bb03c1071635d81c48d031aec35546758d761a02337c6ef0dc519b637786de8cd71c4c33543bf8da60efa195c6bd0655078634c81e0838b1a5c0e2466b8d2a0712023c675008d00f6337803c8cab19ac01e46538cda00f2000c6550001026e329800080f7142c45c40218042026a03cc07900f519de20c8898881f00b44ad4243843a090a206c28113210d861408922841700b445d420580b6081208fc059023d051600a8144813b008404e4025804a0d82041c507116900ce00880328063004401840138026020a0a8c1c902a1071e139867680c7018c0e3406580ca082a00ec01d12ad102e032840c86f700b41bd4377805a0dda1bcc02d06f10d2600e83488077009c01d440980ca103a108c0650815021e032840880330064043408980320222106c06304190496031821080c301840924037804e00da095c061025500e60138038824f018409348b3805a22ca055c029015502b601480ac815f00a4057417b805605ea058c0290161022e00c808a841f018c10741538036054a094c06102510606015818082fb00ac0be434b803a0d2a1a6c01d0699053600d814c829f006c0a7471b80c21c6a1e1c3c313a5257600e895c838f071c10749e1843617924efc11d04b60c52167c0fb0946010c16749dd856625ba4ecc7230c39273e168861c93830ed428185ab0ab926ee48384ee8ab3156423e47058e421c124d1c1af052d19c63388046868f07340dd432787120e2c1938346890f121c417499d907a266e2f98832932b0acc30849918a96254e22e86089297152c301493b8ad220da0a8c12f02a1249e39185cc924700d422e80c691bf025c3c548a98b32186a445c22313811c9620885ec8e37040407481268d1b1a3441d46fd93b61efa37dc5cb0def266c37b46f38a96264234ec54b0c0d1a362f788328cc3011c338866080f701ec4ca45e582e209122f0c53b12f5175e447861d0bab0b5c3e945a5808200fc2c044eb88ee076407688af0089104e4ce888e880f025c2248424871f268c30e43838df61c6c394861c8703127424f804486ff010402182cc862309b4302428382220c1a113c231045a03dc043420b879a101a0dec25305a608e203ac9dd00e905fe2a4897080eb27943bc88df13ca278c3bc817f0b4e079c31484cb13be15240bf81e70b4e1de431484cb13ca278c4ef84a506020bcc0ee85a505a2254c4ed89e9037a27bc3bc89e313ca27a44ed895305a216940bf81dd0b4e079c17983010c52129426589df037a27b43bc89e313ca27a44ed895305a216940bf81dd0b4e079c17983010c52129426589df037a27ac0bf82f300ea093c12982570c0a115c3c3407582c205fc0f385a70ef218a426589e513c6277c4ec85e10a56129418082f3009e0b444ed82390d3a1a8c39287130de61b9434686fd0a3217e44e788050e76159c47e80fb069e14ac4f18613090203e43df88191062082c288813d046a08cc2ff82790bd601d421b420b87020dfc1c184eb09d20c440c341bd8a5627643a1885110161f7c3a087630efa21943fb87ab0bc223f412981610aee249c071823910ce184c34f86a309021c8438986a90dc21bf4233896108ca145c069828707b60e94152866882ff1de44f285a505a2276c4f489e300aa137417a830302060434314838f0b0a175c113841306f210e422b85e5115205fc295880b0fbe21943c885d50f5505fe4f489db115205fc2f585e713ca1de402a84dd1276278c301824f0506082c2bf87430fbe219441087910f5606f44458161005e14dc09d869d027a1c9449148a98a92180c13b87c48bcb276c2f285490c0609dc32dc5f90f7d17964f2877900aa13744f4810d13c6089c20983790872)) (q (ReplayFast.packedGroup 6 0x1d1a2e2c255150916e631b8a9e8b6f16dc02985b88b87170c2e24141889e27fa00ac0150281008e011889894e7161c539404780b2011a4efc63b13bd0fee22583fa8eab179c3aa4aab8a662862554c5990c391d36283874c94a316a452849f183d627c21bcc3e906f129660978a58941301cc5044a078a06281a553c779000a000c00386d0928b2514552c7790006001c0028730920b1de44824923800a248a551c83d110e27cc4254aa18566184a49ec67d0d1e02e449e8184861f0c3c2774a9f895e25e254ec8cb12212a6e10980a304c6092254cc213044e2a0c0048718917314fc45c4135826a05ea513ca270e012a5e097814c952b0ae430a48d188222342331c169048914f64c386228a1f14f4017825d023a080c1ff84ef0dd21bac34786cb0e22062448c850f12d1007e331801e952709943014a918426282a547c411139127ce21f89f2951b094c29881610a2e1c0435388f493b316244ec85e0951718ec255893686f30ccc1bc48bf83f622fa544c30902660a7a543c8c70611130620b85ec812b0254260842291471064451492f805e09744974a8585ba2282541c23100d6089a540c33506f117162b385c50c2a0a84189418d849a06341234a7f81ba0a7253ec11d11cd0cc6198834a94f7037423e4a738a6629ca2fbc5fb00c50e862fb806281930324063806b01610dee1cf837b074129e62a488e294ef0ae410a8296947315a42aa4719849228e4123448f85a61c64247828694eb08c411680f714e90ade15a82b7008929d60ec80448cdf19bc3964a738892269a538c3d301f60112537ca6d093e0e0447e82bb0c2129b6309860f057a23f2535c8930596184a534c56d074a1552533c4dd14cb0bd43164a638b6a0bcc315407780ee1cd2530c11b092213b22ffc5eb048a092408680ac80e308c40388226833306642ff8196917f0804334473b8e7622fa507c73b141d26b639d89ac92131cec48444eb8e7613aa4f6c73b13d9253e39d894e92471cec49142c78e760b1a025c73b00951cde39d873680931cec02440298e7600a2026c73b009900ae39d802a8e971cec3a5402d8e7600b2398c73b0e611d5639d875487031cec1c042278e76089a47ec73b11f9237639d88dc913b1cec44e40458e760112449c73b112519ce39d867294bf03ec077829a94bb12dc30d4a5b81da037a52cc1c90371295e16180f50c25295607a812694a703bc0704a518a0614a244bc89700a9293e117823304ee0532526c4af087e26aa44bc5f90da50b1639d82c487bb10941ee84228283050c0a08896949711643004a2388b21d62304c5490c1116b628185ad144529262d4862a948f0de421d4a4581520932521c2ef015924f6046893c948312dc21140b7823a02da51fc4b70c3d28f62538422841f079c1074a3b937a109251cc1f102f928de178862a946b26042124a33840628c61ff85d08ccb06fc18940318cca00c2517c1f5061112fe25f8357084128b62c284a50c5128ae2a38608945305ec29442e585ca024c11d4a278d4e08f24abc5f30d790b5616a89569317129c4c540e5862e039418949738ace25ca2cac4bf0b2928962538a12944706d42af410b8222042c14d4a21899a059a50fc4531201287614086049437080c38c4a1986b6265a4c6c913133e263250bc5230a5228562a1837685d70bac3164a018d4a19b44be474394020c52095c12b00c213d4081862c8e771cec2fc87428e8f18ec2578746942719244c54925924a0e22508c5470741283e16482cb008922fe308860f05920b2c45f437b865a0dea0e5c29903960a7a506c8f1053a07b41a346218c72188439185e08ef7041403046bb8ef6001400186ba941709941224a09820e02aa503c5050a0e1aa24d6c005000e00a22cac59506ae26b2502c61b12f2163c43842c5858e127c162405d80ba016c2e842c5858e242416283808ba707fc2e94a0384ba047418b46658cca1952500c65f0de11b1e36383848daf0d4c21043f980ba0fe2363c6d70d8d27fe01789fe9217150c485471f88ba1c7a4ccc0a308ae26624ffc91907120cf4012476185461d824fec2d70c3d047e08f847693f7106410f85ec8d0f122434349df85ae1dd615189de81cf11141ff898b01ce13ba358c50b0bd91a1e0688466823f042c23e4047823e011c343448f8d2a1ac2031c7750006001c0028062890f123c24346ad800a1ab2034c069084527e62088457116927de3e5858f0f8d27d603f80ba93e712bc21149f1826606e24f6c9511126253a4f5c81705a61fa24f4c4570621279622a875893a7163c406499190d2162443349518936254245dc27f1175256e22e875892af0a8c08a83149247001c001802a923300bc1c544eb8c26183c27584789213224c30846818d021cba45dc4570c090fee24683fa8e0f0ffc22884e8807b00f438348b987fe16242e548b5814610d244cc15f02b6193a242c48507f70fec27448558146091a420c161070d1dc643c83ff10491dbe37684e88edb163c484898c8ed710844cf898a8ed31da44188441103d1da621f844510311d9e465861a8ecb197c397476184060964189475f85c608ea0fcc1f90ba115c60a182a503fa06842b8475d81aa225a3acc5430c011bbe02e805909dd1afe42b8845094e2142335c2030ddd000600086be8ae315c433542c78c1e184c16388928eaf) (ReplayFast.packedGroup 6 0x21c25adc8730b3221e20a7c215029d2cee0d78562878704441e1414f8442053a2dfc2151675157e58e81af0abe158c1da85be96b304344274b578d5e2b725aac22d046a086400c4b5396a62d5442e863910112d5631b863b10212d4e43188830c92205a5a8c49700892cae08884d1120a001c0fa85288c6318c4595438f903220e4416883f106a0d6c1c7487f906e21fc41f4aa9846608b4131801890ff2aa441a485f81f203ec11942bf84260afa409c85f10fe19244094635907220c432488048c6718cc430863b102918ce31a863310112d3e0038003150a001457d43c380a204241e1847e969b07d43144b3b856e08ca4abc95700a92b0e2088b3a835307d40d48ac29697261c5544b4991460cbc23b4a7b883229ea5a3c43b0866115c5044b458b7a2a92584cb45107d18c658486310c7e205a5a2c82b088221325a1c87d1056220c426887706b6161c4d24b4184262a0c1244427906e20b43eb8819106a1e2c2138838967f0a8c1444b3d80a60c12197c3c3065e0132118c21304612cee268800700061d2a59cc26b0c0901ce03980ac96072c0c408864110b92cde41087df10ce219442284270f2128a62a28a28966b112c4214b3382c2226a4a3c213128d2cc620b841900991a3634685f90be221aa597c881102a19244304b2d882e10640254b2b910e220431c8814884f025c2134b2988520dda593c203101504ee0d8813a8c6318c45844b25952a2742591c7ab10ca219c3ef8aa9130e2102590c8370fae20144198839106a1e942c48a8c962b187c30e8b150b1e2c5a58fc5fd0fdd2c760fa81ed0abd2c6e088810908f5245e4268877122e20aa3b0c5fb10d103163d687f9101a1d843e34089818a031c07880889603104421942bf857e097c116496d90ce2114432896d10411f3658087cc95b709dc56d4b1984ee08b23e6c86d0bf61f32582cb0510892c5e42c84af108d2c564418849095e2172589c877101a216442387ad10e21e4c2dc87658eca2b72588c59913492c3e433865910c92c362fe87c6961721bc2fd87ce9613220c31a8810960f141c2f64b05895e215a2cdcb010b35274658089d0960718fc31e8808960317cc2fa88328f1b1e34580878b088e20c2580c43f08861e3a3c6c843105a11343c64aff90d222162fc88388b37166c4424afd857a011257dc5f300a92afe15b8abe8b3717bc436411b82be166c28b403182360474018475d81a21d7257cc5a70c552bde26686288d8708740b486c2948b0dcc01646c386062912177c0a905de093232ac6c30ca907f637684ee838717e441f4189838607f40c449f5822e27d257ac1130171179610982610bc92bce079806095e3001c00180050dbd2b96109826115c92bbe07c801895db084c1308ab695d7089c574c019007e05320e7c1cf04191c6e0bc8301048903861e98ae906420c7407a827f008a073414d82970e360404111849501c12ba61e981d3008a03bc52f829903c608841068577037506e62b0855d027206e2573c085045d2b960b88248857f0b0415f804495c711e423b80d9076201124d1c93f126211742a6477b8576268a280c5010ef613e2570c5ff02d200aa56fc5430c052b763248adc8cb3166432c838695bb080c5014adb828e08b22bec6130c1e15f450741b383660012158c5b50c550abe15882af0089199615e82bb0089070e0e1866494e3094c0ac88f48ef31de45384a758ef229d2537c77914dd29b63bc8a6c881f1de420742c58ef20b1239dc7790e75283e3bc8a0e935b1de44d649098ef22422275c77909d5253e3bc894e858f1de416340058ef20012001c7790005001e3bc800687031de41c048fd8ef223f246ec77911b922763bc889c84171de410540378ef200da019c779006522ce3bc88b2808b1de402248938ef2224a339c7790ce5294e14e82970212294a56cc7791132000c0038005005a149a56bc4a712252b563bc8a0f0c22075c11946ad8ef2001c35644fb894a18b21e5c88305ba20421c7c58f0a660e3a043c4fb09fe0f2c0434415882a02aa15bc779056d2b4e0ec81d7046909c6042827100bd009e2828507004d0e5e3bc854307360e5c22e803695a31de4449855e959f1de415e82bb0516011444e83b108f51b1e07780de87ef0d641fb8388884b1b1c2124acd843e0024463826500d61c82565c4451225245631189870a2d14f62c7853d12292b2616e8622958f1de40018007112d2b162b1855d03de06e2561c55d0ac2142c0f681b895831de424c849b141e2422535c77914d6183a4f6c77913d926f637f866d088a12bc489462f82c214dc28c460984fa1822213c35b08922aac4de842687730fa419983b8820f16d431740df820e037a55fc0d905392af6086807c9577114c2194a11876e0dda196c7790a8e101422c8a2b09f209fc13e803714220e7c196801c95730f141dd425184a209643ce49b3807e128a06fc07301bd257629c8345089626ca297c52f0a5a209a427c779000626b2245c5150a6214b43d84487890e20c4245884e87830f841e08210879f257423f847701de0f3c2514ab782da091205bc08104b602da55ac361006a04a407880c495670c045574ab189b616bc3144aaf8b6218aa556c43f0a5a0d6c1a283ff0d8e244a54fc1f50b752a163bc8005000e000c35e49ff806a066a491c1f311331de449147478616))) (q (q (ReplayFast.packedGroup 6 0xf4c53a81d71139245656089d08e931d2440087f70f3e1f445bd87ea8e931ea42958749122a270e3d285f90f5524563d085f9107e2dec3eb47a990ae218c3d487dd16f620223d0c86f160a1f7c0b0825311f11d2640b88070fa61e844e18749095e058448a4c11925a22742be406f80de0062607c41108f211dc1bc8b46981b0f4c2c14c0b8c5a18a459e8a9e9813223c4374c0796b6161c43e4c058fae2edc2094925924a1452601c8c711da05541688b4b113530064c2892910592ffe01488c696c709945b14bfd96d61c825fdc34510552fe622c83e297ef0c0c491884f118d2d660018b5897eb116c1884449888211243c54bf3825a00aa49ac35b1269191e208864708692fc6132873d042608c42f687190a122daa5b1c9f915311b1e5b187ee8c8f10cc1bc846a8b3320dc2cc883e8c8b1914323885c8c87190c404446b88ee1b1c23f41ad913a11ac2bd81ac8e071c0c3854bef90e620443f281bd0f612fb642d811d0f292cf60288b3c97d717f43db45bb87de0fac19d804c831b014402785ba80430d7401040a196ea0284109818c97d301041e986ba97cf0d6c5f2c1bd114e18ba5e8c41917a12f8e081830481fb24dc11c87d6808f03f40234b59800a001c02a471389a62d643894be197be20825acc4110ce60e445e5862d0b4e2d625efc865122621125eec835105a24a440c47138822134c3398bcb0c5a169c34d84d3021a0424389847e957f1eac40581bd0fbd1c4e1c88a468ab7179c06e855b14fd19ce269862885bf105c38942bf9126126c339861284df06bc53f420985be0fe20cbc26f0586126444e814b0412065c15f822d042e06040f8831c8ab303642ac8abe97b709bc161889d09362d560a58b54916b104410988b51536215426884d512092b065608a6a95c3105c20c8ae097b303c4079822e8807124c20184f892ef07b414c46bb88ee25dc23d4321800e1aea157c2af05d20c820cbc26f0296065a5ebc97f1725198e10e86628f731ee44fe87ba978705b444c4abd84462f0c55e800297ab2afc1d88562957f085455f804497a7104406e8223178623ac14f84d5036a000a5e8c223178516762ce835f0a290f5e1eb851495fb2f443bd8afc97a30a6414b80d917a11c4e284871297a306bc0224a97913a2b8a080c1c9152d03a608080e900c12f3e04680b8979b21cc1c388788c372edc2e5439188760e4421a43cb8c3e186c1e5858f17112f2e26b816687670a4c1d9847e97930aec44e4bc785f20bdc00241f784420a7c0fb80db000929fe1118a7e978b105c23c847701b20ebc0224bc381ba228c0e5829908fe2d4407d83c509450d8e1b1804c8d5b000c3564bc18bd60a7a5a8c49316a1291e1bc843a8d37001c4278a46840b19c434d8204977f0ecc00349b3808626ca1b7c41108fe03740d581a7005a0dbc5dec417000e036c23f4b81970221ba554ca0f15512eee3a489ea977317ac23681ca976f20c41ff8818976b0adc10a8232926f1e940b087d68b7f16fc10a81c9126d2ece016802908710cbe23f8ba30396088c1974bb18a860d325d7c5fd0f752eb62fe87c28e771cec4e84bab8bf221a239dc73b1753276c3df85f90f892e9e0f781eb0a51190e3218810974b045444648ab857622aa5d1c22103560a7a5d0c61508fa047c2f6828d14b5190626884d5000d18ce1f885bc83c708541568273052e078c18e41db8c66221c4318641102d053e146814f03b5113e4108833089e1e425cfc5ed042a1f3244ac7d7112a1e2a5aecb5d0fed2d7e5af861a926f0adc14b480f8c3e203c4bc83ca901f203c49b87e296871f0c2fd88568ec31d843e54b0996122d0a4dec63d001d25b6422882110de25b44de8856973b26f44944b9b94f6255a4e2c5e908e62712147c28f0ac52e1e1108b8697332d6c30d4b978fc60b744074b9581b60a7a5c9c2230bd9249e4bc8589124d2e461f683f10a512e3e11085ec971b08845c547c98bf61f22589c87710e62e245894b8b809601340248b4487970f2c3f24b89901a0b743f04b87836e0a7a591c7df10160b745914b85842a17b259bcb3710d104ee10a8507028e05ac09d4b8381b6132423d442586b6109209dc13b00092e065b08b2296ff070c437473f80a61cfa5bec87510da22043d988150fce2dee2c78a8c82f305e412242e38fbe0b8c5914b798f361eec0de87b6966b116c4804b2f90ca1f1e2fd87c68463084c13282310bda04c43904b038fee17e43f7481b96062cba3b4c76910362cd44164233846608b413c8018837b05840de4b7793fa270c30d4b738fda0b5c4014b5f8c3e2dcc5af4b759132213c1254b738b322dba2b5c56b0b992dc620c817293d727ac4004b6f8ff20b5c4064b6d85ba1faa4e9c4c908f6040427e49c393a62042130c21304c208b2423c0ed13851746423897d0f2505ce2f5824d113205cc01541c18ba207042e541738bd605cc126474f8bd61d3c5964b1f963e1ee25b4cb690fad2c9e59387aa8e632a943a6873096d701ac0144b6985a620125b3c55d03de158a447c7f7111e1f7a4d6c2690b1e1f943a287fc84d31fe43a287e080e726b40b68245049a09a40394b658fd60b743e846818d020a1a0d6c50b035a158a5b1c2e30fad26b600189ad113209325b0c7f705ae202a3ffc7ff05ae20525afc7fb05ae203a5aec2d310152d6e5ad858f0b12) (ReplayFast.packedGroup 6 0x1cfc1418839100a20fc16b8403094a14f4304815515211826402883f05ae20e425284030a7a27f439486bb103203f401a89368bbf20c406f84d709b204144cd883d182218d441c8ac1106e20cc2c385690c12177c1808a9103e618aa2efc8050fae177c2f1854b0f4918264168819176e0d6c33345e38a5a178437b898e8bbf2da4402893f0c061e2c50582770d421e943598adc84fb09f434e440591c6282a1bdc459080a182401b837a80cb178c03285de9457000c003800514ea2ab402a46cd85e62aba03cc47d00f2296a1b0c27f08ba28aa087c26705e22dd2082c003000e291a01ac45d006a152c1f284e1021e04141b04011908e1b6c37486dd0d9a1c441ad8aad07fe17ec3be8481091a183c1c484ef0ace00444b44a758006001c0028150948f001436946678a5a161c2b48666941b161c41b498d84d6238c22f860491c7152c47149358a8e117430048d9879a0842008c6490021183630c8b1481432bb4050450f88a2143a113c411044d081600482048583088c306405989aa2b0a018c05900610386070899484e30b04138437386e623623c3c535166519ce2e08786877316a433985031492243c31484dd077124b649683810af91a6e2d48629098e140c266862b02220ee64828529154a07b42b28b1d078e0ee2008c0110d351b8e56586e28ab31564022480f8c32203a222c0dd157909d62228934814309d4050450f8c92143a2fdc44b1319081610f85fa80b7016c102460d8bd22e32018c0110061038630680e0917318dc45c49df80862b52138c03f04e1254e10a8a0c928f07d45fb41e385d2078a1b1cb3106c516fe02185be91b3141459548b5882e2dc205bc44d016d1d1e0028ac6850b0a143a3426384c622d2423c44112251e1e2898c068ef3085c56d474f888a2b5a322c2851775190e32286428ddf179c3a7425f84be251a217c3ed16510a36146884680ef10bc03b464783b21de22c9c6510c9a2234325859302c6145a2ebc81f10061ef44ef87888ba32084297864686bf09e44a940df81be2ea207ec78d16a62eec0108b15162e1f8439486db0ba1037e4e88ac101bd00862c7878d0bae1ca43508a0b04a2163c2eb872d0dda1ca436d86a100421e1c52387d280431a8407e86db130a1a842c784af13e61bbc21088d906be00841f0826094b30dfc13c8ba8948f0f8404b89f31011282e41688050f160f843eb49d3878e16024e1c5f90fed237e2fc880a8bff17e442b446b8bf21e42128c5f9108903f62ff87dc80431e4c3c287910a5a008428b40c5963e2eec2eb87290e5e1a8432f80c501fa17f45bc40fd900a1efc12880fc86ff115c30340df93a2037c07688df059b2a4c5d440ed892a070c4b7860f03b211ac1bf80ed0599237e06f88df127e2ea24b6c5f910dd237e4e888dd11be037c5d489710ff62d4c4b3896d0c0211544a685f9170125b64b38b130f4317e440587ab0f4221a24b3cb21107d237e4e880df0c0623745d48ac104e6099460548dd93a21ec66088ba88f4717e4433478f91be20b21c8c6290c5a2f2c2d383908e3b1c7429b85330f611c7641385350f451aee2c7853318011a6e4e582010061196e5b38a590ac517fe3c783e184aa259a1c8c41108aa1a6c084810d148e11fa113c2130832105c2ff8bf3044d03ae03680eb003109862fc87de81bf2ea406f89d10d1a18b43148c1115822a7c1f58391093203cc50783e10182098460543e193a21a3406f8c11158218a43168a9f07d60e4407989a30ff6302c1328a98872318b430785a5072103ce24c889d141e075c30840ed81da03cc38e847b07c213f22fdc0a70e3111ae4b7849512a2237445783cd13a61aea188c45d0621037e06f8ba8880720fc418863b10090eee2fd865a81bf2744346852b0386100c1dd80df0a9611ac442819798222b04060819681bf037c44244038806221641a87658bf221920e1c49512de183c50783c7079a274c5f4419792da2d4c0e140c184ee253c48e8bdb032e227449880c115a5070e0e1858f0c8e1fc43f68b9d0fe9191e2c787650bad11ae34682770a96274460786470932126c44e8457141e2d52201c68d01be09dc2a589d1182214ac53a840307762454235849517ea2b84275446b980e25b45a981c308d622143f887ef0fda1fd42578aac910b26c43b2c729130a1d262fc8bdc88d7163c4018807173a20221ddc9d118220eec4344403842627442088725158213ac4bf8499093622740a58aa887772744608888487232c6c35d40df8d1a2744608854d122a1d9457f87fb08062d4c3a4841107221154235843306660fa41dd80410932037c23c440388b225bc2018a0e8ff730444a7827312a20b0c48e889d134601be0eb8ad300de08b23b2c9150d1a2744608854d14ea2fe43fd8b530eca282a3fdc2130d1a09944e88c110a9a10443928b63072211ac098833917f91d966088c0714ea14ac3b28c1113451d963b287f110021fdc3cf87f50ff61fac25782030ad2249a3b2cbcd1386304c4378b6110ae1e443b289b09827070c16b8c1310b627662b489d898270b5c4d8872b0e5e1c4432f897b15ba15a43ca4bcd90162dee2fc880494171a344e88a7504262454608854d0a561ff4441881110f22d6c4d88729130a2f344b58155069e231c5668a0b021a2dec208845508652dee4d180ac94eb084c132894f123a)) (q (ReplayFast.packedGroup 6 0x1c44245880d0f7621c2104cb5316fe2d6c31087290e5a1cbc4c286ed0cbe0cc446b8209106a20cc370883884132d6c2fc88650e821d8c405885710d21f143c88515089a0822198c52b0a2a221209bc411086a156450480ab08fe11e40288ab8824b186c0da85b701e6104410d89c90cc6049402c82f7026e10c407984d1006e10444e487bd048623641cc83d1066104de3aa813704991d2e32c87c683ef216c43c88250f2a143c3d741d1929a215c434886710421eac4bc87231465049620889c904362c0419a874b026e04e43de8369178e07dc14b81d102491ef62a686008cc703cc20889c9036a2d4c13586070a561f0402c8b01069e0cd43a5866305a21ef441a883f0dee20da3decb530f7a25b202cc4d109aa001402c47c184360bdc55b47bd96b61044580834f066a1d2c33182d10bf20e0a37bcb4b12d50e0e4328867070625aa30dc1b516a603cc37b8835100a20cc41c883f106e16642b4852d0f7a1f5c59082dd050221fc1bf872b0a961c4430d47bd8e3227e4051878304da135455a46f7836a03cc50e87190ded008643b881711061fa43da887d0ce600823ddc8730f5a15a42f046f796a61bda1eac61507aa19923dcc7df0fc615a43f240f789de241c454408b81ee022a05bc7b70fa61f7405b87848c4318845c4862111522e5a2b9cba10c2a0ebc3324559882210cc21a8333056b282423f41b581e610445d482150e7a17b407e855912ae2f4c06e855b11d6135417c8003145e06d453f82b7056a0ec42b9856085f30bdc17c8b4e8f63075c0a947a9882210cc1bc84768f43028c4a14719843627e4051826d10aa13445e38718857f0afc1214797805200ac124478388ae10444fc80a3151e134454084368983130459d477b8bfa1f022f1c251105903ce5d485e30bbe00445d489d1042a0ae430886130b4a227407981cd14fe08ca3b9c009093622740a48232845708ac14e4753900a20cc41c883f106e27643d246fb92ce1bde2fc869c8dc721643d4885c8d3b2194434886f0f5614d4591462196b6188a2adc0dd0bce156c2e4847e814b029447645e3982227422efc91517510756080814d03aa29fa2acc21505721564137877b0056012c0248029150d156644e8a950af215622e8cb7d110d17261d882b68ae7160c60688b089cf27ec07e802b17fd1306237829a86bb14cc518431989020c4c18b82a109ce24e430a42d9839606ea0fdc2d903f60c5a122c21b04890aae2578ac885530d7428a425b89b20bfc31642098c92096c08e84ef0b920c6418b82a905560b841044405823213b2100c2010ae625a21e5c651174a13ba1dbc21b12e90a0e2c383ff155614cc37d42438c1e2f2430841db876e2ef20cbc3b70ac905f64d98c0c81fb142426040c9876e06dc02440c588b6032203cc0791605030612988f480f322145d480df098e129406089d118221254307861314d6169450783cd16fe2d6c03c80c504a101e624a8613141e22bc53580df099209945fa822700f1031632286250e521b6c42385f91042116449885008183037c26384a5100a20b441f883305ae274460884950c1e20e456085670c72163c50289b70c421ca41ad87a50d422064206840480231a3400880bd97522744050c0c10ff500464428011160500862b485e28023037c25289db0bbe076c008873f16a60a0c01080a10f822134403884915220b5c0aa853d1089028606f80110e7e0a0c0508ba9152223b40be800904861cd405e83e28143076c00880df0e7e0a0c0508b53094a031454888ed02aa03f4431880905ae14f442b40fd811a2d4c252843f08461b7436d88a50e522ddc031882b0a66245a062c73f050609ac25287cf0f861eec16b87b90e521b6c4f9808d0496055429e89cc81432d4c3e5881110ba220c47682d71222023401ac7290db627ca010c9db0bbe076c0088b5301be12944e880210f82213440388490fb20f2c39486a1037a1e9c4aa80fd006a065a010c02113b6177c0ed80110f4100864ed80df0bbe076c00880a113a22d4c5d58021032e14cc2e8882a804300d4010896c814319145a984a50f9e1f0c3dd89f70f961edc13a843f13561ef43c18035018900460ed80df094a135c26c89d1002202843e08af10d3a1aee1808aec8143129426b84d900222ea434e80a10bfd1a76560821304ca268c54c822701e617b4118861312fe03dc00c40a19526238c4c68bab01420c0451540118022199e2ff8bab0c92237a008c251002217fa031c2771295004603180111346237c21f86618bf20f7e3c885f50fbd004613b86030a56152c008881110062ab44054011887e17e4410801110d1018e21f87730ea61eec3e580630f6e07741ef879b0bea1e0c20687bd155a1f122fac97d13020f821efc535040606f412986a30d4a1a8434888a50cda1acc1ef86e305b619820edc0df0cce1ec439f828303b61f3434e88ed011a17d44258861110e1ffc54e8aa28d3b076c252869d0d7600d42fa8887102a1f9c3d985d5131206f235dc64503b617d44258861110e09d4414469d8f1a17d44258887102a1f9c4d587968ccf1ec406f84d909ae1f3433385f90d3a05fc40588450f561f7c5f388208d3b037c26b84d90cce05fc25289350f1a17d442588150f661f9c3cb8a010379199e304884f1132231a304c30115f1177e06f89db0f7e177c4ce8c111066) (q (ReplayFast.packedGroup 6 0x209c31c880280e7086c13583b7120a091a02bca7b0e6a0ae425280770436006c26484c500ae11f4145824d00e6055401d8b0f0e961f22014c21b003606d426280fd057e0be401489c50a162e6a03bc8771056220c2998b0880af105c20c8077116a0b445e380568053006c0da84c9098a086c4e489fb01fa11c401440578d52054400780570dbe1aac1ad85330ded00a62f58029178e0bdc27383a10d7900a65c3802902e506d600d819980c22742079cb5b128102de05b80db17a22e1c02440b7809e01440ed4061892a25bc1218aa1057a19941e688af09fa13e45c1845b00c1006e079801b09a602dc38983910c0102de079801b09a6037c4e884d30c520afc316825b05f62a7c45983eb016d065e17187f683071d043b1877d0cd102ae01680290875028622a8411086610d41b48365015610445d98b6b17a60ba4222401b93a2006c0508ba881c30384550401b91ba006a0c0c977053905b653e861e827317242b04137818e2742089c411042a1c641328a9904620404075822a818f090c536849b11f902de2088b4708fd02ae11086b08067104421984350ab20da401940a980b22064226878880b3112c228878a80631044219843506f20ad200dc01b00b200c405586e3015220044f58877102e220c3f487b50f322d5c0de40a980620164055801b01be12945a980a90e521cbc350865f022602dc0634131873e0e741e48210818f21644068b6f0f5a2b743c940ab96fe02ac07984570062016400d80df094a2d4c05487290d422ea413c8607018e044e5f787fc818f02a4397865f0e521a8420880c7016f163c05b81130bf22afa089c6c7106624dc29e40c7901a2dbc3d687e10ff2094c101875f062e02340898437072a031a05bc7eb0f3e1fdc54687d0815700c4079854d14b1027e13c837e8063016400d80df094a2d4c0798411006211542a588f7013e1d8458580a90e521cbc33e86a1130a197c5a189cd0156093c30340ab81562c34370834f086e023405b823b0ebe2db2055c6c7100a1e2c3df87750fdd02a64d685d516ca188a04fc54b01030a041bf40318062274202ec8050f1609543eb4031807a006c01880df00b212945a98b7f00ba201441c878b0fae2edc40c87ef023a1d1422889ba80bb0174406826910e6208c3c9811d0e5a112c1ff81fc80bb2eac2c7846b089a17e44058821111e04741ff89ba8063006c06f8059094a2d4c079841108ae0a041bf852b00622dfc31080ab16b61ca4442898506620d3c21b808d010201742ff4081906620e441b87ef0ad2301202ecb5311be2eac5ad86210e521cb4376872b0e221a844e1875f0bf2208422583ff061e0d72018c60b03062d4c2088ba90e7a2dfc018803d8bfe20c2018cbcd0a5600f441a886504d221cc41187290e561cb4225834507fe1b2c38886ed09de0e2c1fd8201006100f62958411007a1b1c41988390fae2edc3f7858f0826159c4db873b069e10dc16f809f0da500f65d5854f0a56163c4e185d50e561cb438886ed0bf201743a087df1042112c1ff83fb14c2104c0e0803d0ae901660798411026e01640408ba90426099454c8725040a08c40988ae881130b841fc408188aa1044051826d06fe02241ca843680b304dc02c80f30036037c26a84d1094a04e422b842b010202a44634139826e00e402c801b01be12940798089010209942a68606810300ec5a9813910ee20fc40b886311061ed43cc882b0f9e19cc017811d089a020451987170cea096405d413982d204e45a14169975e201209ccb530ec204e441a88370f162edc40c811d08a203da09ccb5b00762d4c5cc872b0e5e1c4432f81390bae17f4519879a82731fb4519879e8113098c051826d040a022209bc0f30036037c26a84d1167210ac5d488db01532414476405981e6104402c8bf117510166079801b01be1354268826b00b210ac5e18249049617a410e821f060e07b40fa81970095016613580f30036037c208805902da2ea439e821311b603f4053879680771c7443987ad0a7e208a00dc01b13a100ce504802188fe2ae423c401b836a2d4c079841117ae00845bf80330df603cc22a888508ae10f400d84a50c421cb4376803a80672d4c0da80f308222f5c010845516fe221422b843d0b6e086c4e480a9129a04e409b88df094a1344215803303ee19640aa824d178e0bdc320850c826f03cc2088b5b110a17e409b413984361d4c37e82d1057208c40758298826f2534405885710d21eac3c88821005e047412e83ff14662494387834f0cfa2f3c21d403b80662dec01d85f9106220e43c58bb7023a03da01dc85b17da1dc427740339016215c43488670f22208408e83ff01ed006e079845508ae10f42088bd7181e120424c849b113a00cc3328019069e006a019c0ab16b600cc5bd89ef0a5e1454460803b05ba1bda055c2610fad00ee42d8bed0ee213c2019cb5b10ca202c43487df10420b7429983828037115c22a8033168e10ec055804f021a0a6c5d185bf003600ec0c08198815310444e4826b0f8204dc05484d109aa10ac44c83b6826f11542168a81066a0edc0b4804c815309ac3e084111392086c22a843b0152213c09283ad067219940268139053a11bc275412588ee0fcc24c8408804306d45a980f30822186c0928137094a13540558437069e082434e802116b61884394872b130a) (ReplayFast.packedGroup 6 0x5dc03c85450a8603843a9896d0bf22642070cb7f16a61d4c46f85f901e5037e1108499113a19940d5829c8193005c0308b31016e17b41d9804c80c301844e840ab81422414459852280c3006c0308017003602dc055800d04422c1c39280bf01b203242a183770e6214a406d8133053a199424c88af08f5032600b801b0156088458380bf01b2148c48280db019103660fa85bc8193006c00b80ab044204cc14e82b9175102fe1108acf035a06dc30a829d01b2224a055c0b7015602f620b82bf171502ae05b80ab0bda2724149847908fe126c05f8b8b066602f40fa81f10a5102fe14889ed01922b440248a2e816f10645c940ab8056105c2f680ab0526126c23f80c9066603aa00bc137002d00ae015802d0a4902ae23b847901b60284199802c8107216c43c80df10cd005e00d801713a2007647080e0802f006c00b8411022600745e8817d079e020c05589c1016d02ae00d8017082200745e88083079e044c0be80ab016f2e3c4d98b8b148a0cec1e284a314be2e9c0dd40ab97a2104405b85ad000e0014055401d8036005c08984110932199400e8375086610ec22a888b0106049200ec4990822007428186770105007644e8499082203a44e487250cee0884160801d148a0cbc05f80ea822710444518479003a020e2828507015500762f689c9044229145a340178036005c00e85e90a0a141c02680dd17a2228c0e5889c803b005c0298051003604e42a1836b128a0f9c09d811317a205240068083003a0e5a0a4cb31079e0d8a089c1130277005c00d805300a204e42a1894507ce0dac451813b009a020c1cb834b07a22c945d44139802e04e44e88125803605240298051093222741a68bb90bda088411182c10b760dc45df812482932704074817c8273005c09d813913a104ee0298051082e2efc23b4139802e228c0268ba905721de40b940f3960a074200bc01713a103ae292852103e616f200bc01b002e01862818061093219dc09140618036228c091401780c2126400b866502e62ea205fc89d177203a419d846f115602f62de8a2880c3005c00d88a3029201842a180bf0bd6105c5c580c50b7a02f43778297057629dc0a940c58a4605d40998b9515b1018600d81491146005c20580f30bd6105c1bb8349171600c42de80c5017a1bbc23a83d514ee1ec2018c5290e6204cc5ca40178036151403080310bce1414283850301d6126400e82110cee00b400b839a81d7228c23b8b49005a005c1e0839a8063018400d8545006222745dc85ed01d20b041b380eb0a4a05bc5de40e98932199444e849b112606bc2604031803604e4030854516a6228c0a480bf082e2e2c041816b069e148c2c285bd009e07a409d80310f1a05a40a88bad17d62c2c074877a82a320b4418883f0fae03a625780e8829f181c1c9819a817f17b423b8479017e0b020a4c1490bd62bf42bc83b10c2a0a3c23d41498bda2a5c456857b0c2904e613589e080c3006c0308503024619dc24c88a28247141c282889680c3006c0308113913a2ee4079c5ed042a2ea2075c89d066611bc29088ab0b7903a649982aa81bf257441240c991260a52030c5451146018420b847708f202fe19980db01431494491852080c315141bb808300c101e629183ef0a4901861bb802b0a49006e00d8029098e066406f403384f222f2018c54b050227fa014c01b0052130c22980df00c201e445d86cf006202840194079803600a426180df0822114c55d8061017e18c403c82150bda0cd406488f7022617440a882150bda1cf42ad89568193006c26180df042a104455d84530f520de4249849716a211fc15b80dd0466052401640bf8986104422984351576278c30086050f520de42a48b5108fe0dbc0648031017e13fc20085d90bba2a040a785ec8193130c2088abb13c60de423f8453151e1e0c54080e9080213fa03cc01b0052130c06f80610f9900a600d8079003600a406480eb06c2151c1bd84c5065903ae00d80c90052116413e80f3042a071c156827303c6073c192822f0202048c075829c81e7006c06489dd0f99032600d802908b223ec00d8ba9036a076c0fb80c9027218c407981518be61a7209cc4950572184a064c01b057e032409c82b70b0600fc13781508273124c1d88b8314f628bc184807b03da255c284856481930854064850b0a12255c06e855b098a13245a78a2f03da04e40c040c9963a157c0e08bd506122d4420c80c9170507de0da8ba902e60ae44e841e58a6a25ea079c63110ea221c44088150f661f9c43d80f3130e1e1a0edcba900362fe401441c1963a157c1848b5109922b8a0dacba9003600a422c88f68117022c0c041a78446247a014c01b00f200a400d8a6f13a105ce10a88f1052e036406e8101046505460eb8bb481e317dc5ac40c5817a2f0423c40bd914606c40d38bc5009500a600d802900f302f403c4029803606d426284c9005203142798493092a2d445a78207055d03160148aa113a101de13f8123018901ce078832480771b3c173826709ea0c8c12281e516e900a600d8029092a2742014c1b5094a00ec014801b00ae109c2fc8b3680af116c50e87bc80770afc4e8402993a200a40da84a500ee2d6c00d84c9098a184c3078bf5057a0ae433283c7079a29ec2808735087a015c039803b01fa05444d38b2e82a3212431c880681fb))))) (q (q (q (ReplayFast.packedGroup 6 0x16340d1897b0e0622da074c58d03f103862b781ff0b990266338864b01320f7206fcb5d0fbd02ae346801b0b6a0044314407d914e1e1a008c4d709b21d1c008868d0036292400d85030b62136426b84d303e207b40558a510aca150c508401180fa0044531801a802301f426980df0022166c06dc2f30566036c30940df94c601f626b807d0b4e1a3400d8af90a8207c40f38065918a149c032838d0b4501f657f84d309ae1a3400d80df00fa005c2528ba901c200c43c680f1138603cc07480fb108a14ec3d340fb81f614ec1ef40fb8f0217d43ce40f38d1a037c5d4852b12e103c629588330a7603ae4b887a481d30ff4405407d80fa253206fcaff01be1e8c346801b09a62ea407580e90ed103ae346801b09a6135c00b80df1752038425280eb0062270c128866111bd03ae07081dd00fa270c12888df13a217e43a0877d0ec6215c41087ab164e1f7c16980eb12d228cc2b385530c220a8424740eb84a61c3c38b86a10db6197c11d82390dae108416d809902b20d5c32740df8d1a005c00d84d709a6129441b87ef01be1bf2074c0310f19037e07088330ad2037a070c26504261c6a06fc80510621f5c5b480df103200c43c5878f00ba271c3598add00c61e9206fc82d06fa0ffc03e87a513961c5438b86ed0cbe284c50d84810542184c4e8407d8a8a01f206ecbb71071036e44e84691155036641688391032286441a4021804211fa064c86910ae1e443d58b270e12202a010c3e906660082062c68b111902f60ec89d2816f190c40940af8e06172a03ec5b502de148c03e852681432d642f786ac81171abc5014077809a18a431584d9060a07c403b80aa80fb14141bb407b90ae2084383879080ef149c282842e80c31514301405586020ac2005c3050c4e042423f80210016003419c8224809f18a431584d90609013626b890c80970d6c0b08257012e289c317402b8a8200aa01dc4d914c900765758720802f005c12d801c8057168456c401d802e007400d84d700561d1a018c2790e3d00b613b814e80570bf4158402797b204a200ec01b002e009c00e8746804f0bf4083401d8036243400bc01b002e007428285070a06009c06d81110061009e09b801b003a140c28385050bd2009c01582e704ce05e43cb80dd01e500ae013801b003a141c0158545024607540e38ba88057006c00e85030a0e141400b802d09a200ac2148600805b00b4013801b003a141c00b84e10e7e0fb41f8852711c205ea016c0270036007428385e90bce005c26184c5007623840258543007201dc057812301ba0754001807d038e022a013c02d004e007400d80c90245009e00d801d004e048c06e85030a0e17a402781810036007409189d10572199415d804d113a0b3a027c30901e5009e00b84c5003600b42a2852b003a17a4252802701ba000c0c089d1092a1994026c8af14f5009e2838505140e009c00786ab00aa1b4410185690c72249a016c01b003a141c28285e90bce005c025804d0a3e0fb40168ad909c203742188429030201f430382291751013600d801d0a06141c28285e9002e00ac02983f1009a149c06e80f3061208fc301404b8036007428185070a0a005c26184c514960ddc015c02b120a0364293402b80562b64293804b03d6069a015c63303de069c025401d803600ac00e8541018e23243e64031809e012411180f2803b005c018801b0222036c015801d11221f32018c02b002e006c0188061082e106420880a10e6e01ec27040a188e2104420b85eb0036131408988e1165a03c40e382ad0107040414e4061805600c44f68b9e806300ac00b801b13a2007455082e705d211a45a2863301be0fb45148030805704dc015403187da0fc4290402b802e006c07080b7005600341108b070e4a11c4089804f02222e1c2de80c5142a00c2015c01b00c202dc05e801b00c202dc0708017094a2e144e4802b009e132426a80db022201245a980e90b7a02845148543069e020a074c0e911dd028603089c9002e038401584d509922d4c00d80b700922e1425280eb069e0d9c041c3330ed2047c24084990cca042c0ce8083109a218c441876b1055020e3b4880f139a1ca439386cb0db61c1405080830b1222da041c083106d0286210884880570afc00d8017016e17b40158b8b168a03ec2708a4506e62e9c09288ab053622740508664824b006c05b846908e615cc19d83d1176103ee24a896f0cca0a34050c3af08f900ae01580fb01421254199896f051a11f2030c0e1002e006c5cf85eb082e104423880610226013c088829f170e04cc2de8a16822700140d8829f015607d42a183770e9901865cf8419082e018435e40fb89c2291405040f385b20a7a070c0170036014c5c883ed07e214842a280e10bda272409a40e180a601442f58b3108e205dc54440bf912a20b203cc99110dd005e0cc801680c3105c20c8afa802f04dc00d806100a601e42f385050a0e140c02680dd114611fc1e280171366128c0dd80fb14fd005e03080790bce006c2838505009a037423f83e907d6228c1e285030bd2014c0288017113a199453f83470392265418480bf0193151428d8acd175102fe293823f045a2ea203dc3b500f501e603c89d080f716ac03d4079819208842f68079154211b406f4079802e032400d82210bda02fc392806100a601441688b530612) (ReplayFast.packedGroup 6 0x4ec07e8b730a7a03340aa808d118d04ee10982770586097c116819103160c7409d88c682f7152413b8179099a133c35d874682f3003c22d89490c5218b44a385af07ce169409584fd0c8e04e624e813882eb2114405886910ca19242fd41738b4a18420b7c90f02d60bfc17e874682d7243c31682b109ba1d1a0b4c819105e20c44168769144a267c489416780222ea20b0c8310902103447181510f161e343eb89a11059054e3c689a0807319241ff803882a3152c474412797b2049a0a7c31b15e505361c084f914d6183c1e685808293075c0a640718bd601c2097c5030b5204bc528414190de215c2558850827701ac52141398b4a01bc2c041378a8a232209ac0450f22110c422413384ca09cc022412f93e21592094c4dd09b61d1a08cc1191191021e5f18086824b12dc58841238c26127c484406d941a20e2022c84510160f7c3fb4017967a18ac1f8862c8023011400b8010808b0ae4308861307a60854004803f121201144a9806d13bd00fe01f80f9149d004615c86110c260f4c10a8a53039a011400880f9025e293a08fc3e50261046613988c30586240448e89a3023211642a6411982320c7c31680f50ea1046617a82f314aa0c940e9820c81471b345588a670e8d00e608e845109e1009e04f8457004e2a6c051818f007210e2002c4cb0009044e49d88328213161c0f241078d461a94388866d0bc228b421140cf812e0f842fa86a5094a19fc57a8086819b290425b8766816b1a843598316813b09ec18f832505e20bd40ca80b1018501ee01283b90b82118403d86490c7a202c436807f923a230c2d2802a80f7279441083ff004a0ee443380210f56264c3c88483015217044a6807f0d921b9c386891900f613c408380e9068212b42548119030501fe4f2882107fe00941dc886700421eac4c987910ec61df43a08483015217044a68513083e1a5c382809d094a12b4254807f016a13c408e880b05d61fdc06686cb0e1e041c0748183074a0d042b683be819b24640a083410d821b1432886570ade06842c68556816b1ba437586cb0e2224640a081070682195203fc4a513261e444f2882100421eac01784830152046403f84f10dd219f431480bb121e13ec12b89470fbd027601783ff09061c1c23284670dd21bac1d283a70cfa1b2c38881410d821b1433d81070ca20464067807f019a02ec05a82570139041e2b785d2804b120c4c989e5015200842e0894d0a26107c2fc882110de1e443d583ff0c6e12ac01787070dd21b9c37286cb0d2e234c48c838908ca0d0419e83d9004a1b0434c83aa8207084c1398a9111ca05dc084403d92c6041c132803c804f09e4109899910aa040c013410f8ede1cb2085c4b7135d0426390806b0039041e240857d13a1013e24080030afa013a077c5f9106100f607789d1118a10f46088541013e04044648bcd007a042408e810b08061f5c41f8107105d042e085863b12d9042e08585f910a1042e08e85f90fbe21bc083c4ab11ce2a2a077c10713a2020e10a8a6d0572184447e885f01de020a083c1010a82232408380310f1a274460887570212042c42188090fba17d43fa410b82121d5c3c6810f0bc6042c5e6410f8fe21fbc3e888010fd61fcc31d84831341042e2fa87d7023a17d43f487db0c760a1424188e6821311ac3c54107820e09e44b141078202117c4624101925a2742076c9eb0c8a2d9206dc8510bf220ba063c645047102f604b8447147902de2bd838081430d541ac864e80ef12242024065906621442418856809f121c4298861090620f201cc39500710136308860f05760e02024c079181100ee26f800309c100ae1e984a0801f1844307800b893a283a003c83f17f621ba001c0030d1a131c00d80170d3603b44e84005969a23ca001c00b001e012400d804d009e000c26c803b137e206a001c003000e0014190802b137a2a12027ca63056216d40f881e71036150403240498b36003e0058049009e1a3400d804d00aa00ac0018007000a0c840078649021e2a9a027c4d913ad0126346801b009a012401d8a630e8d0126346801b009a01240508541118a26fc2d0807709b2013c315890503ce168c1c685268143028400540ab887a1d643b440a18cce18d2024c01700920bac26b84d901b60282024c0170016031c05b40218a8a25c2008c85f0465002e4e8868d00360044314862d0b52041c08081070d1a006c00886290b5218b44df800b0bd6105c20c8049017a2ea444e82c90ee5002e008868d0c5a041c084830300760084168801b0c5216a42c2890d137e005c05584eb0786002c23f889d07460f0416486110ace042c0318396821702bc46f85ff0226117c30086050a8a093c2fc8869108a1e4408587de822724fc29585450bf221a443388210f5615543818a32815f20dc41c883301ba206429c80af1471041e346801b00222434055874680431a3400b834f0022103c316801b0c5216a4105810106061474300843d02120084486841706ee256c08282d10b0a26fc2ff8113020d02f63078613017a2c6a083c7d30fca1f7c3dc87850bfa1edc03181070f39044e301824f175217e40318869108a1e44405810b8f562d5c45041078bc226e456e4105905a1fbc3eb878f146a282a080c411021a042401088d081e72434079862c81f720e4316816701e70c0c08240f18ad2)) (q (ReplayFast.packedGroup 6 0x1d3c4d286d90dba161434b88a510662ea40418a370a32013c3f7880502b61194233857112bd01862e08a210c121d1c26780fa80af014c00d882f106a116422e84550a8e20c416680418f1601043d24053975205fc02b8ba913a2003413b88350036018c302805300fe18d4030405380a6114c4164061887a206441988390a5a044c036882f106e20c406e807f015e0a0c2e580611009015e4e88ba91066006c4178835001a20dc53c883900da044c2968a9307c6018c21e881900ae20fc0bd883101ba01fc4028635015e0a0c2e58061905a1c5422b86ed0f1600e408e846309dd015e5d489d114f2018c1f18a93106a20cc41c852d001a044c03086390c6e2014418805708a604ea030c819001a20d40368839003620bc41b80db105a114c41880dd095626d2006c00d13a1010649b87d704ae1f5c3c5882d017e260405e403f84f22b9a006c00d10662ea40088a0f14d61fbc30889090246159c2bb803f10be17a4020403f801a2ea45358a0f121203d407c86110af604f401f827300be0c940c88970807f00345d48a0f0c2215dc41c8833158229ac00887ef1212048c2bd8071103214e406e80f90ace201431a803f0f4a017c4e582790e1e1e2c347892e807f00345d48a0f0c2215dc0918635100a20e44198ac114d600443f789090af601c440c8539106203e4071856709021ce43bb875b04ee0184117883512e21814109803f0fae2da441689930f16017401c86e90dd61bd435089850e22144411d896901860d0c04988be80e320e407c8ba9010218d4038408181f209cc031805e80e32ea44178043106a20c4402807102a2264c22a87a500be1e2c1f18203049e04745b480b501f901c64188481105e2ea441684a702c2017c13282790fae054c3c540439062150c4f280ab12b62a4c464882d0f161f5c40284a70be9010641c883101f2217c11a821304e609dc13c87d716d2201431a87a50f1614ec1018add0d661ad43508711141606f42f08969106a16144858818805b20fc40287ef05ae00c43c58add0f4a09dc01686f31415007e2a28080801b2ea400f89d10af2010400d88c3001a010c3d2827700221fbc5b4800f1062201440c817f0c1e25c43088605107218d424082a1015a178c22b878b00ba04743a18038808700343eb89d10af2003c41888c3100a00443f7801f1032010400d882f106a06f429b8be50d461a841ad88a50e5220b44c78a8b0b0a20fc3148129115e06a4315400d93a215e400788c30022007c020801b105e20d40218213014a17b400687a500e22acc4578a930372167c2a64071903214dc1098265106220143f7883f08060b5c35c82750e5220b4013878b015201c4017811d04ba04f449e400d808627442bc80a50022084c2f6800d04ca003c41888c3100a1fbc00f8041003629e44198635021a029c44b841b028e1e84038410d8af2010c55988af0372158c56285af13521b0c0d940a593a215e400788311186201400887ef003e010402185e70a12142c5f88833112e29e431a80a70c1e0f1455981b90b5e251c0528746814f20e400d882f106a20fc25582d7071e14f40538902803f010400f85e7175204340318bf0821b27442bc8ba9118600443f78833008220d43eb8b6901fa1a7c3518695114a183c1e280630c221e941508531131e0a1c2c2819d0ac103f63eb8805037a1e9413b86f3081a282a00fc9d1175215e4008810d1752018c02089d11752007c2bc88c3100a00443f78833106a1e9429880fd0fae24dc0de86a3114a145c2c288af0ab903f6132892108ba2a6200fc579001e20c400887ef11860df441a83bd0a56152c2a388390c6a007c07e80110af20436457865a801b003419b8ac4803f20143d282030e721ddc3eb893716d206f4129866b0d461a8415282a70d221acc328818715ba007a07ec54b04ca0c4454c40ef899e1d1a076c66d0e9e20c206dc929130e2972020c9d1175222bc2bc88c3100a00443f7800f0a06010c0208ac50cb6158c2ae8009042e08cc0ce85850b520a8441f840305ae1a0430e4027842609b442a8a9b1236009a061c52d0b220f5c2e5402d92c600c42a5821315ca17940b88a83021a052c183820f03ea00b429340b18eca21bc434876d104100fe20f85450a92004413b843d158229ac0568779121203e401f80f5046a086422f81910326030c192808d01621ccc086862d01da2d4c3ab8b7f0846232c30640ad890215142a4841f058602b435f8857106605d441040ad8a8a03bc4f78549083e17e44178839100a129c0b440078a8a152413b800700a6002e535800b0245014e22d843d00d6014c1c0849f059201bc495406b90d22084432879110ce1f7c1ad8aab012e28ea029c41f0036116c029860f123a184c2d28a0f02560f3427e84a50bf2109a029c5f9083e20fc06d8426800f151400d845b09ca09dc21e8237042605ec0298a830316001c07e882080a7151420f817b0426006c2a4852b04ee10f4476824905a2062c58c8a0f093a29ac5bf8b5b01b6189439486db130a1d245f04007883e04ec109854500361524295801104ee2d0454888c702960b44046810d07020c1c0568a6b00a601ac271822f029e13f41fa817d000e036e25b80da800f21dc003842482fb107c584842316b6233207ec5450a92107c008843d103e209c411881d0faa20ac22d84b70b1e) (ReplayFast.packedGroup 6 0x1f5c04b89d11066044c008810714161fba020c83b00821fbc00889d080830054016883f000620bc01d80011076010402c80431031016640288310f1604741ff805900c21ad435b87110dda13bc25286290b0a25c402987a480c31e2c549880516d22b740754041802a24fc41d4015805a20fc001882f00762014000883b001a20dc29585430a8a20644e888331752044c3d2801104061fbc07880150b0a162c31484a5009e20c44b4850f0e2a1c5c3c586ed0cbe264c3b4848500820a940d081430389013e41d802d107e18ac3148111094a00443f7803b100a00cc57b84cb0f161d1c4168301089217d43eb40159076003441b852b000220cc01d88050a8a1e944e88ba900221fbc0788203005a20fc08985431032000c41787770eb61784387870d0e2a1c5c34786a10e0a1bb432f8a69147222dc1d483a70342010441880330f160974017892f0efe04f40aa804f0fae2da411d808f01ca0052027c2651681010640c8003105e1ce43bb875b09ca0ffc020882d0ed2262c2538489079501060b5899305a22b743c5402d80762014000883b001a20dc2c4863900821cac388802d0a8a20cc08985e10f4900b64e880410e5e197c39587110e521a8401d88050c7220ec00688370b121864000804f11aa20c44198ba9022600440168819176e14e42e540538a7e28ca027cba9105a010439486a10076201441d893f15261e2c2e287d6808300ec40286391076003441b858913621fbc0b389d080770104416883b001a20dc2e0803b107e162400087390eee1d6c4e888331752044c0088273058604dc46489010fde2b7c3d2852b087a2064026883112de116c417878b096e00bc02786250e521c9c36586db0e0a0cfc25f8423012a22dc04881a50346193a027c2d102061b1a026c5b90e4622e2020c83b001a20dc2e0803b107e162400089d11752044c0088a1f132604dc4f287ef10621e9440c8bb7129a18dc45c84130e161f5c46989cf020500ee41d800d003b000c4e88ba900fe00cc13982c3123a04e446140019076003400d8835105e014c00e804d009e20c40008061107e01b422a845d00820bc401d406d92022ea2030c04f106220d402987a5003a20e429a801b105e003441b86370956196449b806108aa015a030c00d106a0074036883700a61e9441c804f106218dc29a801b105e12ac4bc872b0e22038432c8937105a003441b8637095625e439489850b3a0aa4393870514d21cb437686db0e721ddc3ad86cf062210f43c580cd00ee02540488592800320ec41a801b105e014c00e8839001a01b4026804f10622edc000854d0c05000640c87a50a6a003441b87390eb6093c13f827304ce1e2c05483bb0f7e1f5c49b802f124a1e1c1aa86f90dfe1c04382865d0d261a9c5348185047a0c9c09f808f0001013e5d48273009e1164302404f809e20fc00d882f143e20b425b801d107220d40068837103229cc59a878a809f014c00e89d102322ea2026c83b003a20e402987a5106a003441b8805009a1f5c49b878704a61c044c286a70e1e013c11c883f05a2018447980bf00662ea2030c805106a18d4044404d90760074402804d00e218d4418883500a61e9441c8535001a20dc04189e90f1602243878717130a197c44d8add02aa0182044c839106e044c084408380e220c402987a5003a20e410188350a6a0034036801b105e20b4253803b05a22ea41f1843d134a0d6c40c83110f1620cc0898a031372178201dc62d0c5606341f8803a80e300740298ba900cf2a4c5fc854c80b723cc22984cb060618143148241116610e2026c0530f4a007441c8805040620d429a800d00da006c4178837107e18e402d870f0e5204242b589791362159c41e84ab0099016e00e8839100a20fc31c80530f4a080c41a8535001a01b400d882f106e1ce43ad89850236015c21e805b106212ac4bc89270e561cb4397856f0e221bb432f806714661e2c188881880cf12ac31c811d01ee01dc0448adc80b7116422980d8809b20c402687ee809f1e943eb8937018100764e8801d009e015e1f18ba8809f2ea40298835009e007400d882f126224b40208830809f007402987a5106a003441b86050c02093c29589d1175201d4132801104e620fc3eb89370fde210445380c6803b014c00d882f106a003441b804f08ae114c418805b13a201d441f84ab00ae229439588a900e2100c1338ba9040a084c54c812d0039015e02784531062006c417805b13a201d441f84ab00a61e9402b881908ae1e2c01788350a6e10f400688370e721ddc4b5838706b20d540aa80710e521cb4397867d0dda197c04188050806097408e80b9017613b404680670902231c0118a6d0f7e0b543f7408393a2233c1338ba9040a084c12f82c305de2bbc30b81270bb60c92038c00d0b3220fc312806185a22a445d4405b809e014c3d2883500ae206429b800d106e1f5c02d8841107e01d44e8405b80a61e9402784570f161f5c12b8835126e015c40c802f08a620c429b843d0b821d6c37f87010cba1a4c35383f7030e061444f823d03be06fc16880ff00b60b4c47a87ef107e279c094862c809f015c40c80530f4a006c4178835105a0d6c02787d7009618bc3c586ff08b603b2027c00d106e006c417843d105a014c3d2883500ae206429b835b024a20fc39c87770eb627440308831094e))) (q (q (ReplayFast.packedGroup 6 0x42fc8ba913a2004400f8b61002600142f184410b2a0df423084b7021628fc43287290e4e1cb439786db0d2e1c1437686d7004a215c032898a804b197c00085f9175227440088b6110161fdc00985c100421eac4a68b27004a0a8450d83130fbe09745fa8790804b274400085f9175200443fb877d0ec61d0400985c10246219c4c88a69005a249c2b386170902119c4b080d301a21d740c1815703c1007e00080050bc611042fc8ba913a200443fb80130b8209cc161801710a212dc0858865026e24043d5801f08b60b143c88991009603343ef808d0426040c463822d05da05dc0e78149064a13dc30b401f800217e43d589d117520b0c18580130bc611042ca837d0ec6215c22f80b304e2011c4848866802f0b0c30c8029129e25bc4f681370ace215c433804d0f5500161be8ba913a2004c2e080010bf20014437801f04e6287c16188bb10ae18dc00b802510a2253c4a8861300de227200fc0010bf20014437841f1752274400880130b8217f44058b610c72007c42b895911aa0f8c30289930a561f7c12782770f221eac5938027094a070c42884bd097600e40058048807300bc31c877d0ec61ca4397868f0d42197c497818714e206240a2815d0189009e00085f91752274400f885713261e4420f89590c0a09dc3d5802f049e0f8c3ef88d50a56004c002886f101618e40088b610fee1df43b187410bfa27f447c87290e4e1cbc0ae81590d1e1a8432f892f12ca0b9450d8189028a023404782a10d1223fc09186710c96214443383a7067a0d44195401f802600042fc800510de202c31c8ba913a200445b0837d0fee170427283ff0896005c0278851082200e4240848d0922015c4fe872b0e5a1cbc38886ed0cbe13bc08e8791013e009c00f852b0fbe1eac593896904a6170c029405793a2004c00085f9101618e45d4801116c21fdc3be87630e82170425284b10966015c23c88bf0c3a032c393872b0d2a1c4414489730b9d00e600085f91752274400887f7000a21bc40580130c720ffc225804f10a217041be801716c2015c30e872b0e5a1c44376805300721eac00f879080af2b044c84051821e27f2027c6b90956120c087401789ca006c0a080650161001600085f91752274400887f70efa1d8c3a08013000621444c98791009e202c0288867000a21942c38533002e1f7c02d885700ca0ffc32480390dd21b9c37589850d2a1c14388889b132e29a401685cb02aa0d542b38a910c220b441508289050e06943ae4017800217e400989d11752013c002886500a2202c1be8993089e1e4400188510022170411b8b5d002e015c42b88f309962a7c31440578002120c02b4005800621442e0800500f6215a028c0010bf2013c405837d175227444c9844f0f22107c00880130b820ee45358865090201443ef80df00ae215c4ac800f099605340ec812280af09540098533000217e45d489d100221fdc3be87630e820ffc324811d00721ba437886a10d96261432f896504720c5c18a81fb0126023c0b282a7014214541c28591068222fa028cab1156627543a3404f80261704051801c8097025c12b897d13021d7a01ac0350b71011e1ff853f088216e4394872b0e5a1b6c38886ed084603a427780e7008d010e08f8131086610e40288414807b120c2558b5f0cde119201dc6391361004e00085f9002621a200ac27315bd004e00085f90be221ac4e88ba91822005442b80130a8e278c2f186bf00760d7c3c8403b887e17e42f8886b002202cc0998602802700042fc8ba913a217c44358c11002a019442b80111042112c01d817f002601d422b886f02821e4401188c904e60b0c30882c311fa15fc2ed807300bd008e4058b610c7605b2009c0010bf217c443589d1175205fc3d5803b002a215c410844b1822019400887f710a21df43b187410bfa178c22f86bf016609e449f89630a5621945ef89a706b61b6436e86d50d2e229423384650d0e146406980d507b6057c33880230cf20ca4009841c807700042fc801510ae20844e88ba90be221ac02b88c510ca1f7c00887f7182221440bf890112621eac4058abf0f221a840258729108a2a2c03a886e80032224000402d8ade06842ab400d94d21454233846512c2034c06a83d90752155c2b78592800327440068839000200560808ba880032ea441d8001001a20e40b387ef118a15040bf893f182200f441780750086117a006c0011076170401d8805005a20fc00a863f0c6a20f402781670019013e02a80f300831334077400d8b8200ec00a863510761fbc020845b0f1610f4000802d107e2014002882d14462064001882f001a20dc39c87770eb61f5c0828a0b16d201742fa83530d3e1a9425286950e0a19fc33686290b0a29a402787bf05462cfc14381a503421d72027c83b001a20dc016883f000620bc01d8805002a18fc41e8041087a170431a845b0f160004002882d0bea1294314858514d212e43c78a2310321ce43bb875b0042003c3d28567005e155c05c81a50346068408b80990c99010641d80010b8200ec016883f002a18d4402863f107a00144168a23103218043028545049e2ea43d28033009e0f8c3c584490b661f5c01780ce800b288c4798453099600140b7890f00b6021a00acba9002a00b441f803b100a20ec00680410c0200cc21e845312e22a4c3c5882d0f4a) (ReplayFast.packedGroup 5 0x6c428814100ca29a401e868712c2119c32683a9074e00342ab80d30eba19c42e3816303c1002600085f910ce001c405800510422ea44e880110fee004c2e0800300c600240078065002e005415086130056184200bc54300621d644f28a93087a1afc02240159016215c32487ab0b8221944d1866b0f2203243ef844d023a1adc1f186ed08aa1afc276400f80c61eac00887f717f2288c3ef886500fa06f2004c2cb02e5001e00085f9000a20845d489d100261704004801d000e21ba004c2c3058e230c484857b0101001e00085f9175227440028821002a2194008801310ce018c46489010a56116422a88570bc618dc01a8197011a300a002c0010bf22ea44e880110fee004c2e0837d000a178c220801f001e202c13982c3004221bc31b801710ae214425b88c912022cd400387910f56153402587df0426097c081822d05da073c1928a5709ee006430b8009029100864e88ba9000217e4007880b058609cc002837d0026170400e89010c060b14484845f007e0214090827104320272007c01f1752274400980010bf2192442b800f004202dc5354021975200042fc8013003e18e4437864910ae00cc4e880050bc611041be85c110ce00840358a9307c605ec0334021800217e4009801f0c7221bc4e8864910ae009425286290b0a18b40018851000a178c25a84b91752003c2b380330f22110400887f7004224343d58947005e09743ef83e10d3e1a94382867f005a155c53489f50346060a00fc001000a178c220837d1752004c2e085f9003e21bc0018851004e215c35f806507fe17ec27487650dd21b9c37580210db61a5c38887ab129a1084232834f074600a440589cb00a6159c2c285511306219a014c9d11752004400985c1003a230c2bd812e804f00042fc801f10de274400985c1004e202c162801c804f00042fc801f10de274401284a50c5216145d4800f0ace00cc3c880050bc60df400887f70026009c432835b0a66145437f89850cda1c3c20381e50fbe1eac549817b07c5009e2c2862d0b82008448687ab129a251c4bd87df0e1e1a841f04025975200cc4e88001000a178c220837d0022004c2e085f90266181430180070a9a1a6c00e813500aa01040bc401f86fa2ea44e880110026170400085f90c32007c01288510052009c0e185df001e008425288670ace25345938926804f274400085f9004a2ea4008801f16c2202c00980050bc611042ca87f70efa1d8c3a08857160a0ffc48880510e521c9c395872d0e5e123424886db0d2a1c44376865f0dae13bc08a88bf004e0a9418681830b2e0c62013c289050e01a406b86830d0a026c0cf8652804b)) (q (ReplayFast.packedGroup 3 0x17c13280df01162afa001c007000217e4002882117522744008800d10de000c00b400d800217e442b800510422ea40188791089a0024281854313a2001c4058011002617040068265042624842f68455044e2c140328022801b1e442a188570fbe2934422845506da23dc01b80428013004c00085f9000e202c004886f0c7200144108ba90b8200345fc8459144623dc34e400d800217e4004886f000e00144108ba913a20044006854300621d644f28a93087a2c14022400d800217e442b80130b82002403c8ba913a200443fb8867000e202c437803b0e4e1c1401686970e5226143978b610c721df43b1874110ca) (q (ReplayFast.packedGroup 1 0x2c00085f917522744003800300360194009800510420024432880b10ae192400887f70b8229ac03187ab164e268c00a879105421844484857b01f2) (ReplayFast.packedGroup 0 0x1a344e88ba90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1091938 : (runProg 6 (evenMask 217) (s1091938,get4 s1091938 0) p1091938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h106 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1091938 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1178,Z2045,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z437,Z4163,Z437,Z437⟩,Z1421,Z2329,Z3439⟩,⟨(R u71 Z714 71),Z1578,(R Z2487 u128 128),Z3792⟩,⟨Z950,Z1801,(R Z2802 u114 114),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4106 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1260 121),(R (R Z2191 u41 41) u59 59),(R Z3235 u61 61)⟩,⟨Z506,Z1481,(R Z2377 u106 106),Z3575⟩,⟨Z777,(R Z1637 u128 128),(R Z2641 u123 123),Z3875⟩,⟨Z1013,Z1851,Z2837,Z4035⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1354,Z2225,Z3280⟩,⟨Z568,Z1519,Z2401,Z3644⟩,⟨Z849,Z1704,Z2678,(R Z3925 u114 114)⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2859,Z4053⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4145,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1403,Z2276,Z3351⟩,⟨(R Z628 u69 69),Z1544,Z2433,Z3735⟩,⟨Z907,Z1772,(R Z2750 u125 125),Z3964⟩,⟨Z1132,(R u71 Z1988 71),(R Z2909 u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,Z2060,(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z472 u106 106),(R (R Z1451 u25 25) u61 61),Z2333,Z3488⟩,⟨(R u71 Z726 71),Z1585,(R u121 Z2531 121),Z3823⟩,⟨Z977,Z1824,Z2808,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4111,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1307,Z2201,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z519,Z1492,Z2384,Z3591⟩,⟨Z789,(R u1 Z1647 1),(R Z2646 u123 123),Z3883⟩,⟨Z1034,Z1869,Z2843,Z4040⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4128,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1372 u123 123),Z2232,Z3284⟩,⟨Z579,Z1525,Z2412,Z3653⟩,⟨Z876,(R (R Z1743 u106 106) u114 114),Z2691,Z3932⟩,⟨(R u70 Z1089 70),(R u70 Z1944 70),Z2878,Z4058⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4149 u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1409,Z2306,Z3373⟩,⟨(R u70 Z661 70),Z1562,Z2456,Z3760⟩,⟨Z926,Z1777,Z2754,Z3970⟩,⟨(R u71 Z1146 71),(R u71 Z1997 71),(R u121 Z2943 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4098,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1215,(R u121 Z2102 121),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z478,Z1465,Z2342,Z3512⟩,⟨(R u71 Z732 71),Z1607,(R Z2564 u49 49),Z3829⟩,⟨Z990,Z1833,Z2812,(R Z4025 u114 114)⟩⟩,⟨⟨⟨Z162,(R Z4115 u106 106),Z162,Z162⟩,(R Z1319 u122 122),Z2214,Z3266⟩,⟨Z526,Z1510,Z2390,Z3615⟩,⟨(R u65 Z828 65),(R u65 Z1676 65),Z2651,Z3906⟩,⟨Z1041,Z1886,Z2847,Z4044⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4133 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1376,Z2241,Z3320⟩,⟨Z590,Z1534,Z2419,Z3663⟩,⟨(R Z896 u114 114),Z1747,Z2703,Z3946⟩,⟨(R u70 Z1097 70),(R u70 Z1950 70),Z2884,Z4063⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4153,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1413,Z2315,Z3382⟩,⟨(R u70 Z670 70),Z1567,Z2461,Z3764⟩,⟨Z933,Z1784,Z2760,Z3978⟩,⟨(R u71 Z1153 71),(R u71 Z2004 71),(R u58 (R u57 Z2949 57) 58),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4102 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1252 121),(R u121 Z2109 121),Z3211⟩,⟨Z490,(R Z1477 u125 125),Z2363,Z3543⟩,⟨Z752,Z1613,(R (R Z2618 u49 49) u59 59),Z3854⟩,⟨Z1000,Z1847,Z2817,Z4031⟩⟩,⟨⟨⟨Z189,(R Z4119 u106 106),Z189,Z189⟩,(R (R Z1344 u25 25) u59 59),(R Z2221 u123 123),Z3273⟩,⟨Z552,Z1514,Z2395,Z3619⟩,⟨(R u65 Z837 65),(R u65 Z1685 65),Z2659,(R Z3917 u106 106)⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2854,Z4049⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4141,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1386,Z2266,Z3333⟩,⟨Z616,Z1539,Z2424,Z3718⟩,⟨Z900,Z1752,Z2736,Z3956⟩,⟨(R u70 Z1103 70),(R u7 Z1971 7),Z2897,Z4067⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4158,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1417,(R Z2325 u125 125),Z3412⟩,⟨(R u70 Z677 70),Z1572,(R Z2482 u128 128),Z3786⟩,⟨Z942,Z1795,Z2787,(R Z3994 u106 106)⟩,⟨Z1170,Z2019,(R u58 (R u57 Z2954 57) 58),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1181,Z2048,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z442,Z4164,Z442,Z442⟩,Z1422,Z2330,Z3445⟩,⟨(R u71 Z720 71),Z1579,(R u121 Z2525 121),Z3801⟩,⟨Z951,Z1803,(R Z2805 u114 114),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1261 121),(R (R Z2193 u41 41) u59 59),(R Z3236 u59 59)⟩,⟨Z510,Z1482,(R Z2381 u106 106),Z3577⟩,⟨Z784,(R Z1638 u128 128),(R Z2642 u123 123),Z3880⟩,⟨Z1019,Z1852,Z2839,Z4036⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1356,Z2227,Z3281⟩,⟨Z574,Z1520,Z2409,Z3645⟩,⟨Z858,Z1705,Z2681,(R Z3926 u114 114)⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2861,Z4055⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4146,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1404,Z2278,Z3352⟩,⟨Z633,Z1547,Z2434,Z3739⟩,⟨Z911,Z1773,(R Z2751 u125 125),(R Z3965 u114 114)⟩,⟨(R u71 Z1139 71),(R u71 Z1991 71),(R Z2910 u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4095 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,Z2061,Z3158⟩,⟨(R Z473 u106 106),Z1457,Z2335,Z3489⟩,⟨(R u71 Z727 71),Z1587,(R u121 Z2532 121),Z3826⟩,⟨Z981,Z1825,Z2809,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4112,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1312,Z2203,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z521,Z1493,Z2385,Z3596⟩,⟨Z791,(R (R Z1661 u41 41) u49 49),Z2647,Z3884⟩,⟨Z1035,(R Z1875 u5 5),Z2844,(R Z4041 u114 114)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4130,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1373 u123 123),Z2234,Z3317⟩,⟨Z580,Z1526,Z2414,Z3654⟩,⟨Z882,(R (R Z1744 u106 106) u114 114),Z2693,Z3934⟩,⟨(R u70 Z1091 70),(R u70 Z1946 70),Z2880,Z4059⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4150 u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1410,Z2307,Z3375⟩,⟨(R u70 Z664 70),Z1564,Z2457,Z3761⟩,⟨Z928,Z1778,Z2755,Z3972⟩,⟨(R u71 Z1148 71),(R u71 Z2000 71),(R u121 Z2944 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4099,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1246 121),(R u121 Z2104 121),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z480,Z1466,Z2357,Z3515⟩,⟨Z739,Z1609,Z2594,Z3830⟩,⟨Z993,Z1834,Z2813,Z4026⟩⟩,⟨⟨⟨Z163,(R (R Z4116 u106 106) u114 114),Z163,Z163⟩,(R Z1320 u122 122),(R Z2217 u123 123),Z3267⟩,⟨Z527,Z1511,Z2392,Z3616⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),Z2653,Z3908⟩,⟨Z1043,Z1889,Z2849,Z4046⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4138,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1380,Z2255,Z3321⟩,⟨Z596,Z1535,Z2420,Z3672⟩,⟨(R Z897 u114 114),Z1748,Z2704,Z3947⟩,⟨(R u70 Z1099 70),(R u70 Z1951 70),Z2885,Z4064⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4154,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1414,Z2317,Z3384⟩,⟨(R u70 Z673 70),Z1569,Z2465,Z3775⟩,⟨Z935,Z1786,Z2766,Z3983⟩,⟨(R u71 Z1155 71),Z2005,(R u58 (R u57 Z2951 57) 58),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4103,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1255 121),(R Z2112 u106 106),(R (R Z3232 u59 59) u61 61)⟩,⟨Z493,(R Z1478 u125 125),Z2365,Z3545⟩,⟨Z755,Z1616,Z2624,Z3861⟩,⟨Z1002,Z1848,Z2819,Z4032⟩⟩,⟨⟨⟨Z190,(R Z4120 u106 106),Z190,Z190⟩,(R (R Z1345 u25 25) u59 59),(R Z2222 u123 123),Z3274⟩,⟨Z553,Z1516,Z2396,Z3620⟩,⟨Z840,Z1687,Z2660,(R Z3918 u106 106)⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),Z2855,Z4050⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4142,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1387,Z2268,Z3335⟩,⟨Z622,Z1540,Z2425,Z3719⟩,⟨Z902,Z1754,Z2745,(R Z3957 u106 106)⟩,⟨Z1105,(R u7 Z1974 7),Z2898,Z4068⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4160,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1418,(R Z2326 u125 125),Z3430⟩,⟨(R u70 Z679 70),Z1573,(R Z2484 u128 128),Z3787⟩,⟨Z945,Z1798,Z2788,Z4000⟩,⟨Z1172,Z2022,(R u58 (R u57 Z2955 57) 58),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4091 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2054,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,Z1428,Z2331,Z3446⟩,⟨(R u71 Z721 71),Z1581,(R u121 Z2528 121),Z3803⟩,⟨Z975,Z1820,Z2806,Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1263,(R (R Z2194 u41 41) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨Z512,Z1483,Z2382,Z3578⟩,⟨Z786,(R Z1639 u128 128),(R Z2644 u123 123),Z3881⟩,⟨Z1022,Z1860,Z2840,(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4125 u114 114),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1370 u123 123),Z2228,Z3282⟩,⟨Z577,Z1522,Z2410,Z3651⟩,⟨Z870,Z1707,Z2682,Z3928⟩,⟨Z1079,(R u70 Z1940 70),Z2863,(R Z4056 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4147 u114 114),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1405,(R (R Z2297 u41 41) u61 61),Z3353⟩,⟨(R u6 Z647 6),Z1553,Z2435,Z3758⟩,⟨Z913,Z1774,(R Z2752 u125 125),(R Z3966 u114 114)⟩,⟨(R u71 Z1142 71),(R u71 Z1993 71),(R Z2911 u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1212,Z2062,Z3204⟩,⟨Z474,Z1460,Z2340,Z3508⟩,⟨(R u71 Z729 71),Z1599,(R Z2537 u114 114),Z3827⟩,⟨Z986,Z1830,Z2810,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4113 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1317 u122 122),Z2205,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z522,Z1508,Z2386,Z3613⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2648,Z3885⟩,⟨Z1037,Z1880,Z2845,Z4042⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4131,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1374 u123 123),Z2236,Z3318⟩,⟨Z584,Z1528,Z2416,Z3656⟩,⟨(R Z894 u114 114),(R (R Z1745 u106 106) u114 114),(R Z2696 u114 114),Z3936⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),Z2881,Z4061⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4151 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1411,Z2309,Z3376⟩,⟨(R u70 Z667 70),Z1565,Z2458,Z3762⟩,⟨Z929,Z1780,Z2756,Z3974⟩,⟨(R u71 Z1150 71),(R u71 Z2002 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4100,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1249 121),(R u121 Z2106 121),(R (R Z3209 u122 122) u125 125)⟩,⟨Z481,Z1471,Z2358,Z3531⟩,⟨Z749,Z1610,(R (R Z2615 u49 49) u59 59),Z3831⟩,⟨Z996,Z1835,Z2814,Z4027⟩⟩,⟨⟨⟨Z187,(R Z4117 u106 106),Z187,Z187⟩,(R Z1321 u122 122),(R Z2219 u123 123),Z3268⟩,⟨Z549,Z1512,Z2393,Z3617⟩,⟨(R u65 Z832 65),(R u65 Z1682 65),Z2654,Z3914⟩,⟨Z1045,Z1892,Z2850,Z4047⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4139,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1381,Z2257,Z3327⟩,⟨Z599,Z1537,Z2421,Z3708⟩,⟨Z898,Z1749,(R (R Z2721 u49 49) u61 61),Z3948⟩,⟨(R u70 Z1100 70),Z1952,Z2886,Z4065⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4156,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1415,Z2320,Z3386⟩,⟨(R u70 Z674 70),Z1570,Z2468,Z3778⟩,⟨Z937,Z1789,Z2778,Z3984⟩,⟨(R u71 Z1156 71),Z2011,(R u58 (R u57 Z2952 57) 58),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4104,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1257 121),(R Z2139 u41 41),(R (R Z3233 u59 59) u61 61)⟩,⟨Z500,(R Z1479 u125 125),Z2369,Z3572⟩,⟨Z758,(R Z1635 u128 128),Z2626,Z3866⟩,⟨Z1004,Z1849,Z2823,Z4033⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4121 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1346 u25 25) u59 59),Z2223,Z3278⟩,⟨Z557,Z1517,Z2398,Z3623⟩,⟨Z845,Z1695,Z2663,Z3920⟩,⟨(R Z1054 u69 69),Z1905,Z2856,Z4051⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4143,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1392,Z2269,Z3337⟩,⟨Z625,Z1541,Z2427,Z3721⟩,⟨Z903,Z1760,(R Z2747 u125 125),(R Z3958 u106 106)⟩,⟨Z1110,(R u7 Z1976 7),Z2904,Z4069⟩⟩,⟨⟨⟨Z417,Z4161,Z417,Z417⟩,Z1419,(R Z2327 u125 125),Z3434⟩,⟨(R u7 Z691 7),Z1575,(R Z2485 u128 128),Z3789⟩,⟨Z947,Z1799,Z2793,(R Z4001 u114 114)⟩,⟨Z1174,Z2025,(R u58 (R u57 Z2956 57) 58),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1191,Z2059,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z469 u106 106),Z4167,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1450 u25 25) u61 61),Z2332,Z3472⟩,⟨(R u71 Z723 71),Z1584,(R u121 Z2529 121),Z3817⟩,⟨Z976,Z1823,Z2807,Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4109,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1296,(R Z2195 u59 59),Z3257⟩,⟨Z516,Z1484,Z2383,Z3579⟩,⟨Z787,(R u1 Z1644 1),(R Z2645 u123 123),Z3882⟩,⟨Z1032,Z1866,Z2841,Z4038⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4126,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1371 u123 123),Z2230,Z3283⟩,⟨Z578,Z1523,Z2411,Z3652⟩,⟨Z873,Z1718,Z2690,Z3930⟩,⟨(R u70 Z1086 70),(R u70 Z1941 70),Z2872,Z4057⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4148 u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1408,(R (R Z2299 u41 41) u61 61),Z3372⟩,⟨(R u6 Z648 6),Z1561,Z2450,Z3759⟩,⟨Z916,Z1775,Z2753,Z3968⟩,⟨(R u71 Z1144 71),(R u71 Z1994 71),(R u121 Z2942 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1213,Z2063,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z477,Z1462,Z2341,Z3510⟩,⟨(R u71 Z730 71),Z1604,Z2560,Z3828⟩,⟨Z987,Z1831,Z2811,Z4024⟩⟩,⟨⟨⟨Z161,(R Z4114 u106 106),Z161,Z161⟩,(R Z1318 u122 122),Z2209,(R (R Z3263 u123 123) u125 125)⟩,⟨Z525,Z1509,Z2388,Z3614⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),Z2650,Z3886⟩,⟨Z1039,Z1883,Z2846,Z4043⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4132,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1375,Z2238,Z3319⟩,⟨Z587,Z1533,Z2418,Z3658⟩,⟨(R Z895 u114 114),Z1746,Z2700,Z3938⟩,⟨(R u70 Z1095 70),(R u70 Z1949 70),Z2883,Z4062⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4152 u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1412,Z2311,Z3380⟩,⟨(R u70 Z668 70),Z1566,Z2460,Z3763⟩,⟨Z931,Z1783,Z2757,Z3976⟩,⟨(R u71 Z1152 71),(R u71 Z2003 71),(R u58 (R u57 Z2948 57) 58),(R Z4079 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4101,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1251 121),(R u121 Z2107 121),(R (R Z3210 u122 122) u128 128)⟩,⟨Z484,(R Z1476 u125 125),Z2359,Z3534⟩,⟨Z751,Z1612,(R (R Z2616 u49 49) u59 59),Z3832⟩,⟨Z998,Z1846,Z2815,Z4030⟩⟩,⟨⟨⟨Z188,(R Z4118 u106 106),Z188,Z188⟩,Z1322,(R Z2220 u123 123),Z3272⟩,⟨Z550,Z1513,Z2394,Z3618⟩,⟨(R u65 Z834 65),(R u65 Z1684 65),Z2657,Z3916⟩,⟨Z1048,Z1895,Z2853,Z4048⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4140 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1383,Z2259,Z3328⟩,⟨(R Z602 u5 5),Z1538,Z2422,Z3716⟩,⟨Z899,Z1751,(R (R Z2722 u49 49) u61 61),Z3954⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),Z2888,(R Z4066 u106 106)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4157,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1416,(R Z2323 u125 125),Z3390⟩,⟨(R u70 Z676 70),Z1571,Z2474,Z3784⟩,⟨Z939,Z1794,Z2781,(R Z3993 u106 106)⟩,⟨Z1158,Z2016,(R u58 (R u57 Z2953 57) 58),(R Z4083 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1258 121),Z2170,(R (R Z3234 u59 59) u61 61)⟩,⟨Z504,(R Z1480 u125 125),Z2371,Z3574⟩,⟨Z760,(R Z1636 u128 128),Z2632,Z3868⟩,⟨Z1009,Z1850,Z2834,Z4034⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4122 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1353,Z2224,Z3279⟩,⟨Z559,Z1518,Z2399,Z3641⟩,⟨Z847,Z1696,Z2666,Z3924⟩,⟨(R u6 Z1069 6),Z1926,Z2857,(R Z4052 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4144,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1402,(R Z2271 u106 106),Z3339⟩,⟨(R Z627 u69 69),Z1543,Z2430,Z3722⟩,⟨Z905,Z1763,(R Z2748 u125 125),Z3960⟩,⟨(R u7 Z1118 7),(R u7 Z1978 7),(R Z2907 u128 128),(R Z4070 u114 114)⟩⟩,⟨⟨⟨Z434,Z4162,Z434,Z434⟩,Z1420,(R Z2328 u125 125),Z3437⟩,⟨(R u7 Z703 7),Z1576,(R Z2486 u128 128),Z3791⟩,⟨Z949,Z1800,Z2794,(R Z4002 u114 114)⟩,⟨Z1176,Z2028,Z3098,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1091938 ok1091938)
