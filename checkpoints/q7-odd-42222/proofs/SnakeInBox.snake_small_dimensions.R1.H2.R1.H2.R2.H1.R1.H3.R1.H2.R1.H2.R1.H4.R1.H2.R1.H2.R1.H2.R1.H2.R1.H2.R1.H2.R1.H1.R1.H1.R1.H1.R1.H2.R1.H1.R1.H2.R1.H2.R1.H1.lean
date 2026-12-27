import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 17047289928) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280857) (lf 1843297)) (node (node (lf 7379454317793297612932) (lf 3424615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 55528357404677) (lf 1581121) (lf 128108608659657)) (node (node (lf 29138736029715) (lf 16912539772) (lf 29138736029715) (lf 29138736029715)) (lf 58826892337187) (lf 1044949476249747652) (lf 1007699)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (lf 4362477585) (lf 14698602707) (lf 3211535))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 125359358771296) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 6778806307)) (node (node (lf 647199) (lf 3539313) (lf 647199) (lf 647199)) (lf 99517413499013) (lf 869298094524989600) (lf 8255299691)) (node (node (lf 99516071190661) (lf 126454038577176) (lf 99516071190661) (lf 99516071190661)) (lf 11068532859376786292772) (lf 1679437) (lf 16712007864)) (node (node (lf 18143888236557) (lf 138550545711156) (lf 18143888236557) (lf 18143888236557)) (lf 3557187619) (lf 12618104422856248672326) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624741008) (lf 139100906021021) (lf 1603340847750348836)) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (lf 6912532515) (lf 125907840344261) (lf 68726792429645)) (node (node (lf 5838725143) (lf 125354795368476) (lf 5838725143) (lf 5838725143)) (lf 4228259887) (lf 15906611405) (lf 16980476092)) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (lf 1387137825643986964) (lf 120960977617050) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3342687) (lf 22541666230281) (lf 22541666230281)) (lf 8338730055520019054755) (lf 35738356244527) (lf 13208400238163494748198)) (node (node (lf 1812111379) (lf 1597447) (lf 1812111379) (lf 1812111379)) (lf 128105521160359) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 1261025489527685128) (lf 125355600674856) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16040583343) (lf 5436416017) (lf 3285391)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 4228276247) (lf 15101305037) (lf 3440941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732817) (lf 2031695) (lf 35736342732817) (lf 35736342732817)) (lf 136901614182553) (lf 12986944728738600452128)) (node (node (lf 24740957888517) (lf 3441003) (lf 24740957888517) (lf 24740957888517)) (lf 95119098552483) (lf 175926223028256) (lf 128108608430249)) (node (node (lf 29138736029701) (lf 92369177608216) (lf 29138736029701) (lf 29138736029701)) (lf 10994736881380318601250) (lf 1044949476249747592) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106114751783081) (lf 14832787605) (lf 3326223))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893785) (lf 17047486560) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 15504023779)) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 6641602578041397330052) (lf 680003) (lf 7315742821)) (node (node (lf 10537312389) (lf 92369446043676) (lf 10537312389) (lf 10537312389)) (lf 130303739125925) (lf 7315497029) (lf 8389615675)) (node (node (lf 51129237020685) (lf 13087752250) (lf 51129237020685) (lf 51129237020685)) (lf 417811) (lf 14430126278) (lf 3326235))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (lf 2885984291) (lf 106115557073053) (lf 130307497435301)) (node (node (lf 9731940489) (lf 10469212167) (lf 9731940489) (lf 9731940489)) (lf 127005338443943) (lf 15369609413) (lf 139104127590605)) (node (node (lf 711652314142883974) (lf 17046929436) (lf 711652314142883974) (lf 711652314142883974)) (lf 7449468971) (lf 647239) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 117660629778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973740181) (lf 68725718605853) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 55528088969251) (lf 4228341807) (lf 131407277777095)) (node (node (lf 82814444134824463330082835) (lf 13422878792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128105521225897) (lf 44535120437257) (lf 7449976881)) (node (node (lf 101715094462613) (lf 17047027752) (lf 101715094462613) (lf 101715094462613)) (lf 35737416622121) (lf 114912724066449) (lf 3416479)) (node (node (lf 10805829783) (lf 2031683) (lf 10805829783) (lf 10805829783)) (lf 7986470935) (lf 123709890863261) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 53328528744465) (lf 2080847) (lf 53328528744465) (lf 53328528744465)) (lf 1116998273120665752) (lf 15101296848)) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 125905692565667) (lf 106115691421881) (lf 136904835670185)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (lf 102816082649251) (lf 876621) (lf 1728691)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 106114751733905) (lf 14765670548) (lf 3424531))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454621) (lf 17047519332) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 1876069)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 8412526040113556504708) (lf 1728707) (lf 59930565189677)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 130304812884109) (lf 100344827939109294114897932) (lf 68727732019293)) (node (node (lf 10478164982626875768844) (lf 117660227125306) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12148170899) (lf 118211594469526) (lf 3522845))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (lf 11208532131) (lf 139100905971885) (lf 1062975421309026468)) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (lf 22542605918217) (lf 1630279) (lf 138554371768524)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 91277957943850287122169894) (lf 1695943) (lf 17114710206)) (node (node (lf 1302559) (lf 16644571200) (lf 1302559) (lf 1302559)) (lf 103916265447589) (lf 68725718491165) (lf 3506473))) (node (node (node (lf 110512261111941) (lf 3375461) (lf 110512261111941) (lf 110512261111941)) (lf 29140078370853) (lf 106115691405471) (lf 127008828350631)) (node (node (lf 14161191059) (lf 15033171975) (lf 14161191059) (lf 14161191059)) (lf 8560118009301034123428) (lf 1477220814650114056) (lf 1657385143260282928)) (node (node (lf 6789122479188201341064) (lf 11543273516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 26941055115281) (lf 1008921229322190992) (lf 3522821)) (node (node (lf 12819095703) (lf 2080835) (lf 12819095703) (lf 12819095703)) (lf 1396180759026647062) (lf 16980353181) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820304) (lf 126458199326806) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11585104751532957909018) (lf 123709823778976)) (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905692598437) (lf 869299194305118384) (lf 1117020815994978472)) (node (node (lf 12147925139) (lf 10201194520) (lf 12147925139) (lf 12147925139)) (lf 102266259726498) (lf 1679555) (lf 974935)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 864788446778294416) (lf 1761367) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 16913465468) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665309) (lf 1603340847750594628)) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (lf 3154452519) (lf 55530236715013) (lf 7315693613)) (node (node (lf 47830836387863) (lf 10469629980) (lf 47830836387863) (lf 47830836387863)) (lf 8707709974640019669132) (lf 14027432077) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 16644522042) (lf 121506840682651) (lf 121506840682651)) (lf 1482805) (lf 6241869851) (lf 3359011))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 11476983971) (lf 9298023808194401632412) (lf 61029808136231)) (node (node (lf 14027202705) (lf 12482723847) (lf 14027202705) (lf 14027202705)) (lf 1333091880732508168) (lf 98531217821735768159698950) (lf 1957999)) (node (node (lf 18143619751945) (lf 11274936360) (lf 18143619751945) (lf 18143619751945)) (lf 12819226795) (lf 5436448841) (lf 3195139)) (node (node (lf 6375612447) (lf 13423370312) (lf 6375612447) (lf 6375612447)) (lf 846777897163571348) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 110512261243017) (lf 3506533) (lf 110512261243017) (lf 110512261243017)) (lf 55528894308389) (lf 140200551866543) (lf 1044962122311188646)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 8560118009301034107016) (lf 128106595147973) (lf 1007735)) (node (node (lf 828750302635278472) (lf 13892943916) (lf 828750302635278472) (lf 828750302635278472)) (lf 3288702993) (lf 12470404365078690807826) (lf 3227913)) (node (node (lf 35736342749213) (lf 123158724870216) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703129) (lf 53332690001951) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 18143888220177) (lf 14362001487) (lf 18143888220177) (lf 18143888220177)) (lf 106115288604825) (lf 53332690051153)) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (lf 55528894275589) (lf 35738356162593) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 2080775) (lf 29139004465171) (lf 29139004465171)) (lf 58827831877675) (lf 936859236700815496) (lf 1007667)) (node (node (lf 50029725442067) (lf 16644407340) (lf 50029725442067) (lf 50029725442067)) (lf 91880723694654925561987088) (lf 14430134419) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 102816351084699) (lf 7181492323)) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (lf 125906229502117) (lf 1597507) (lf 7449960491)) (node (node (lf 10268876933) (lf 16644243480) (lf 10268876933) (lf 10268876933)) (lf 11068532859376786292748) (lf 5436448837) (lf 16712007864)) (node (node (lf 51129237069845) (lf 17047126068) (lf 51129237069845) (lf 51129237069845)) (lf 3557187603) (lf 12618104422856248672278) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 8265006124671490523280) (lf 106115557138605) (lf 130307766132933)) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (lf 6912598055) (lf 15369576645) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 126454307012636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449485359) (lf 14832738445) (lf 16980345020)) (node (node (lf 121508719730837) (lf 109964048269376) (lf 121508719730837) (lf 121508719730837)) (lf 169328347742228) (lf 1810525) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (lf 1351717) (lf 35738356244511) (lf 13208400242012120989734)) (node (node (lf 5570207763) (lf 1105987) (lf 5570207763) (lf 5570207763)) (lf 101716705222821) (lf 1646665) (lf 140203773452463)) (node (node (lf 1261025489527668744) (lf 126455112319016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8781505959783715651750) (lf 6510223377) (lf 3293443)) (node (node (lf 6375858207) (lf 15033983072) (lf 6375858207) (lf 6375858207)) (lf 3422871575) (lf 16980386013) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 2031823) (lf 53328528777233) (lf 53328528777233)) (lf 864792845361676440) (lf 1585320401457250336)) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (lf 99517145063587) (lf 1441187619047604256) (lf 136904835899593)) (node (node (lf 29139004465157) (lf 94568200896536) (lf 29139004465157) (lf 29139004465157)) (lf 96218878664867) (lf 1044949476249731208) (lf 13651140118577370775602)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 106114751766697) (lf 14161584277) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 15369789603)) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 8412526040113757855906) (lf 811075) (lf 8389501035)) (node (node (lf 12147990677) (lf 94568469331996) (lf 12147990677) (lf 12147990677)) (lf 130303739125901) (lf 5167947789) (lf 8255266875)) (node (node (lf 10478164982626875818004) (lf 109963645616186) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 3959840787) (lf 14430126230) (lf 3375389))) (node (node (node (lf 188423) (lf 3227987) (lf 188423) (lf 188423)) (lf 6644080675) (lf 139101174472877) (lf 1062977070778040516)) (node (node (lf 10805715085) (lf 10470088732) (lf 10805715085) (lf 10805715085)) (lf 783718705347707014) (lf 13758931077) (lf 139104127590573)) (node (node (lf 963853893275631750) (lf 94569274638376) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228243495) (lf 778319) (lf 2089198)) (node (node (lf 8117414157133615939724) (lf 123158187999296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996995749) (lf 68725987057741) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140078338083) (lf 4228341791) (lf 131407277777063)) (node (node (lf 10134659219) (lf 1105999) (lf 10134659219) (lf 10134659219)) (lf 128104984289417) (lf 1477224663142154308) (lf 7315529777)) (node (node (lf 101715631349911) (lf 98967589650476) (lf 101715631349911) (lf 101715631349911)) (lf 3288719401) (lf 123709085524113) (lf 3449251)) (node (node (lf 12819112095) (lf 2031811) (lf 12819112095) (lf 12819112095)) (lf 1396149972701069334) (lf 139103322218653) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 2080975) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 123709823778976)) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (lf 125906229436579) (lf 106115691421857) (lf 1117020816129425608)) (node (node (lf 10268876947) (lf 10201096216) (lf 10268876947) (lf 10268876947)) (lf 95669055742114) (lf 745551) (lf 15168323762)) (node (node (lf 120409073885339) (lf 12080242740) (lf 120409073885339) (lf 120409073885339)) (lf 864788446912544936) (lf 14094467220) (lf 3490067))) (node (node (node (lf 78582687194285503361908741) (lf 3457353) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677861009) (lf 16644882534) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187741) (lf 59930162520133)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 8412526040113757855876) (lf 1859779) (lf 68726792478765)) (node (node (lf 1677910035) (lf 10469531676) (lf 1677910035) (lf 1677910035)) (lf 6936768500368374268044) (lf 14027432133) (lf 1711436586065690716)) (node (node (lf 88521223397525) (lf 123157785346106) (lf 88521223397525) (lf 88521223397525)) (lf 12550824099) (lf 1794139) (lf 3440927))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (lf 11476967587) (lf 139100905971869) (lf 1062977070777794724)) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (lf 1333091880732508196) (lf 56630687899719) (lf 138554371768492)) (node (node (lf 18143619768341) (lf 11274838056) (lf 18143619768341) (lf 18143619768341)) (lf 12819243183) (lf 1958095) (lf 17114710206)) (node (node (lf 2214846491) (lf 138551351017536) (lf 2214846491) (lf 2214846491)) (lf 103916265447573) (lf 12839366271999406604316) (lf 3522857))) (node (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (lf 24741763391493) (lf 140200686117051) (lf 131407143297191)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 8560081976655523119240) (lf 1477224663142154248) (lf 1657385143260282928)) (node (node (lf 720660063086346376) (lf 13087637548) (lf 720660063086346376) (lf 720660063086346376)) (lf 3288703017) (lf 1728595) (lf 3547567)) (node (node (lf 855771900802187414) (lf 2080963) (lf 855771900802187414) (lf 855771900802187414)) (lf 1396180759831953430) (lf 139103053652125) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 16644751446) (lf 88521357631641) (lf 88521357631641)) (lf 11585104751532957843482) (lf 1859683)) (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517145063557) (lf 869299194305118368) (lf 7449976939)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (lf 1417261) (lf 1794253) (lf 2040040)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 1466419) (lf 65427317907527) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 2081016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 1603340847750594596)) (node (node (lf 2214731789) (lf 3441021) (lf 2214731789) (lf 2214731789)) (lf 56628003282983) (lf 11953832472922519257092) (lf 8389501005)) (node (node (lf 5838675991) (lf 13892812828) (lf 5838675991) (lf 5838675991)) (lf 8707709976289488437388) (lf 14832738501) (lf 208915598770268)) (node (node (lf 103914386186389) (lf 138550948364346) (lf 103914386186389) (lf 103914386186389)) (lf 169328347856932) (lf 14832853203) (lf 3391779))) (node (node (node (lf 22541666164741) (lf 3211615) (lf 22541666164741) (lf 22541666164741)) (lf 12013854883) (lf 9298010295745849426076) (lf 65427854647335)) (node (node (lf 7674638256168252833928) (lf 12483354682) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1333091880732491784) (lf 127008023060679) (lf 7449960551)) (node (node (lf 10330320810210796666888) (lf 13892911144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16040452267) (lf 6510223437) (lf 3227907)) (node (node (lf 2080595991) (lf 1597519) (lf 2080595991) (lf 2080595991)) (lf 828761849185206420) (lf 16980353243) (lf 3309867))) (node (node (node (lf 6198790635083801870468) (lf 3539301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 55528088969221) (lf 140200551866527) (lf 1071984270166769830)) (node (node (lf 7748434236364146507923) (lf 2031623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1400875) (lf 128107132035271) (lf 974947)) (node (node (lf 828750302635262088) (lf 117659287601196) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737416572945) (lf 1761491) (lf 3178765)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184565) (lf 52232909938719) (lf 3408183))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 15033172047) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 1585320401457348688)) (node (node (lf 24740152582149) (lf 3539303) (lf 24740152582149) (lf 24740152582149)) (lf 88253503491431971867082756) (lf 1441187619047604256) (lf 136904835915977)) (node (node (lf 15944596496389) (lf 2080903) (lf 15944596496389) (lf 15944596496389)) (lf 58827831894059) (lf 8560226109437932765320) (lf 811091)) (node (node (lf 50031738724379) (lf 138550008840236) (lf 50031738724379) (lf 50031738724379)) (lf 97318524526761) (lf 14698569875) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 16644833376) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221098) (lf 6913024035)) (node (node (lf 9961593105864873607174) (lf 3391859) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 125905692565637) (lf 565315) (lf 109412288176133265261609002)) (node (node (lf 12147957909) (lf 138548666662936) (lf 12147957909) (lf 12147957909)) (lf 11068532859376786243596) (lf 5436448781) (lf 8389615723)) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (lf 483379) (lf 12618104419007622332438) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1335331) (lf 106115557138589) (lf 130307766132901)) (node (node (lf 5436088337) (lf 10200743943) (lf 5436088337) (lf 5436088337)) (lf 88859811084653856798556166) (lf 13490495621) (lf 59930162339885)) (node (node (lf 118207768879251) (lf 16644276252) (lf 118207768879251) (lf 118207768879251)) (lf 3154468903) (lf 8707854109071898083468) (lf 139104060407996)) (node (node (lf 6936696433977169445004) (lf 12885549120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916265447603) (lf 68725987057755) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (lf 24741763391523) (lf 4362592303) (lf 131407277777123)) (node (node (lf 1812127763) (lf 1597575) (lf 1812127763) (lf 1812127763)) (lf 101716168319113) (lf 44535120453701) (lf 131407076245678)) (node (node (lf 88520954929301) (lf 16644374568) (lf 88520954929301) (lf 88520954929301)) (lf 1450033) (lf 101553310987325458780586000) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228177943) (lf 15101304989) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 16912449615) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120764056) (lf 1585320401323032608)) (node (node (lf 9887797112474236461060) (lf 3211631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905424130211) (lf 1441187619047604256) (lf 136904835899561)) (node (node (lf 10182728842672787832836) (lf 98966247473176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 102816082665643) (lf 647245) (lf 1859795)) (node (node (lf 120407194837147) (lf 12080144436) (lf 120407194837147) (lf 120407194837147)) (lf 97318390276241) (lf 14832672917) (lf 3358995))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 16644866148) (lf 106113677893777) (lf 106113677893777)) (lf 855786745484361882) (lf 15504007331)) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (lf 8412490009117514285188) (lf 1614019) (lf 7315742765)) (node (node (lf 12147925125) (lf 98966515908636) (lf 12147925125) (lf 12147925125)) (lf 130304007577765) (lf 7315628109) (lf 8255135803)) (node (node (lf 10478164982626875817996) (lf 12482895930) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12550840499) (lf 118211594469526) (lf 3391773))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (lf 2886000675) (lf 139101174472861) (lf 1062977070778040484)) (node (node (lf 14026940557) (lf 11274616839) (lf 14026940557) (lf 14026940557)) (lf 1384489) (lf 15369543813) (lf 130307497500845)) (node (node (lf 963857191877664902) (lf 98967321215016) (lf 963857191877664902) (lf 963857191877664902)) (lf 7449468967) (lf 909391) (lf 17114710206)) (node (node (lf 8117414155484147122316) (lf 125357211287616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103915996995733) (lf 53332555702301) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (lf 55528357404707) (lf 11732417495893935505438) (lf 128108608413863)) (node (node (lf 10403094675) (lf 1695879) (lf 10403094675) (lf 10403094675)) (lf 128105521160329) (lf 12101424440460528091144) (lf 202317522370640)) (node (node (lf 88520954912905) (lf 102266124582956) (lf 88520954912905) (lf 88520954912905)) (lf 4362477615) (lf 1008921229322191048) (lf 3482023)) (node (node (lf 10671579287) (lf 16912449603) (lf 10671579287) (lf 10671579287)) (lf 1396180759832051750) (lf 16980353229) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 11584834533905444192282) (lf 15101296800)) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (lf 99517413531813) (lf 106115691389105) (lf 1117020816129425576)) (node (node (lf 99516339626131) (lf 13087473688) (lf 99516339626131) (lf 99516339626131)) (lf 102266259734699) (lf 876623) (lf 7986798679)) (node (node (lf 120409073868947) (lf 13893009460) (lf 120409073868947) (lf 120409073868947)) (lf 797232803100295312) (lf 120960373522580) (lf 3522835))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472891) (lf 59930162520101)) (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 1368103) (lf 1613893) (lf 8389501029)) (node (node (lf 47830433718291) (lf 13087506460) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488486564) (lf 14832771277) (lf 208915598884972)) (node (node (lf 88521223397517) (lf 125356808634426) (lf 88521223397517) (lf 88521223397517)) (lf 12550824083) (lf 6376104027) (lf 3178785))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (lf 12013838499) (lf 139100905906333) (lf 1892455)) (node (node (lf 11879587985) (lf 12080021511) (lf 11879587985) (lf 11879587985)) (lf 10920688686960707141640) (lf 98530627489893313900199942) (lf 130307430383788)) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (lf 16040468655) (lf 1712209) (lf 3162371)) (node (node (lf 2214846487) (lf 17047224384) (lf 2214846487) (lf 2214846487)) (lf 101716973625493) (lf 15101305051) (lf 3162411))) (node (node (node (lf 110511187435657) (lf 3424613) (lf 110511187435657) (lf 110511187435657)) (lf 55528357437477) (lf 140200686117039) (lf 1071984270166999238)) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (lf 8560118005452542083208) (lf 1477224663142137864) (lf 202317522141232)) (node (node (lf 828750302635278484) (lf 109962706092076) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737416605713) (lf 6107619411) (lf 3383707)) (node (node (lf 1318945) (lf 13422420040) (lf 1318945) (lf 1318945)) (lf 11437512784544167936022) (lf 9298167940976811278492) (lf 3506485)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910173) (lf 138552827412566) (lf 106113677910173) (lf 106113677910173)) (lf 11585104749883086422042) (lf 6913040483)) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 125906229469349) (lf 869299194305052832) (lf 7315742763)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 26941055131685) (lf 1794243) (lf 16712007864)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 434227) (lf 65427317907479) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624773784) (lf 17047715964) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103916399599773) (lf 1603336999258325028)) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (lf 6912548903) (lf 11953940561512599404548) (lf 8389500973)) (node (node (lf 2080563219) (lf 117658213859356) (lf 2080563219) (lf 2080563219)) (lf 1433647) (lf 15906480325) (lf 139104127525053)) (node (node (lf 121506572230805) (lf 17047175226) (lf 121506572230805) (lf 121506572230805)) (lf 169328347856916) (lf 14832853147) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3244383) (lf 40133852209157) (lf 40133852209157)) (lf 12013887651) (lf 1564735) (lf 13208400242012121219142)) (node (node (lf 1204243) (lf 12885426183) (lf 1204243) (lf 1204243)) (lf 92919941079177) (lf 7896134315035445444742) (lf 7449960495)) (node (node (lf 1261025489527685140) (lf 117659019165736) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819226791) (lf 6510223433) (lf 3252619)) (node (node (lf 4228112411) (lf 14362001475) (lf 4228112411) (lf 4228112411)) (lf 846776247694688404) (lf 14832853149) (lf 3326251))) (node (node (node (lf 7379382255801213173892) (lf 3359079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 29140078338053) (lf 864796144299262110) (lf 1071983720075411622)) (node (node (lf 1220629) (lf 2031751) (lf 1220629) (lf 1220629)) (lf 32438747504683) (lf 128107132035269) (lf 974899)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (lf 4362477609) (lf 1794259) (lf 3195149)) (node (node (lf 35736342749209) (lf 16644636744) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 12913153249393756454942) (lf 3424567))))) (node (node (node (node (node (lf 548899) (lf 3391803) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 15301640271) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 1585320401457348640)) (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 88255274378863047984037892) (lf 175926223028272) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 85772107743256) (lf 29139004497941) (lf 29139004497941)) (lf 10994736874783114616866) (lf 1044945627757707400) (lf 811059)) (node (node (lf 50031738740763) (lf 17047060524) (lf 50031738740763) (lf 50031738740763)) (lf 106114751783085) (lf 14832787653) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 855787295844221082) (lf 106993846205060452603936802)) (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (lf 125906229436549) (lf 581699) (lf 1941613)) (node (node (lf 99516339626117) (lf 17046896664) (lf 99516339626117) (lf 99516339626117)) (lf 97318390292621) (lf 6241755205) (lf 8389615707)) (node (node (lf 51129505521685) (lf 12482797626) (lf 51129505521685) (lf 51129505521685)) (lf 417827) (lf 12618104422856248573974) (lf 3522841))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (lf 2617548835) (lf 139101174472885) (lf 128108474179749)) (node (node (lf 82209907429036952849055752) (lf 10201653272) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 127004935774371) (lf 125907571875973) (lf 68726792233005)) (node (node (lf 118208171548823) (lf 138548935098396) (lf 118208171548823) (lf 118208171548823)) (lf 4228243499) (lf 663631) (lf 139104060407996)) (node (node (lf 8117288054694580748428) (lf 13893107776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101716973740197) (lf 53332555816989) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (lf 29139809902627) (lf 4362592287) (lf 128108608643271)) (node (node (lf 5570224147) (lf 13422362631) (lf 5570224147) (lf 5570224147)) (lf 128105521160357) (lf 44535120453641) (lf 139654017433774)) (node (node (lf 84122774184073) (lf 138549740404776) (lf 84122774184073) (lf 84122774184073)) (lf 35737416622125) (lf 123709085556937) (lf 3350935)) (node (node (lf 10805829787) (lf 15302418532) (lf 10805829787) (lf 10805829787)) (lf 7986470951) (lf 139103322218701) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 35736342700049) (lf 16913129596) (lf 35736342700049) (lf 35736342700049)) (lf 1116994424494424216) (lf 123709890896033)) (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517413499043) (lf 175926222913568) (lf 128108474212521)) (node (node (lf 86321931657363) (lf 102264782405656) (lf 86321931657363) (lf 86321931657363)) (lf 102815948431523) (lf 630851) (lf 1859763)) (node (node (lf 102814874558611) (lf 13087703092) (lf 102814874558611) (lf 102814874558611)) (lf 106114751766673) (lf 14765670596) (lf 3391763))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187765) (lf 1035953273856082082)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 8412526037914533249156) (lf 1630403) (lf 68726792478821)) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130304812916909) (lf 6241755149) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 13893058618) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12148170915) (lf 14430027926) (lf 3490077))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (lf 87650737709102135901454371) (lf 103915996946589) (lf 1044961022799544484)) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (lf 26940786663461) (lf 8412634141899923931268) (lf 139104127393965)) (node (node (lf 963857191810515078) (lf 102265856147496) (lf 963857191810515078) (lf 963857191810515078)) (lf 7449600047) (lf 1712335) (lf 2089150)) (node (node (lf 8117414157133615890572) (lf 126456722931776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 99517816152213) (lf 68725987057693) (lf 3457321))) (node (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (lf 55528894275619) (lf 106115691405487) (lf 131407143526599)) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (lf 6789194545579406164104) (lf 12101424440460528091144) (lf 202317522370608)) (node (node (lf 101715631349909) (lf 105564659515436) (lf 101715631349909) (lf 101715631349909)) (lf 35737416605737) (lf 941365585509941392) (lf 3514795)) (node (node (lf 12819095707) (lf 16913031292) (lf 12819095707) (lf 12819095707)) (lf 1396180759832051734) (lf 14832738461) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 125358687682646) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11585104751532957909034) (lf 15101198496)) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 95119098552453) (lf 106115691389089) (lf 1049465172316979368)) (node (node (lf 10537312403) (lf 109961363914776) (lf 10537312403) (lf 10537312403)) (lf 102266125508770) (lf 12175328519692063703106) (lf 974951)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 864788446912512144) (lf 14765555860) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 17047535718) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 59930162274341)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 2751782947) (lf 55530505183301) (lf 7315693645)) (node (node (lf 2080579607) (lf 109961632350236) (lf 2080579607) (lf 2080579607)) (lf 8707709976289488486540) (lf 15906513101) (lf 208915598884956)) (node (node (lf 103914654638235) (lf 126456320278586) (lf 103914654638235) (lf 103914654638235)) (lf 837768498751226002) (lf 8255152219) (lf 3277089))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (lf 15235063971) (lf 7084401006900703232156) (lf 61029808365607)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 1333088032240467976) (lf 98531217785703672605851654) (lf 138554371571884)) (node (node (lf 18143619768329) (lf 109962437656616) (lf 18143619768329) (lf 18143619768329)) (lf 11745452199) (lf 53331750395977) (lf 3187075)) (node (node (lf 4228128799) (lf 13422362691) (lf 4228128799) (lf 4228128799)) (lf 846777897163571364) (lf 139103322218715) (lf 3195179))) (node (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (lf 29139809902597) (lf 140200686117023) (lf 1071984270166999206)) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (lf 8560118009301034123400) (lf 114912455614661) (lf 202317387923504)) (node (node (lf 828746454143238280) (lf 11543371820) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362477613) (lf 5839151123) (lf 3178761)) (node (node (lf 18144022470681) (lf 117661166649416) (lf 18144022470681) (lf 18144022470681)) (lf 106115288703145) (lf 53332690034775) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 17047404630) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 7181475939)) (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (lf 125905424130181) (lf 869299194036617376) (lf 7449960547)) (node (node (lf 10537345173) (lf 125354526933016) (lf 10537345173) (lf 10537345173)) (lf 11068262641749675245580) (lf 119860593524930) (lf 2039992)) (node (node (lf 18143888236565) (lf 16644472884) (lf 18143888236565) (lf 18143888236565)) (lf 3959857203) (lf 65426780905495) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624773776) (lf 139100906021037) (lf 13134568224772871192612)) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (lf 3154436131) (lf 13758963909) (lf 7315497005)) (node (node (lf 5838659603) (lf 123155772080156) (lf 5838659603) (lf 5838659603)) (lf 3288719399) (lf 13758931085) (lf 16980476124)) (node (node (lf 103914654638229) (lf 12885450816) (lf 103914654638229) (lf 103914654638229)) (lf 1387137825643986964) (lf 14698569883) (lf 3195173))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 15235113123) (lf 4362592315) (lf 13208400242012121219110)) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (lf 101716705222823) (lf 8486430125394151096454) (lf 7449927727)) (node (node (lf 1261021641035644936) (lf 123156577386536) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16040452263) (lf 53331750363153) (lf 3260675)) (node (node (lf 4228112407) (lf 14362894422) (lf 4228112407) (lf 4228112407)) (lf 846777897163456660) (lf 139103053766813) (lf 3391789))) (node (node (node (lf 7379454313395251101828) (lf 3408231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 55528894341157) (lf 1144019871287591070) (lf 136904835916005)) (node (node (lf 15944596496403) (lf 16912449543) (lf 15944596496403) (lf 15944596496403)) (lf 32438613270563) (lf 128106595131529) (lf 1007715)) (node (node (lf 32437673631771) (lf 125355869110316) (lf 32437673631771) (lf 32437673631771)) (lf 3288670225) (lf 1728659) (lf 3162383)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280873) (lf 12913148743045081579550) (lf 3473719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117c51fc377090d 0x290e261858e9483 0x29162e385f70c0d 0x291e2ad85cd0c19) (w 0x29262d1870907dd 0x292e0a085f908ce 0x293616186df0cbd 0x1c64527c13b0b49)) (q (w 0x294e1ff872094a3 0x2956117821f0169 0x1fa63bf88b10fd1 0xfba52bc8b90fdd) (w 0x1ca439a4a598ff2 0x29763b587f094b7 0x20f252fc5e30e7d 0x2428b875b115a))) (q (q (w 0x2a4055847c94c3 0x20763b9881c94c7 0xbca532c39d0779 0xeea533c05906ca) (w 0x227c43b4a69873e 0x18ec536c7f314d7 0x243ae875a94df 0x1d6445987808ebb)) (q (w 0x5fc538c009014a 0x6c40d580890302 0x29d6457881694e7 0x29de00680170559) (w 0x204c53cc8c30ff1 0xaf424283ed14f7 0x21f253ec71706de 0x16143894a7f9186)))) (q (q (q (w 0x2a0e1fb84989503 0x2054542c8b9116d 0x2a262448737150f 0x2a22545ca870911) (w 0xe7c1de4a898426 0x2a3e52e88ba951b 0x2a461cf8739077a 0x16c2549c2790775)) (q (w 0x8e405a4a958af6 0x9fc1dd4a97844a 0x2a6e13883ba9533 0x1e22303c5cf0c0d) (w 0x20ac3b3c0a50ece 0x2a76049833a8f13 0xf7254fc5c30e65 0x22c43bb4aa18256))) (q (q (w 0x1ae052806b0efe 0x1c2a551c05902c1 0x8d405a4aa59146 0x44c2bf8590954f) (w 0x2aae46188b49553 0x228e38587371146 0x2ab63f788b90f3d 0x15ec2d44aaf82be)) (q (w 0x2ace3b987f69563 0x1c4a55ac6a70e81 0x22bc4284ab78afa 0x1ff645787fc9573) (w 0x123a55dc5f10e8d 0x3cc0a44abd840a 0x1a0c33b4abf83da 0x15fc3894ac18c52))))) (q (q (q (q (w 0x2b16346864c9587 0x2202401c7731005 0x4641ec4881915e 0x2a1444c4ac78762) (w 0x2b2e40a848e9593 0x206c434c86b10d1 0x2b3e543848e959b 0x1642568c67f0e39)) (q (w 0x11743a74ad38bc6 0x2b5e2f8874295ab 0x1c4a56cc5e50b21 0x150436b4adb8c56) (w 0x1e04459883a95bb 0x1b6c56fc0a50a2e 0x230c3ce4ae18dbe 0x2b8e0ae87f98ff2))) (q (q (w 0x1c4a572c8c3112d 0x18ac3274ae784ae 0x2bae53c87c895d3 0x117c53e4aed87e2) (w 0x2bbe346872294fb 0x19fc38d4af187fe 0x2bd63a58a3095e7 0x2bde20083fd12c9)) (q (w 0x7257cc4470e85 0x21d24d4c9a911b6 0x2bee3f08875915e 0x7257ec57f01f5) (w 0x100c4e84aff8226 0xff44cf4b018812 0xa544bf4b038812 0x2c1e3658746960b)))) (q (q (q (w 0x20523ebc8b30fad 0x1b2c3a04b0994ae 0x1d2622587489617 0xe2c14a83f705dd) (w 0x2c3e45787e0961b 0xec4588c11107b1 0x2c5634887229627 0x1fc258bc11915f9)) (q (w 0x22e43ef4b0f961e 0x183258cc8150fbf 0x164a58dc76910c6 0x2bfe386862b15fe) (w 0x1b2c58ec44b0e81 0x2c863b58864963f 0x1d3a591c57d0b21 0xebc1eb4b2588e6))) (q (q (w 0xc9457d8640964f 0xa2c1eb4afb8d86 0x2cae17d842a9653 0x2d2596c8b910e5) (w 0x227c3f14b2f8712 0x1ec2598c8bd0fc7 0x154428447b18ee6 0x1db43f94b338a9e)) (q (w 0xd4c0f580b4966b 0x11c623880b4966f 0x18f259cc39d07d9 0x141a59dc3bf14da) (w 0x2cf600e84ad095e 0x21dc3b687f30781 0x2d0611b8178967f 0x15c25a1c39d077d)))))) (q (q (q (q (q (w 0x14262848507097e 0x22f25a2c4c30c9d 0x2cc439a4b47913e 0x1ca439b4b31864a) (w 0x2d2e2bf85929693 0x16b25a6c6c30e69 0x117c2424b4f89b6 0x1fbc3b48aca96a3)) (q (w 0x28a23f7c3c30ed3 0x11441eb4acb8e9e 0x14f429d873e96a7 0x2d5e314864e96ab) (w 0x2d4a3d6c8b90f59 0x1b2c3264b53851e 0x2d6e14783dc96b3 0x18a43254b5d88a2))) (q (q (w 0x2d86225874296bf 0x21dc3b687f30785 0x2d961ac80b496c7 0xcd25b3c45d084d) (w 0x47c0bb4335861e 0x21f6572887c96d3 0x2b9617b825105f1 0x2dae23a84770169)) (q (w 0x11343a14b6d8936 0x159c30c4b6f8be2 0x2dce3488a5296e3 0x1d0a5bac70d0b21) (w 0x1a741844b7788a6 0x5ca18fc31f064a 0x102458a4b79823e 0x2df6220874296f7)))) (q (q (q (w 0x7ac5b24b7f8be2 0x79c5b2c4270856 0x11c623784709703 0x17c45c1c57b0b21) (w 0x10aa5c3c11f170b 0x201420c4b89861e 0xa241774b8b8eea 0x11e423d80b4971b)) (q (w 0x88c0f58aca971f 0x1dbe3b787ae9597 0x10623d7c437084d 0x145a5c8c3a508be) (w 0x130c325483b9076 0x2e56203871e9727 0x10925cbc7030e6d 0xe2c5c64b99861e))) (q (q (w 0x8a411589ca971b 0x267c13c8a2c9737 0x2e7e53683ba973b 0x1bfc3818ba18c7a) (w 0x8f405482429747 0xd841ad8424847b 0x22bc45d42438dce 0xf045478734974b)) (q (w 0x158c37b4ba7873e 0x29c25d5c3811753 0xfb409f82c30582 0x187431d4bad87de) (w 0x1d5c41c8516975f 0x3541aa80b49073 0x2ec626d8ab086ab 0x185a5d9c1230b25))))) (q (q (q (q (w 0x29e445a4bb582d6 0x2ee6146864c976f 0x20125ddc57d0b1d 0x16042d44aab9556) (w 0xa7c266864e977b 0x2f062bd8712977f 0x18a426186810c9d 0x2f162be85949787)) (q (w 0x1e5a5e3c4c90b1d 0x2408687551162 0x2f2606a80b48f2f 0x203e3c28891101d) (w 0x211c10b80670ac9 0x2943bf87570f6a 0x31416982db0696 0x3b42de8198818b))) (q (q (w 0xaac00782b28eaf 0xace461884c8557 0x2f12423c5e30b2d 0x2b3c39a484d8bb6) (w 0xaf416b4bc58426 0x2f3653d84869797 0x1cd25e7c2bd05a5 0x22dc5e8c63b0dfe)) (q (w 0x2a1c243487390e6 0x2f4e394845f0e6a 0x252a5eac68305e1 0x9fc13c89810d0e) (w 0x2f5e31c86410c3a 0x2f661bb86bd17a5 0x2f6e38b82bd07d9 0x18a426d86810cf1)))) (q (q (q (w 0x2f7e2ae84f297bb 0x2ee2553c223154d 0x2a6a5dcc6290d06 0x1bfc31d4be1873e) (w 0x21dc5f2c73917c7 0x1fcc3b5876d1176 0x29d43d0476b8fe2 0x5745f4c48517cf)) (q (w 0x193a5f6c45d17d7 0x21ac3d244c7898e 0x2fc60f6819a97df 0x9661ab82590631) (w 0xd5e15c846907d9 0x20fa5f9c0970675 0x1d8642c85170ec2 0x194241fc27305b5))) (q (q (w 0x25c0e748598992 0x2fde341864c97eb 0x1c6a5fcc06702c5 0x81c5fc4bfb8d16) (w 0x2ffe1bb848e97fb 0x1874600c6b90c75 0x2fc60798bf09807 0x1904602cb2d0f95)) (q (w 0x1f3c44f87a2980f 0xb6c605c1631813 0x1222606c37d00ce 0x20f428b4c0f840a) (w 0x30462ae860c907b 0x1234609ca751061 0x30562ae821309ea 0x123453aca750f99))))))) (q (q (q (q (q (q (w 0x306615183dc982f 0xb6a3e6c8af0f99 0xfec38e4a7594ea 0x29f61d28a7c9837) (w 0x2f3c3b6c76d0f9d 0xce260fc37d183b 0x1a1438d4c21812e 0x205c3fe8bda9847)) (q (w 0x1c6409d8a58984b 0x4ac1ec47758eea 0x30a6204871e984f 0x292615ca57105d) (w 0x1dcc3d347818f02 0x1e8645787a08ee7 0x1cd23d3cbe717f9 0x2d1c43b4c2d8d6a))) (q (q (w 0x2d1e103860c90ef 0x30be39a88770c71 0x1fa61c187e90149 0x2d2618c6b50c71) (w 0x1982619c38f070e 0x8b42384c3589a6 0x30e635a8a30986f 0x30ee09d871907dd)) (q (w 0x1cd461ecac90ded 0x30e63468c38987f 0xb623e7cb350f9d 0x9e45a14b35857a) (w 0x4dc0998a709883 0x2407f82189887 0x22b4458875b0f6a 0x1d6e05287830efe)))) (q (q (q (w 0x30ea622c39d0775 0x117c1d2848514f6 0x312603c8506988f 0x1ce443bc8770c75) (w 0x58a625c7030e0e 0x1c442c94c4d820e 0x147a628c3db189f 0xf72629c5ef0bba)) (q (w 0x315e2c98c558e22 0x314e4f98a1318a5 0x170262cc55f09e5 0x1fd41de4c5b8bb6) (w 0x41c3d2c7a510d6 0xe741f84c4d989a 0x317e3d2816298bb 0x18ea439c8b910e5))) (q (q (w 0x318630e8bcf180a 0x584631cbe7091d 0xb6a633c13b18cb 0x10dc1ee4c6984f2) (w 0x29ec2444c6b875a 0x56a637cc3b18db 0x164a638c3bd155a 0x210c28b4c738af6)) (q (w 0x31d61fb83de9087 0x31de39485cf0e6d 0x1f2263cc5f10b2d 0x16aa63dc66114fe) (w 0x2c6c45b4c7d8af6 0x2c6e343871c916f 0xf7a63fc719143d 0x1c5c51b4c8187fe))))) (q (q (q (q (w 0x4ec1ce8c709907 0xe740838c70990b 0x21465908850990f 0x1de2590c62d0e25) (w 0x1e417b4779915a 0x322e09d815e9913 0x22411c8ad1045 0x73a646c8b10eaa)) (q (w 0x1682647c093044e 0x722648c5750bee 0xc3c1304c93831e 0xa241878332992b) (w 0x326609885aa992f 0x1fc63f88ba50e6d 0x1fc41de4ba58df2 0x326e37c87368fe3))) (q (q (w 0x1cea64ec55d0ded 0x1cc06d4c9f8d7a 0x328e5b5874e9943 0x185a652c0fd0779) (w 0xe445974ca78ad6 0x32a61ce8a9a965f 0x32ae13f827112c1 0x312e625876b0775)) (q (w 0x16a2656c45d17b5 0xa645ab45bb8b76 0x32be353865296af 0x1fde40f87f714c9) (w 0x32c61df87cf05a5 0x712659c4030941 0x16f42134cb58126 0x32e61ce8bda996f)))) (q (q (q (w 0x1e1265dc27912fd 0x203c05247859122 0xdac1bf880f88da 0x11cc5098470997b) (w 0x1efe45987be997f 0x239647288ed0a3d 0x2962476c6d90de9 0x1ed252cc45d1186)) (q (w 0x23ba3dac77f1162 0x1ed40524cc18b5e 0x330e36c86ec8f6b 0x1bd4662c6d90ea5) (w 0x1d42664c55d198f 0x96c3894ccb88e6 0x242413c891e84b7 0x333e33985b0999b))) (q (q (w 0xcda668c74f1379 0x2a92669c5410a86 0x63c2134aa59186 0x335e1c680b499ab) (w 0xa1c3aa88b10f79 0x1c1c31d47558012 0x336e315826099b3 0x201206ac0d5166d)) (q (w 0x10643f688059186 0x106440f880a966f 0x202e5a4817d1182 0xcca66eca6b0c81) (w 0x1d6400443198632 0x337e16483628eb3 0xe8c1d082770eb9 0x1e163c280a499c3)))))) (q (q (q (q (q (w 0x19d2624c4db1891 0x187432f4ce389b6 0x2afe0298abe99cb 0xc4a0dec1bd0ead) (w 0x144040475786b6 0x52e029814a8103 0x137226fc4af09bd 0x12bc27044dd895e)) (q (w 0x18be259862e89c3 0x133a373c5530dcd 0x15416544cf895a 0x1b962a986e48597) (w 0x5220a6c0530299 0x14c0a7414980a6 0x15b62a7856c829f 0x15ba2b8c54f0ae1))) (q (q (w 0x14403e454f8a9e 0x1ee028807a80fb 0x2d4a03fc05100fd 0x154c1aa456f875e) (w 0x50e025814286ab 0x13522b2c5470ac9 0x13c26b44d5809e 0x136602784d889af)) (q (w 0x12ea034c04900d1 0x129425e44bb894a 0x17f62a585fc897b 0x1b822ffc54b0bfd) (w 0x12ac31346e18a9a 0x15e625485788c4f 0x2d02162c04d0589 0xebc5ae4b41880e)))) (q (q (q (w 0x2d762be8c5a96a7 0x1aa526c7171499 0x12cc57f406b8092 0x2ce0598b8095ff) (w 0x292a121c5530485 0x12c6214a4b8e32 0x310e1be8cbc9703 0x3125d6c7151759)) (q (w 0x1d9400440c58a8e 0x1d7e3af80088ecb 0xca004c7630011 0x1e0c05240338ee2) (w 0x1dc63bf80a48ec7 0x31a052c7870149 0x1e3c07440c78f16 0x1e0e3c980e88eff))) (q (q (w 0x3a23c3c79101d1 0x1e54074478b8f1a 0x7963d981e481d3 0x93a3c6c7bb049d) (w 0x1f9c1a8424f8f72 0x145e420851686a3 0x15e2298c8450a61 0x21bc31345799096)) (q (w 0x1e3e44386a48c4f 0x1c2a352c8890d49 0x229c3854791914a 0x1e56455870a8f27) (w 0x1e2a385c8a90e15 0x230c127478b9186 0x1e3e461878e849f 0x220a3d9c89f1065))))) (q (q (q (q (w 0x227c44e47b9913e 0x31e44f80c68f77 0x14c21a8c89f06a1 0x21ac41a4531913e) (w 0x20ce43588548fcf 0x201a3c1c86b0f05 0x22e43bf48079172 0x1e3645c878c8eff)) (q (w 0x20c23c8c8b90f21 0x22bc3c34831915e 0x1e4e45787928f0f 0x1f4a3f2c81f0fc9) (w 0x207c01947d3903e 0x3a640f80e88067 0x222a3eac8b10fa9 0x22c43b8481f9162))) (q (q (w 0x1df6459877c8ee3 0x20ea3acc8b30eb1 0x22b441448359166 0x1e6645687989053) (w 0x1f1a3e0c8ad0f81 0x22b42bc47c7915a 0x1d7e448875e8af3 0x292004c85f0011)) (q (w 0x217c28b40a590be 0x1ea640887a88a2f 0x1d923eec8110fb9 0x12cc00e47659022) (w 0x12b6256801c8967 0x7228cc5190039 0x128c00e44b18962 0x12be257801c8947)))) (q (q (q (w 0x7228ec51d0039 0x276c00e481191c2 0x21064ec801c9077 0x72422c9730039) (w 0x27cc00e484b92aa 0x217e4f3801c90ab 0x72435c9350039 0x263c00e486f93be)) (q (w 0x221e4e0801c9107 0x72444c9eb0039 0x27bc00e488b922a 0x764f1801c9123) (w 0x147a00cc0190a3d 0x6c28f40118022 0x135625384d48037 0x136226bc4a709ad))) (q (q (w 0x152426a44d9894e 0x135e2a484d689ab 0x137a26cc54909b1 0x154426e44df8aa2) (w 0x13862a884e089bb 0x12ba251c8e30945 0x11c40844af80ae 0x1546475883a8a3f)) (q (w 0x2112408c8e91081 0x233c425483b91a6 0x211648288549083 0x21aa425c8f710bd) (w 0x23bc43748559196 0x21ae46b888290bf 0x2222437c8df110d 0x231c445488391fa)))))))) (q (q (q (q (q (q (q (w 0x22264808890910f 0x2ca00ec8f30039 0x1ca45d340b3815a 0x3160eb80c49117) (w 0x1ef441e86c1050d 0x16523decc8d0eba 0x1c441d98891895a 0x227e0ca851c913b)) (q (w 0x147444f83b50855 0x229e1ce83ee914b 0x22a649482791281 0x10aa455c7110b29) (w 0x22962de88a50766 0x17242e887251079 0x10a2456c73b0e6a 0x22be23880b50316))) (q (q (w 0x2bf2458c6b512c1 0x187c55248b3876a 0xe1c1c788ae9173 0x1b406d48af8862) (w 0x232e44f84269187 0x237e2a0853d0b29 0x334c19b853f0b29 0xe8c3ae48e191be)) (q (w 0xca402243a18742 0xecc28e43298656 0x295c3fd432b876a 0xe7445383bd122b) (w 0x32dc2f78018926b 0x1b4419d4955876a 0x1702368c4cd0086 0x154453849738afa)))) (q (q (q (w 0x1d9c43044a38946 0xdb43558ade931f 0x28144788a709383 0x288413789d993c2) (w 0x7b4079814e93b7 0x25644a98a7081e7 0xfb437c841683db 0x277e1d282b905fa)) (q (w 0x1e324f1c27505b5 0x99417f83ed0df6 0x277c1d28b81056e 0x275c4fa89751356) (w 0x58c02d806700c2 0x29e440287a102ba 0x12244098815102e 0x27ae5f3816293cf))) (q (q (w 0x26ac1b78067091e 0x279e4f3845f12da 0x13624f7c3770ded 0x226a3c4c5490f12) (w 0x1bda4f9c6f70f9a 0xfec4ea4ba786e6 0x200441985a497cf 0x32f61fd871e98b7)) (q (w 0x26944dd8af91311 0x33a613a8c6099cf 0x2e02675c275175d 0x644414ced856e) (w 0x11a44ef4cef8036 0x33c656a8c3a93bf 0x33b2679c74f1345 0x19c5ef4ced8572))))) (q (q (q (q (w 0x28d434289fe99eb 0x6c00c885499ef 0x6c00c89a899f3 0x33f61b7848699f7) (w 0x20ea67fc40b0e3d 0xc1a680c0190036 0x2b7a681c0090fb6 0x4541ec4d058ab6)) (q (w 0x1ecc3d14d078762 0xebc14783d69a13 0x34361be848c9a17 0x3052609cc1309e9) (w 0x121a60ac06706fa 0x295c54d4d0f86fa 0x344e67e88151a23 0x220a668c45d19a1))) (q (q (w 0x29c268ac127022a 0x1f4c41b4d1780ca 0x64008886e9a33 0x444354d1b8036) (w 0x13d268ec01b0032 0x3402615c3bf1856 0x21c1924d018022 0x1d3c4c34d1f86e2)) (q (w 0x348e02d82d69a43 0x58c0ae80611701 0x349e03382da9a4b 0x34a6030821102c5) (w 0x2db2677c01119dd 0x1cfa5b6c4a1071e 0x1a1433b4d2b8d4e 0x33ee0088cfa9a5b)))) (q (q (q (w 0x226a697c61d0cc1 0xaf46974d319062 0x20a426b4d338e2e 0x19c0308d358ec6) (w 0x57c2358469057a 0x2fbc61d83f10b4a 0x1fb43fa8a790566 0x34de09d8719074a)) (q (w 0x34e63a583610e9d 0x1eec69dc6d90ddd 0xd7c3734d3d8e9a 0x1932373c6750cf2) (w 0x1e7269fc6290cfe 0x24fa6a0c5a30566 0x1d2a6a1c213040a 0x9d431d4d458db2))) (q (q (w 0x26564ca8d1c9a8f 0x29ac31d4d1d8d92 0x352e43d863c9a93 0x31a26a6cb2d105d) (w 0x9c43f74c0b9816 0x35463dc87f29a9f 0xb6a6a9c2711a4d 0x34ec3a64d558f9e)) (q (w 0x32ee1388cba9a77 0x346a67cc01119f1 0x18ec4f249c7938e 0xc0c41c877a9a37) (w 0x20e61928321011a 0x33126abc1810839 0x2c241dd4cc588ba 0x356e30d863a9ab3)))))) (q (q (q (q (q (w 0x357626086810c95 0x357e354861f0c75 0x330a6b0c68b0e45 0x644204cc38d4e) (w 0x20f26b1c0110036 0xa841ef4d658d6e 0x256e4ad8d629acf 0x358e25484ab1549)) (q (w 0x57210cc7b50431 0x121a0f0c1fd03c2 0x182a6b4c36908c2 0xb4a6b5c5470a96) (w 0x1bd437b834d0c6e 0x18dc3774d6d86d6 0xdac1a5834f05a6 0x12c425987128c6f))) (q (q (w 0x1144229892a9adf 0xdf422f84869ae3 0x151c2a686f49ae7 0x12c02481609aeb) (w 0x189631286609aef 0x1d743c086dd1079 0x9416c4d798eb2 0x8342444d7b85a6)) (q (w 0x82e105860c9afb 0x25ba6bfc2690c75 0x1d326c0c37306fa 0xdc416d4d8388ba) (w 0x3616109848886e3 0x6c00880191111 0x22343704d87941e 0x362e23583ee9b13)))) (q (q (q (w 0xb626c6c6dd0ddd 0xb6a6c7c2db048e 0x19426c8c05b04f6 0x4dc6c54d938c56) (w 0x99415b82d29b17 0x20fe02d883e9b2b 0x16926cbcd950eba 0x16043894d998566)) (q (w 0x36761bb894a9b37 0x281c4f288f515bd 0x18a4340864c9b3f 0x35fe3108d7e9b43) (w 0x368e2a3854b0c09 0x24aa6d2c1db0831 0x174a6d3c4450886 0x4dc0b045d38ec2))) (q (q (w 0x83c247476183fe 0x2f6a6d5c37b1b53 0x99c3ac4dad874a 0x1e026d8c7811b5f) (w 0xf9416c4db38fae 0x23244998ade9b6b 0x20f4310875c9b6f 0x36361b58d8c9b73)) (q (w 0xd5a6c5c3a51b15 0x187c31c4357874a 0x36f60e984189b77 0x36fe1a6834305a5) (w 0x36f62318dbd0911 0x26d26e0c61f1a8d 0xe3c54e4dc38d6a 0x27e426d8a14953b))))) (q (q (q (q (w 0x16141d887129b8b 0x1ca41be8bc49b8f 0x11ac23487629b93 0x158c2ad8ae09b97) (w 0x6aa570c6f70dde 0x2a926e6c17f03ee 0xebc441469f8d3e 0xdf455e4dcf8762)) (q (w 0x113c08a83dc957b 0x24b4224896a9ba3 0x25f4224893e9ba7 0x2db62218b6c9bab) (w 0x375e35e8373187d 0x1a740c487a91085 0x106407284170832 0x6261af82ca81cb))) (q (q (w 0xf62165c6790cea 0x1b0c6a347a9888a 0x376e5478b489bb3 0xeea6e4c6b51b91) (w 0x377e39a8ddd951e 0x1bb26f0c6b504f2 0x1cd26f1c7351592 0x2f2a6f2ca6b117a)) (q (w 0x2a6c13887f30eda 0x37a634289b69bcf 0x1bba6f5c7a110c9 0xfec5b64ac99592) (w 0x1b646c183ec96db 0x37b638b82bd0cbe 0x37be53588bd0e75 0x1cea6f8c445125d)))) (q (q (q (w 0x1c9c4214acf959e 0x164a6f9c7330e4a 0x130c3278df58e1a 0x37e60928c6a9bef) (w 0x37ee1d383a90eb1 0x9d41b986b918c1 0x4e409a8a709bfb 0x20f42fd87629bff)) (q (w 0x169c2bb875d0bf7 0x15dc5304e018b4a 0x1ac46e04e038aea 0x16c08281629b83) (w 0x381e2ea86149c0b 0x1644704c041099d 0x38363dc87fe9c17 0x522707c11f0b21))) (q (q (w 0x1df43c04e1183d2 0x6ac0d881dd011e 0x9e41ce8cb0811f 0x36c613b8db09c27) (w 0xa541d6843707ad 0x1d3c0f881489c2b 0x16a42d785831c2f 0x33561da8cd48b07)) (q (w 0x27aa5ccc3b31731 0x4243f7848f004a 0x27ae1ff8e14804b 0x122c70aca870e69) (w 0x206270cc3770d7a 0x387637b8e1b8f76 0x8042444e1f8916 0x22ea711c4671c43))))))) (q (q (q (q (q (q (w 0x13342564e258f26 0x38a62f187429c4f 0x2132715c5ed19f5 0x1c442c84e2d899a) (w 0x38ae2ed8e2a9c5f 0x19e253aca75091d 0xebc7134e318c52 0x389e1ed8c510762)) (q (w 0x38ce4d786c919f5 0x38d61db80f70b81 0x123a71bc46714e1 0x38ee37b8e399c36) (w 0x219a71ec37d1a4d 0x30240b048678f66 0x38fe0338c0985b6 0x1d0c3a085d71c65))) (q (q (w 0x390e200871e9c83 0x39165ed8a7b0919 0x38aa723c20702b9 0x29345c04e2b935e) (w 0x29e453f8dec9c93 0x393671587429c97 0x33ea727ce1b0ddd 0x26bc39f85e70bae)) (q (w 0x211c0df86189ca3 0x394e2f1853d0a6e 0x395643d87d31a4d 0x394422b8e530da9) (w 0x337666e87f29ca7 0x41c2c783c3096a 0x115467d892f0afa 0x1a9c4d78e530d9e)))) (q (q (q (w 0x262413c85e31ca2 0x33ea729c94f136a 0x2b4c423857d0a7a 0x1d0c4d78e5307a6) (w 0x33ea729c5e31ca2 0x47c2be84570d9e 0x190425a88470b1e 0xe741dd87f314d6)) (q (w 0x243c200898904f2 0x1a9c4d7894f1ca6 0x178c7288743136a 0x4ec2698d989ca7) (w 0x15ec1de89b10fda 0x211c2c780fd0ae6 0x366638b839d0bc6 0xedc5ba8ab719f5))) (q (q (w 0x133c006800f0082 0x26ac4db8d990a7a 0x1a443438989121e 0x178c72983ff0812) (w 0x31126ccce51135e 0x30743f94e5384fe 0x2eea60ec2711952 0x390471986430e7a)) (q (w 0x366638f8e511b32 0x33a2720c7cf1a4d 0xd843724e5186de 0x26f472bc74f0e96) (w 0x36666cc871a9cb3 0x32c44d582bd1bd1 0x41c3b683731a4e 0x113454d892f0fe6))))) (q (q (q (q (w 0x2e54487839d0e86 0x1c7c202894f04e2 0x25b4397848119ce 0x1c6c6cc85e316c2) (w 0x34fc365896c96c3 0x1c72673c26304e2 0x1fe40af4d99880a 0x12e467647f987e2)) (q (w 0x57c69484f505ae 0x1fcc5f787e70eda 0x9e42ae80670fea 0x1a144da89ab1882) (w 0x37a64d389ad0cfe 0x99c13b83411701 0x2f6c6948bcb05b2 0x1fcc53c8bef0eda))) (q (q (w 0x19c3fc87ed0fea 0xef41ce82bd0e2e 0x26dc1ce89a7135a 0x2d844d9871b1bd2) (w 0x396e374863a9a53 0x1fcc53f8a6b0cbe 0x310413c8e130fda 0x26ac34589b50c3a)) (q (w 0x26dc38b82bd1a52 0x1c6c5b089b31bd2 0x37a61c884a09a53 0x253c709c4050e3d) (w 0x1d2c23a86e49cbb 0x195434b4e5f8e9e 0x26240838d289cc3 0x243c226892f088e)))) (q (q (q (w 0x2d8c31d4d29972a 0x26d413f86b90c3a 0x1c6c694894f0d1a 0x2624083844b12da) (w 0x243c226892f088e 0x19c6054d29972a 0x26d44a789ab06e6 0x302e33f86870d0a)) (q (w 0x1c6c6058d29136d 0x2624083844b12da 0x11344978207088e 0x2e544878b611366) (w 0x34a665e89889817 0x398e36c874b1379 0x393243ec87d0cb9 0x84c2464c0b9816))) (q (q (w 0x399e40e848e9ccb 0x1b54734c5410e85 0x2622736c7411cd7 0x1c1c38f84011536) (w 0x2cb471e8d47121e 0x228444c8ab30fa6 0x308c4d5855d0dee 0xdf413a8dfd136e)) (q (w 0x176c3a14e6f92da 0x243c707892e9ce3 0x115a707c213041a 0x39ce2c8811f024a) (w 0x164452180fd13cd 0x15f47078e73121e 0x2d844d9873d1c66 0x393439f8c0b134a)))))) (q (q (q (q (q (w 0x33445ed49e79c56 0x295c1dd8ce7136e 0x123c409881514f2 0x2624497839d041a) (w 0x26cc4f3845108aa 0x302c4d2837d16c2 0xe7454949e79c9a 0x25b435c8e6e99a3)) (q (w 0x3344106876899cf 0x114422a8989125e 0x26cc4f389b519ce 0x302c4d2837d16c2) (w 0x1ae437747699c9a 0x339e58483bc93cf 0x26aa707c55d0de9 0x1a4438d4e2b97f6))) (q (q (w 0x39be3b4894f1c67 0x39ce40a8a5714c9 0x39d62468a7b114d 0x39de6058e391349) (w 0x84c73b8e630de5 0x269473789ab0aba 0x34ac5b089b31816 0x206c434860d0b86)) (q (w 0x302c4d28213091e 0x26cc73789ab0aba 0x30a44874d2b96c2 0x1da44a78d2b1cc7) (w 0x396658d8e589a57 0x41c3d2c7a502b9 0x4ec7268455125e 0x26945b089b30426)))) (q (q (q (w 0x2ac25b0c39d1816 0x1c6c3438e4d89be 0x39bc5b089b111b6 0x102448783ff1312) (w 0xddc4b68769129e 0x396460589a51a56 0x2eba3b4c769129e 0x41c5fe4b6184f2)) (q (w 0x34162b18d049817 0x1642695c4c51765 0x1c1432e4e598bb6 0x39de1b282ee9cdf) (w 0x359273cc57b0b1d 0x219c2754d658d52 0x123470d86f29cf7 0x1dc43bd808c9cfb))) (q (q (w 0x39fe566860a8ef7 0x21b2740c27105b5 0x2b8c4534e679cce 0x3a0e2ae860a95c7) (w 0x140c742c4b50c71 0x139c4d5868b136a 0x139e26880590aaa 0x26da743c12518a1)) (q (w 0xb644da82bd0cfe 0x10043914e8998d2 0x16442e187369d17 0xef407e85909d1b) (w 0x3a4626984f29d1f 0x3932749c5c30b1d 0xeea726c8db0d22 0x3a5640a870314ae))))) (q (q (q (q (w 0x181a74bc6b5187d 0x25418c4607840e 0x33841de4319852e 0x1c9439a4ce18786) (w 0xdb44e08adf1d33 0x1aae3558e989d37 0xb4a74cc6df0de9 0x2e8c6f24e9d84f2)) (q (w 0x3a7e13c8ba38c82 0x3a8631c86ff0e65 0x2d8261ecc3d0e75 0x33641dd4ea38d6a) (w 0x1f2c52b8b2d1d4b 0x3a9e35a827918d2 0x1d641d081010779 0x1852754c7810ec6))) (q (q (w 0x4241d04eab8bca 0x3abe1e183bb1d5b 0x3ac607e85c30b21 0x30f2759c4d30b49) (w 0x173c61e4eb586e6 0x17dc56f4eb78aba 0x2a144274eb98bf2 0xdec10a848e909f)) (q (w 0x3af635a86409d77 0x388c232821515bd 0x26ea75fc487091e 0x1cd2760c7691d7a) (w 0x1da44dd86ff0c66 0x18ec3988aa48c67 0x15ec4d887190c66 0x26ec2e1858f0ae6)))) (q (q (q (w 0x18ce76084b50ed2 0x22ec31986b50ed5 0x1fb43f98a5d14d6 0x1da44dd827919a2) (w 0xdf41694633873a 0x1fca761c2bd0e63 0x26941dd8c1f983e 0x10044c4839d080e)) (q (w 0x1c9440e8ebe9d8b 0x30fc45085c50b96 0x13ca763c6f7187a 0x15843e884d30fce) (w 0x1e6c3c08e890286 0x5cc3af875900b2 0x269c4d680fd01be 0x3b14133827711b2))) (q (q (w 0x119c2328af3136e 0xdf424781f5090e 0x262431989b50e36 0x1c7c20389a50802) (w 0x26c20a1c131121e 0x1d7409f875f8b5e 0x1db416c80650ec6 0x4c40a183bd0fe6)) (q (w 0x137c46c89a7135a 0x9dc15e84e311b6 0x26dc1ce8ec504ce 0x121c233846515e6) (w 0x262431989b506fa 0x1c7c20389a50802 0x332410b4143921e 0x1d8c3db875d0206))))))))) (q (q (q (q (q (q (q (q (w 0xef416c80650f0a 0x1ffc52b876d0f76 0x119c0a183f10ff6 0x121c247845d08ca) (w 0x1c5c46c89a7135a 0x3b141338277057a 0x26dc1ce89bd06fa 0x262431989b515e6)) (q (w 0x243c20389a50802 0x37c68b41438e3e 0xef416c846508ce 0x295c3e68bdb07e2) (w 0x204c40a881714f2 0x9dc133837d0286 0x26dc38b82bd1d8a 0x26b431989b515e6))) (q (q (w 0x101c4d288d9134e 0x1c7c2008989073a 0xb3c1dd4143921e 0x171441e463387da) (w 0x1e1639b87350a5a 0x17143cdc7270e6d 0x33262048aee8f6f 0x345e114811f02e9)) (q (w 0x50e0a18e63129d 0x1da44dd868d1b85 0x3b16204871c9b87 0x1cda764c5cb1d35) (w 0x213e3938c91109e 0x13ae31c8d4d09d5 0x1cea648cb95121d 0x390c4c44d4d8b8a)))) (q (q (q (w 0xdf44878c6104f2 0x398c4a78c91134a 0x1a2c34289b5136e 0x3182648c1431356) (w 0x47c2cb4ecb84f2 0x38ae0a18e2a9d9b 0x37843f986ff1a91 0x38ac4da827919a2)) (q (w 0x32447458989073a 0x253c48787691376 0x1ad44dd4c919cc6 0x26d2648cc910ed2) (w 0x26ac6488d4997f6 0x18cc24341438286 0xe7440e8ab31006 0x198427386f68c67))) (q (q (w 0x139e3dc87bb05b2 0xaf438b876d14d6 0x1da44dd86b506fa 0x324634589b50c3a) (w 0x7d44d985c30c29 0x22f42468e650e66 0xdf40a18c911032 0x26ec34589b50d6a)) (q (w 0x1db42734e2b8ed2 0x2f6c3fd87ff165a 0xaf438b8e2b0e06 0x1da44dd86b506fa) (w 0x139e34589b50c3a 0x209c16c84d518f5 0x4ec5c0875900c2 0x31ee15e87170266))))) (q (q (q (q (w 0xfc4715c7030e69 0x32443ff88bd18f6 0x9ec13484e708ca 0x26d435a861d18c2) (w 0x269c4d684e30d16 0x50c3b489bb11b2 0x139e1be82bd0e2e 0x1b643a8845d090d)) (q (w 0x205c38b865f18f7 0x1f2453f89bd0f9a 0x139c4d5806705b2 0x32460a1837d057a) (w 0xfc4098813b0ebd 0x1f2453c8c910e0e 0x26ac26f806705b2 0x50c46d837d09ce))) (q (q (w 0x139e15e87170caa 0xdf43e68817090d 0x4ac62a8ad88ebf 0x3fc3ae4c55889e) (w 0x814456815b1923 0x26cc6768c55125e 0x1eec37b855d0ac2 0x205c40c8a850f42)) (q (w 0x26244b68d0f102a 0x3644744826304ea 0x1d7c16c8e3d1b1e 0x19c46c89a7135a) (w 0x1ad40a186851356 0x1da44dd867f136a 0x1d7e27389b706fa 0x1aac37b856115bd)))) (q (q (q (w 0x205440c8a850f76 0x2b3c55e85c90ba2 0x1862731c37d040a 0x1b8c67d8a550a66) (w 0x2b642cb857d0e9a 0x1c7c20585e50256 0x50c0a889af11b6 0x1f4c6da816099f7)) (q (w 0x157437b88a10ee6 0x36d61be80670426 0x34c637b8d3109e9 0x24bc6da8cfb1365) (w 0x119423389bd1cc6 0x26d435a875f08ba 0x26dc342867f1356 0x23644d389ad09ce))) (q (q (w 0x50c16687691376 0x2bac1f944e78902 0x139c38d475f85b2 0x33ee0958ad889cf) (w 0x1e026dac7090b49 0x16459a4e639bf6 0xebc1d889a8966b 0xfc438386609d9f)) (q (w 0x215c42988030f72 0x38343304ed18e2e 0x1694384870507e2 0x1c5c09d84d31da2) (w 0x2f6c09b880e8e13 0x3b4615e871707e2 0xaf43848ab11361 0x195446d84df1356)))))) (q (q (q (q (q (w 0x13442d64ed38286 0x29fc1f886610262 0x3a8c6a44ed594f2 0x4ec1f887fb165a) (w 0x50c3b489bb1362 0xe7476982bd0e2e 0x31045368ea29daf 0x3b4c3b489bb1a92)) (q (w 0xdac53c8ed09a93 0x3a8c765887106fe 0x164c26189b50d6a 0x3b5c2bd8d4901fa) (w 0x26ec46c89ad073a 0x3b4c27381430ed2 0x352627389a51a52 0x3f410387a9125d))) (q (q (w 0x34a23d4c15f02c2 0x3b2e27389a5073a 0x1cda768c4b50b1d 0x3b02769c3bd1d62) (w 0x1dac53585c31da2 0x1da44dd8cd10fe6 0x26d435a857b04f2 0x1da44dd871b0cfe)) (q (w 0x26244d88d49136e 0x139c4d2871f07f6 0x3b4615985a69d83 0x29c276bcdeb02c1) (w 0x1e8a538c2b9056e 0xdfc0b086f70f76 0x17e44074ed98422 0x30ec27a8e830c6e)))) (q (q (q (w 0x1db43d987bb10ca 0x1e743d187a114f2 0x19c2ae8ed902c2 0x310c61d4edb8276) (w 0xfec3d44edd94f2 0x4042e189891156 0x22d40af8df301fa 0x1d9c3ac8edd0f3a)) (q (w 0x12e46b684b70f02 0x13d46bf86f7096a 0x1db43d98a6b0f76 0x157476c89a5134e) (w 0x3b6c0ff813b00ce 0x26d43b489bb0d6a 0x26dc34289ab0cfe 0x3b2c760871b1a92))) (q (q (w 0x50c4d688d909ce 0x17142e588348f53 0xfc415c880e9be7 0x7fc3d487ff1876) (w 0x26b42ae8ed91db6 0x1c6476584e711b2 0x1a144d580670276 0x26d435a81431d82)) (q (w 0x35244db871b0cfe 0x8623d4c7691376 0xae415b875b020a 0x8661f8815f02c2) (w 0x31023adc7ff0f46 0x26240808aaf955e 0x1e043ac871f07f6 0x13d46bf84b91ada))))) (q (q (q (q (w 0x1db43d98a6b0f76 0x23644d389ad0eb6 0x19c09d87191d96 0x1a144d581431d82) (w 0x1c6c33f89b50d6a 0x1da44dd8d49136e 0x1d6e27389a50f52 0x22843e98e891a51)) (q (w 0x26ac0a180670dee 0x19fc4da86b50d0a 0x26ec6a489b70e36 0x34a627389a50ed2) (w 0x200c0b081d71875 0x3782744c13b0ee6 0x262413c863b0dfe 0x3a2443d871f07f6))) (q (q (w 0x3b2c694837f0eb6 0x26ac0a18ec100ce 0x19fc4da86b50d0a 0x26ec6a489b70e36) (w 0x1d6e27389a50ed2 0x38043928a9f0c21 0x269c4d684b909ca 0x3b0409d871911b2)) (q (w 0x15543d489b30286 0x26ac3ad85610ab2 0x35fc46088570d0a 0x1da44dd86b510f6) (w 0x26dc38d867f136a 0x11d454b4d299a92 0x110c24c84a1137a 0x25b44c48c3307f6)))) (q (q (q (w 0x34a4320827504f2 0x26bc46d809f03a2 0x1c6c33f89b50d6a 0x1da44dd8d49136e) (w 0x139c4d287a91366 0x216c2fe409f90f6 0x168c2da8835135f 0x36ec37f87050e66)) (q (w 0x380635a87190c72 0x34a42d28d8d1c05 0x27c70084b909ca 0x21ec45088c11afe) (w 0x23644d389ad10ae 0x50c760813b0e32 0x26ec33f89b50d6a 0x1d6c2ac87a90ed2))) (q (q (w 0x26dc38d86851356 0x3a2410c409f9a92 0x158404f87731006 0x23644d389ad0eb6) (w 0x4ec38c8ecb09ce 0x1c6c34289ab00ce 0x50c7608d49136e 0x134c2d3409f8f52)) (q (w 0x2c544d58b1b136e 0x119c0f189a5080a 0x253c53c82b31876 0x1c640a18137013e) (w 0x4dc0eb81608433 0x15cc56c44e58286 0x7644d9892f0b46 0x58407e81ff03ee))))))) (q (q (q (q (q (q (w 0x30ec400883302be 0x4dc10c879d09ca 0x1c7a272c7190286 0xe744c484e787fe) (w 0x139604f894f09ca 0x7fc2fc8d4102c1 0x24bc2f28b828eb7 0xe746388c8701fa)) (q (w 0x253c0a183ff1312 0x50c09b871f013e 0x7f470989a48f53 0x50c04f894f0f52) (w 0x3b4a3d4c4e51362 0x2a142bd88a70df2 0x204c40a8a7914ae 0x2624233839d1c46))) (q (q (w 0x1c7c20283ff134a 0x13944d887a91366 0x50c3b489bb026e 0x2702272c09f129e) (w 0x27061c087a98d76 0x1fec0848a571d51 0x4ec1ce8c3b126a 0x34a60808758990f)) (q (w 0x321c2418c850212 0x26c43c087090582 0x1c5c2c1838106da 0x137c4d589a51312) (w 0x1a4420283ff136e 0x26f438d871f0d0e 0x236c46c89a7135a 0x27c4a7814302a2)))) (q (q (q (w 0x1a3438d44e589ca 0x321e04f8e5c990b 0x253c38d86871c99 0x4ec0b04d41813e) (w 0x205c3d08d411362 0x50c4d98213091e 0x350664389a509ca 0x7d41028eab125d)) (q (w 0x321c4d284e518ca 0x13960a1813b1a82 0x1c6c343869109bd 0x26c44de892f8b06) (w 0x50c0a888db09ca 0x123a272c09f129e 0x1fdc4504d418426 0x56422e8d3b1312))) (q (q (w 0x123c2438dc307fe 0x253c0a1871b0e3e 0x18e269dc4e5013e 0x26ac30e86f709d2) (w 0x370c34889b7136a 0x253c38d86870d1a 0x205459684e5013e 0x34ee69d88190f76)) (q (w 0x1cdc39d87270f51 0x1c9435987348f53 0x1ea42e28ec89a93 0x15ec74647a988ce) (w 0x38063d484889b1b 0x1fec53c8a851026 0x8645598ea89c9b 0x269c4d688b51182))))) (q (q (q (q (w 0x8661ce814311b2 0x200c7548467114d 0x1c042d288571566 0xdb402e82190e6a) (w 0x262438482c109a6 0x1c6409d89b71356 0x1a1c6e1869107fe 0x24bc38d871f1362)) (q (w 0x269c4d68d3b0182 0x1da44dd88db11b2 0x27c4a7814302a2 0x321c4d2409f89ca) (w 0x1cea04fc9bd013e 0x1c1c32f40c1916e 0x33c20a1cbdb057a 0x6246714219873a))) (q (q (w 0x262272c62917ba 0x197e0e481c50a86 0x1da6116821d0169 0x1d7245bc2790c81) (w 0x40c1de48d984de 0xa0c1d0875911b7 0x1bf474749a784de 0x5ec0f481769357)) (q (w 0x26c61c0848e935b 0x11d43a649b78412 0x208425d4c878dc6 0x33c62948c8d991a) (w 0x312a3cdc5c90f35 0x27c4dc4d3b84fe 0x36e630f8db89373 0x370e39286af0e69)))) (q (q (q (w 0x9e41d18101077d 0x3a262278aa09cbb 0xf741ed84430821 0x3a3e2628c569d1b) (w 0x35ba760c5530e95 0x444728ec9876e 0xaf43844ecb8032 0x161407685c09db3)) (q (w 0x3b2e00d8eca9db7 0x12c425785a910bd 0x3b7647280190036 0x2c461d883f91621) (w 0x982593c293164d 0x2f221aec35906ba 0x1b246774bc983ce 0x24ec67c4edf9416))) (q (q (w 0x1ebe1d687ae9277 0xa7c14684af0cf1 0xd4c66b4cf98c52 0xbc406882f499af) (w 0x3b8e33684de9dc3 0xc1641e83050ec5 0x17fa772c21317f1 0xf7a773c75910b6)) (q (w 0x1ad45d74ee9889e 0x10ac1ac83129dd7 0x163c08c84ac9ddb 0xa6c6404eef8b22) (w 0x3bce36c86f29de3 0x3bc23abc7570ea5 0xebc5944ef1824e 0x36663488d989653)))))) (q (q (q (q (q (w 0x1cca77ac29f05f1 0x1c342ca4ef7976e 0x3baa77ccbbf0252 0x16926f2c6b51bca) (w 0x173c0604efb8e02 0x14ec26740c1840e 0x18e277ec5930b22 0x164425a85c31bde)) (q (w 0x170c39d4def8b26 0x17bc2ee80109dff 0x22ca77cc4cd1df2 0xa6c25848b3831e) (w 0x1c441ed4f018516 0x1bb2781c57f1e02 0x19a43a5487d90fa 0x3c1e02b84df1e0b))) (q (q (w 0x302784c27f0781 0x2cfc5d74f0b8aba 0x1d2a59fc6b904fe 0x157470f4f0d8dca) (w 0xc0c3524e1f8426 0x20cc38546a58db6 0x1e3443f470b8b4a 0xb0417f826d0cc2)) (q (w 0x1e361d2861d0e2e 0x3c3e25b84b914c1 0x30d2788cdc30f09 0x21442d34c358c3a) (w 0x10f40c781cc90a3 0x1e3e181878e9e27 0x3c5631682c70ced 0x16a2601c27f1805)))) (q (q (q (w 0x4a44354f178e22 0x3b8403e82f49e33 0x137602b84dc9dc3 0x28ba373c6290dcd) (w 0x1a0c7184f1b8d7a 0x3c7e09488829e3b 0x1692790c1171289 0x39be1598a7f1cde)) (q (w 0x5c0068eed1195 0x286a0cac195076a 0x14cc2a748cb8af6 0x3c8e35a8e9e9ddb) (w 0x284c00d80191089 0x12e4141863c9e4b 0x1cc0a781789e4f 0x2a3c39d4f298152))) (q (q (w 0x3cb6353873a9e57 0x2ce2528c70114a1 0x42c6d74c6d98da 0x391a6d7c3bd0776) (w 0x117c49a4e478276 0x3cc626185929e5f 0x33c2799c0d300f5 0x397431e863b0212)) (q (w 0x1fec52b8b2d1882 0xabc1ce824507e2 0x98c48189f11346 0xf6a678c9691462) (w 0x26b40a74f358802 0x3ce668481609e6f 0x157e2af821109e6 0x3cee090829b07b5))))) (q (q (q (q (w 0x398a79ec7cf0775 0x3c9202dc06100b6 0x1d8a731ca130022 0x121c2478461042a) (w 0x2540c788449e4b 0x3cfe21e81cf0392 0x138226fc05709bd 0xeb476744e180ae)) (q (w 0x3b8e02a8ee29d9f 0x3402505ca0b19dd 0x369c6e9497992f2 0x2ce05480b299df) (w 0x25ca3c4c04f0f11 0x112454e49738baa 0x34063148d5c953b 0x22726aec3b11ba1))) (q (q (w 0x1a04272489d876a 0x369e1b58e9889cb 0x7b267cc68319f1 0x24e46db41ed919a) (w 0x37462548e029b6f 0x323218cc00f0631 0x1c547374c8d894a 0x142659985089ba7)) (q (w 0x17ea251c51f0945 0x12c6ff451f8a96 0x50e38b81428bf7 0x2922538c04d14e1) (w 0x152c75c4a498e32 0x34162a38d049667 0x16a6ffc4a51e1d 0xf4368405b8092)))) (q (q (q (w 0x379e1ce8de68da3 0x35e2651cec11945 0x35d45704d798a9a 0x380e1c08e9a95c3) (w 0xe4e1c980ab0731 0x6521ccc57b15a5 0x18c2af41958026 0x1b4626586d08abf)) (q (w 0x2b4e201807302e1 0x192a737c5db0e7d 0x64c2e04e998e1a 0x3ae60c981cc9d37) (w 0x3252760c80310f5 0x3c3e1d9862d0512 0x3d063a586690b51 0x3bc44444f438e22))) (q (q (w 0x27fa683cd071652 0x85a778c7cd1c7a 0x99c3ae42178f6a 0x3ab478847b584ee) (w 0x295c54283c30776 0x3d1603381609d5b 0x1cea7a3c5c515bd 0x1b063608f498b96)) (q (w 0x14430b80d316d5 0x3d360c984269e97 0x2e2a7a7c30d0665 0x1840b04b8b82fa) (w 0xcea7a9c2111ea3 0xa4c1ee4f55812a 0x1b0c13a8b309eaf 0x3d6e1ac83329eb3)))))))) (q (q (q (q (q (q (q (w 0x165a7aec4cd1155 0x11bc2144f5f8a66 0x3d8e23984249ec3 0x10f40c9832b1711) (w 0x3d9655683c29713 0xe827b3c10717fa 0xeb41ec4f698216 0x2a145cb83bc9ed7)) (q (w 0x32c04c4f6d94ae 0x35ea04cc1c9039a 0x15343c0875906fa 0x3dc637c87349edf) (w 0x2c6a734ce690e81 0x2c246684f7387fe 0x1fba7bbc4871eeb 0x164a7bcc107040a))) (q (q (w 0x163a7bdc4c50252 0x349a7bec4bf0bde 0x27344a886b5180e 0x301e48889c313a6) (w 0x2cb475e83c31335 0x3c8c4fd4f7f94ae 0x3dfc3e58e3d1322 0x2434791891e9eff)) (q (w 0x2d8c75e4f7f9efe 0x2d8e7bf894d12c2 0x30827bfc43d1731 0x3c267853d15ce) (w 0x2b9e187843d0766 0x163c7c0c5ef0035 0x3c5c48ae71f07 0x132400d4ae7802a)))) (q (q (q (w 0x3c5c48ae71f06 0x22bc23f4ae7802a 0xe747608bda88ff 0x11fe1a9847e9f07) (w 0x2e245738f7d0035 0x6a7bec015001e 0xa3c7444f858d9a 0x3e2629b856c9f0f)) (q (w 0x6a7c5c37d18c1 0x10f42f887470d9e 0x3e3600a800f1712 0x24c19b8f8901b5) (w 0x1c74205849708e2 0x3e1c1878015087a 0x11c600780810766 0x20545968eeb1461))) (q (q (w 0x6a7c4c37d091a 0x3e4664b8f8f812e 0x3c5c4843d08e2 0x10f47c84471802a) (w 0x3e4600a800f1712 0x540078b891f1d 0x19f42bd84dc9f1f 0x2e3c121c7130486)) (q (w 0x30ec7268e1e9f27 0x259c4848951073a 0x257c4a68957119a 0x39f270fc95912a6) (w 0x4ec7a24e7d86fa 0x22843b98e7d1222 0x3dda7a2c55d0dda 0x27ec4e18f9586fa))))) (q (q (q (q (w 0xdf473a4f979322 0x26644e5813b0e32 0x387c7cb8f45123a 0x39f270fc1f5016e) (w 0x27dc4ae89c90aba 0x19f436c8e1f142a 0x1da4389857b09ba 0x14dc05580db03ea)) (q (w 0x95c34b801b1f26 0xccc353864504a2 0x11c47c88081066e 0x540078b89087a) (w 0x3e341d98f87061e 0x30ea040cf8f08ba 0x24444c58257873a 0x228453c881d090e))) (q (q (w 0x11c62ae86f7112e 0x272a70fcf9712ad 0x28844af89991eee 0x11c62388e1e9cfb) (w 0x72a7a2cf81039d 0x3c5c4843d1f02 0x327470f4f93802a 0x387e24388190f76)) (q (w 0x27227cbc57b1ef9 0x39f2238c9cb08e2 0xecc7c384711c3e 0x22bc1b2845d1f2e) (w 0xd4c05a838d061e 0x3e3c06a8f9303de 0x2e247c286a70102 0x3112238c015001e)))) (q (q (q (w 0x253270fc81514ae 0x387c48689911a4e 0x3e1c24388170f9a 0xe341b2845d0766) (w 0x3e4c0f78353016a 0x98c040801501aa 0x3e3c18784710672 0x15744f94e7d887a)) (q (w 0x254435a89f39a4e 0x24444e189d3139a 0x98c1488e7d1396 0x2d41c684710672) (w 0xd4c4578f9303de 0x3e3c040836501aa 0x3e34187843d002a 0x11c61be895e8103))) (q (q (w 0x216614886cd10b1 0x20621e80811731 0x325c1c68b8f08fd 0x3e3c187843d002a) (w 0x344079817288ff 0x7bc06a8353016a 0x1a5e34b871a82e7 0xdf44a64e7d8486)) (q (w 0x2e3c7c08c8e9f33 0xccc7c282511cfa 0x7bc23f8173066e 0x1c34212842b1f1e) (w 0x10f4040811f15ce 0xc3c00a800f1712 0x90a040cf970766 0xc3c1d9833304a2)))))) (q (q (q (q (q (w 0x184c06c80b482e7 0x540b980d506a6 0xc3c212842b03de 0x11cc20541738766) (w 0x1c7c52a81cf023e 0xce2121c5e508f2 0x1a5a23fc2911f0a 0x1c342f2824302e6)) (q (w 0x10947c7847f1f0e 0xc3c1d9808115ce 0x10f400a800f1712 0xe341ae80b48103) (w 0x7bc0408289192e 0x1c34212842b1f1e 0x10f41d9801515ce 0xb7c1304081861e))) (q (q (w 0xecc58a8289192e 0x2de42054173861e 0x161c0e740f381e6 0x138428182438b16) (w 0x36407987230d0a 0x35445780b501a2 0x3e1c00a833306ba 0x5cc21581ef1f2e)) (q (w 0xecc18784251f1e 0x10f40408f7d0e1a 0x140c34284e081e7 0x36412182df8a16) (w 0x3541a980b501a2 0x187409d8cf086bb 0x249c51b8719057a 0x3a8a309ca31143e)))) (q (q (q (w 0x1a5e4c589cd1f06 0x6a573ce1b090d 0x3c5c482df0a6e 0x10ac0f7835d066e) (w 0x3e3c12180151f2e 0x3df41d9830f084a 0x184a647c43d0102 0x90c7c084e31d9a)) (q (w 0x11fc386817301e6 0x3df4187843d1f1e 0x2e241d98f871f2e 0x25a40408015001e) (w 0x10f47c7870d02e6 0x33fa121c0811efa 0x90c5c7847300ea 0x5438681731f0e))) (q (q (w 0x2047be84251f1e 0x323c18783b3087a 0x2e3c113840a8487 0x28ac74f899c8c27) (w 0x323c7c489d4991f 0x125c3098969147a 0x6cc2cb84b50e3e 0x308c12181f50372)) (q (w 0x98c1ae83370d4e 0x7bc23f817301e6 0x1094215845d1f1e 0x3e5c0408f7d0e1a) (w 0x3c5c4843d1f1a 0xecc7c3830f002a 0x29e465c899e8103 0x1a5c1be84871026))))) (q (q (q (q (w 0x11744b28a331472 0x3e1c06a8f91186e 0x3e3c23f80810766 0x540078b89061e) (w 0x3d8c51d40f3887a 0x2592121c43d02e7 0x28b44e88a331f16 0x1ad451c42438486)) (q (w 0x17bc2a2435d945a 0x3e3c23f835c8c27 0x540078b89061e 0x2041218081087a) (w 0x3c5c4830f08fe 0x3e3c21e8ad7002a 0x2e744b242438766 0xc3c23f80810486))) (q (q (w 0x10f400a800f1712 0x90e1d98f871f1e 0x7bc1218cd7192d 0x5456b80f31f26) (w 0x10f45cc8f8f087a 0x90e040896481e7 0x274234bc2c71e1d 0x22bc4cf8a2d1eee)) (q (w 0x11fc128833306ca 0x540078b89061e 0x2041d98f87087a 0x3cc34b8f8f0486) (w 0x28e261bcf7f08ba 0x301a647cf8d0102 0x151425a84bf16c6 0x3f408f81bd0036)))) (q (q (q (w 0x7bc316826104c6 0x21cc40a41bd9e8a 0x6f464748739a1e 0x3e4c0f780b501b2) (w 0x22bc19680d506a6 0x3c5c4847f06ca 0x3e347c3843d002a 0x9847bf86971f1e)) (q (w 0xc3c079862d186e 0x5cc4e840d58766 0x1a9c22e8a2d10e6 0x30dc1308263066e) (w 0x3540408f7f0c5a 0x3cc34b82430766 0x2e241878f8f08fe 0x28e421e8015001e))) (q (q (w 0xfb2007c0811f1a 0x2c82040c7070df6 0x2ab40ae40d58766 0x3ce3e582da81b3) (w 0x297453588bb17a1 0x1bf41f541738fe6 0x3cf439841bd87e6 0xcb615e839d0487)) (q (w 0xfce6878a7b1971 0x57223fce73090d 0xffc5944b6383be 0x301e2028b1a9713) (w 0x1c6a61bc55d0dd9 0x2acc7294c8f8d0e 0x2b1264bcc0310f6 0x10e45c44ac5851a))))))) (q (q (q (q (q (q (w 0x3c64b898499af 0x28d466b89a1141e 0x14f436b4cd7991e 0xa34346864d0c9e) (w 0x283e507800f0c56 0x283e5078cd7145d 0x335e601827f173d 0x154e2a9874b1425)) (q (w 0x39a43a185df0035 0x283e50785530882 0x2d82509c62b1589 0x29a2562c279173e) (w 0x4cc1f84cf194da 0xfec1eb4e7d8752 0x10bc1fd8b269d3f 0xdbc13883209e1f))) (q (q (w 0x3df621d8b889e8b 0x1e027bfc205188d 0x3e0641a836706ea 0xb5a7c1c0df07e1) (w 0xfec24c4f8984f2 0x3d5614b8f549f1b 0x1d9a7c7c2bd0379 0xdbc6a04f91842a)) (q (w 0x3e5e1518c6a9f27 0x3e6e03487790ec5 0x35f27cec43b07b1 0x9c41e14f9f88be) (w 0x31361038c4c9f43 0x12c27d1ce1b0de9 0xa4c1538fa58afe 0x1de63bc80689f4f)))) (q (q (q (w 0x84c1be8e671d05 0x3da67b483c29f53 0xfc27d5c6bd0e69 0x9246814fad94e2) (w 0x3ec62e8873a9f5f 0x91c1f84fb38d76 0x3ede35d8f489f6b 0x121c7dcc5b91381)) (q (w 0xa127ddc7370832 0x82a142c0090f86 0x8544d8420b8ac6 0x26c61378ea88f87) (w 0x1d0a7dec45515ad 0x10fc3a04fbf887e 0x3f0e21a87409f83 0x3b127d1cfa30919))) (q (q (w 0x2e0c50e4fc58d0e 0x176c2f6893a9f8f 0x17746c34fc98be2 0x28e27e5c9470bde) (w 0x165a7e6c9450be2 0x2f745164fcf8986 0x3f465198a1b13fa 0x3f4e37c86fd1bc1)) (q (w 0x1bf46accd59091d 0x41c6738abc9fab 0x3cf416d4ce78dfa 0x301431e4f3d8dfa) (w 0x1bec35c8d46980b 0x3f665f7815e9faf 0x3f6e37e820718bd 0xa947ed8f211105))))) (q (q (q (q (w 0x165432880fd0522 0x3f425a8b3a9e43 0x1bec37e8b830b1e 0x1a144ab4b3b8af6) (w 0x2efc7704fdb8d0e 0x378a7eec62919f2 0x2d547044fdf8d6a 0x282a704c58f0b22)) (q (w 0x25127f0c5db0bda 0x3f8e07e8107170a 0x1062c780410b21 0x3f40838ad91289) (w 0x2f5667c8bd49fcb 0x33e609484cb0b2d 0x73a7f3c7191439 0x25c1998cd3007e))) (q (q (w 0x30de3dd8c3699a7 0x273a7f4c7191391 0x1c644bd4feb8e2e 0x3fbe53783ba9fdb) (w 0x2c2c3538a3104f2 0x2c2e37d86fd0e82 0x2d252ac55314a9 0x154c5b240b58aa6)) (q (w 0x2a5e2a98a9696cb 0x2daa553c553154d 0x154c5c74b6b8aa6 0x6e2a9801a971f) (w 0x30ca457c553115d 0x154c00c4c338aa6 0x25562a989548033 0x2db2008c5530021)))) (q (q (q (w 0x154c3b44b6d8aa6 0x3be62a98ef88ed3 0x3b72765c5531d95 0x154c5e44edd8aa6) (w 0x3e2a9800e9793 0x2cba7c2c5531f09 0x154c7a54b2f8aa6 0x3d2e2bd8a428aa7)) (q (w 0x3fc65fd84df1561 0x3fce0a883b90815 0x28c2585c44b1615 0x1be437e8af31bc2) (w 0x2c2c51e8717146e 0x582585c9691fe6 0x12241f487a900c6 0x2fbc40b88bb1a82))) (q (q (w 0x3fce10987f514ba 0x3fd638b8c8f146d 0x2bcc51b4b0b9616 0x3f5c5184ff78e2e) (w 0x2a6c3f98a6b1fee 0x1bf4585898712d2 0x3a645214b0b9fea 0x16d42ff4e998986)) (q (w 0x1d9c4308e830c1a 0x388c3e1848f06da 0x1fd452e8869102e 0x21842ff4ff58aba) (w 0x3fe62e18b829fef 0x35027fdc3b50039 0x205c45d87c31c02 0x20747114e018426)))))) (q (q (q (q (q (w 0xe041b688c11d52 0x3ffe56a84889ffb 0x252a800c7bb0de5 0x2862801ccab1976) (w 0x1a1c34884df1562 0x401638b87190e36 0x1222803c7191431 0x285a73fc2131cfe)) (q (w 0x1c644fb50098e32 0x403600d885ea017 0x1eec40b8c7b0de9 0x3b4a63dc7f314ba) (w 0x1bf452b900f950a 0x6442e050118df2 0x1c644ae50138032 0x2ad62258ab4a02b))) (q (q (w 0x3f9c8048fed0c76 0x1fcc1b98a6b0816 0x1bec37e83bb1e7a 0x378413c90150772) (w 0x402c80a80672012 0x19fc0a886f90dfa 0x38227f6c71b0d0a 0x3d0458550178bc6)) (q (w 0x2c2e7f6857b0e36 0x271a7f6c717200d 0x3fc47f650078bda 0x406638b8a2a9fe3) (w 0x1c5c51a8b1d1301 0x29ac7eb863b0d4e 0x406413c83bb0fe6 0xee437d86fd0816)))) (q (q (q (w 0x26065858ff102a2 0x1daa58ec6b51589 0x1ad41dd8b3b0b86 0x3fc44c0901904f2) (w 0x26065858fed0dfa 0x26047f8c71712c5 0x12124c0d0051616 0xdbc79e4b0b95aa)) (q (w 0xddc6a0500584e2 0x4076248874ea037 0x407e10983e90911 0x166c0b08d0919e9) (w 0x404a2cdc0670b3a 0x1a9c2e186530992 0x205454287350e6e 0x177c4ad459d8df2))) (q (q (w 0x26064c0871e9a13 0x404e500869112d1 0x1852626c6fd1899 0x1be4616502194aa) (w 0x14c02b85aca047 0x1d3418686e4a04b 0x40a64c08a3aa04f 0x40ae109837d1fa9)) (q (w 0x98c3658d811fa9 0x1a043148bc31726 0x2e74815502d93a2 0x1c54519902d2057) (w 0x27445128a1b0426 0x282a816c9810772 0x3f84521502f8bb6 0x289481590318af6))))) (q (q (q (q (w 0x40b44c083b913a2 0x3ea2815c98112ca 0x27f41098a1b0b36 0x304c6a0459b9302) (w 0x304e033837d0aba 0x3f47e68595096a 0x166c2bd8c5f189a 0x19c109872f0dfa)) (q (w 0x2744512898113fa 0x26044b2902b1302 0x98c3538dde8b37 0x1a043148bc31726) (w 0x1fc27d4c6f90dfa 0x164c2e187f181fa 0x28cc38a88cb1486 0x1be437e84c31f52))) (q (q (w 0x3ea46f08a2c9f53 0x2604815c6f90dfa 0x1a9c1318650a05b 0x304c5e28fd5096a) (w 0x18a410986f906fa 0x40ce4c0902d13fa 0x40d62ee85ef1415 0x40cc81bc7171465)) (q (w 0x582819c98113a2 0x20543cf848907d2 0x40cc5168b9d1d5a 0x84c81689fd00ce) (w 0x23ec4e88a251472 0xee437c8a0913d2 0x165a1f4c59b1302 0x1714701459b898a)))) (q (q (q (w 0x2592756c7370b96 0x26e21f4c3e91302 0x5f420f8a9b166e 0x1d3c5ae898308ba) (w 0x297c3a18edf0d96 0x260437c86fd0bc6 0xfa4814898112ca 0xeec3538a6e966f)) (q (w 0x28b437d86fd14be 0xfa41dc8b37173a 0x35e259bc98112ca 0xef43778dbd0202) (w 0x207455987bb1372 0x16cc2be8e9b100a 0x230445e85590ac2 0x1cd461f8a0b116a))) (q (q (w 0x1be437e86a70d9a 0x3ea44fe88fb13d2 0x1e222acc5e51302 0xb64687859f0696) (w 0x1db440b815f09e2 0x83c0fe8bef0fce 0x317c3fa87f314ba 0x19c1be86fd077a)) (q (w 0x1c644658fe48b3f 0x18a432884b50b3e 0x19c79e82630caa 0x26047d489fd06fa) (w 0x286c46585a88b3f 0x28cc26f87151af3 0x9dc13385590b3e 0x19c8028f3d1306)))))))))) (q (q (q (q (q (w 0x339c7d4894513fa 0x25941f4898106fa 0x26044e88b371472 0x15667e98a2c87d3) (w 0x2cdc51c896507d2 0x3ac09743e99302 0x3ac0df812e8b3f 0x16ac02087430c2a)) (q (w 0x6fe2bd85e30732 0x18421ccc1730775 0x39a48174b378ace 0x40ac51c4ce78e86) (w 0x33e27f2c9811f53 0x1c6450d4cf98bde 0x260a815c981200b 0x1bec7eb863b156a))) (q (q (w 0x2e741df87f314d6 0x1bf48188fe3145a 0xfa47f289810772 0x1d042ed8ede956b) (w 0x31344a24fe38e86 0x26046738981089a 0x13243668f209fcb 0xd1c3c44f219302)) (q (w 0x1f9c20e841919ea 0x1fd410881ff100a 0x1bf41de8c5f0fda 0x1e120ffc0670df2) (w 0x914542875d0d56 0x133427a8883105e 0x42408088ab096a 0x6444dc81ff01fa)))) (q (q (q (w 0x282c2e08e9b02fa 0x23ec4f48a091e42 0x260c62689450b32 0x28e42ae86f91bae) (w 0x19544c080671fca 0x40d42bd86290e26 0x26040338c4d128a 0x1324366865283ff)) (q (w 0x27f40ff90368ca7 0x28941f4902b156a 0x19ec51941ff9302 0xad4268865b0db2) (w 0x226c16b8cf50dda 0x21e443a87d30fce 0xd7434c863b10f6 0x19c37d8a2d173a))) (q (q (w 0xee40ff89fd0aba 0x2ad44fe80671fca 0x26041f48a252056 0x39a42ed8e6283ff) (w 0x1b2439f465b8e86 0x6c256467b8bda 0x2ad647287898032 0xaa25cec4cd0992)) (q (w 0x4442542a98022 0x6c00e4c4d8032 0x403262fc0190022 0x65a6ebc0110032) (w 0x178c59d4f2181ee 0x2dc62f08b709fcb 0x185470385e11d95 0x1d3c2398475152e))))) (q (w 0x1c6450d88cb204a 0x403681489810772 0x18620ffc3e903fe 0x7fc4b243e99ebe) (w 0x32c12041ff9302 0x3d7e0e481cd03d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(7,102815948365981),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(18,2398315446752919101445),(25,130868728892618215167950853),(32,14765670533),(45,193138595286318047908881178633),(52,9740205143287027277828),(53,193140408490553001469529890820),(61,756688309946753156),(62,900803498022609028),(63,900812294115631236),(64,170430946590758),(71,25942680003083386629978382538154258800297690316804),(76,544755279439118144216222564484),(79,16711630906),(82,14942214005766452543494),(89,846779546229547167),(90,95668115996806),(96,4612172460518826811417),(98,402910274813403923555219794054312712437766),(99,128451320029296518781566984),(106,127007687401635),(108,1391629878721429524),(114,28683330126454147512456834814838538996538088325143),(116,130869245464505973024653331),(121,1873523836016951304),(161,13209264933140576059433),(164,86871620378770),(165,117657945956498),(166,117658348617879),(167,117658348609682),(185,1391681011582804004),(196,131402915176610),(202,986391685037916307),(222,170428463366166),(223,1139534415212740760),(240,10330604558978157584404),(242,126940679326662691903455254),(246,415961757322706005379592093700),(255,92366963122201),(261,1585320401322614801),(267,1947304454500553425822304321011718),(268,1396256078056300569),(286,1008911880453062808),(289,2398315447853034815524),(295,124825206662251983023669283),(299,1396163717401845785),(300,12483649703),(301,124258908168355),(322,1338767792904755849467804898082820),(340,65893984251321865720864930),(341,1026919682631073957),(345,3383639),(354,10847144907794660253730),(357,8560329705973257404578),(367,9187442433390313767048),(386,65798611401359282513404559324264660998),(396,465521676315952699018717667461),(399,6085460710890110692861538700902412),(404,71636086715060426458071173),(405,986391134744920196),(406,463906499304169508),(410,71333560175304735051776163),(424,128452426897000134244384806),(426,1076457628526428294),(427,1396180759630700585),(430,138555109965933),(440,10920675176161690656776),(457,105564995944616),(460,4612172462716038299684),(464,14647012061241271173124),(500,1013430876196044948),(505,463906499908247593),(568,1008898681950707761),(575,292768064196706324),(593,3286111874179291240596150509764612),(598,887298196832829572),(599,109412279795844),(600,950348591616016516),(601,1022406185653944452),(605,1459208065542299652),(606,1459221259950268420),(611,8560320698774203957381),(615,1026932878649892996),(618,179226167279687),(619,179227241021511),(620,179227241136199),(622,14362935495),(623,15436677319),(624,15436792007),(626,8523427204579470934178),(627,16711590057),(629,32644723813294625893433412),(644,8560298167031970267272),(651,14942340130748496445506),(652,923326993851793540),(654,986377388634980484),(655,8032096675049588280127517135863814),(664,128452353245149422426816524),(679,114912656949392),(680,89070240825423),(681,9408852893623720870025),(684,9150611950002441199657),(687,3578997151557035933713),(690,12396644407632368042000),(694,123159329734856),(695,1139511872942612643),(696,123159329734800),(700,1787978535861379090),(705,140202162569368),(717,120959769149573),(718,6511227956169166166659759537627255),(719,6641530511650326749316),(733,121510733471942),(745,262472305979671133941301526556),(765,1764762774112797123438590556241924),(766,1576312652513886238),(767,1576312102422495262),(771,12987070831177568067609),(777,8707800064226497896588),(786,13208400238161615437859),(787,14905446649199623692322),(791,126459139874978),(793,15975411828326790504489),(795,111232096331939019871346729),(809,1044961021390069924),(813,17047724220),(815,465517444485211665817465389188),(829,16980418765),(843,1040434329870999715),(847,124826092412250233525387314),(850,1039906509222196338817910661165),(853,25502392427),(864,1711436584656314445),(872,9298046325642111590533),(880,1648378493627318318),(882,16040902830),(883,1144041864204951750),(900,463918595274227737),(901,302093036513265115335368261654),(920,1333101226581344292),(932,1139540462862344365),(938,2028404381750012634529708617285636),(939,1148522370128240802),(940,14499438098204019703812),(941,292183168932578180672694435848),(942,14647012050793696116740),(943,35665599291092025290702856),(944,1261061224058265608),(945,14610172612439680614406),(946,15089733908562725355524),(947,15089787958356128956422),(948,869290396399935622),(949,11400650846886330859556),(950,3481897),(951,3514653),(952,14351918195407746891782),(953,3547417),(954,1860034479020982297),(956,14647039066893768007684),(957,1582216129874555527191914881269764),(958,3219725),(959,126033542186047456325828627),(960,14462598659850004201478),(961,129660319644891343849947155),(962,980563363679120083354257047618),(963,127242468005662085500534803),(964,981896882174345348),(965,124824616366432827151122451),(966,3800484181233398816803),(967,1022575348745992497062811754541),(968,15385134061506068627506),(969,15532708014095745040434),(970,15938536383717355175986),(971,163418362088262686699541282820),(972,3252501),(973,208915598630941),(976,3449113),(978,1955580069388444942356),(979,97019876021209605655961620),(980,63140865341167904531843073712408625158),(982,3416349),(983,855786745685713050),(984,3547421),(985,3481929),(986,119988322805682997972582406),(987,208915598680155),(988,3481959),(989,3481969),(990,11419197076555677939049360733958707010131013451780),(991,3219749),(992,3252517),(993,175928370536465),(995,3252519),(998,3449129),(999,2531625),(1001,3547433),(1002,3186987),(1003,3219755),(1006,3350827),(1007,3416365),(1009,3481901),(1010,3547437),(1011,3514697),(1012,1582186420220897410657437207363590),(1015,2398315446753187594260),(1016,5497692750995251437618),(1019,29058572308),(1020,35665156524189462820978696),(1022,3449143),(1025,3547447),(1026,3383611),(1027,3416379),(1029,46850487745575044143079474),(1031,193137991266184144307630505990),(1032,900808995714924616),(1038,3547457),(1039,3187055),(1041,3252549),(1044,3252551),(1048,3449161),(1049,3514711),(1050,14499618272979467206722),(1052,27404360062709763976092039114932252269254893764612),(1053,774708206148550700),(1054,14610298737421724516418),(1055,10920688689159931633669),(1056,756693807639068712),(1057,15053020595190753755202),(1058,139648849559684),(1059,139103322013844),(1061,1026909785281298532),(1062,139102919360660),(1063,37783285731458304661184582),(1064,13023932792477858709526),(1066,729668911339962396),(1068,1031448573240516771),(1071,963859390498111574),(1075,2892105),(1076,3514721),(1077,810737003167514676),(1079,864780198695960640),(1081,37782916814576383626125348),(1082,3449189),(1083,1715930838434856996),(1086,35667370448773167937355846),(1088,3449191),(1089,136350314676356),(1091,729666712316706840),(1092,1134996176338190460),(1093,4612172439626294001684),(1096,66498668440980075913986180),(1102,8117409663978744889476),(1103,8080516166485946712196),(1105,37783433399989785114329138),(1106,66801232054392092378579076),(1107,1396180759832076310),(1108,8412471988114417819676),(1109,120959433859220),(1110,119697676230353639839383581),(1111,58337570675921678262050950),(1112,1026913082406707240),(1113,842259452048605331),(1115,13134568224770857803817),(1116,124826092412248034099478578),(1121,62870636635070970534658181),(1125,16644726870),(1132,982954919004746136508650536964),(1133,1387137825643929619),(1135,130306222432404),(1136,63476169541611751168360596),(1138,14631403655),(1142,202326179184688),(1162,2548021),(1175,9408960992107929206918),(1178,531458844447129620),(1181,119860458913820),(1194,8154316667875465863315),(1197,119860459012136),(1209,15101288602),(1212,119860459044908),(1216,136897184047129),(1223,12949965645805820968966),(1226,119860459110452),(1235,8053089726611606117099180201844742),(1236,837758600931737658),(1237,1387229645603004469),(1238,828749752879448200),(1239,1765463836863447070),(1240,3434452247611263752108058764759410025710010372),(1243,175926222757905),(1244,1523770),(1248,2535571098588731946571302363709446),(1251,119860459208768),(1260,554626153516774707917492453380),(1261,37887541377321827859103476480848560132),(1263,11585951426612830773289),(1265,10920927381589718278152),(1267,1657385142790258733),(1269,1121499123700572329),(1271,1657384041869484077),(1273,32644576126734451198951449),(1285,16644784332),(1287,9187320814757347565692),(1289,1121526064956645539),(1311,175926223028269),(1312,175926223003693),(1313,125908847050953),(1314,12986944727088997072925),(1315,1585320400316006429),(1316,12618969113984703643670),(1317,12618969115633971109919),(1318,196819494387759),(1319,12618104419007622332441),(1320,1540298698364862489),(1321,136904768397481),(1322,1013405584475791494),(1323,3416373),(1324,1860091657383723030),(1325,208915598770235),(1326,3449141),(1327,16980476129),(1328,2150158270771006118228631549427716),(1329,105565935583377),(1330,20669964308),(1331,8560050449808728924169),(1332,169328750534692),(1333,3481957),(1334,2924853),(1335,1391671665264181284),(1336,193138594917351635189179219972),(1337,25942680003081725013854013281011702741382419578886),(1338,2398292924906760044552),(1339,1026915284316102803),(1340,3383607),(1341,2629943),(1342,3800322045598559969312),(1343,3383655),(1344,124259512238227),(1345,7121298999747328475305),(1346,3416445),(1347,3121473),(1348,37783433305410892592562201),(1349,209461327675424),(1350,169328750534676),(1351,3121461),(1352,37783433354950488090910740),(1353,1387164214124494889),(1354,14430027926),(1355,1013416030708703366),(1356,1387164214124494893),(1357,1387137825644060713),(1358,8707732492637753811089),(1359,1711489362825265260),(1360,846776247694688413),(1361,1261083214357930006),(1362,15237560108916392214578),(1363,1013405584475758726),(1364,14765203603),(1365,3121467),(1366,2531609),(1367,30527332484802529967898632),(1368,1761478),(1369,3547445),(1370,119860459249796),(1371,15168397490),(1372,3449175),(1373,139104060145821),(1374,1441187617638162457),(1375,10403119255),(1376,1071983720276500646),(1377,15168061587),(1378,3984960646211776692265),(1379,103366442524819),(1380,209464347951152),(1381,88521357598816),(1382,2892097),(1383,4612172457769041264672),(1384,136904701681848),(1385,58336906516562834594365585),(1386,2089023),(1387,16980082845),(1388,123709152272532),(1389,125908175700131),(1390,138554371711148),(1391,2150158270771006118235229424582662),(1392,7464194160325719286939221154316294),(1393,35665599313605074752815124),(1394,8560118009301034098824),(1395,202864257908784),(1396,1044961020786016419),(1397,2548009),(1398,1337633963870830614),(1399,136904567095465),(1400,136904567070889),(1401,16711999717),(1402,15973777508),(1403,101716973527080),(1404,139102986444981),(1405,37782658411531216999448588),(1406,801725406134829203),(1407,8449631210636796018820),(1408,101716168220736),(1409,101716168220724),(1410,8412530542063915925548),(1411,1139536614571606189),(1412,2629941),(1413,1441292072853569568),(1414,7121258459103539544200),(1415,2531629),(1416,869298094323474579),(1417,846777897163366547),(1418,136902688047273),(1419,815249399424925843),(1420,2629933),(1421,136904701313193),(1422,4612149944717901447209),(1423,139103590424749),(1424,127007687327907),(1425,14765744276),(1426,17114341563),(1427,1031427681110368419),(1428,846777897163497635),(1429,846779546229489707),(1430,3416421),(1431,869292046204256390),(1432,37783433354926297895436300),(1433,2150175607069896720337866078683142),(1434,1333140813160775721),(1435,123709823754441),(1436,1396180759832076326),(1437,8117535731779807649828),(1438,70125113858429536483459204),(1439,3800484171886946000916),(1440,9187491964736656031880),(1441,169328347742228),(1442,1044961022799585444),(1443,12986944727638283100185),(1444,208915598639163),(1445,13154549907),(1446,1711436586065633325),(1447,1040449725517078678),(1448,1441187618846277664),(1449,1139510223138218132),(1450,16980222149),(1451,8560329707622390669481),(1452,9335097462319832473764),(1453,6936791021115491508372),(1454,16980336794),(1455,1062977070912282820),(1456,13134568225872584024105),(1457,10330460425648139870228),(1458,56826413405900393277423750),(1459,846779546229489727),(1460,828748653367836808),(1461,1148524020670529670),(1462,77078208348275562740187270),(1463,16980123805),(1464,123708817088672),(1465,136902688022697),(1466,15235514516),(1467,139102986346653),(1468,720662262310944904),(1469,136902687924377),(1470,139102986395805),(1471,16980074653),(1472,193138595101796555179694358532),(1473,14765711508),(1474,139102650605716),(1475,139102650605721),(1476,1121499673456353443),(1477,15237708729900702588978),(1478,58337459977440638203617416),(1479,1148522920890466438),(1480,1414197357566189594),(1481,1062977070778040521),(1482,16711688345),(1483,208915598639155),(1484,855787295844180131),(1485,725165861937872960),(1486,15369715909),(1487,196266382737444),(1488,3726683693039764258852),(1489,4612172462717044957220),(1490,169882936074332),(1491,1657384041869320233),(1492,1657384043010195473),(1493,1657384043010334737),(1494,421967250557172199599835641040585300688900),(1495,1603340847884836900),(1496,15503909065),(1497,115461875507333),(1498,1013424277784043671),(1499,3121463),(1500,1062976521021759651),(1501,14765744324),(1502,14698602694),(1503,1044961022799323269),(1504,15168364722),(1505,127008962584740),(1506,37783433354953237272592409),(1507,125908847050957),(1508,797232802361991302),(1509,1333122117302255624),(1510,170978420703280),(1511,1333122117772058660),(1512,14021128846213328445476),(1513,563009331411771440),(1514,69823915520289693616095378),(1515,881488572200419183259267137589),(1516,68723839295533),(1517,1396172513494843433),(1518,1040457422434017446),(1519,1477234008990990344),(1520,1387141124380270633),(1521,1603349094557589540),(1522,114861087508179586625798180),(1523,1144051206966386752),(1524,1265547233580154912),(1525,19647332181193240051105812),(1526,57728606179518501311660052),(1527,3514649),(1528,119859250946199),(1529,71334187369106840803901597),(1530,66498484090646673965162644),(1531,8707903660214080315556),(1532,10330505466592283009044),(1533,16711983305),(1534,84628386370159656615223316),(1535,175926222888992),(1536,1603336999258136612),(1537,1603338098971156525),(1538,1337624621243465764),(1539,136904701386921),(1540,14508622630536774728990728),(1541,84628386370166254490329113),(1542,22065294469363942759276564),(1543,1441187619047448601),(1544,1585320401322975264),(1545,3578997150460208816153),(1546,29319144656570032031342617),(1547,1337604827618082848),(1548,8449455562006669402260),(1549,136904768495797),(1550,463899901898891305),(1551,1391668914068725796),(1552,71334187369105191335133341),(1553,16711999689),(1554,1445712109395918889),(1555,846777897163571357),(1556,16711491737),(1557,198092471690864723261254696968),(1558,208915598884965),(1559,4612235516962333802564),(1560,1603350193599430724),(1561,869292046472691846),(1562,108203214751036999385817126),(1563,1914090322020540489),(1564,9372067513856114532461),(1565,1396163717401821209),(1566,563009333223882800),(1567,563017030879019056),(1568,1387164214124421140),(1569,23576378033474275484352518),(1570,20669964324),(1571,3210026235240055570457),(1572,70126220901794979903774873),(1573,4612172462718655569956),(1574,1026940575499436132),(1575,13154803860),(1576,882806694182420628),(1577,17047462045),(1578,1013409433571852445),(1579,882808893205676180),(1580,12101501001654192971784),(1581,11474406286437630132246),(1582,1396180759227973654),(1583,123159933714528),(1584,3984960646211441074212),(1585,154485746171936),(1586,2398292919958219440136),(1587,3210026229191667818504),(1588,10920927384338698674184),(1589,842272647731773588),(1590,4353724369459650805792),(1591,3210026236889457229849),(1592,16020111928430140967780360),(1593,14430011540),(1594,7121289988698977632404),(1595,1711436584387567645),(1596,139101375537300),(1597,1391752477959266352),(1598,1761430),(1599,17047404663),(1600,9187325324954447413396),(1601,17047535735),(1602,16711983273),(1603,140203236270255),(1604,70125113957525223174881433),(1605,1261055726097432584),(1606,22972247214591635689095172),(1607,16711999657),(1608,982944339723124794798035222532),(1609,66497856896837421186056339),(1610,68311208692245968312369315),(1611,56631627259949),(1612,14430126103),(1613,208915598860380),(1614,1657384043010400304),(1615,208915598639149),(1616,62870636635070971071570060),(1617,140200685731974),(1618,169334790332466),(1619,123708548317329),(1620,169328347815977),(1621,1026913077574344741),(1622,1396220894757929001),(1623,1044961020786016365),(1624,16020112000496532172603412),(1625,7121289985950198530201),(1626,56825896815999337094086801),(1627,8154447273364238590130),(1628,1396172513494868009),(1629,1026915276597567525),(1630,16711688373),(1631,869299743993495686),(1632,108861718585430),(1633,202326180470864),(1634,17113669695),(1635,1657464863356223536),(1636,136904566972569),(1637,140203706032315),(1638,8412471985915394564120),(1639,8818584116958682472598),(1640,169331569106985),(1641,507612242114560930430376452229),(1642,855787295844049043),(1643,463926290513543213),(1644,1603340847750209572),(1645,8449410519962276364451),(1646,1391671665263935524),(1647,71939609518613187676946601),(1648,119997251088368065889599494),(1649,8781695141208057897161),(1650,13208400242012121243686),(1651,16980574396),(1652,3984960646211441106985),(1653,13134568225872583958569),(1654,193138594917351632440735694852),(1655,869298635421351964),(1656,196266785415204),(1657,12752158772),(1658,12101501001654193168409),(1659,9298280537558256238664),(1660,13758603397),(1661,123709152469149),(1662,1441187619047579689),(1663,1121501872412491928),(1664,1062976521022054601),(1665,2150098839976533167854894152990724),(1666,262472608100405034160608231430),(1667,623997042368907202778656645244),(1668,9335047908976143605800),(1669,846777897163530403),(1670,1441187619047546912),(1671,175926223028265),(1672,1878030185027444777),(1673,2398355981899552628777),(1674,1116992224263118997),(1675,869295893689606294),(1676,2695465),(1677,13135108660576446341156),(1678,9335119980317432512564),(1679,90673421170501635002310673),(1680,12752093228),(1681,10920657160113913798661),(1682,46524562043843129727308233542983647236),(1683,10920801280799883427865),(1684,973040820109840545397942042628),(1685,115462211051653),(1686,9187550532427432140966),(1687,13208400238163696074790),(1688,3984857048028190998536),(1689,1612345298226036777),(1690,252563344724350988826827685894),(1691,6267479993881059077077849547636742),(1692,2089135),(1693,4612172462718655569965),(1694,1914170042116571184),(1695,1121526065091354788),(1696,1441205211434975257),(1697,1008892082800304153),(1698,2089071),(1699,13134568224772871004201),(1700,208915598762029),(1701,1945610570938482724),(1702,1711436585126076507),(1703,19647000139807061178581012),(1704,2941237),(1705,89463204114834492072730649),(1706,1391638675888308232),(1707,94905178111042243969392659),(1708,2398315447853504561184),(1709,1603406269162233892),(1710,815246651317002387),(1711,195720251220004),(1712,136904567234744),(1713,1860053724232704050),(1714,14610312254268725903426),(1715,6936804533563640938629),(1716,1441187618846269481),(1717,193520556695584),(1718,111232096331945067587952681),(1719,801729803912790148),(1720,1139514621720625180),(1721,175926223003689),(1722,24696709168),(1723,153933775577095),(1724,16644620374),(1725,1333091880732508165),(1726,1441205211435089949),(1727,1603340847750127651),(1728,105564659392553),(1729,17114710079),(1730,1441205211435089945),(1731,138553096503420),(1732,1765472083938951214),(1733,1396180759630569497),(1734,1711486065833910394),(1735,1333091880732483592),(1736,10920927381589449711621),(1737,1062975419295498403),(1738,1333091881000968227),(1739,8052849493102017217186781439606790),(1740,136902688121001),(1741,124259512541362),(1742,774711499246936104),(1743,564532698138107373520033136656),(1744,1062976521022021796),(1745,193520556802127),(1746,94905178124557991190716439),(1747,1657381293090267177),(1748,1441187618107891729),(1749,1441187617638129681),(1750,1396172513494917161),(1751,7971749565248537874576325514248198),(1752,12961311729172319095035640455412973574),(1753,11031504262140027600902),(1754,12618104419006816870422),(1755,386269332112014665571836854288),(1756,2048768509300306193827614299308036),(1757,1603340848153272388),(1758,96725650673923516201844767),(1759,1333126515751460900),(1760,1603340297994346537),(1761,208915598762085),(1762,8523404677778193956936),(1763,124259512262803),(1764,37782658542144952981594137),(1765,14610172621787475607558),(1766,85837127659277656353087508),(1767,136351590015108),(1768,262469585527588075253608267780),(1769,15237506057473788264470),(1770,8265010643660253265948),(1771,119861130395734),(1772,13134644785966536302633),(1773,169882935853115),(1774,209460522270756),(1775,4612235516959112183844),(1776,4612235513110821486633),(1777,563017031013466192),(1778,563017030543646756),(1779,463899901697531912),(1780,7121289990348245041297),(1781,2892057),(1782,108210298985309547463589929),(1783,7748299112429587832930),(1784,7121294495048188510236),(1785,118781573940590636859768898),(1786,15235317908),(1787,1044961021121560724),(1788,842272647731773593),(1789,1769950940862922756),(1790,56631627194409),(1791,2150185509078721673959301611405318),(1792,1039907415510602055435807825926),(1793,63140865323836744350787136037151031302),(1794,10330361346456203501573),(1795,15101288608),(1796,1139536064815972552),(1797,8412706204991989809349),(1798,2941239),(1799,1657385142522028080),(1800,88520887820434),(1801,16711688361),(1802,176480005865580),(1803,140197934325906),(1804,4612235493320216125472),(1805,3023169),(1806,176478864670768),(1807,21542379556),(1808,1441205211435089951),(1809,175928370536479),(1810,14056968488198980911154),(1811,8449437547607220191366),(1812,16980385980),(1813,208915598770227),(1814,1139536614504169605),(1815,14765416596),(1816,1044962122512515238),(1817,16711753897),(1818,66499000698567077802696866),(1819,12961311758888018157072052567993794564),(1820,202864257794080),(1821,486432744583594016),(1822,10920801290145732263961),(1823,22064667280065436634521622),(1824,11400416626716331769881),(1825,16711590041),(1826,31132238211056951399620640),(1827,10330613578271906013204),(1828,59485042142223985623039405525993390084),(1829,15238159079420495020073),(1830,51676273877523005128047730119768408070),(1831,176478999117872),(1832,3984960646212581957673),(1833,169331569106989),(1834,13171304057792448725017),(1835,2089190),(1836,139102919475348),(1837,13134581735571753148452),(1838,11363649242107258019859),(1839,17114644673),(1840,1049464070926041191),(1841,17047437516),(1842,11806353092076257017881),(1843,194068164771872),(1844,16980222140),(1845,1139541013154988204),(1846,139103523274924),(1847,16980476123),(1848,16980336828),(1849,21542379540),(1850,35665710034613460072136726),(1851,6789163018732612681777),(1852,14765711556),(1853,1589814653826416708),(1854,1396180758221234195),(1855,3579091732649453535257),(1856,10920711208807604494344),(1857,1585320401457192992),(1858,1603389776487817314),(1859,882806694182420633),(1860,815249400700108957),(1861,136904768397465),(1862,614072969946706283666240372884),(1863,7416437893877994782853),(1864,12101528030949210136584),(1865,14094467165),(1866,176479871082532),(1867,563017030409257008),(1868,1062977070777991369),(1869,990912328639144093),(1870,10920927384338698674214),(1871,9187347846801680384164),(1872,114861087508179586625798212),(1873,13134644787066249322537),(1874,13135468948546837192740),(1875,4612140911130032021512),(1876,419240837358325359305714266051415610802180),(1877,15100805277),(1878,63140865403070649336481619414113042438),(1879,119997251088368065554096134),(1880,14093623317),(1881,103367511472570785770053654),(1882,4612172457770047873065),(1883,4612172460518357205021),(1884,66499000599488434212601996),(1885,1441205211434917905),(1886,1603350193599184932),(1887,53171270007002193323556708665327484934),(1888,2924855),(1889,1333122118912909348),(1890,136904768299161),(1891,2535568624824347401156394817552390),(1892,6862999532423120732292),(1893,119860459159732),(1894,120959433679001),(1895,99517815881786),(1896,15237542081323004903446),(1897,114859317003563826093137970),(1898,1022603459960692385730284372006),(1899,1589788262325731336),(1900,463918595274252313),(1901,120960977117331),(1902,119860458717270),(1903,1139547061073256666),(1904,574464631308560197744541761668),(1905,128106528039079),(1906,84628386370172851560062996),(1907,1927051767548320303795608844550148),(1908,6789217065776431997076),(1909,1603350193733672996),(1910,114912388489360),(1911,8117513247870625562756),(1912,1042421682784182024677563334681),(1913,1657456061760274480),(1914,70126146975193350909526149),(1915,1400688211777126492),(1916,1044961018974019717),(1917,12618126954048524959766),(1918,1026936177184374916),(1919,208922041360492),(1920,7785341243557791547526),(1921,7785354760954011877510),(1922,140203370799303),(1923,140203370545351),(1924,11363649242107862163476),(1925,4612172460518357049369),(1926,17114644654),(1927,9187509979137447469219),(1928,980563363679120080605477978178),(1929,66497819940297229112336524),(1930,1071984270166532259),(1931,14430027955),(1932,6641557535996735799348),(1933,1135032457738616877),(1934,1040457421292904614),(1935,1116981778567045266),(1936,837767947586076827),(1937,563005483322351657),(1938,8032626513990533241755717719015430),(1939,13134536697924534312965),(1940,64684320512398094186463377),(1941,169882935984220),(1942,208923115102300),(1943,4353724367810383233044),(1944,125908175888532),(1945,941344691298836612),(1946,9187293798107452743828),(1947,64684320440335552010666120),(1948,1481701871268839432),(1949,6789217068525546578053),(1950,4390563806714154745864),(1951,628940037776913479627451900052),(1952,1148546013588021458),(1953,1148546013588021427),(1954,90673421260580225223573545),(1955,170158797699037393845380075860786378047494),(1956,1711436585126076493),(1957,125908847091913),(1958,8080529691580627828893),(1959,56826413396900891879309452),(1960,10330361346455935041553),(1961,10330613552982870114321),(1962,71333560125763489614766213),(1963,8449455562006669320340),(1964,37783433323401100503883788),(1965,57733144655100011179442316),(1966,1031445272960598149),(1967,4543804502870635766708869174321300),(1968,7121289991997915218074),(1969,9408708775686597656746),(1970,154484940767252),(1971,29319144589002841736323097),(1972,983017480915911201266231123974),(1973,846779546632364180),(1974,1878069770264682516),(1975,3300661385720894557377733858723345749516615686),(1976,208915598860396),(1977,136904701288617),(1978,176478394687529),(1979,3726535070953526132777),(1980,2398315446753187569689),(1981,115462211084421),(1982,9335174000420733657251),(1983,3210026235240055545881),(1984,17614096554156082120668578286408024070),(1985,11437512777946292723731),(1986,1067479020399337635),(1987,815249400700100765),(1988,10920927384338228887560),(1989,3984960646212581924900),(1990,9187347847901661798576),(1991,1396172513494769686),(1992,1012664271464551554390421651462),(1993,11806353092075116109849),(1994,454899300653506601),(1995,1031427131153162388),(1996,810740296265924657),(1997,1582206226354241226135316910358532),(1998,9334894775594569318548),(1999,1441205211435065373),(2000,1387137825308483604),(2001,4058644019924580040736),(2002,116009349464196),(2003,1031440325292630150),(2004,9298276016366106877993),(2005,208915598884909),(2006,421969742677092894486811320950697526165508),(2007,2150098839976533167856543420432388),(2008,1711436585125912605),(2009,208915598516253),(2010,11437512777946225729558),(2011,208915598680141),(2012,20771398447066532342024390612902699014),(2013,284378992093234247449779208708134702832377378155773958),(2014,16979959965),(2015,139102986395821),(2016,139104060137645),(2017,139104060186811),(2018,136904701190297),(2019,1135028062309548118),(2020,16980353052),(2021,138553297174556),(2022,136354273919004),(2023,125908846977172),(2024,9150332714179885711432),(2025,563015381141594153),(2026,4390617852658932023328),(2027,1603346895064113193),(2028,1932057985513848840),(2029,1121524415822626856),(2030,4706091025563720083365021076357266),(2031,563017031013408848),(2032,16980574429),(2033,139104865788092),(2034,76472860093797812203331620),(2035,138552827412599),(2036,117660630048832),(2037,126456723071040),(2038,15436791927),(2039,3984951637363254509604),(2040,126455112458280),(2041,51343966933051880728779575852951347206),(2042,765076263902681966230659923974),(2043,1837520880809984030),(2044,14429618269),(2045,8264983616569360810080),(2046,4248711204314601944918463183522098195927711748),(2047,175938973736992),(2048,1914090322020401200),(2049,1026915284315185189),(2050,16644751479),(2051,1139532216390910016),(2052,125358687838308),(2053,117661166919752),(2054,1013416027016831001),(2055,126041880834999145959170098),(2056,1878116501723996213),(2057,1144051210186719272),(2058,117659019436072),(2059,1139536065151516872),(2060,126459138990180),(2061,1441205211434950681),(2062,140200686100665),(2063,11806452188860446351383),(2064,1013430874115645574),(2065,208915598860389),(2066,14430126215),(2067,9408875409972321951915),(2068,139645963116569),(2069,117655730561049),(2072,1139547060536271049),(2075,16644882551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40b613f83771fa9 0x1d1c25a86a709d5 0x25147e6845518f2 0x28e437d80fd020e) (w 0x57263cc98113fa 0x29745f78817203e 0x260c63c83bd0fea 0x157410986fd205a)) (q (w 0x31e64c089fd144a 0xb1c76f889d1c69 0x41c770864d1f9a 0x3114532826301fa) (w 0x18a47fa8bbf0e26 0x23ec50483b90d06 0x15ec2cc821311fa 0x7fc51c8bb113fa))) (q (q (w 0x34a244ec98102a2 0x2994413826f0506 0x31e47fa84d9188a 0x2ec44fe889d145a) (w 0xee48158599081a 0x23ec4f48a0902a2 0x260451289d10426 0x260481b489d8caa)) (q (w 0x2a8a44ec89d18f3 0xd942ce82f9203e 0x1a9c1638bc51106 0x18a477c864d1dc2) (w 0x7fc0a886f90d06 0x3ff22cec9810426 0x28b474b902304de 0x42408389450b3a)))) (q (q (q (w 0x311453287a104c6 0x15742068e011fe6 0xee437c8bb113fa 0x23ec4f48a0902a2) (w 0x289444e902b0af6 0x622cec98113a2 0x40da44ec5ef0bba 0x3f2a2cec9810b3a)) (q (w 0x17b462f4aa39f92 0x1d3c0f78f209a53 0x1c4c505843516ba 0x15ec314867b1fc6) (w 0x9fc6004e0196de 0x1bec673844b1306 0x28b41de87f314d6 0x2dbc4a281071c02))) (q (q (w 0x260a600c9810dfa 0x1a9c35e864d0532 0x3c866c183ea9c6b 0x19d426884ed02aa) (w 0x3d4667855d0dfa 0x2efc15a82c71106 0x15ec31487130d06 0x299c3794ccf896a)) (q (w 0x19dc26886d909da 0x193c25a8ccf1e3a 0x1eec53283bb04c6 0x22f453c8ab31062) (w 0x3dc445a88c11176 0x260437e855d1c6a 0x28e431481ff0d06 0x26045d889fd1802))))) (q (q (q (q (w 0x18c1a1838289db 0x157474b84f31bc6 0x1fac26c8bb113fa 0x9bc3b287591056) (w 0x2a641dd81090202 0x22ec559883114ca 0x1bf41ae8f711182 0x195424082cd0df2)) (q (w 0x28e447d89e90b32 0x13b451681ff1802 0x40a44c08a251302 0xe0e63c902b0b3a) (w 0x1c4a276c1171e3d 0x2efc441859d81ea 0x1fae4658a1b0b56 0x1bf445a8a791e41))) (q (q (w 0x1fac516902314cf 0xad4163866d0ce2 0x6fc51c85a903fe 0x16ac09883b902a2) (w 0x232c51d83831436 0x3aa2336c9810e32 0x9bc1c0836d03fa 0x311479384870912)) (q (w 0x2074559887507ce 0x408c46088bb14ce 0x1bec3368ac1145a 0x23ec4f48a0903fe) (w 0x5440df8a3913a2 0x27f42d581310772 0x28ec46585a909b6 0x260438c8a1b0706)))) (q (q (q (w 0x3f7400b87ea8cdb 0x286c46585a909b6 0x98c1b282f08ce3 0x2acc3dd8c450dde) (w 0xd7481188c1117a 0x19bc3348671145a 0x28e433686d90ce6 0x286c46581bf0b52)) (q (w 0x10341c181ff0e32 0x40dc4c083b902a2 0x40341c141ff9302 0x47c4a241ff83fe) (w 0xe0e2e185cf0b22 0x1036343869109bd 0x2522336c20d1fa9 0x3f4c3368a3d170e))) (q (q (w 0x19fc518827906fa 0x249c4b4871b1452 0x3f92336cc7f03fe 0x3f4c51e466f84f2) (w 0x1c6c33f8a310cde 0x320c4ea866d12d2 0x7fc4938fc518fe 0x383a336ca3b1906)) (q (w 0x2b2439a466f86fa 0xdf42ae8c7a8ce3 0x2e823f5c3bb0ce7 0x2eea4c0c6fb0dfa) (w 0x19443668a0b0baa 0x75c31b8f9a94cf 0x7fc7ea8d0f017e 0x205c3f987bb0eda)))))) (q (q (q (q (q (w 0x260437e83bb14ba 0x282a31bc37d1e7a 0x232c1c14ac18bc2 0x17c476643838b32) (w 0x5fc3ae83049593 0x106420b8181030a 0x220a182c6f90dfa 0x33fa5d0c11b021e)) (q (w 0x19ac3a54c018772 0x3fb2335cfed0e36 0x1bf43f54c799846 0x1cfc7378d288fd7) (w 0x18ec3538c7f94be 0x1fac1dd87f314d6 0x1bf4579900904f2 0x1fae7f68fe90df6))) (q (q (w 0x4024641c67f1c61 0x13743f58fe71fa6 0x40547f68c792016 0x9e4121466b8cd6) (w 0x35d431b42438dfa 0x3cf4013837d04f2 0x2604121837d009a 0xeec3f987bb09c6)) (q (w 0x2fec80c82790dfa 0x18de6118ff11fd6 0x25fc2ef800f1899 0x80424647eb9282) (w 0x36fc3bb83e70ee2 0x124011855d00d2 0x1bdc5d586ef1aea 0x1a61be81ff01e6)))) (q (q (q (w 0x16bc2aa8bb518bd 0x199433486f11b36 0x1a47a1874b0db2 0x1f4c44d83bf1d3a) (w 0x21d4596881d1566 0x1fac13c863b10f6 0x1a9c37d86fd06fa 0x3ce684892880d3)) (q (w 0x1d04579874300d2 0x1a638f871b1cd2 0x1a4353820d1c75 0x2a6c801843f0e82) (w 0x1bf4339855d0776 0x90a034c37d15e6 0xdf44fd8f7707ce 0x1b8400488928ccb))) (q (q (w 0x1bdc070869d0692 0x1eec20c84170cde 0x121c4098819100a 0x99c47a89e508be) (w 0xeec04f827904ee 0x19cc2ae8069077a 0x195437c86fd0cca 0x3b72004c37d15e6)) (q (w 0x5ac30a85e70022 0x28843348bbd0b5e 0x25f2034c59915ea 0x1a9c3a0843f1fca) (w 0x1fcc535863b1fae 0x1bf403482790776 0x51c23e40698df6 0x1b8c334874f0b5e))))) (q (q (q (q (w 0x179c765466595ea 0xc1449f46738bae 0x117c15b845500ca 0x19cc502897d13f2) (w 0x1a9c35b873f0e82 0x2014535863b1fae 0x9c02687ed0fe6 0x90c1dd8f3d094a)) (q (w 0x27c33282791302 0x1bf41be800900d2 0x2bcc38f83b90df6 0x26600866b0e36) (w 0x18ec4a586a71f81 0x1fcc63d8a6b06ee 0x1a637d86fd0776 0x90e38d85811e81))) (q (q (w 0x400c21f8e6912b5 0x31ea034c96100d2 0x400c4a583bb06ee 0x39a476543058dfa) (w 0x1d947fb86088ccb 0x6140bf81a30492 0xef41dd8f2701c2 0x2cb44348419082e)) (q (w 0x205440d880514ae 0x24a41068d7d1026 0x117c182866508aa 0x1bf42ae8069013e) (w 0x254c1dc86fb0df2 0x1852034c961119a 0x256c2d785e702d6 0x1a44af874b0cd2)))) (q (q (q (w 0x1c7c2cc800912ae 0x3004121871b15e6 0x1aec7a340098cd6 0x1cd439b86ab08ca) (w 0x85440b88bb090e 0xeec7ea8a5d0402 0x2e72034c6f90dfa 0xf9c243416b8bba)) (q (w 0x29743b6881705a6 0xdf437e83bb0fe6 0x6400d884a8347 0x2a146c643058022) (w 0x343c23f881501fa 0x68c13c8a2f15aa 0x19ac37c837d15e6 0x68e33686370012))) (q (q (w 0x205c45d8e231d59 0x1bf41dd806914ba 0x12d463940698df2 0x21d41de863901fa) (w 0x408c46088bb1566 0x259c57989611162 0x19ac37d86fd0346 0x2633686370012)) (q (w 0x273413c90071675 0x27320d1c24315e6 0x68c4e98af31fa6 0x19b4004866b12a2) (w 0x246a004c66d1cae 0xdb424341a38e32 0x1cc05a424388ca 0xf9e0ba817b028e))))))) (q (q (q (q (q (q (w 0x221a23fcad5147d 0x323c00446098032 0x199638b89208c6f 0x7fc00486371852) (w 0x295c7f089aa8013 0x2514106848f102a 0x7fc491857b170e 0x2438c8a1b13a2)) (q (w 0x18de00489d106fa 0x282a335c45f1371 0xa645ac46738d9a 0xa7c14688828eef) (w 0x12d446585928fd7 0x1bca4c0c6fb0c72 0x19343dd86a71a8a 0x3f5424782631032))) (q (q (w 0x1a0c3bb898306ee 0x83431b855d12ca 0x2e1c818894513fa 0x1c6450d81ff1246) (w 0x28cc31489d10cda 0x382231bc0090e2e 0x26ae2bd8fe11762 0x286c38b8a330c6e)) (q (w 0xfaa31bc0090e32 0x343c0988287048e 0x19cc2c08ad50b56 0x29e4318866d0636) (w 0x2acc1de802d116a 0x1efc4f480690dfa 0x282471187c30f02 0x230440e824311f6)))) (q (q (q (w 0x1c6450d83830e6e 0x28e437c81ff1246 0xfae00489d10c6e 0x1b8223fc47f1305) (w 0xdf43378c3f0d36 0x1a0c4fe89650aba 0x11fc1f5864d1b42 0x90c7118767112a)) (q (w 0x22f440e87bb0f86 0x18a41c187371182 0x7fc491866d0df2 0x1c6450d87171466) (w 0x18dc51c806904c6 0x274447d8a0913d2 0x3f44c040698012 0x22ec5598875077a))) (q (q (w 0x28b41ae90231182 0x28e438c86fd00d2 0x19b2034c0090c6e 0x381c50543eb8e96) (w 0x185c30a853508ff 0xfac3718aa70c6f 0x28cc0348a2511fa 0x19b40ff89230e2e)) (q (w 0x101c49340098012 0xfae01c8efc80d3 0x1a60ff80690e3d 0x33420d1c1ff0345) (w 0x12443a086a714de 0x1bec55886690e9a 0x247c2028909199a 0x68c034871b03fe))))) (q (q (q (q (w 0x3f4c492406995e6 0x247c202890900d2 0x1a638f81ff15e6 0x1a20d1c4070e39) (w 0x155427a4069972a 0x7fc03486648cdb 0x2d2034c009172a 0x2592332c2330442)) (q (w 0x242408b011f52 0x1efe0ff80691246 0x19424c0c8591415 0x2d22537c4cd054a) (w 0x106257ac6fd1bba 0x20a43ac8dcb01c2 0x13bc1de84d9104e 0x9dc41788051566))) (q (q (w 0x2bd480888b51182 0x157405b89b91692 0x27f403f824501aa 0x12d426184cd095a) (w 0x5d42c98059028a 0x282437c86fd02f6 0x195447e88fb13d2 0x248c1c1857b0b32)) (q (w 0x1fc4166806903fe 0x248c1c186f90dfa 0x1cd21c1c06903fe 0x321c1f347f190ee) (w 0x59c2d5482791fa 0x220c4c182c7171a 0x3f409181131e12 0x1cd44608ab3104e)))) (q (q (q (w 0x1be437e8fd312ca 0x7fc491857b145a 0x2d20b3c0690012 0x2f74671807506be) (w 0x28ea413c6290d02 0x22c192487780d2 0x380443b46bf8d7e 0x1a438c8a1b0012)) (q (w 0x21de3a7887695eb 0x2bd438c89ab1435 0x1efe3df89ab80d2 0x30da57ac5c31749) (w 0x326c32688bd0d4e 0x1d2c5128f430db2 0x98c4c08e071b36 0x2bd454d83bb1306))) (q (q (w 0x164426684ad0b86 0x16ac0a281690b26 0x259447e86fd0c52 0x232c50d84811602) (w 0x27f40ff89230e32 0x28e40048a3b0f7e 0x28e42ac80691356 0x120458089651356)) (q (w 0x1a400481ff1246 0x136c26085068ab3 0x2ef450544c18d02 0x23f426d88270982) (w 0x1bf603490048983 0x1cc512838312c9 0x28e40ff89230aa6 0x2dac37e85591356)))))) (q (q (q (q (q (w 0x23f40048a3b10ee 0x2ee44b2455380d2 0x15b406d83830662 0x1bf44d58a39144a) (w 0x23f451d887716d6 0x156400484a100d2 0x299a1c1c62910b2 0xa441c186150b1a)) (q (w 0x48c08f888308b6 0x154c0bc817b028a 0x11cc31489ab0772 0x1bf443b84770982) (w 0x1a40ff89231476 0xe0e2ac80090942 0x9c435e80fd1115 0x3444c1896502f6))) (q (q (w 0x248c1c18c33165e 0x2dac23b855903fe 0x21dc23989b911fa 0x26ac51c80091476) (w 0x15640b340d180d2 0x34451686b50dfa 0x1a44d58a391476 0x344643866481a3)) (q (w 0x248c47e80091476 0x1a481b81ff00d2 0x1a62668bb28013 0x1822068caa70c29) (w 0x35ba0b3c0110036 0x26520ffc119025a 0x3bf21c1c5dd0bde 0x392260c3db0536)))) (q (q (q (w 0xa6c44140e59b4a 0xa8442245538516 0xdbc6a74559851e 0x1b9e33f86e68c13) (w 0x1bf608881211105 0x34d23dfcf690775 0x1ed43df48278a92 0x7e4104876290ef)) (q (w 0x260606f87b49117 0xc1a4d5c0df0f2d 0x107430f84611b66 0x2bd64028aa50832) (w 0x2d259dc36f091d 0x2d66009818f196a 0x7125d2c0bf042d 0x12c44484bb38436))) (q (q (w 0x2ed660189869123 0x1125eec37b0ec5 0x9e45344c01898a 0x313621d83d6986f) (w 0x3db2639c61d1bb1 0xe8c46d4c798b9e 0x62c5d9487790ee 0x2ece21b898491b7)) (q (w 0x25aa63dc5db200d 0x1bfc7f74c9b887e 0x2ec10b4cb58e06 0x338e0918882999f) (w 0x1e4261868f0a0d 0x8fe11f81789a13 0xa2c78084ad0b25 0x5dc1ed8f3b00a6))))) (q (q (q (q (w 0x3e9477e4d35824a 0x4941ed828b053a 0x353e03c806f00a2 0x1e026c6c27f0785) (w 0x10c2c94da19be6 0xa4c4204da59dfa 0x1b2c7e04dbf854e 0x37ce1d687129bbb)) (q (w 0x19e433a82510311 0x380629686408313 0x133a718c3ad1f39 0x1340de403d807a) (w 0x8047c84e3b8096 0x34a62ed8d289d5b 0x220a766cc9907dd 0x122276ec293054e))) (q (q (w 0xa3c19a4f019ce6 0x339615e8ce4866b 0x3c26229845512d5 0x26aa745c6851d15) (w 0xed454049ab856e 0x359e0908d669503 0x1c4a0ccc1ef0331 0x6642154f1f8766)) (q (w 0x33e40084199884a 0x3c2be857f0962 0x3c861da871299f3 0x18f2793cb9717b5) (w 0xeea79dc7fb165a 0x3d3a79ec3a104d6 0x2b342454385870a 0x154a566c3771822)))) (q (q (q (w 0x1bf41ef83d90762 0x373c1ed4f419652 0x3d1e12382c49e87 0x27be35c855d13dd) (w 0x1e043b189a70f7d 0x269e7058e788f7f 0x15fc1ed829d0981 0x13060928d4f1a6a)) (q (w 0x396269ac6830c9d 0x4441ed4d4f8afa 0xb1c17941118762 0x7e43df4e0b8512) (w 0x121c24482430186 0x396638783da8187 0x2acc247887717b9 0x1b3c3a24bdd903a))) (q (q (w 0x3d3e0328a708e8b 0x2bfa7b4c45f1eed 0x3b444094f918246 0x3b4671181410bf2) (w 0x164a7cdc45315ad 0x130c62b8f9d9f4e 0x130c7ce8bc29f4b 0x2a643618f2a9f3b)) (q (w 0x3e067c08ebe9e57 0x1562774c11d1dd1 0x15662278ee91626 0x38027c0ce231f01) (w 0x208c25d4e018a4e 0xad402c82f29f4f 0x3f2e09987649f53 0x271a7e9c6c90e8d)))))))) (q (q (q (q (q (q (q (w 0x12ac68d4fd58d9e 0x3f761d684249a37 0x20ea7f1c0210ef5 0xf6414d82950762) (w 0x32065c483ff1902 0x3c08a81271081 0x3f4a08ac9291296 0xbec19041278be6)) (q (w 0x34560078d148be7 0x2512683c4391a0d 0x313268ac9831a2a 0xe944dc4c4d875a) (w 0x25c2c280189fa7 0x63c7af8f1301f6 0x16167e5884281f7 0x21027e5c20f0f01))) (q (q (w 0x3f964a582a1051e 0xa54145829b1075 0x10ec5d94fe59fca 0x37046bf83089767) (w 0x36fe14e8dbe9b83 0xc4a7f3c55312c9 0xfc2584fef8162 0x37cc6268e3101e2)) (q (w 0x15bc37e83d8989b 0xa3c441456f88a2 0xddc4f34ff18542 0x3fd6039817a9fe7) (w 0x352a7fbccd51fcd 0x224140805d0066 0x83c0318c648067 0x17642f480189a97)))) (q (q (q (w 0x7240498b649ffb 0x40160c78ffd1e26 0x40121cbc30d072d 0x19c16c50058026) (w 0x63c7fe81c8a013 0x2540c7886a9ffb 0x402e00781cf0392 0x403625284ab0c71)) (q (w 0x40464a5811518d5 0x3f9280ac24d0589 0xeb408a9011200a 0x3c4c04b8018822b) (w 0x40161508c6a9e27 0x1b5280cc6c912f1 0x2acc061501f8636 0x7f47e55029903a))) (q (q (w 0x10241ff890c9f97 0x40b604a8882a057 0x1245d2502f839e 0x83c1c0848c974b) (w 0x40d66fd83eea067 0xef2104c209091d 0x10ec64d43a38746 0x1dde31487769937)) (q (w 0x3e1a01ec53f0079 0x178c694453f875e 0x2ce60048b389f0f 0x2162453c009114d) (w 0x8cc56948598c56 0x2d5e3418b5695a7 0xcd274cc68b1d31 0x1c5461a4335886e))))) (q (q (q (q (w 0x209e0278826986b 0x329a69ac6291a69 0x247975037846a 0xfa62f083e89e5f) (w 0x3d02079c54101e5 0xffc6834f4187fa 0x3ff621e8ffc9a0f 0x39d249ac0091269)) (q (w 0x245714e758012 0x1a9639586a495c7 0x2d6279fc00f1e7d 0x12ac6dc4b59887a) (w 0x13061fe84c08957 0x402a6dcc0b91fc5 0x243194fe3887a 0x1d6e09c875a8c67))) (q (q (w 0x213a636c00918d9 0x1c64768484f8b8a 0xce25c80329da3 0x31225d6ce3b1759) (w 0x1c5c6724c498d12 0x1a9635686a499cb 0x21ca6dcc0491b71 0x414019487384f2)) (q (w 0x110421f892a8067 0x1dde3418776a017 0x25944918f41133d 0x40ee1878198a073) (w 0xfba817cba1205d 0x6c6b7503d8e06 0xa54635503f8022 0x34564c18d152083)))) (q (q (q (w 0x123a12fc25f0c5d 0x36761028abd1b3a 0x410e027804d0cc1 0x221a822c45d19f9) (w 0x1062823c12d0232 0x13a437b5049900e 0x1f343dd864105b6 0x205440b8819165a)) (q (w 0x3ea825c6b904ea 0x155430840fb913a 0x413639d86f70b86 0x413e08b8129110d) (w 0x32e2828cb0910ed 0x3d3a829ccd1122a 0x387c51f4f4f80be 0x12c442c801a9c3f))) (q (q (w 0x15f45ce85970246 0x4156007898290b3 0x165a82bc0430959 0xdec10450598246) (w 0x41662669058a0b7 0x1a3c5a28f911bed 0x44c6714f918986 0x2b062ea8ac099c7)) (q (w 0x320282ec12b07bd 0x15fc7f2505f889e 0x10408b84aca0c3 0x179456c90638b1e) (w 0x182c43384f2a0cb 0x419e0208eee90cf 0x3c46b8cf920c9 0x36d66da8c3aa0d3)))))) (q (q (q (q (q (w 0x582835c36f14e9 0xf42cb4be997d2 0x1524433506d839e 0x4a400e48678a8e) (w 0x158474b506f822e 0x358c3f64e978702 0x41ce2bf8efca0e3 0x73a83ac4b51cf1)) (q (w 0x418c2c850778252 0x8140838f00a0c7 0x41e608389349e03 0x3abc3da810119c1) (w 0x29e41598db49d5f 0x188c32e4db58276 0x285476c8a22a0f7 0x46400e4a2393f2))) (q (q (w 0x10e4550507d825a 0x41ae13a906aa0ff 0x1ace36386b31085 0x10f40e78ffd2059) (w 0x171435946c7801e 0x4b408c88829ffb 0x41fe1d6907ea05b 0x16c4840cabf0b81)) (q (w 0xddc13f8f788b63 0x42162ed8994a107 0x305e1b78c1713c5 0x421e49e8ed91285) (w 0x422613c8d55186d 0x154a73fc55d1cfd 0x4ac83f81c9031e 0x1b1e27686c6a117)))) (q (q (q (w 0x24aa60bc067182d 0x29f2846c439086e 0x2c2459d508f840a 0x1c3431690669613) (w 0xdc01a8df6a123 0x141c28080d300f6 0x12fc55a407b8986 0x1ea55ac0410b1e)) (q (w 0x2c64190407b8d16 0x18ac0ff4b199a82 0x42567c38742a127 0x7f4080810913b5) (w 0x122449a8c450486 0x204c81987fb14ae 0x37da4edc8a714f2 0x1a3c14e864f2126))) (q (q (w 0x2b0452150338986 0xa5420850978e1a 0x426e09d8a1aa133 0x2e0284ec27f1c3d) (w 0xfb41f782c30582 0x3cf679e875ca13f 0x3482808cfe52021 0xa0431f4d218f5e)) (q (w 0x3fde7fb89448c7f 0xc8c19080290119 0x10941ad87528053 0x42863d984f2811b) (w 0x36a656f8e031b51 0x362339c6731305 0x1c946d450a38276 0x75c5b14da98e4e))))) (q (q (q (q (w 0x251c2f48a2696c7 0x429e13a82d2a14b 0x42a64728019207d 0x42a2855c35b0dc9) (w 0x263c2ff50ad9cd2 0x356e6ad8712931f 0x42661ee909907b1 0x862857c45f1365)) (q (w 0x263a10cc7ed14f2 0x2d7a4c7ce8300c6 0x1cfa858cb550d92 0x42d62f390b38d9e) (w 0x26e285bc3450379 0x2a2c39a50b997b2 0x38ae7158c3a9517 0x204c40a8a79150a))) (q (q (w 0x42ee1bb86bd090e 0x34ca79ccf3909e1 0x2f4a699cbdb1c1a 0x204c2424e0d8d6a) (w 0x1c7c348840aa17b 0x24bc20550bf8e36 0x7ac23e492f8e3e 0x430e38c8db4a183)) (q (w 0x11f22c0c5810b61 0x18540f5874b06c2 0x22484f45b18e9e 0x160626f8580a18b) (w 0x3132863c249082d 0x31361ff8f7d0c5e 0x3c162c18f050e35 0x30b27bec6b5159d)))) (q (q (q (w 0x29e454283ef0e06 0x1cea864c813102a 0x361451350cb950e 0xb6415d85faa19b) (w 0x195437250cf9b1e 0x1b414b8044a1a3 0x24a408a894a80db 0x2cb45428be4822b)) (q (w 0x43566a28ce4a1a7 0x14f446181b300d9 0x2d41c68f550a6e 0xc344ca818b012a) (w 0x10947a6842710d6 0x230e00788d719aa 0x395a571c13b15c5 0x2d5c3724f059e0a))) (q (q (w 0x23623c808c9eab 0x435e0e680cb0391 0x335421584790625 0x94c3ab4313831e) (w 0xc641ad83328857 0x3d6c18c435b812a 0x3e143284319812a 0xc641ad874c8eaf)) (q (w 0xd6e461894c8633 0x16aa461c28311b1 0x4c409d8a1b1196 0x5741bb8c6291b3) (w 0x229a631c8d91306 0x43662448f5b94f6 0x154c190818f1655 0x10e41d6907f04c6))))))) (q (q (q (q (q (q (w 0xc2405c83229657 0x119c13587d90ec6 0x311479e86ab08ca 0x2cac4cf810121b2) (w 0x8c3ef8a57150a 0x1af42478c65102a 0x23ec2098c6306ee 0x260c51c89e91412)) (q (w 0x29923ecc96511b2 0xffc6134b2ba146 0x3bea613c439075a 0x265c2698c2d0276) (w 0x26844c8899d1336 0x205454288130566 0x3fcc78d86ee98c7 0x95c50b4efb86ee))) (q (q (w 0x1b643a6845d213a 0x29e43dd8c631df6 0xddc24788131032 0x4ec56a90d898c7) (w 0x3cf64b5897b1e37 0x3cf27f9d0bb132d 0x10345588fed18c6 0x1c6c85f86870d1a)) (q (w 0x309c631c48102a2 0x2a145e889609e7b 0x20541318dbf165a 0x33ec247907f0afe) (w 0x1af438f83770816 0x3cf44b3895f1296 0x1f6624081510fb2 0x4ac61d88cb0b21)))) (q (q (q (w 0x4364409899f14f2 0xe9446c85e50912 0x25f279eca2508be 0x2572851ca2717b2) (w 0x12245c188130eea 0x4ac22f83a50bca 0x26e479e84e712be 0x427450b47758fb2)) (q (w 0x29e461d899712f6 0x117c1d284891026 0x1c6c346840d1562 0x26e479e877519fe) (w 0x1dd624081510fb2 0x1a3451a8c97145d 0x422a3ecc71b191e 0x3d6c51f508b8872))) (q (q (w 0x311413e8ea89eb7 0x267c56a8f5aa177 0x23640fa85e52116 0x25943ba8a251306) (w 0x422e51c89832172 0x3aaa85cc24d0611 0x9ac85d50db83ea 0x92418450bb988a)) (q (w 0x36a42978323064a 0x352435e873b0e6a 0x1b0c13f8bae8a5f 0x205c45d852e9b53) (w 0x42ec3f98a5d0fc6 0x119424187810fae 0x28144f0820f03fa 0x54c739448391e2))))) (q (q (q (q (w 0x26642418f5b147e 0x120e613841321b6 0x7d42418eab12f9 0x26143ec89a08907) (w 0x30b2241cc270906 0x428a3ecc257176e 0x7d424189b91d56 0x120c755895e8907)) (q (w 0x120e3ba81f52116 0x1b0c24485c32195 0x2bf4516845d1ebe 0x154c14e8ff7031e) (w 0x120421c83ad20fe 0x1dd60958965033a 0x1d740318085018d 0x20f456f813313fa))) (q (q (w 0x362c1f78f4b1a0a 0x3dc42e185cb0b8a 0x23ec35e83770e76 0x2a1440c89e91412) (w 0xbf417f8303102a 0x286c3948805082e 0x12244098a791876 0x21622f83a50426)) (q (w 0x2a140428b4d1459 0x117c3948489102a 0x18040a887751372 0x35426f40858426) (w 0x31e2bd90630b52 0xdd43d48a8f2175 0x2b3a06ac46708ca 0x1c9c3598a610b96)))) (q (q (q (w 0x4043ae87650f0a 0x29946a4826b04fa 0x205452b8a85188a 0x42ea13ec2131a82) (w 0x122409b881514ae 0xd9c72680d507de 0x241ce827d06ea 0x260c51c8085133e)) (q (w 0x84c47d8a0913d2 0x10ac55040858906 0x26e421c83ad084a 0xc4a06ac45d08be) (w 0xeb421c8dbf0526 0x30ec4ae4313a0fe 0x1cd42e187031706 0xc4c4b086c30e76))) (q (q (w 0x164a189c12b184e 0x25742bd8b8302d6 0x3eaa1bac12b15e2 0xc4c4dc842b8e52) (w 0x204c40a8a79150a 0xc4e06a82130912 0x2b3462385c31f8d 0x26e458a89ff06ee)) (q (w 0x259c683812b07fe 0xc4e06a82130626 0x30b461d837512fd 0xe943948a79150a) (w 0x12244dc8813102a 0xc4c4c2894b184e 0x31a06ac21301aa 0x1be476640c79e96)))))) (q (q (q (q (q (w 0x31c2e18b970e6e 0x204c53c857b204a 0x84c2448815150a 0x267426990c28627) (w 0x9f21bac9971322 0x95c50189dd06ee 0x204c53c8e3b1fe6 0x418a13ec2130912)) (q (w 0x1a9c2e1894d1426 0x1ca439a87371da6 0xc4c81289b9074a 0x2a1452b827d0af6) (w 0x9f61098489102a 0x12d4122863f0ec9 0x39e483188430266 0x172c2e290c90dfe))) (q (q (w 0x1cec7b887350b86 0x264c4c6899b0d86 0x204c53c8e3b165a 0x409440a8a851a92) (w 0x326445343138af6 0x204c53c857b0626 0x265c3618e2a8627 0x2a6450b463f9336)) (q (w 0xc4c31f839d04ae 0x29e452b8a8504fa 0x2b542448813102a 0x2a8c063427d8426) (w 0x3ea2189c901033a 0x5841f8836504c6 0x1dcc401848f188a 0xe74004881d1566)))) (q (q (q (w 0x10b47f7814c8c7f 0x45c1da818f15fa 0x3be41898a0f1112 0x205c80d43138d1a) (w 0x9fc622842d94ba 0x117c4dc8313145e 0x4362189c15108ba 0x205c86647758276)) (q (w 0x28bc13f8c4514ba 0x259c4d08313190a 0x21406a860104fa 0x17744bc427d8906) (w 0x15ec81280c70bde 0x35043e187a8818f 0x40412387548627 0xfc45328c450212))) (q (q (w 0x204c40a8a7914ae 0x4ec31f88c10626 0x18c434680c712f6 0x25c4468894b0426) (w 0x25ac1ce800912ee 0x2614241808501aa 0x31e22f89b904fa 0x299462281091361)) (q (w 0x1f0c18988c11566 0x2982123c46708ca 0x40413787270b96 0x370c616873b0212) (w 0x295c5428a65188a 0x25fc35a8247102a 0x25dc4b888d1018e 0x120c04280d512d6))))) (q (q (q (q (w 0x25ea063c27d130a 0x4364098813b18fa 0x35413e896b018e 0x21604284830426) (w 0x3f342408b7f0b61 0x2dda063c19d0e5e 0x3560ce872f1f9a 0xecc19584ed1c59)) (q (w 0x11043a38edf1e9a 0x23f422e845f1372 0x942da8ee6848f 0x3d2c4fe8acd1cfe) (w 0x84c4f488fb0b32 0x4dc135909b06ee 0x91c7ad8e1f0266 0x960ce872f1f9a))) (q (q (w 0x91e063842d1449 0x91c72980251459 0x31c51280d5133e 0x163a012c0851306) (w 0x15f439f871b0c86 0x316a063c67b1d96 0x15cc09d8c3b09a6 0x26444cb8fed133a)) (q (w 0x42fc0df8c8f1c12 0x38cc70440d582a2 0xddc62341bf8af6 0x266410981bf132e) (w 0x117c240894d01aa 0x17c45bf80c7074a 0x323c50c40d59f36 0x3aca123ca17192e)))) (q (q (q (w 0x38244fd8a2b0ae6 0x20cc72990bf191e 0x95c3fd880114ae 0x12040a882470276) (w 0x117c2f881bf0012 0x9f653c825684d7 0x31c06a826b19fd 0x5442f88b7f1372)) (q (w 0x2140128f9b0902 0x3561098774818f 0x1c6c42384b517ad 0x9ac6c2897c84d7) (w 0x29e407e8b2d1026 0x4ec12b8f2f0ff6 0x32144bf81bf12f6 0x1cfc4dc86a708be))) (q (q (w 0x252c4b585f116fe 0x2140128f9b018e 0x20f43938784804b 0x17bc2ee8c5e810b) (w 0x406c70d89ee818f 0x9fc6788c02837f 0x3dc481e873484d7 0x204c40a8a79150a)) (q (w 0x3ed419243138912 0x6a43c08dfb0eb2 0x5746a5805d01fe 0x1f7c4098a7918ca) (w 0x123c40b87a1102a 0xeb481989fd040a 0x1194233845f1372 0x1cec7b888d90626))))))))) (q (q (q (q (q (q (q (q (w 0xddc2478815150a 0x27a450488fd11f6 0x28e435e8983040a 0x2ffa0d4c983128a) (w 0x2994216ca5d102e 0x8140d4899f020e 0x6a64c18025128a 0xc94191826d0611)) (q (w 0x11942338767010e 0x236442190c90fba 0x1f7c5428dc31ee2 0x2b3c40a85d10b92) (w 0x23ec1bb8bd9091e 0x1b0c10289e91412 0x251451c81a9145a 0x25020d4c0251306))) (q (q (w 0x1a344a1892d192e 0x1c7c38d8c8f07fe 0x139c63144839256 0x406a31fc483040a) (w 0x6a23bac6bd2196 0x16c20d4c0250c7e 0x1d3a2d8c5e30902 0x297c76f8973083e)) (q (w 0x394a20fc5e30e86 0x41c20f8a2d01b2 0x1d0c2d8843b133e 0x107e10288d90bc6) (w 0xf941f190c50361 0x16c6102815c87c7 0xafc18086dd06a1 0x217442d875d106a)))) (q (q (q (w 0x17409985ff08ca 0x58c0ae81e1131e 0x282a0f0ce8306ee 0x373c38986290b02) (w 0x3f42cb84c9099a 0x291c2e185c703c2 0x23ec0a889fd1822 0x206410289e91412)) (q (w 0x206c43488170f42 0x15ec2cc8a252036 0x171c1f142bfa062 0x187457086611756) (w 0x2d3c2688a330e2e 0x23ec0988137152a 0xddc10289e91412 0x1eb44098a7f14f2))) (q (q (w 0x27f435c857b102a 0x406c40c87bb13de 0x205c3d085b08603 0x164a180c3012036) (w 0x187418080fd1d0a 0x27bc4fe8bb11466 0x15ec15f8a2d0d72 0x20643dd8815165a)) (q (w 0xafe20f8a252036 0x1094035845d216d 0x2c6419282fb010e 0xa7451686b913de) (w 0x10ec1d683dd04c6 0x319407e81051372 0x4ec7238c471496 0x81450482bf1436))))) (q (q (q (q (w 0x204c1598a7906ee 0x205c3d088150fbe 0x289480d88190f76 0x171c0f0406b883e) (w 0x20641028c11148e 0x1e84723881b10d2 0x27f20f0d01b102e 0x28b450d81e12062)) (q (w 0x267c08390831c8e 0x406c40b87a100d6 0x260c4a2841f144a 0x9447d8a0913d2) (w 0x1034558406b8352 0x2b5457141a98e36 0x311c4dc41e1820e 0x1ac0128482857f))) (q (q (w 0x265c64282468603 0x2b541ba90bc848f 0xddc1028c8f03c2 0x91e123871b0d22) (w 0x91c4bd81e112d5 0xc0427381a9040a 0x2b54861406b80d6 0x173c826895e848f)) (q (w 0x206454287bb0e76 0xddc35e8d9d102a 0x9403589291296 0x1574476874a8603) (w 0xf8e0a88f0486a3 0x10363a185db2159 0x253220fc43b075a 0xddc15f841f03c2)))) (q (q (q (w 0xc044b383e312ba 0x2594494894b040a 0x2a32012c02500d6 0x3c2a035cb49151e) (w 0x176c4ad42bf8d6a 0x3a2418c8dce8603 0xc6c4a28d15089e 0x2a1c6be4319852a)) (q (w 0x3be21f1c45f18ee 0x3a2482e8dcf05d2 0xa544a28319089e 0x1a3c84b8b44883f) (w 0x18a471a83128907 0x2b5424184df0d06 0x120e2cc88d91af2 0xeb4635833503fd))) (q (q (w 0x35f41b2845f1372 0x3044436881d1a82 0x81447e8f0b0d4e 0x1c3c5a243358b9e) (w 0xcd44fe90330d1e 0x107c1028483144a 0x2f4a241c29511fa 0x345418c89b906ca)) (q (w 0x2b5418945818636 0xd742c0820511b2 0x1942241ca390906 0x386c1a84581973a) (w 0x3aac4a245b19a82 0x2b5486c8f0103ea 0x2e0486c45ff91b2 0x9bc1b6838115aa)))))) (q (q (q (q (q (w 0x15741cc8ec70506 0xe744f48a0911f6 0x326486c463f8426 0x41c53246dd8426) (w 0x289456a86dc8f0b 0x15ec241899f0bfe 0x3ce2241c965004a 0x1b1a2ffc4b900ba)) (q (w 0x26e2363c5e5001e 0x1b764a28d151e7a 0x41407f80631c6d 0x204c0ae81610912) (w 0x91c16182c10f3a 0x282447d84d30e12 0x2ada123c13b13d2 0x2d5c5df8b9d1b9e))) (q (q (w 0x7fa3eec6830c52 0xa541d68c6b0d2e 0x211c3358312908f 0x91c51987dd06ba) (w 0x4ec47e831b0dba 0xd745e942479472 0x107c4dc83650dbb 0x28e418d8d150632)) (q (w 0x27f419a82468633 0x81414a8a1b1472 0x2e640ff42478632 0x26e421b83ad18d6) (w 0x32ba19ac45d08be 0x28b418984c30d1e 0x91c19a84892192 0x1c6447e8319040a)))) (q (q (q (w 0x28e414a8a1b0276 0xc662668f54848f 0x107e47e8a550d8d 0x27f4038c0711801) (w 0xd7420f8a250c7e 0xa5c1c28319145a 0x33542768883012a 0x2594012843d001e)) (q (w 0x117c4dc874d1472 0x3ec4701431988ba 0x22ec247879b1382 0x41c5328a5d102e) (w 0x43642338319128a 0x28e44f48a0911f6 0x204c7dd87348c7f 0x29e43948807150a))) (q (q (w 0x1b1c12b89b90ff6 0x84c4a28a250632 0x18fc0fa820503fa 0x27a450488fb004a) (w 0x267c51c839d0276 0x942418a1b048e 0x3c044cf424792ca 0x117c7de894508a2)) (q (w 0x91c673843f1372 0x4243de4247804a 0x92434e80e10b72 0x2a345348b490e6a) (w 0x295c54284170832 0x12244098815100a 0x1cd218cc39f0e52 0x22ec20c84871f72))))) (q (q (q (q (w 0x1fb452e8805102e 0xe7c3948a8d00d6 0x15d412587928907 0x1cd41b689c11d52) (w 0x204c45a8a69090e 0x24404880514ba 0x120c084839f0e52 0x1a767f0873e8c7f)) (q (w 0x436206cc0d914c9 0x86453246c788be 0x30ec53d8c0e8433 0x10f466a8f188f27) (w 0x2f2419947bd801e 0x2541c281cd0846 0xd6c4488fe3052e 0x10f466a87bd0706))) (q (q (w 0x18ba1adc8d7001e 0x108e38d8c8f0d1a 0x1cd23dec31b20bd 0x1ad422f8375116a) (w 0x1a4434683ff1336 0x1ca438d871f191e 0x1f764dc81a906eb 0x1bb2423c4e71341)) (q (w 0x1ccc16286030cb2 0xcfc3b189c10f8e 0x6f438183a70bee 0x1eec61d8a491496) (w 0x29e41598db5150a 0x5743ce879f0f46 0x4ec38c821317d6 0x17de35a8312867f)))) (q (q (q (w 0x1a34496899b040a 0xcfc4cc871b20d2 0x2dc0d489970276 0x264c4c688d7016a) (w 0x27ac23c847b11aa 0x1f7422e8247004a 0xcfe12388470e9e 0x10f4210838321ad)) (q (w 0xa5c459886a8c07 0xe3404986030666 0xd6c23d8b8f029a 0xd6e46b800f087a) (w 0x1c6c34685f71335 0x24b4102874f08ba 0x6a44cb813b06b6 0x940a889eb1342))) (q (q (w 0xcfe19f80fd048e 0x26821adc45f0f25 0x26e40d484e706ea 0x1cea19fc247067e) (w 0x6a412343759182 0x45c595885e8bef 0x1642301c21301fa 0x24d20b5c59302d6)) (q (w 0x86442f465995aa 0x86607e8129022e 0xccc37284210e99 0x165c01e8385039a) (w 0x323c17382e90432 0x1c7c2f2871b217e 0x3c1dc848102a2 0x3aa20e6cc85087a))))))) (q (q (q (q (q (q (w 0x2acc13786ff1d2e 0x1cec46083991bde 0x7c7bd85c313f2 0x335467c801d0b22) (w 0x276c22e846508ce 0x28841ce813b0d6a 0x28144788a1520de 0x3c51388f313c2)) (q (w 0x4a43014219887a 0x15fc78d885e8843 0x1b4402246039dfa 0x180c368c43d012a) (w 0xbb434882e705d2 0x1084109871f0e36 0x3c64281cd0432 0x94123833f0bee))) (q (q (w 0x8662ee8eb8839b 0x3ee21e83b501f5 0x15fc1da84230e25 0x10860a883b9025e) (w 0x280c4ee909f1431 0x11745c78257016e 0xe7400f800b0012 0x1f7653289150847)) (q (w 0x323c07e85f70e9e 0x1082423c33f048e 0x544423812f002e 0x73419f83b9048e) (w 0x1c443868c948843 0x21541028602908f 0x180e77e857f108e 0x2504596861d1861)))) (q (q (q (w 0x1fec25a89471286 0x108c048806d020e 0x2c3a78b8f0fba 0xb9c1708c8f0c06) (w 0x42fc38d868d0e3e 0x108424083b902a2 0x7342fb8247004a 0x2774241406d867e)) (q (w 0x4ec09b8a1d1406 0x24622f8f2f0096 0x4ec50189dd0631 0x73622f90d90096) (w 0x2874170c13b0d8d 0x179430a81f5039a 0x250439487d88633 0xc640838947127a))) (q (q (w 0x1c6c346845f0122 0x17dc12380250636 0xc6619f806d1372 0x35651380d51439) (w 0xeec35582431f5d 0x105c52b8a851026 0x229c31f87fb14f2 0x278450288f1142a)) (q (w 0x84c084810102a6 0x73404881fd041e 0xc6422f80d50e52 0x17dc03689b9073a) (w 0x1b619f80250636 0x2461d690931f2d 0x1d2c04686690dc9 0x5441d685830e36))))) (q (q (q (q (w 0x2adc81d408d886e 0x24483f811903fe 0xeb421b82a31f2e 0x404408a80fa8123) (w 0x10dc18d819d0256 0x3f9407c8da481ab 0x117419a87af07aa 0x4ec18d88b10626)) (q (w 0x24a410288cf0122 0x544240802501aa 0x91c38f806d12ce 0x1174813842481f3) (w 0x3e461188b10626 0x24409d83ad086e 0x3544948205119e 0x5442408025048e))) (q (q (w 0x2344ae806d12ce 0x33fc0368247004a 0x1b4123848102a2 0x2fec57984de811b) (w 0x35612381510b06 0x84c4af8cfb125d 0x207460784891252 0x3544b08c2d1182)) (q (w 0x233c240815108be 0x259c04689b90e52 0x3562bd824700da 0xc6c62a906115b1) (w 0xe943c940f98256 0x26e422f80d512ba 0x24a208ac06d011a 0x1c7c08a840b01f2)))) (q (q (q (w 0x29e44098d8512be 0x5441d2845f1876 0x26e412380250902 0x1b406a895d011a) (w 0x35622f8f00811b 0x27ac73490850e85 0xe941ad40f9887e 0x139c49681a9132e)) (q (w 0x3e607c89b91f7a 0x176c7e481e11bad 0x38a473487431a86 0x3b2a08acfbd087e) (w 0x42fc36590170afa 0x24f20a9d0b514be 0x350c17040d581aa 0x139c0a989b901aa))) (q (q (w 0x5440d48481022a 0x2340128fbd01f2 0xc043a140d5848e 0x33fa08ace6901f3) (w 0x736240815382a2 0x23406a811508a2 0x174a06ac025048e 0x2c3c29741e18a4e)) (q (w 0x119c10787d72176 0x90c51f848f1f96 0x8147ff41fd97b2 0x11941b38486841f) (w 0xc0686b8b6485c3 0xc662bf857d0335 0x2f0c14982a7095d 0xa9c14984b0867f)))))) (q (q (q (q (q (w 0xd9e22f8dac86b7 0x27344b7827512a1 0x5de79b81768843 0x3bf2211c6c317a1) (w 0x4646354483962a 0x3ee08b80fa8a5f 0x209a2fbc373214d 0x180e2d185a10282)) (q (w 0x274231fcc7b13a5 0x207c37046c78e3e 0x1b1a3c9c4bb1042 0x1ad41cc46c787aa) (w 0x1f6663d87428f5f 0x33943eec6e9179d 0x209e61189ce903f 0x270a423c6cd0031))) (q (q (w 0x401c39f4827904e 0x36046a9485b9cde 0x354491485d92de 0x22ce106848e90db) (w 0x10f43b4830d1ec1 0x24be1cf8a9891db 0x121c24481f91c05 0x1b6c83d49738f36)) (q (w 0xe041b6821692ef 0x1c4c1d79066931f 0x3c48549b18af6 0x1094855874c9383) (w 0x4cc1d38f6e93b7 0x2045268143026e 0x29fc3e68f8f07da 0x50e409881714f2)))) (q (q (q (w 0xfb2507c6551cad 0x205453c8a85172e 0x2122509cd0f1026 0x1abc39948499046) (w 0xdac56f46af8e4a 0x360c7c74a4986fe 0x98c63584209497 0x2b3621c8930951f)) (q (w 0x2d6a076c0ed084d 0x33146e94ae1875e 0x16a571c13b2186 0x3e3c67283f1069e) (w 0x7d4638405b857a 0xe946c58fac95fb 0x169c55c81e4961f 0x391a0f2c5f902fe))) (q (q (w 0x8440b04ab9820e 0x1ca4552421180c6 0x2d3613882d29633 0x2d6e4c590531399) (w 0x190c39e8bbb138d 0x2ddc73789c696ef 0x2dde38d867b0fb2 0x1945cbc37f05b1)) (q (w 0x32d438387f09763 0xb475443998732 0x2f5e1688f469793 0x25a25f5c0672111) (w 0x35450f8a3b0352 0xc94295864097ff 0x353c854452b8d8a 0x12b4258858e981f))))) (q (q (q (q (w 0x239400d80110032 0x4bc1118196984f 0x3ef47038b5d1db6 0x1d0c36a8451087e) (w 0x290c020851b14be 0x309a111c5e30afa 0x2ad236ac5e3166e 0x88c36a4ab58e1a)) (q (w 0x1b565b88c268447 0x309a59bcfd512dd 0x30a485f4c478d92 0x28cc64b8a2c98ab) (w 0x303a62dc99f1306 0x16442cb8711097e 0x41e2111c5e30446 0x329c5b54c0f8276))) (q (q (w 0x124c248871f11fa 0x23f454b86368927 0x414c48f463788ea 0x2502490c9091242) (w 0x1fb2631ca17181e 0x414c6688a1904fa 0x2574607892884fb 0x2b6213ecc6304fa)) (q (w 0x28662f281c90632 0x3bda13ec27d1241 0x1ad41d28bdb0b86 0x26744a686150e52) (w 0x9f613e89a11336 0x15ec2c184f90b25 0x2e5424b8a1904fa 0x3664611871b17f6)))) (q (q (q (w 0x26e424986370e3e 0x124e22e847308ee 0x267c5168f2312c9 0x12d427c871b1472) (w 0x160e558857b0b26 0xd74516887312c9 0x18de51c89d1133e 0x21ca490cb5b139d)) (q (w 0xfcc51548738d6a 0x782439c92110e6 0x370c39d85b70186 0x2a143c888130c72) (w 0x1fec53c8a57165a 0x2f4c4dc40c3873a 0x2dc1c08b8f03c3 0x30c1f78141175a))) (q (q (w 0xe646f782830ae6 0x258c458839d0c3a 0x23344ac895312a2 0x21cc4ae88cf12c2) (w 0x28d2061cfed08ba 0x30c517896720a6 0x11e406840c388ba 0x2f4c50989890b86)) (q (w 0x25347cc86b5057a 0x26844cd898b133a 0x18047f680c311ae 0x117431b8583217e) (w 0x117431b8c230926 0x263c24440c38926 0x201440e90291b7a 0x2f4c61688b51182)))))))) (q (q (q (q (q (q (w 0x2e3a068c39d0e52 0x21b406889b9206e 0x28241ae8a2d00da 0x267c47e89e911f6) (w 0x180438d8a3913a2 0x1a24166849308ba 0xdd22c1c2230186 0x18544a290290b86)) (q (w 0x26e423c8aa7083e 0x316c036886d01a2 0x23ec504835d145a 0x27444cf88fd13d2) (w 0xb3422e86011472 0x124c061858318aa 0xa3425740c38446 0x3e443478d09177e))) (q (q (w 0x130c560859686eb 0x30e3a780c317f6 0x107e26284bf0f11 0x124e35a839d1589) (w 0x4fc1bf83411b61 0x32e416b82d90282 0x1fcc53c876d07e2 0x140c02c8a650fda)) (q (w 0x259434a82bd0986 0x282447d89e901fa 0x1384519839d0012 0x2bf424f45838b32) (w 0x236403689d116d6 0xbb417580771246 0xe7447e805900f2 0x21ea036c2cd133e)))) (q (q (q (w 0x140c25a86390fee 0xd74516861d00da 0x267c07e85830d1e 0x1b62cc84e11466) (w 0x32c44c1826314cd 0x1de15e839d183a 0x1da175c56708fd 0x259434a837d212e)) (q (w 0x3e9c45640779466 0x18e44a285270506 0x47c39d81730c3a 0x1a3c436835d145a) (w 0x29ac45d8077059a 0x274453287f314ba 0x27a451c80fd09c6 0x328c519899f1412))) (q (q (w 0x23f4036856b09fa 0x5940758e1080db 0x16ac27d861700ef 0x1b44658a1b1af2) (w 0x267c46c865880db 0x142c2c6861082cb 0x5b40b2892282e7 0x5960b9861701fa)) (q (w 0x88c061806d05d6 0x65c23c874e82db 0x15f42e08edb0366 0x2af20b9c0b11416) (w 0x91c52e82eb902e 0x248c4e8894514ca 0x5cc5538a9714aa 0x5942b3816d0c1e))))) (q (q (q (q (w 0x23f406180fd00da 0x822036c99f0446 0x1e6c7d98adf1c06 0x119c4b941658d56) (w 0x90c7d9816d82ca 0x8e4560861882e7 0x27443a78b6b0ad6 0x297440b88bb02e6)) (q (w 0x27a447e80fd14ca 0x40820b9ca0911f6 0x4152104c5e5190e 0x26e440b88bb03fa) (w 0x21b47978a5d06fa 0x236410489d114ca 0x2514276811f1246 0x23ec504806d02e6))) (q (q (w 0x28e44cf88fd13d2 0x1b606180fd0446 0x250c49886b51f15 0x24a44a3892d1152) (w 0x2b5443941739282 0x22b40188fa683fb 0x187431c8eeb1f66 0x25644a989631162)) (q (w 0x3b0a0fec1fd12c2 0x28bc4b38a3504f2 0x1db453588bb03fa 0x5cc53287f314ba) (w 0x124c4a84173932a 0x274c4c589cf139a 0x9e41cc417382e6 0x2dc40b941fd8d6a)))) (q (q (q (w 0x102c08f816f1c0e 0x308c5fd80fd09c6 0x3ac70b41738e3e 0x52a104c57b0b56) (w 0x9f44dc414b81d6 0x1d3c22e8473092e 0x82438f8c2317f6 0x88c3488173172a)) (q (w 0x826061806d0e36 0x17941188e070da9 0x1c6c34881730412 0x1b611180c300da) (w 0x2f4061cdb30611 0x18ec6af86f10c42 0x32e45db8b48817b 0x12641198cbe82e7))) (q (q (w 0x396432842098942 0x327a111c4cd054e 0x9cc53042478b9e 0x18a45fb426584ca) (w 0x9f60c7830084e7 0xf0a180c1010745 0x9f21d1c2770212 0x9d4211427d876a)) (q (w 0x1cd223fca85165a 0x12c2249c7371ffa 0x13f6386857f0eae 0x37da2c1cf851b25) (w 0x101457745b78d16 0x364c2be8c468c1f 0x213400846378b1e 0x130c5644659899a)))))) (q (q (q (q (q (w 0x10f447681ca8d2b 0x1d5e04a90768dab 0x1e2620c8aab0e69 0x13f23fbce57146d) (w 0xf7a27ec57d0b16 0xbfc127458b825a 0x1262127c621056e 0x57217fc2d306ca)) (q (w 0x3d42439c13703ee 0xdcc41f49218406 0x258e35e8ba69287 0x3cb24cec3b1162d) (w 0x2bfc52e864b1176 0x273e07e81230786 0xfc4084810114e1 0xe740048f5302be))) (q (q (w 0x6d419b4a138ec2 0xcde3b488ed061a 0x72250cc06f1de9 0x100c1044a2b913a) (w 0x28d621a87429467 0x3ad251bc37d1a81 0xe3c65f4a558d7a 0x23b2533c4a10936)) (q (w 0x230c6af4a978366 0x2aae1be88b2954f 0x118c2308da11691 0x172c41a8d889583) (w 0x2b666a686ab0e76 0x12f401780310781 0x1d8c5538ade805f 0x2a9e7338c10897b)))) (q (q (q (w 0x21e645f887917c9 0x2a6413f86b919b1 0x2bfe43b883c95fb 0x2bfa57ecb2d15f9) (w 0x1e6c3558fb314ae 0x18cc68788c1102a 0x126c1c88cbe95ff 0x2c5e20184350412)) (q (w 0x2d6e02b80531529 0x16c25b8ce1b1a81 0x176c4724bad86fa 0x17744724bb78bda) (w 0x1ad43764be58bde 0x4c3a7884497ef 0x311e00a845d0016 0x284a62ac12b10a9))) (q (q (w 0x284e47188eb00ce 0x153a62dc0671795 0x69c0b045398a72 0x31962b086f498c7) (w 0x31c62eb85e711c9 0x12440cd8bf30cbd 0x1d3c2398495092e 0x2abc07e810710aa)) (q (w 0x2ac438f88ef0276 0x29c02b88f7055e 0x19c166851b015a 0x241447e8cbd11ae) (w 0x66e00a800b0026 0x2bcc3fb8ed91981 0x23f402b80530336 0x19fc2648b5e8337))))) (q (q (q (q (w 0x1f2452c849e855f 0xdcc71f82db03ea 0x29c469839504ea 0x1c6403382cd015e) (w 0x11245fa44958276 0x81c07e885517ca 0x4c0b0815f03ea 0x3c32264c0150016)) (q (w 0x146e48280af1846 0x66e0cd88e911fa 0x231c32fcb9511f9 0x283c422419b8336) (w 0x296600a80130016 0x2c009874b1089 0xfca5f2c6e5002a 0x2bc37288451b06))) (q (q (w 0x66c43788d70fee 0x2fd600a80130016 0x1eba642c5ed0e7d 0xabc47b47af84f2) (w 0x2fd464289010f5e 0x390c47e88d7073a 0x331a157c8fd118e 0x2fa43d1845d0f76)) (q (w 0x21142ae821302c2 0x4ec00a800b0026 0x81462a83e88f5f 0x23cc6238be903ea) (w 0x2a54477813b0f5e 0x19c1be805700a6 0x66c43782af11d2 0x33fc00a80130016)))) (q (w 0x66c16682af02a2 0x2fb43a942af91fa 0x1b9409d80fd0426 0x1a144778597003a) (w 0x141c54a85350ace 0x14402984bf0a06 0x4c42280af00ae 0xfa647e80150016)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,974901),(7,102815948365981),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(18,1148512467341869081),(20,6085386449600359341903236829511696),(23,97934355033536117044846642),(25,30528992835895347489480709),(30,125357748953229),(32,14765670533),(45,3992255360280165782133737826986275415435427849),(52,125908175495301),(53,563000534916046868),(54,140202833682612),(56,7416352316138152099973),(59,10805764245),(61,9187509983536232071320),(62,900803498022609028),(63,900812294115631236),(64,170430946590758),(66,980563363679048020811141709890),(70,1148556447806980121),(71,25942680003083386629978382538154258800297690316804),(72,1031427131153162374),(76,544755279439118144216222564484),(79,16711630906),(82,14942214005766452543494),(89,846779546229547167),(90,95668115996806),(94,275402812137458021510975249978480891491998755725615110),(96,4612172460518826811417),(97,2150128554164327262801674899685382),(98,402910274813403923555219794054312712437766),(99,123160134656096),(104,1393943593674124543007307828541145654088630278),(106,140192094945305),(108,238708374114582548),(114,3501383072076922303766703468608220092350824471),(116,130869245464505973024653331),(118,7010609527555859062931),(121,9335119975916029411356),(124,1139522868528611368),(125,67706930290411786862788755),(136,828761848245592211),(138,139100838756392),(147,1139536613564973213),(161,436942167328674431504738200630724279795718),(164,86871620378770),(165,117657945956501),(166,117658348617879),(167,117658348609682),(169,1121501872412491801),(178,63144820480365258807557029473636556806),(179,119860458881048),(181,125908175528084),(182,63144820480365259176496424993889165318),(185,37782732306601600415604777),(187,7896035210001697095816),(196,8560329705973257404581),(202,986391685037916307),(204,65893393987040003075834002),(205,1062962224954400809),(209,136904768495769),(212,16711868585),(222,170428463366166),(223,3726679192189721223193),(230,1121495274536575001),(240,837738257415938096),(242,19608080546981788662523695977780715542),(246,415961757322706005379592093700),(254,68726255165481),(255,815249399961788550),(260,58337607614451869671432326),(261,1585320401322614801),(263,1441292072853413913),(264,10330613570575056158737),(267,1947304454500553425822304321011718),(268,8080520683829603762316),(273,8707894628272793878661),(286,1008911880453062808),(287,4543735175809477337035644383395976),(289,21475369007),(291,1711436584387452957),(295,1022569000003610381874196938787),(299,1396163717401845785),(300,12483649703),(301,124258908168355),(303,126459139874987),(306,17614096554156082120578501895277133830),(309,463926290916220973),(313,1062976521021759652),(318,544750443698896657955800899718),(322,1338767792904755849467804898082820),(340,65893984251321865720864930),(341,1026919682631073957),(343,1062962225424162857),(345,3383639),(351,4612140935320965455897),(354,10847144907794660253730),(357,8560329705973257404578),(367,9187442433390313767048),(368,175926222905389),(373,1891547580375212057),(383,732918840938351054495357911076),(384,169328347652115),(386,125358956970084),(393,4612172442925432832022),(396,116010960273563),(399,6085460710890110692861538700902412),(404,71636086715060426458071173),(405,986391134744920196),(406,463906499304169508),(410,6678500567587339378751),(411,4787126568143371773737453927768198),(415,8523427196882755428498),(424,1657464857115041840),(426,1076457628526428294),(427,1396180759630700585),(429,8449559144797226287238),(430,138555109965933),(435,1396172513696243753),(440,10920675176161690656776),(442,69219342006575281072128134),(449,121508115750964),(450,56826413392396192471875724),(457,105564995944616),(459,58035339221018021035573392),(460,563009333827641380),(464,14647012061241271173124),(465,1387137825039917061),(497,563003284097818653),(499,532369833900643925107808567430),(500,7564070367967414976537),(501,8412661163497687777417),(505,463906499908247593),(518,16980082866),(527,119860257923206),(528,8412580083309285474341),(529,14021128846212858224676),(533,208915598368813),(534,169878908936224),(568,1008898681950707761),(575,1878069770868596777),(577,75264044932165365841166468),(585,1010273924621969205002758537261),(586,32071357787570345828379316115885858841),(593,3286111874179291240596150509764612),(597,250093812170447533423001124868),(598,887298196832829572),(599,109412279795844),(600,950348591616016516),(601,1022406185653944452),(605,1459208065542299652),(606,3969670134370084147048820659297205152179683334),(608,900819443223175321),(611,8560320698774203957381),(612,5679582302775628702512577872314376),(615,1026932878649892996),(618,179226167279687),(619,179227241021511),(620,179227241136199),(622,14362935495),(623,15436677319),(624,15436792007),(626,8523427204579470934178),(627,16711590057),(629,32644723813294625893433412),(630,136350314766485),(638,69218788478149531171602564),(644,8560298167031970267272),(651,14942340130748496445506),(652,923326993851793540),(653,16711753863),(654,986377388634980484),(655,8032096675049588280127517135863814),(661,107605466447052119063502884),(663,842272647731773587),(664,128452353245149422426816524),(668,114912388055181),(671,99517413482653),(679,114912656949392),(680,89070240825423),(681,1116992224732946578),(684,9371774751293301825689),(687,3578997151557035933713),(690,12396644407632368042000),(694,123159329734856),(695,76473708504447704423047321),(696,123159329734800),(700,1787978535861379090),(704,1062975421309206692),(705,8449590678241492107427),(706,17614096554156082120528953502343413764),(709,846777897163456645),(717,120959769149573),(718,124258908037267),(719,6641530511650326749316),(728,9408276366892263145497),(731,1121522214786859156),(733,121510733471942),(745,262472305979671133941301526556),(761,11068816619138860818468),(763,1333121018059104294),(765,1764762774112797123438590556241924),(766,1576312652513886238),(767,30528070485173716035747845),(769,6936876269129219414651989874032656),(771,12987070831177568067609),(772,2398315445104255696916),(775,136904567169193),(777,8707800064226497896588),(786,13208400238161615437859),(787,14905446649199623692322),(791,126459139874978),(793,1950094376940511273),(795,9335083946571134697635),(799,121508920787008),(809,1044961021390069924),(812,1139536613497536645),(813,17047724220),(815,12953264263),(818,869290396399902854),(821,12482781247),(822,1477295581642129416),(823,13577299087540454170665),(824,563017031013466160),(825,1117023015085490220),(829,16980418765),(842,1139536613296283801),(843,1040434329870999715),(846,16980574444),(847,124826092412250233525387314),(850,15495746963707577983021),(853,25502392427),(855,1711436585059000412),(857,123315045777652445849600045),(863,11068393247788337758237),(864,1711436584656314445),(867,864790645331632192),(872,5111630262894033054227367273234565),(874,544751954856225219438200324230),(878,76171477247671636823859248),(880,1648378493627318318),(883,1144051210053787846),(894,1116992224263086229),(900,463918595274227737),(901,302093036513265115335368261654),(920,1333101226581344292),(930,1139531665762648237),(932,1139540462862344365),(938,2028404381750012634529708617285636),(939,8117414164280642871429),(940,14499438098204019703812),(941,35666890738840109945397256),(942,14647012050793696116740),(943,35665599291092025290702856),(944,1261061224058265608),(945,14610172612439680614406),(946,15089733908562725355524),(947,15089787958356128956422),(948,869290396399935622),(949,11400650846886330859556),(950,3481897),(951,3514653),(952,14351918195407746891782),(953,3547417),(954,4612122918173140164633),(955,1139537714687090857),(956,14647039066893768007684),(957,1582216129874555527191914881269764),(958,3219725),(959,126033542186047456325828627),(960,14462598659850004201478),(961,129660319644891343849947155),(962,169328347684889),(963,127242468005662085500534803),(964,37783433354933995416469530),(965,124824616366432827151122451),(966,3800484181233398816803),(967,1022575348745992497062811754541),(968,15385134061506068627506),(969,274854729019052312896213467140),(970,15938536383717355175986),(971,163418362088262686699541282820),(972,3252501),(973,208915598630941),(976,3449113),(978,1955580069388444942356),(979,97019876021209605655961620),(980,63140865341167904531843073712408625158),(982,3416349),(983,334273130268240596315859525640),(984,3547421),(985,3481929),(986,119988322805682997972582406),(987,208915598680155),(988,3481959),(989,3481969),(990,9187293795359009251476),(991,51177326554227825285614408649511403526),(992,3252517),(993,175928370536465),(995,3252519),(998,3449129),(999,2531625),(1001,3547433),(1002,3186987),(1003,3219755),(1004,139101107355712),(1006,10920972451124988944420),(1007,3416365),(1009,3481901),(1010,3547437),(1011,3514697),(1012,1582186420220897410657437207363590),(1013,1117018613012013202),(1015,2398315446753187594260),(1016,4612235516962333802532),(1019,1884262),(1020,35665156524189462820978696),(1022,3449143),(1025,3547447),(1026,3383611),(1027,3416379),(1029,46850487745575044143079474),(1031,193137991266184144307630505990),(1032,900808995714924616),(1038,3547457),(1039,108209781818949938201305124),(1041,3252549),(1043,1121501867177214016),(1044,3252551),(1048,3449161),(1049,3514711),(1050,14499618272979467206722),(1052,27404360062709763976092039114932252269254893764612),(1053,774708206148550700),(1054,14610298737421724516418),(1055,10920688689159931633669),(1056,756693807639068712),(1057,15053020595190753755202),(1058,139648849559684),(1059,1067479020399337619),(1060,2761029),(1061,1026909785281298532),(1062,139102919360660),(1063,4612217496515839189062),(1064,13023932792477858709526),(1066,729668911339962396),(1068,69219120690684591854469254),(1069,139104060178496),(1070,732918538042295384257480433689),(1071,963859390498111574),(1075,3579091732100234346504),(1076,3514721),(1077,810737003167514676),(1078,1148554254622400552),(1079,864780198695960640),(1081,1261024940040331284),(1082,3449189),(1083,119997251088368065889673222),(1084,15790975936429204144164),(1086,35667370448773167937355846),(1088,3449191),(1089,136350314676356),(1091,729666712316706840),(1092,1134996176338190460),(1093,119686534126683053747314694),(1096,8117297056945496178820),(1102,14832345235),(1103,8080516166485946712196),(1105,37783433399989785114329138),(1106,66801232054392092378579076),(1107,170428463489046),(1108,8412471988114417819676),(1109,120959433859220),(1110,119697676230353639839383581),(1111,58337570675921678262050950),(1112,1026913082406707240),(1113,1441205211434975261),(1115,13134568224770857803817),(1116,124826092412248034099478578),(1121,119989614136321549866778630),(1125,16644726870),(1132,16643203095),(1133,56826413320329801267052684),(1135,130306222432404),(1136,63476169541611751168360596),(1138,14631403655),(1142,58337570657900681810362502),(1162,2548021),(1168,10330361344806667599889),(1175,1387164214527172653),(1178,34088417411092),(1181,119860458913820),(1185,1333090231464960005),(1194,8154316667875465863315),(1197,119860459012136),(1201,1657393387718156329),(1209,63144820480365259176496424994962907142),(1211,1612353544966168646),(1212,119860459044908),(1216,982944340424155119391730737158),(1223,1947304460243541378314050268758022),(1226,119860459110452),(1230,99516138307731),(1235,8412706207741171564744),(1236,837758600931737658),(1237,1338740556712291516172859351285764),(1238,828749752879448200),(1239,1765463836863447070),(1240,1017934476494676102),(1243,175926222757905),(1244,1523770),(1248,6899816456628497383448),(1251,119860459208768),(1255,38552257034880538856940101036228911140),(1260,554626153516774707917492453380),(1261,9408875409972389175474),(1263,11585951426612830773289),(1265,10920927381589718278152),(1267,1657385142790258733),(1269,1121499123700572329),(1271,13577258555143807836205),(1273,32644576126734451198951449),(1285,16644784332),(1287,2089063),(1289,6288240264358843053513538315427862),(1292,70126146975193350909665413),(1297,69521499733066477287579673),(1301,6936696433977169445011),(1305,58337607614447471155159174),(1306,139102986444987),(1307,1441205211434917913),(1311,175926223028269),(1312,175926223003693),(1313,125908847050953),(1314,12986944727088997072925),(1315,1585320400316006429),(1316,2150158270771006118236879430336518),(1317,11438129874453697732630),(1318,196819494387759),(1319,12618104419007622332441),(1320,1540298698364862489),(1321,136904768397481),(1322,563000536325267497),(1323,3416373),(1324,1106023),(1325,208915598770235),(1326,3449141),(1327,16980476129),(1328,2150158270771006118228631549427716),(1329,105565935583377),(1330,20669964308),(1331,58337607614451869470163078),(1332,169328750534692),(1333,3481957),(1334,2924853),(1335,1062975421308838021),(1336,193138594917351635189179219972),(1337,25942680003081725013854013281011702741382419578886),(1338,2398292924906760044552),(1339,1026915284316102803),(1340,3383607),(1341,2629943),(1342,3800322045598559969312),(1343,3383655),(1344,124259512311955),(1345,7121298999747328475305),(1346,3416445),(1347,3121473),(1348,37783433305410892592562201),(1349,4612235516959917588512),(1350,169328750534676),(1351,564558693253372435023222276133),(1352,37783433354950488090910740),(1353,1387164214124494889),(1354,14430027926),(1355,58337570657900681810321542),(1356,1387164214124494893),(1357,1387137825644060713),(1358,8707732492637753811089),(1359,1711489362825265260),(1360,846776247694688413),(1361,14832074780),(1362,15237560108916392214578),(1363,3579082721601907982368),(1364,14765203603),(1365,1441205211434917917),(1366,2531609),(1367,30527332484802529967898632),(1368,1761478),(1369,3547445),(1370,124809335488713),(1371,15168397490),(1372,10330613578273516658713),(1373,139104060145821),(1374,1441187617638162457),(1375,10403119255),(1376,517249969057436205706030699464956550709254),(1377,15168061587),(1378,3984960646211776692265),(1379,103366442524819),(1380,139101375537305),(1381,88521357598816),(1382,7084401007450525270044),(1383,4612172457769041264672),(1384,136904701681848),(1385,7121204404911619604625),(1386,2089023),(1387,16980082845),(1388,7707625167949132556615054671757358),(1389,125908175700131),(1390,138554371711148),(1391,2150158270771006118235229424582662),(1392,846776247359135892),(1393,15238159079419756986393),(1394,8560118009301034098824),(1395,202864257908784),(1396,1044961020786016419),(1397,2548009),(1398,1337633963870830614),(1399,136904567095465),(1400,136904567070889),(1401,16711999717),(1402,2531773935528423506101384423571959977234200415936241074182),(1403,101716973527080),(1404,139102986444981),(1405,37782658411531216999448588),(1406,1878170376182603821),(1407,2535494339052261701939571005300742),(1408,101716168220736),(1409,101716168220724),(1410,8412530542063915925548),(1411,1139536614571606189),(1412,1391648022005620768),(1413,1441292072853569568),(1414,7121258459103539544200),(1415,421969742677092897206894392565615032401924),(1416,869298094323474579),(1417,846777897163366547),(1418,136902688047273),(1419,76471679376103796976590982),(1420,124826203092707527279206450),(1421,136904701313193),(1422,4612149944717901447209),(1423,139103590424749),(1424,127007687327907),(1425,14765744276),(1426,17114341563),(1427,1031427681110368419),(1428,846777897163497635),(1429,391842306787057684),(1430,3416421),(1431,869292046204256390),(1432,37783433354926297895436300),(1433,2150175607069896720337866078683142),(1434,1333140813160775721),(1435,9335119974268372779052),(1436,170428463489062),(1437,1441187617906696224),(1438,70125113858429536483459204),(1439,3800484171886946000916),(1440,9187491964736656031880),(1441,169328347742228),(1442,1044961022799585444),(1443,12986944727638283100185),(1444,208915598639163),(1445,13154549907),(1446,10920711208807604494374),(1447,1040449725517078678),(1448,1441187618846277664),(1449,1139510223138218132),(1450,16980222149),(1451,1040457421158719657),(1452,463042169349179571497212215443),(1453,1761415),(1454,16980336794),(1455,1062977070912282820),(1456,13134568225872584024105),(1457,1261042532360593428),(1458,56826413405900393277423750),(1459,846779546229489727),(1460,828748653367836808),(1461,1148524020670529670),(1462,77078208348275562740187270),(1463,16980123805),(1464,1661881593176129561),(1465,136902688022697),(1466,15235514516),(1467,1139547610291896384),(1468,720662262310944904),(1469,136902687924377),(1470,139102986395805),(1471,16980074653),(1472,193138595101796555179694358532),(1473,14765711508),(1474,139102650605716),(1475,139102650605721),(1476,1121499673456353443),(1477,15237708729900702588978),(1478,58337459977440638203617416),(1479,1148522920890466438),(1480,1414197357566189594),(1481,1062977070778040521),(1482,16711688345),(1483,1333088032240312328),(1484,855787295844180131),(1485,725165861937872960),(1486,15369715909),(1487,196266382737444),(1488,1116981778567078037),(1489,4612172462717044957220),(1490,237708063293524588113074257929),(1491,1657384041869320233),(1492,1657384043010195473),(1493,1657384043010334737),(1494,9408276366892263088153),(1495,1603340847884836900),(1496,1333105624627855377),(1497,851283146057941036),(1498,13135225789351465885749),(1499,16980353159),(1500,1062976521021759651),(1501,14765744324),(1502,14698602694),(1503,1044961022799323269),(1504,15168364722),(1505,127008962584740),(1506,37783433354953237272592409),(1507,125908847050957),(1508,3434420939639401343433318109454383192194809862),(1509,1333122117302255624),(1510,170978420703280),(1511,1333122117772058660),(1512,14021128846213328445476),(1513,563009331411771440),(1514,69823915520289693616095378),(1515,10847144907794593128457),(1516,68723839295533),(1517,1396172513494843433),(1518,589382020818824303714407374620712511971334),(1519,1477234008990990344),(1520,1387141124380270633),(1521,1603349094557589540),(1522,15436464263),(1523,1144051206966386752),(1524,19647332181193240051105800),(1525,30528070435645666550423577),(1527,3514649),(1528,119859250946199),(1529,71334187369106840803901597),(1531,1657393389731881040),(1532,10330505466592283009044),(1533,16711983305),(1534,84628386370159656615223316),(1535,47283362398233),(1536,7416329789343385321605),(1537,1603338098971156525),(1538,1337624621243465764),(1539,136904701386921),(1540,14508622630536774728990728),(1541,84628386370166254490329113),(1542,22065294469363942759276564),(1543,391847255998701593),(1544,1585320401322975264),(1545,3578997150460208816153),(1546,29319144656570032031342617),(1547,250085953230210760012963512345),(1548,8449455562006669402260),(1549,136904768495797),(1550,463899901898891305),(1551,1391668914068725796),(1552,71334187369105191335133341),(1553,16711999689),(1554,1445712109395918889),(1555,14765736140),(1556,16711491737),(1557,198092471690864723261254696968),(1558,208915598884965),(1559,4612235516962333802564),(1560,1603350193599430724),(1561,869292046472691846),(1562,13208332683068834390054),(1563,1387164214527172649),(1564,9372067513856114532461),(1565,1396163717401821209),(1566,563009333223882800),(1567,563017030879019056),(1568,1387164214124421140),(1569,23576378033474275484352518),(1570,20669964324),(1572,8523364146487770816665),(1573,4612172462718655569956),(1574,626472923997202627203001819270),(1575,13154803860),(1576,882806694182420628),(1577,17047462045),(1579,882808893205676180),(1580,12101501001654192971784),(1581,10920936402532599889945),(1582,1396180759227973654),(1583,123159933714528),(1584,3984960646211441074212),(1585,84628238598039886771691528),(1586,1657385140911210513),(1587,3210026229191667818504),(1588,10920927384338698674184),(1589,842272647731773588),(1590,292768064196624416),(1591,3210026236889457229849),(1592,139103322218631),(1593,13134644787066249257001),(1594,7121289988698977632404),(1595,1711436584387567645),(1596,15385147560757058314260),(1597,139103053545536),(1598,1761430),(1599,16980476000),(1600,9187325324954447282220),(1601,1121523316177813670),(1602,16980476109),(1604,70125113957525223174881433),(1605,1261055726097432584),(1606,22972247214591635689095172),(1607,16711999657),(1608,982944339723124794798035222532),(1609,66497856896837421186056339),(1611,56631627259949),(1613,1139514622123343916),(1614,1657384043010400304),(1616,62870636635070971071570060),(1618,169334790332466),(1620,169328347815977),(1621,1026913077574344741),(1622,1396220894757929001),(1624,16020112000496532172603412),(1625,7121289985950198530201),(1626,554002134572900388),(1627,8154447273364238590130),(1628,1396172513494868009),(1629,1026915276597567525),(1630,16711688373),(1631,869299743993495686),(1633,202326180470864),(1634,17113669695),(1636,136904566972569),(1637,140203706032315),(1638,8412471985915394564120),(1639,1947304454500553425822304320987142),(1640,169331569106985),(1641,507612242114560930430376452229),(1642,855787295844049043),(1643,463926290513543213),(1645,8449410519962276364451),(1646,1391671665263935524),(1647,71939609518613187676946601),(1648,119997251088368065889599494),(1649,136350314733717),(1650,1612349146651205673),(1651,16980574396),(1652,3984960646211441106985),(1653,13134568225872583958569),(1654,193138594917351632440735694852),(1655,869298635421351964),(1657,12752158772),(1658,12101501001654193168409),(1659,9298280537558256238664),(1660,950362337323491462),(1662,1441187619047579689),(1663,1121501872412491928),(1664,1062976521022054601),(1665,2150098839976533167854894152990724),(1666,262472608100405034160608231430),(1668,1031434828875374745),(1669,846777897163530403),(1670,1441187619047546912),(1671,175926223028265),(1672,1878030185027444777),(1673,2398355981899552628777),(1675,869295893689606294),(1676,2695465),(1677,1603406818917769252),(1678,9335119980317432512564),(1679,90673421170501635002310673),(1680,855786745685557292),(1681,10920657160113913798661),(1682,46524562043843129727308233542983647236),(1683,10920801280799883427865),(1684,139103255109728),(1685,115462211051653),(1686,9187550532427432140966),(1687,13208400238163696074790),(1688,3984857048028190998536),(1689,3800484181233600184361),(1690,1040457421158686884),(1691,6267479993881059077077849547636742),(1692,2089135),(1693,4612172462718655569965),(1694,1914170042116571184),(1695,1121526065091354788),(1696,1441205211434975257),(1697,1008892082800304153),(1698,2089071),(1699,13134568224772871004201),(1700,208915598762029),(1702,1711436585126076507),(1703,16980336788),(1704,2941237),(1706,1391638675888308232),(1707,94905178111042243969392659),(1708,2398315447853504561184),(1709,13135027634266732011556),(1710,815246651317002387),(1711,195720251220004),(1712,136904567234744),(1713,1860053724232704050),(1714,14610312254268725903426),(1715,6936804533563640979589),(1716,1441187618846269481),(1717,193520556695584),(1718,111232096331945067587952681),(1719,801729803912790148),(1720,1139514621720625180),(1721,175926223003689),(1722,24696709168),(1723,153933775577095),(1725,1333091880732508165),(1726,1441205211435089949),(1727,1603340847750127651),(1728,105564659392553),(1730,1441205211435089945),(1731,138553096503420),(1732,1765472083938951214),(1733,1396180759630569497),(1734,1387164214124453908),(1735,1333091880732483592),(1736,10920927381589449711621),(1738,1333091881000968227),(1739,8052849493102017217186781439606790),(1741,124259512541362),(1743,564532698138107373520033136656),(1745,193520556802127),(1746,1026936177184514196),(1747,1657381293090267177),(1748,13134644787066249322541),(1749,1441187617638129681),(1751,7971749565248537874576325514248198),(1755,386269332112014665571836854288),(1756,23576857594766550171230217),(1757,1603340848153272388),(1758,96725650673923516201844767),(1760,7221275663808132390701008557531177),(1761,208915598762085),(1762,8523404677778193956936),(1763,124259512262803),(1764,37782658542144952981594137),(1765,14610172621787475607558),(1766,85837127659277656353087508),(1767,136351590015108),(1768,262469585527588075253608267780),(1770,8265010643660253265948),(1772,13134644785966536302633),(1773,169882935853115),(1774,139103590375597),(1775,4612235516959112183844),(1776,4612235513110821486633),(1777,563017031013466192),(1778,563017030543646756),(1779,463899901697531912),(1780,7121289990348245041297),(1781,2892057),(1782,108210298985309547463589929),(1783,7748299112429587832930),(1784,7121294495048188510236),(1785,124258908332213),(1786,15235317908),(1788,842272647731773593),(1789,1769950940862922756),(1790,56631627194409),(1791,2150185509078721673959301611405318),(1792,1603336998922854436),(1793,63140865323836744350787136037151031302),(1794,10330361346456203501573),(1796,1139536064815972552),(1797,70126220726139199461548168),(1798,563005483121074224),(1799,1657385142522028080),(1801,16711688361),(1802,176480005865580),(1803,140197934325906),(1804,4612235493320216125472),(1805,3023169),(1806,176478864670768),(1808,1441205211435089951),(1809,175928370536479),(1810,14056968488198980911154),(1811,8449437547607220191366),(1815,14765416596),(1816,1139513522411446420),(1817,16711753897),(1820,202864257794080),(1821,20804255751),(1822,10920801290145732263961),(1824,11400416626716331769881),(1825,16711590041),(1826,31132238211056951399620640),(1827,10330613578271906013204),(1828,59485042142223985623039405525993390084),(1829,15238159079420495020073),(1831,176478999117872),(1832,3984960646212581957673),(1833,169331569106989),(1834,13171304057792448725017),(1837,13134581735571753148452),(1838,11363649242107258019859),(1839,17114644673),(1840,1049464070926041191),(1841,17047437516),(1842,11806353092076257017881),(1844,16980222140),(1845,1139541013154988204),(1846,139103523274924),(1847,16980476123),(1848,16980336828),(1850,2398355981899418304534),(1851,6789163018732612681777),(1852,14765711556),(1853,1589814653826416708),(1854,1396180758221234195),(1856,10920711208807604494344),(1857,1585320401457192992),(1858,1603389776487817314),(1859,882806694182420633),(1861,1121523314298626201),(1862,614072969946706283666240372884),(1863,7416437893877994782853),(1864,12101528030949210136584),(1865,14094467165),(1866,176479871082532),(1868,1121526064957063369),(1869,990912328639144093),(1870,10920927384338698674214),(1871,9187347846801680384164),(1872,114861087508179586625798212),(1873,13134644787066249322537),(1874,13135468948546837192740),(1875,4612140911130032021512),(1876,419240837358325359305714266051415610802180),(1878,123616244075262640916799494),(1879,119997251088368065889640454),(1880,14093623317),(1883,4612172460518357205021),(1885,1441205211434917905),(1886,1603350193599184932),(1887,53171270007002193323556708665327484934),(1888,2924855),(1889,1333122118912909348),(1890,136904768299161),(1891,2535568624824347401156394817552390),(1892,6862999532423120732292),(1893,119860459159732),(1895,99517815881786),(1896,436896997308899359),(1897,114859317003563826093137970),(1898,1022603459960692385730284372006),(1899,1589788262325731336),(1900,463918595274252313),(1901,120960977117331),(1902,1117018613817319570),(1903,1139547061073256666),(1904,574464631308560197744541761668),(1905,128106528039079),(1906,84628386370172851560062996),(1908,6789217065776431997081),(1909,1603350193733672996),(1910,114912388489360),(1911,8117513247870625562756),(1912,1042421682784182024677563334681),(1913,1657456061760274480),(1917,13577938670708035428397),(1918,1026936177184374916),(1919,208922041360492),(1920,292768064196550681),(1921,7785354760954011877510),(1923,140203370545351),(1924,1139514620110077996),(1925,4612172460518357049369),(1926,17114644654),(1927,9187509979137447469219),(1928,980563363679120080605477978178),(1929,66498963701488990584733843),(1930,1071984270166532259),(1931,14430027955),(1934,1040457421292904614),(1935,124258908332195),(1936,124258908332179),(1938,8032626513990533241755717719015430),(1939,114859390407722055963754537),(1940,64684320512398094186463377),(1941,4612140932570844381229),(1944,125908175888532),(1945,941344691298836612),(1946,9187293798107452743828),(1949,1400675016026652708),(1951,76774906955189633609343124),(1952,1116996073828982937),(1953,9150413822408183152772),(1954,90673421260580225223573545),(1956,1711436585126076493),(1959,193140711459882176623574925321),(1961,10330613552982870114321),(1963,8449455562006669320340),(1964,37783433323401100503883788),(1966,1031445272960598149),(1969,9408708775686597656746),(1970,154484940767252),(1971,29319144589002841736323097),(1972,3726535069304258691113),(1973,846779546632364180),(1974,1878069770264682516),(1977,136904701288617),(1978,176478394687529),(1979,3726535070953526132777),(1980,2398315446753187569689),(1982,4612140932571649671200),(1983,3210026235240055545881),(1984,53171270007002193323556708665327460358),(1985,11437512777946292723731),(1987,16980353120),(1988,10920927384338228887560),(1990,9187347847901661798576),(1991,1396172513494769686),(1992,8449514102203815764102),(1993,11806353092075116109849),(1994,454899300653506601),(1995,1031427131153162388),(1996,810740296265924657),(1997,16980025501),(1998,8523427196881547198598),(1999,1441205211435065373),(2000,1387137825308483604),(2001,4058644019924580040736),(2002,8449514112650317037702),(2003,1787970838340345860),(2009,208915598516253),(2011,208915598680141),(2014,16979959965),(2015,139102986395821),(2016,139104060137645),(2017,139104060186811),(2018,136904701190297),(2019,1135028062309548118),(2020,16980353052),(2021,118477608307068424572575750),(2022,136354273919004),(2023,125908846977172),(2024,9150332714179885711432),(2025,1523763),(2027,1603346895064113193),(2028,1932057985513848840),(2029,1121524415822626856),(2030,855787295844245674),(2031,563017031013408848),(2032,16980574429),(2035,1116992224464355368),(2036,117660630048832),(2037,126456723071040),(2040,1116992225001382034),(2042,6789163015433339699345),(2044,14429618269),(2045,8264983616569360810080),(2048,1914090322020401200),(2049,1026915284315185189),(2050,842272647731642501),(2052,10920801280799883444249),(2053,1139514622123278364),(2054,195720318328899),(2055,126041880834999145959170098),(2057,1144051210186719272),(2058,10847144907794861588519),(2060,9335119980317432447020),(2061,1441205211434950681),(2062,140200686100665),(2063,130307430383661),(2065,208915598860389),(2068,8782533445845597685855752194072582),(2069,1121498023382646808),(2070,136351589875861),(2071,5030582332148796657468059751227538),(2074,973114566983057902888948908036),(2076,1116996065170882584),(2079,981896880899375238),(2080,842272647731814548),(2081,1612353544697692167),(2082,1441256888481456169),(2083,815240603197677592),(2084,15385134030717125541914),(2085,11843264599019292565545),(2087,729669461498568728),(2088,119997730703713982338015238),(2089,463926291117547561),(2091,887299847174111366),(2092,125908846583941),(2093,1441187617638162449),(2097,990907377615347846),(2098,1013425375752200326),(2099,990907378890457222),(2101,3726535061606871859208),(2102,68916889186249585466777748),(2104,1391679362986172466),(2105,1026930676136566916),(2106,14765711429),(2108,279252315901468694),(2110,1008905833206161504),(2111,102816485245085),(2112,990912328638857367),(2115,69521130536906402029600793),(2116,3726508044407623983112),(2118,851283146057285660),(2119,31132238197543403268579353),(2120,1040456323257770118),(2122,16980082784),(2124,614076294861681139665842929812),(2126,454899300653506605),(2128,1914073826997092360),(2130,9298154421375527026716),(2132,14631403698),(2135,1008908577555357759),(2136,1139538264577581261),(2137,139102986543277),(2140,10994736881380318601255),(2144,864796144299262113),(2145,1860034479557951513),(2147,94905178124557991190765603),(2148,11843372710152917991446),(2151,3300650500174640297126871971063377574643171332),(2152,16040444007),(2153,15385147566807594008612),(2154,1612428861244219433),(2155,8117414155484147122321),(2156,292768064196575254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144284868517c9 0x23f405780a700ae 0x12fc721806c897f 0x211415783e9118e) (w 0x4c0cd886f06fa 0x66e47e80150016 0x23f2157ce1311f9 0x39dc37b43e99636)) (q (w 0x21c444b8eeb04c6 0x1fdc02a805115c6 0x2bbc47b86b507d2 0xfa478644bf91fa) (w 0x66c15788ce87d3 0x2bbc52982b08a13 0xe2c17a80150016 0x14447e840505ee))) (q (q (w 0x35442242b180aa 0xbd600a800b0026 0x8fa17bcec511f9 0x29c028805316d2) (w 0x1a1c78640ad815a 0x211417a88c705ee 0x66c467850910de 0x2bc00a800b0026)) (q (w 0x3c34422419b91fa 0x102405783e8847f 0x2aaa1f4c90511fa 0x21bc2ae837d1c3a) (w 0x47c47488550cbe 0x14473c859705be 0x14f42a086a711fa 0x4c00e819b0a6e)))) (q (q (q (w 0xfa446780150016 0x15464142df918e 0xac202ac8fd00ae 0x1fdc76c88cf0d1a) (w 0x12fa284c8fd00aa 0x134c4678845080a 0x5400580131db2 0x23f225fc55d11fa)) (q (w 0x2b643764535980e 0x1ecc3dd84f51ada 0x1e7c3d18a850eda 0x14d446780670992) (w 0x23dc36984bf11f2 0x1a9c47188eb0a12 0x14f473c88ef0276 0x157416f819b0a82))) (q (q (w 0x2c009801d1202 0x19c3d744c9802a 0x4c43782f506fa 0x284a29ac0150016) (w 0x1f4446b8a7917de 0x12544f183fb0f92 0x4ec47e806706e6 0x234c29a850911ee)) (q (w 0x101458d8be4892b 0x26a41d28495119e 0x14d426486cf146a 0x23f40578e7911de) (w 0x740cd853d0a82 0xb7c00a800b0026 0x1414342823e85bf 0x2c00982df11d2))))) (q (q (q (q (w 0x2bc02b8051002a 0x66c29b853d11fa 0x14dc2a08610815f 0x1fda057c0af0336) (w 0x195426f419b95a2 0xb7e32a8692847f 0x1fda24ac65509c1 0x195431744c98c52)) (q (w 0x138633387f689bf 0x1fda282c6750fed 0x19dc3fb45358cf2 0x18a633e87f68acf) (w 0x1fda317c6810fed 0x1a243fb465f8d0a 0x19d634387f68ccf 0x1fda33bc6830fed))) (q (q (w 0x19a43fb46798cfe 0x18b631687f68cd3 0x1fda33ec6e30fed 0xb1c3fb44db89b6) (w 0xb2616487f6858f 0x1fda33fcaf30fed 0x2f0c3fb4681969e 0x1a165dc87f68d07)) (q (w 0x1fda343cb210fed 0x308c3fb468999be 0x1b8e69f87f68d27 0x1fda372cd010fed) (w 0xb2c3fb47539b8a 0x1ebe58d87f68597 0x1fda272c4e50fed 0x195472f48c796be)))) (q (q (q (w 0x234e78e87f6919f 0x1fda46bcf730fed 0x34b43fb46978d2e 0x23ae5ea87f691d3) (w 0x1fda477cfc50fed 0x31243fb48f39fb6 0x24065ab87f691f3 0x1fda482c6551fd5)) (q (w 0x6243fb46e78dce 0x26a670587f68313 0x1fda509cd350fed 0x1ddc3fb4a539f3a) (w 0x2b4678a87f68eef 0x1fda56cd0910fed 0x19548434af3991e 0x288e32a8a229637))) (q (q (w 0x3132590d0b10fed 0xcfc3fb4b4f8caa 0x276e32a89da867f 0x1fda139c2730fed) (w 0x195412f4b579d16 0x23dc02a87f684bf 0x7d47be888880ab 0x184430b85c318e2)) (q (w 0x138c05780a70a9e 0x4c005886f06fa 0x296402a4655802a 0x146c40846558caa) (w 0x4c42088fd0caa 0x1b228dc00b002a 0x211447e851b197a 0x1b600580150026)))))) (q (q (q (q (q (w 0x41c2cb85e510a9 0x217c09d8aaf01fa 0x133c65e886b1562 0x19c05780571096) (w 0x221c420806d1022 0x14c028851b1682 0x54009800b11fa 0x3b642d7885e8cab)) (q (w 0x1b440886550cfe 0x2d04443884100ae 0x23f402980510a36 0x1b600a80130016) (w 0x30a444342af855e 0xb34157886f05ea 0x54005801300da 0x2de4443406d91fa))) (q (q (w 0x7d4106821310aa 0x1b400e805100a6 0x14e00a800b0026 0x3a0c5588b3310bd) (w 0x238c0238aa70b96 0x4c036801d00ae 0x206c43480150016 0x369c5d88053091e)) (q (w 0x1a6c35a8055057a 0x1f343dd866f0dee 0x14c24788171032 0x742ae884106fa) (w 0x54005801300da 0x1b6456a8fa280ab 0xdf402988450e96 0x1b400e855d1082)))) (q (q (q (w 0xabe00a800b0026 0x2edc4268af9025d 0x221c28484cf11ca 0x23f40578b9516de) (w 0x21bc2718b5b10be 0x54009800b055e 0x1ccc758815e855f 0x1fec4008a8517de)) (q (w 0x26e41d287291876 0x15f43a7845d08e6 0x4ec42586b511ca 0x2e5444380670a12) (w 0x222402a886f108a 0x217c47e80af055e 0x54009884116b6 0x12d460240558016))) (q (q (w 0x187413c85031d86 0x1a4c5fd884b0ae2 0x2bc053805700a2 0x21bc02a88111082) (w 0x2e54056840110d6 0x2c00a88fd00da 0x117c72240ad8026 0x1840a142af874a)) (q (w 0x238c0238e6517d2 0x2b4443813b0e32 0x1a4c15e8b5b10be 0x74420837d00a6) (w 0x15440888fd00da 0x2b5400980150016 0x4c00a800b108a 0x9e479d83f0808f))))) (q (q (q (q (w 0x21bc65e886b073a 0x15c428184b5008e 0x212c34982bd0c3a 0x2b4443807b0276) (w 0x2bc053805700a2 0x217c38c884100da 0x4c02a881116b6 0x11e47e80150016)) (q (w 0x21bc17b82f5110d 0x23f433a82b100a3 0xb3400a800b0026 0x4c0284053808e) (w 0x11c16680150016 0x11a028c0470562 0x3fc251405587d2 0x1741038e4703ca))) (q (q (w 0x2dbc4dc8e9110aa 0x1174239879d105a 0xb0c1608ae31112 0x134c25f874f0abe) (w 0x2d6c42f813b0e12 0x15740298717108a 0x1b400e86911022 0x15444382f510de)) (q (w 0x4c0058047059a 0x2e02888fd002a 0xf343a140139d92 0x14740098891207e) (w 0x4192009c00b0a32 0x282a00ac00b0962 0x5409783c90e3e 0x5600585190a3a)))) (q (q (q (w 0x35ba023c00b207d 0x217a00ac00b002a 0x1e7c0ae85a90276 0x179400e82131eda) (w 0x309c07e812f0b86 0x12b428e84af0b26 0xee40a884b10a32 0x542fa40518016)) (q (w 0x147477785930256 0x21ac3978519095a 0x2c258815100a2 0x217c1be8f7e802b) (w 0x3b3c00985a91f92 0x222438984af1be6 0x35425984b1002a 0x33fa009c00b108a))) (q (q (w 0xb340e640158902 0x282c009884501aa 0x4e00585190a3a 0x2154551811f1121) (w 0x132c30940518016 0x15626a862480a7 0x193a02bc5e31cf1 0x1b42036c4c90cf2)) (q (w 0x10c01c86d31866 0x29e0058129099a 0x32fa056c00b0169 0x2c5b240af8016) (w 0x50e0058354816b 0x2e3a0aec00b16d5 0x2c28c41cd8016 0xbd600588ae8563))))))) (q (q (q (q (q (q (w 0x12c217bc00b1149 0x2c59e43558016 0xfa6005851c879b 0x12b2251c00b0965) (w 0x2c61944ad8016 0xcae005832a8963 0x35ba259c00b113d 0x2c71344bf8016)) (q (w 0x140e0058b6c899f 0x2cba284c00b0ed1 0x2c0ff45198016 0xf9e00583e683ff) (w 0x224228dc00b0cc9 0x2c781451d8016 0x178e0058fa48ae3 0x33e2309c00b14a5))) (q (q (w 0x2c83346258016 0x199600588588cab 0x2b6234dc00b1f21 0x2c83146d38016) (w 0xcd600583348ed3 0x2d3a048c00b0121 0x2c10447f78016 0xdd600583748413)) (q (w 0x107a408c00b20ad 0x2c4d8441f8016 0x216600588ec9083 0x9f21adc00b06b5) (w 0x2c36a427d8016 0x13f600584fc8dab 0xcda42fc00b139d 0x2c51943378016)))) (q (q (q (w 0x22460058a669113 0x2c5a44fc00b152d 0xeb474f400b8016 0xc3c0078198914b) (w 0xe446504199802e 0x82411084b0915f 0x18c62c48e39122 0x23b601f812e91cb)) (q (w 0x2acc5ee88771115 0x594828883c91ef 0x2304355879b1f66 0x2bfc233846511ee) (w 0x23f66948fbe91ef 0x2fec85790531441 0x23dc513869311fa 0x272c47889e1140a))) (q (q (w 0x2664204895f172a 0x1b2c63f49b18802 0x1052519ce61139f 0x1e040c087d7060e) (w 0xadc44581f90eba 0x2ce41ab8d5f16a2 0x29e44028a6b102e 0x1fcc52e805f00ca)) (q (w 0x30dc13c90890fda 0xdf4519867f1442 0x257c47889e1140a 0xc6c1ce871b1852) (w 0x2447e90af013e 0x26c44fc8b951396 0x17e38f8fbd127e 0xaf45ed8aeb0e61))))) (q (q (q (q (w 0x76c0d0821691fb 0xd5c453832516a2 0x20143f188170832 0x29740328cb514f2) (w 0x422435c87ed0fe6 0x19fc4fc8a21186e 0x27c85788fd0d26 0xe7400488f1140a)) (q (w 0x30a0d0c27106de 0x357c24282b903aa 0x229c6ca8f451a3e 0x1f8c53588171672) (w 0x1fcc52e8a790eda 0x288454c86b90fda 0x23c450288fd0cfe 0x30e138836f073a))) (q (q (w 0x1eec7a280bd0649 0x1ae43f987e314d6 0x2f6138836f1532 0xaf43988d110f95) (w 0x1b6405e8a210cf2 0x117423384650e9a 0x1c6c4788a050186 0x2dfc49f8271073a)) (q (w 0x17c4be81a10826 0x2e5461489cb12be 0x288202fca2902a2 0x27e43498bfb1806) (w 0x1fcc3b68a6b1c7a 0x2f608382711f42 0x92061c43f2129 0x17c48e89cb017a)))) (q (q (q (w 0x30c4be8b7f127e 0x2f65148b251452 0x42543a784910e3d 0x76e34989f88343) (w 0x66a47ed0d10d25 0x2fac51090d10816 0x1d3c1b088fd13f2 0xb341b783b90e96)) (q (w 0x25f40d089cb004a 0x17c48e80bd013e 0x23a012ca29144e 0xb6c6c882bb0172) (w 0x11c439881b1090a 0x170c22589cb1a86 0x1d043b7876d102e 0x1fd43f98a5d0e7e))) (q (q (w 0x9e41de86a70d6e 0x1a44510895f158a 0x2814349871b17f6 0x41c18d839f11e2) (w 0x3ef449f805f123a 0x2faa047c0bd013e 0x6864fc82cd08e2 0x2882398c44b2129)) (q (w 0x272c06a81a1139e 0x27c012808f0e62 0x28a402f891d017a 0x10143d74025944e) (w 0x9c460f8ca880bf 0x2f68578cb8811f 0x2d320d0c3b31ff5 0x10d444447af86e6)))))) (q (q (q (q (q (w 0x23f605784269113 0x1232012c0251449 0x1092246c36d08ca 0x1c4a4d8c71304be) (w 0x204c52049cf8992 0x28ce1d28bdb14f2 0x289a520cf87144d 0x294e012899915f2)) (q (w 0x111c52cc31b1cd9 0x29065208a5294cf 0x1d0c73485db18bd 0x289c012899908a2) (w 0x2a5e16680d494a7 0x76a56cd095144d 0x257c8578a7d182e 0x3e6c6a18a29152e))) (q (q (w 0x2664721891d144e 0x27c52089cb004a 0x25f456c843b144a 0x289c012899914a6) (w 0x390c4cc4ad99442 0x1d7a57cca25004a 0x2afc1d6843b16ce 0xaf454a89b90262)) (q (w 0x8fc38b8a2314fa 0x27e44be80670cfe 0x2fec6a18a5308e2 0x247454b895f1f36) (w 0x272c5148ad915f2 0x944cc8a251482 0x2ba483e4025944e 0x1a2c261859307aa)))) (q (q (q (w 0x2ac23afc57b1ac2 0x1d7e3af8a27847e 0x1d7c24a807b1445 0x272c0a88a9712be) (w 0x464309407b997a 0x1ec33f475f867e 0x2a5c514407b9452 0x278c23f87ca9483)) (q (w 0x18b455b819894a7 0x43246c88584952b 0x1e6c6e190231f66 0x205440b8a850f9a) (w 0x24fc6a183350912 0x2814122853f051e 0xdf401288f113c2 0x350c2e18ace866b))) (q (q (w 0x742bf80fb0caa 0xcd483e8c6b0542 0xdf45e989b902a2 0x3ee01286b51396) (w 0x314292852315f5 0x123c67e8abd0dee 0x11fc40a87cb1132 0xdf407d897d04ea)) (q (w 0x1c7c1fd89cb0d6a 0x9447888d712be 0x25f219ac07b1442 0x3e9a07dcdfd01f6) (w 0x1f3431c88ad1b22 0x205c2e88b2d150a 0x1ad455e8acf102a 0x3ec4af448986fa))))) (q (q (q (q (w 0xcd465e89cb152e 0x1ee514807b1442 0x3ee571879d02c1 0x1ee03d8e431239) (w 0x1c441d788110b25 0x2c4c09283d907be 0x1dac1e043358802 0xc9c0c586d48b0b)) (q (w 0x289217ac2f50962 0x2a6451083278c1e 0x1fec52b8a9b12be 0x272a55bc39d12fa) (w 0x204c4be8ab7147e 0x332448e4ab794f2 0x272a56cca251482 0x257c56c8ae38c1e))) (q (q (w 0x289454c8a9b1442 0x95c693875295b3 0x1c74203891d06e6 0x2f6c33c84c90a6a) (w 0xad4193895f04e2 0x2b643f9876d144a 0x2472193c39d1672 0x27e41b98b951a4e)) (q (w 0x1db4512871b0cbe 0x944af8c7304fe 0xe7456c87f314d6 0x25f455b83271442) (w 0x2be602f89ca8ea7 0x9fc3a98baf144a 0x272c1938a210d86 0x2b643f98a6b004a)))) (q (q (q (w 0x28fc4be839d156e 0x25f456c8a5d102e 0x100c6444327873a 0x288464b88ee8ea7) (w 0x288255bc97d1992 0x25f435e827117a2 0x30740cd4ad9804a 0x2cea57fc9cb080e)) (q (w 0x2bfc23388f7199e 0xc84192834715b2 0x1f8c53588171176 0x32a41b987f314ba) (w 0x23c455b895f04e2 0x1af41938a0513c2 0x28940a8802512fa 0xd1e5208ae2864f))) (q (q (w 0x2ade48e827112be 0xdcc6938bfb13f1 0x1fcc3b6834712be 0x24741ce8ab70776) (w 0xdcc69381da868f 0x257c06a8af883b7 0x29ac5d78a2903b6 0x9fc54c87f30eda)) (q (w 0x247451283471442 0x944be86bd064e 0x366c5ce41db873a 0x15ec0898592864f) (w 0xa3414f8495079a 0x130c03c869b1a12 0xf3613f8398868f 0xeb426044958d86)))))))) (q (q (q (q (q (q (q (w 0x82621782088d37 0x2c624bec2331fe9 0x136c2d44a99874a 0x12ec4248564956f) (w 0x1ec51245658a46 0x76e0ed88499332 0xebc14583f707b5 0xeec08188c28517)) (q (w 0x1ad40684ad9877a 0x2a2c0e9898e81a3 0x74e3948bd30f12 0x23c40688aef1441) (w 0x24742048a0513c2 0x1ec4cc80251482 0x1ee85789b3144a 0x24740ed82951bf1))) (q (q (w 0x2852068c07b1482 0x41d450a498f9562 0x29fc5358c351862 0x40c1de87ed0fe6) (w 0x1cec53087030b86 0x1aac3cd8fb30e6a 0x1ad450289e111e2 0x5b250ac61d004a)) (q (w 0x40c1de8a5d102e 0x3ecc50a8a610586 0x278447886ab0f36 0x5b61ce8025140a) (w 0x29344db84670f7d 0x29fc40e8ab32052 0x9bc0b688b51182 0x1ad430e83990506)))) (q (q (q (w 0x2c5434689f91442 0x23c420488ef0e42 0x24740128a0513c2 0x24fc06889991482) (w 0x2d40e440d1944a 0x63c44e80b5a1ae 0x10f400781a1003a 0xe34056416d83b6)) (q (w 0x25436888db070a 0x10f40b6829700de 0x247403d80d1023e 0x76c012872f1482) (w 0x7142e1880a80f7 0x3461cf8729039e 0x344049815d1451 0x9422e81db0892))) (q (q (w 0x6860c78a2a81a3 0x7600e80c70ead 0x31e1c584431505 0x1ec4e58e131449) (w 0x26cc5928a2880f7 0xe161fc8d66852f 0x3c21e8cd50039 0x123c4d9845d03ea)) (q (w 0x11c40ed8d731a1e 0x257c01288f7127e 0x28144f088f100f6 0xe3635386e2803b) (w 0x257c4d980bd17a6 0x11205ec02500f6 0x254266806d166a 0x288451280bd02da))))) (q (q (q (q (w 0x311466880fd04c6 0x29e452b87cd14ca 0x744098815102e 0x278447888f7127e) (w 0x257c0ed8025140a 0x76424807b08e2 0x1eec5d886570de9 0x230445e8aa50fa6)) (q (w 0x127205ec37f116a 0x272c6ea893f01a2 0x3460ed831b003a 0x11ac5118ff902e5) (w 0x5b603d895f004a 0x12c40688b9b123a 0x744e581db03a2 0x29a413185b7127e))) (q (q (w 0x1ca41cf8de11442 0x2a3407e807b12be 0x2f47694173804a 0x2f2451185610af6) (w 0x5cc38f8407123a 0x272c50289e111e2 0x27e41338009003a 0x288453482630b6e)) (q (w 0x257c394839f1bc2 0x9454680fd00f6 0xb6480787ca817b 0x15cc4ec837f057a) (w 0x2f4071879700ce 0x99c01689e111e2 0x29a413185b713f2 0x1ca41cf8de11442)))) (q (q (q (w 0x2a3407e807b12be 0x38c3cb816d004a 0xb44f088f1017a 0x29a413185b704ce) (w 0x1ca41cf8de11442 0x2a3407e807b12be 0x29e41ab40bd804a 0x26b20b6c07b12be)) (q (w 0xb6448e8059080e 0x12c40b687c92012 0xdac15d850901a2 0x16dc4fc80bd067a) (w 0x2400e89cb03b6 0x1ca41cf8de11442 0x29a41318a8d01fa 0x24fc03d895f004a))) (q (q (w 0x2e5451240bd944a 0x272c05e8107123a 0x24fa05eca8d003a 0x68c48e810702d6) (w 0x19e40368b9d0afa 0x2a3407e801d1396 0xe7c6f08a21017a 0x9453482630e52)) (q (w 0x1b6512807b12be 0xad427784d10a69 0x19c69382d70dd6 0x231c0d184b5123a) (w 0x1324371867904c6 0x2f603d895f0d4e 0x1ec4af89cb18b6 0x1bac2b090ce81a3)))))) (q (q (q (q (q (w 0x134c6e88e910b4a 0x34413b8267131e 0x28144f088f100ce 0x257c01286bb0012) (w 0x27e405e823f00f6 0x2f63538e991396 0x289405e8b951239 0x1aac39b87350b86)) (q (w 0xacc3f3876d1176 0x1fb43fa87f314ba 0xe7c6f08a2100da 0x272c03d895f0e52) (w 0x272c14b8025003a 0x22ac212401d803a 0x142419b80a7061a 0x9617a8757043a))) (q (q (w 0x2f8a036c12d2009 0x74424407b965a 0x29e21888e2803b 0x1da205ec1fd1479) (w 0x28c2068c00f0c4a 0x19d433c896903fa 0x15242a6865c82d7 0x5ce5078a1082db)) (q (w 0x29fc2d0870502d9 0x19c279882d0566 0x5b62a585490a8e 0x76e35a861d10f9) (w 0x15242a3868d140e 0x386c6ba42978a9a 0x35d215dc37d146e 0x11c61be833d9c72)))) (q (q (q (w 0x16866688d5119c9 0x10144e280d51421 0x1c742048919059a 0x1fca312c1730cea) (w 0x297c1dd86a72002 0x25641be854d0a8e 0x2dfc4dc46578c4a 0x22cc61b89390cbb)) (q (w 0x19bc450881d1566 0x281c13c8657003a 0x1a4c4fa837d0cfe 0x18944ac81730a9a) (w 0x195e20389c5073a 0x1bae31281fd12b1 0x2834375867f140d 0x195e38f81730cae))) (q (q (w 0x214a375c1730d25 0x2409d85a72142 0x19c2a585490a8e 0x18944ac86eb13ea) (w 0x283237ac6571232 0x24e425a8b851d7a 0x310407e81070b26 0x20dc4178ab3165a)) (q (w 0x9e42bd86571232 0x1bd4501867f140e 0x202e312895902e6 0x170c07e86b50b09) (w 0x15c73c8593141a 0x33d4277801d096a 0x19fc50382791016 0x5cc2a485470af6))))) (q (q (q (q (w 0x1bac4fa8067073a 0x195c48c862512b2 0x282402bc6f51406 0x13be2bd8ab682e7) (w 0x136c47c8bbd083d 0x6400885508b0b 0x1b2437245518036 0x15462ed85508c4b)) (q (w 0x72118c2310039 0x8bc00e45eb8bd6 0x8ae115801c845f 0x722f2c5e50039) (w 0x17a400e45e78bce 0x17862f0801c8bd3 0x722b5c56b0039 0x175400e4237846e))) (q (q (w 0x175e2eb801c8bab 0x722ecc5d90039 0x87c00e4225844a 0x8e611c801c843f) (w 0x7211ac2350039 0x184400e46198c32 0x185630a801c8c23 0x8f200ec6170039)) (q (w 0x18042b6423d8c02 0x17d630085f48adb 0x22ba120c6010481 0x100c4be46018466) (w 0xa5e14b86748c2f 0x3782127c26d049d 0x1ca43c446578e52 0x1bd635a88788dcb)))) (q (q (q (w 0x7923c4c7f711ad 0x1c6430141e583f6 0x16e38b805a83f7 0x1d0a301c65f1835) (w 0x25622a8ce690aa2 0x8145088a9708e2 0x143428984531b6e 0x145404e80a30142)) (q (w 0x264c2a88447138a 0x390c504447182e6 0x24642a8c1731326 0xd84868447188e2) (w 0x18542f289388fef 0x1842405c1f5040a 0x76a416c61501ae 0x28342a685490a8e))) (q (q (w 0x13245c941db88e2 0x49479948498c5e 0x141c280829d054e 0x1d7c26186830c26) (w 0xdf4405833c8a03 0x256472189c51232 0x5cc4c988d7197a 0x141e65e89c4867b)) (q (w 0x282419e871703b5 0xdf428341db940e 0x198c53f88971aea 0x19fc38b8959057a) (w 0x264c2a6854915e2 0x18bc280417382e6 0x76c0b98a08867b 0x76e2bd89a682e7))))))) (q (q (q (q (q (q (w 0x8ec05683111ec5 0x4ac1e981e7032e 0x170400b83af024a 0x185432a8591105a) (w 0xc9a11dc57d0baa 0x197c39043118992 0x4ec4288d6a864f 0x15241fd89c50426)) (q (w 0x282402b89930a96 0x1bac504450182e6 0x15342a38fde8cc7 0x1bae37c8471141a) (w 0xfec4ac82bb1389 0x264c0b9872111ae 0x1c5c33c8a0900ae 0x1bac6cf8e431232))) (q (q (w 0x143405180a1013a 0x15c4c985150a26 0x84c283409d9412 0x264c0b9854b10ce) (w 0x198c4fa8a0900ae 0x28633189f500ce 0x246405084e712b1 0x28650480571326)) (q (w 0x170c25a8e7b1b45 0x2840928b830b26 0x264c0b985490a8e 0x15ec33189f500ae) (w 0x226c5fb40579412 0x13cc33c8831140e 0xa5c4ac806702da 0x28342a685490a8e)))) (q (q (q (w 0x280c04e8a0908e2 0x246433189f500ae 0x2464280871d0aa2 0x27402b8a030aa2) (w 0xa7408840579412 0x28614e8b04813b 0x2752051c5bf0e25 0x1e44401887f1bda)) (q (w 0xe9430e89050f2a 0x5ce00d82a882db 0xdcc1388e411f41 0x4be0ce812e852f) (w 0x2e02154c05714e5 0x15c62142bb80ae 0x13ce02b88ac88e3 0x1d8a280c0571a49))) (q (q (w 0x15c41e450780ae 0x144e02b8cec8a1b 0x1dc228ac0571a6d 0x15c052454780ae) (w 0x152602b8780814b 0x210a2a5c0570ecd 0x15c41a454d80ae 0x145e02b85168aa3)) (q (w 0x174a2dfc0571071 0x15c56f45d380ae 0x1bae02b8dca8cc7 0x17ea38ec0571c91) (w 0x15c40745fb80ae 0x1d8e02b8dd08ebf 0x1ea2072c05701c9 0x15c75f476780ae))))) (q (q (q (q (w 0x1dee02b877a8ee3 0x29c23c0c0571d51 0x15c76347a980ae 0x203e02b8e029017) (w 0x3c4241ac0571bfd 0x15c792483980ae 0x1fa602b87e8907b 0x222a10bc057042d)) (q (w 0x15c57a484380ae 0x214e02b8eac90a3 0x36e2255c0570955 0x15c7c0486780ae) (w 0x1efe02b87be90f3 0x3f2a43ec0571749 0x15c7a7488b80ae 0x22be02b9028915b))) (q (q (w 0x1aca463c05714c1 0x15c86746b380ae 0x99602b826491b7 0x592471c05712e5) (w 0x15c587416580ae 0x16e02b805a91e3 0x359247bc0571491 0x15c56048f980ae)) (q (w 0x12f602b84bc9233 0x1222249c0570925 0x15c0e9448980ae 0x15e02b808483a7) (w 0x15dc2fc875d0a0d 0x3a442d285a700ba 0x134c2ae87e71066 0x2167c3861080bb)))) (q (q (q (w 0x169e5c18aa902ed 0x2b82369c6d31081 0x208c2864841824a 0x213400c48238976) (w 0x49c00c491d8986 0x349c68c8cf49273 0xa5e0838296927f 0x25660c080ff0355)) (q (w 0x257e2be85d51485 0x36940bd83eb18a1 0x5d21f5c12507f2 0x20424b9c12507f2) (w 0x64c05a497d84a6 0x126411c80ae816b 0x1062448c4311122 0x2e423185bf030e))) (q (q (w 0x14ac01382fd10ce 0x31a41908325116e 0x20143b687e314d6 0x30dc1cf87ed0fe6) (w 0x2a42013c279196a 0x29b46d440b98e52 0x245768f88830f 0x8e405645bf873a)) (q (w 0x1ad4727498f844a 0x16ea4c9c37d1a1e 0x43443a544db89b6 0x12c40ae84988b77) (w 0x343a0aec2250472 0x26661d2845f184a 0x231a231c4631c41 0x14624d3c181030a)))))) (q (q (q (q (q (w 0xeb424c849b0166 0x386c24549b387ee 0x2c2a4e2c9ef0917 0x1acc7a449cb841a) (w 0x278622f8a3293b3 0x1f340de8d7b0e39 0x204c40b8a7914fe 0x399405b8707074e)) (q (w 0xaf422e81cd1c8a 0x159437b471d8426 0x27d63dd8a6b0c82 0x141c1b48465090d) (w 0x2724fcce231d76 0x30a451d409d87fa 0x28167cd8a3c9407 0x2522503c4e71475))) (q (q (w 0x162c4224a098bca 0x117c1d28c6e8b17 0x5e00b8654941b 0x2e5a508c1031069) (w 0x110c4524a1580c2 0x9e413a89a3130e 0x2462e4a2184c6 0x1f445f78b629447)) (q (w 0x3f422e8a2105fe 0x10bc1d683fb07b2 0x119c4ea846b137a 0x4dc51189a3037a) (w 0x2896563884485ff 0xfc17f8a311e1e 0x10bc1d683d907ae 0x26f451189a307f6)))) (q (q (q (w 0x6f4233846b13aa 0x15fc42242ff826e 0x113c29f87570ed2 0x2524200855888d7) (w 0x1566109820d124e 0x8144a485e508d5 0x7d42ac8e43124e 0x156613d8d2288d7)) (q (w 0x28c2514c65b1479 0x1c6c345865f19ae 0x26f44d18987073e 0x28a421a84470896) (w 0x1b3c0124a29947a 0x64c23788451cc6 0x216419b8509031e 0xbd400784311e7e))) (q (q (w 0x36c056402598a6 0xd419d830d0a6e 0x62c422803f19a6 0x3c04b81cb031e) (w 0x25419588fc806b 0x398c0c986d50126 0xbd4012889f006a 0x3342012c43118a6)) (q (w 0x1d843d440358ed6 0xbd628d817a8327 0x5640fb87a905ad 0x5660d781ad020a) (w 0x1520d6c0fd18d5 0x4dc28382bb1052 0x2fc3af40558276 0x2fbc439815f01b2))))) (q (q (q (q (w 0xd2c0838a650fea 0xdf471c40bf87ca 0x14dc2be8e6281b3 0x18c40428e090e7e) (w 0x21651e8f8709c6 0x6be032837b18d1 0x19320fbc07902f5 0x3bc07643378992)) (q (w 0xcee096865881db 0x26921bdc3890a35 0x10bc56643899be2 0x270482743898712) (w 0x168a237c90f120e 0x141a284c577027e 0x3e1c55446d58f6a 0x2b2c69c80ac90b3))) (q (q (w 0x2b2439c615105a 0x89c5ac41eb83d6 0x33540e6847908f6 0x1d3a087c43d021e) (w 0x34c1cb489f8fee 0x1b340298c2117e6 0x25402282190022 0x72029c43d099a)) (q (w 0x4302069c2350ad6 0x1d2c3a781cd06c2 0x115a10cc82d0c2a 0x15fc1aa43978636) (w 0x8d456580ac88af 0xac42fa8c26846b 0x6043bf46cd87d2 0x1cb42ba870a91fb)))) (q (q (q (w 0x12dc36284ea8aeb 0x27061cf8b3e8e17 0x28ae5188bb51345 0x187435a8729185d) (w 0x1054381841a9467 0x1c1c37f8418882b 0x6140bf86628837 0x26be2a889ae9483)) (q (w 0x29262f085d50021 0x18a252fc6690e95 0x35c44a34a6189ba 0x29c62eb861894db) (w 0x1852539ca8518ed 0x28c2e04a838b86 0x1042cf85908147 0x3f9c8168c748b3f))) (q (q (w 0x25941fb8ac71652 0x39c09d85789523 0x15e62f2861481cf 0x2acc560ccd112fd) (w 0x25fc3538b6110f6 0x1a4c71e8974959b 0x2b2256fc96f1216 0x29ac56f88b7096a)) (q (w 0x113461b87f30eda 0x1a9c805892b12da 0x2b3465d897f1306 0x360464e861495c7) (w 0x12d438f859702de 0x2b7c3498975116e 0x260c65d897f0d4e 0x1fcc53588b695bf))))))))) (q (q (q (q (q (q (q (q (w 0x145473c897a95db 0x25fc468863b0e0a 0x2bb425a87f314d6 0x25b45ca890b020e) (w 0x29ac3dd8adf086a 0x2b8c56087f30eda 0x1cf43538cbb159a 0x261a28ac97f1306)) (q (w 0x384c4b74ac1952e 0x260c4858ac1159b 0x198a56fc5151296 0xe0453f836d12ee) (w 0x2b8e39d8c3d116a 0x3822576cc291305 0x1c6c4c14aef9f0e 0x27e44c08ce095eb))) (q (q (w 0x29e440e8ab31446 0x260633788971142 0x27e633f8ad507e5 0x390c4b581fd12fe) (w 0x260c576894b130e 0x2e544b74af99216 0x2be6485898315f2 0x20ea57fcb951305)) (q (w 0x416432186450c6e 0x216463f90950a2a 0x2bd4576894b1f0e 0x19162ed8bba8c6f) (w 0x391241dc64312f2 0x17c4495820d15aa 0x19ec33f883b0e7e 0x2c161ce8983130e)))) (q (q (q (w 0x1cfc73785ed12f1 0x2c2c28a8e6a9617 0x390c4b58637160a 0x261457f896f1b02) (w 0x260c576894b15f2 0x382231bc90b15ea 0x25aa485c5db0afa 0x3b644bd4aed83fa)) (q (w 0x25d411f8ab115f3 0x252c4bf8bfb0cfe 0x260c4b786371582 0x25ec6c08f7e95ff) (w 0xf4c6b8896d1706 0x31fc28a896b1936 0x2b044a58f87212a 0x260c4b786370e3e))) (q (q (w 0x34f228acaff0c62 0x2af4189881908ba 0x39544ba4b05840a 0x318425a86931d7a) (w 0x179409582630b2e 0x26e4582892b20fe 0x260c4c38bd30276 0x18dc560894b1b02)) (q (w 0x261457f86b512de 0x2bb44c24b0b8a2a 0x179409590d695db 0x1d3c495908d039a) (w 0x16ac0988abf160a 0x25ec5e9857b1372 0x360435a8aed1616 0x18dc0a88ac11296))))) (q (q (q (q (w 0x14544c2896f130e 0x3b6433f451595fe 0x76c299861895ff 0x76e11885e51cf2) (w 0x1dac2e1859f0b55 0x76c49581071882 0x1ad44b581510af6 0x10cc18c41db92fe)) (q (w 0x33405481cf038e 0x18642c885971dda 0x41c49582310bca 0x25ec09d8aaf01fa) (w 0x25ac4bf900303b6 0x76e4a5806709c6 0x25ec2718a270cf1 0xfec57a81db15fe))) (q (q (w 0x18dc28a84051296 0x392c43841db9306 0x25fc30e8ea3130e 0x76c4ba868b0cbe) (w 0xe74202894b15ea 0x260c28a83fb12d6 0xc6638f898283b7 0x2b7c63f41db83b6)) (q (w 0x261431b8151212a 0xfec4b5863103b6 0x20ea219c9830a2a 0x10cc4bf8c7f0d92) (w 0x76c4c2871b0e3e 0x177c80c41db9306 0x10ce22687410e86 0x285480483410da9)))) (q (q (q (w 0x29e43b68cb91796 0x1e743d181370266 0xaf40338c0b0ff2 0x2344345867912ea) (w 0x240ed898312e2 0x14561ce8637020e 0x99c13b8a150575 0x2f2c3fc90090682)) (q (w 0xe7400482bd1972 0x624327434180ce 0x2f7c27a84d1096a 0x1ecc1a084c90aba) (w 0x1e743d18a790eda 0x25c44ba80671816 0x145431b810703b6 0x10cc4958bfb1296))) (q (q (w 0x233c4c343419306 0xd044b583fb0336 0x66e4c1860f1306 0x2d821a0ce131305) (w 0x1a4c6728bcf0dd2 0x1db45358c0b12ea 0x1fd43f98a7f17de 0x252c8018c410fda)) (q (w 0x260c0ed81070682 0xd0631b819b12fe 0xd061a08b6f1255 0x25ac223819b1cd9) (w 0x176c4bc419b8682 0xaba1a0c7431cd2 0x84c4c186931b02 0x25bc560894b03b6)))))) (q (q (q (q (q (w 0x2ecc4b686370336 0x16c21a0c72f0682 0xd044ba84339b02 0x2b044a5898703b6) (w 0xd060cd896f0c6e 0xd44450881d146d 0x17c456f873e8a2b 0x76a299c92b15ae)) (q (w 0x2b044a589870866 0x10ce31b819b12de 0x36048018f790a65 0x25ac219897517f6) (w 0x25bc560894b0682 0x18dc0a889830336 0xeb438e89da8337 0x372424489b9211a))) (q (q (w 0x1a4c4bf8aed0c3a 0x26144b8897517f6 0x261c0ed82130336 0x2b044a5837d1306) (w 0x261c4a58bad0c6e 0xd060ed86371582 0x288a219c67f1305 0x16b40988533857a)) (q (w 0x8fc31b8af90af6 0x19fa219c43309c6 0x1344558897b09a6 0x10cc3ff87b317be) (w 0x260c31b806703b6 0x4042898aae83b7 0x7f44bf44338f52 0x76c4b5819b130a)))) (q (q (q (w 0x25bc4c18cbd12d6 0xd0456641db8682 0x76e4c181db1296 0xaf47518ec11445) (w 0x26145fd869312fe 0x252c0ed89750336 0xc641fd896b080a 0x167e1a0896f1306)) (q (w 0x2acc2cf83a300a9 0x21ec1b5837f14fe 0x3a8c35a8c6110e2 0x1a4c4bf9003057a) (w 0x252c4b5800917f6 0x25d418c840507f6 0x23441a0896f03b6 0x261431b898312e2))) (q (q (w 0x4043d4419b8336 0x24fc5a182d706fe 0x2acc1d187d300ce 0x1c8a0edccf5106e) (w 0x1a2c2db85e307a2 0x15fc4be84248633 0x1d0a1a0c5910b2e 0x1aac28643d187a6)) (q (w 0x167e7d9879b10ee 0x3e0a050c0a104e5 0x1c9c28643a98752 0x4c4569450d8e4a) (w 0x36ec30e86e08b5b 0x42042d545e38c72 0x18de3158f1e8c1f 0x141a36ac2310c29))))) (q (q (q (q (w 0x2c8c20f46e98f8e 0x90c23387be883f 0x2acc40e88af136e 0x1dae09285968e3b) (w 0x20241dc46707dd 0x29e452682c308ca 0x2ccc0fd408194fe 0x1a7e350869e83f7)) (q (w 0x1a86262812d0b25 0xfe4092807505e9 0xbd6702850080eb 0x1d4a280c5cf168d) (w 0xdec00547538592 0xdee13f86408017 0x165449c801b06a9 0x19662f88659109a))) (q (q (w 0x64455083af0a39 0x196404c8b9d0c92 0x17c4093812b0676 0x337449740999576) (w 0x12d44e6827f0d72 0x49e4e88ac916ee 0x273219dc2b51445 0x11344e8464996ee)) (q (w 0x25443b6885c8cb3 0x335c4978af30fe6 0xe7c32c8b77139a 0x114c4c58441134a) (w 0x19660cd8ad7089a 0x244242ec6b906f5 0x26944c58659024e 0x2b5c2208453089a)))) (q (q (q (w 0x33430c41278336 0x19665b789d0819b 0x262c095841f0b2d 0x17c40938b6f1386) (w 0xe7c66b8692883f 0x273456b8441134a 0x66c5b789c316ee 0x49e32c841f024e)) (q (w 0x2ce21bcc3791751 0x8542a4441f8dd6 0x16d430542158402 0x10ec84a45b58c1a) (w 0x19660838d8c8c17 0x66a468cfc90e85 0x154525492b8896 0x293450a85590db2))) (q (q (w 0x1fec43f87cb19ca 0x15630e82bd0e2e 0x1cec49cca871a1d 0x25ae1068ace9297) (w 0x268a4b6c4790849 0x173c4b5496f8e96 0x90c040881292d7 0x1ae47e0819a8103)) (q (w 0x227c4b749718d4e 0x11744c9489f9346 0x25be3a5874f0db2 0x227e4c8889f0d25) (w 0x170c11a85550c31 0x11e439d8c9d0dee 0x20644dc8a850f76 0x3e646878bd3102a))))))) (q (q (q (q (q (q (w 0x54444f902b129a 0x1ad438f89a308ba 0x29e45428f2692eb 0x266a4bcc813102a) (w 0x2e544c5497592ea 0x175c4ca497592ea 0x25ee64d8e690e86 0x153c4ca85d70c21)) (q (w 0x25f42f390b292fb 0x227c271897b14c6 0x35147d1497b8336 0x25f6784892d041a) (w 0x1d043538ae71939 0x227c4bd855d12fa 0x121a4bdc98b08ba 0x25347cc897b2096))) (q (q (w 0x1c7c203902b1316 0x11744ba89a11346 0x33cc0a8899b113e 0x25ee541873892eb) (w 0xf9450a85590575 0x10c6218819a92fb 0x23c42b980fd0f15 0x269c15d858f0b2e)) (q (w 0x1904181802b096a 0x347c19083251fae 0x1f7c59689df0a56 0x1f2c53c8805049e) (w 0x9d449689e30f92 0x66c09386b906e6 0xe947c3898d11aa 0x384c4a6402b80ce)))) (q (q (q (w 0x28d44c487310056 0x26844ba890d1f0e 0x3032015c4810c62 0x66c07e81f504ea) (w 0x14dc36785970c32 0x3e1c63f899516aa 0x243454b894d1216 0xac4c589a312ea)) (q (w 0xae31889a109c6 0x3e6406cc0d906a1 0x236a127c94d0426 0x1d7409c850706d2) (w 0x25bc4a64139826a 0x262c54b899b0056 0x262c54b824f113e 0x158409c402b913e))) (q (q (w 0x58c6c78e91005a 0x205c3d087cd1062 0x19c07d8a75091e 0x15e449640fb89a6) (w 0x235407d81f5040a 0x2ac44cb85b1131a 0x1c6c0158679047e 0x262c54b8f99129a)) (q (w 0x3272015c89f09c6 0xb0c02e40fb8d6a 0x1c54384813b0582 0x17626987e711ca) (w 0x11cc1f783a51311 0x93e3a7813988ba 0x242c4ca901d1cd1 0x3b6433f84e31342))))) (q (q (q (q (w 0x227c38f8405129a 0x11fc44c42c38056 0x1ad47858cef12c6 0x7d483643518aba) (w 0xda60af816101fa 0x1bb436c81390e99 0x1e743d18a790f76 0xe0c1b445798aba)) (q (w 0x266c35a84e30af2 0x81c76b850086d3 0xd441b4892d0707 0xd464cd80670aba) (w 0x4ec3ce8a79049d 0x1ca4824424f8e32 0x4e44c487fb074a 0x67c3a7845d08e6))) (q (q (w 0x24b4127815f02c2 0x4e603387190276 0xd4409c85e50da9 0x253476c867f0586) (w 0x1c7c202813b0e32 0x3c1a015c89f0056 0x2ac444f871b09c6 0x25d2015c02b132e)) (q (w 0xac4868a0f0cfe 0x184209cc9a30057 0x3e1c73c8ab109ee 0xb0e09c899e849f) (w 0x18521a8c6230d49 0x17ac49d43699f0e 0x179c85244f79b0e 0xfa42fa44f789ee)))) (q (q (q (w 0xf8c50e45798562 0x16c61098a0d127a 0x24422f5c37d154d 0x1ad46f746119c86) (w 0x2492311c9d3139a 0xf8c48346a58b62 0x27c31186a50b62 0x136c0a681f1196e)) (q (w 0x1c4c4ce861b09be 0x3bf429d85f50b7a 0x136e2bc857f0b26 0x8fc76c8ab11391) (w 0x137e72189111386 0x7fc18782f70331 0xeb421b8c6b00da 0x16c606a89088af3))) (q (q (w 0x188e4fd845f1829 0x117c4cc838d1295 0x1a9415784ee871b 0x30444ff837d02a2) (w 0x251c55e881b10d2 0xce2157c2130b86 0xbdc2fa85410a86 0x1b429786cd061e)) (q (w 0x84c2f542f7886e 0x117c49c8736861f 0x434c44c43398e52 0x3184349891701f6) (w 0x27a2a1c37d0d6a 0x66c1518579071a 0x245c2e1855d14aa 0x66a1c6c92517f6)))))) (q (q (q (q (q (w 0x98c13a89b90af2 0xe3448f85430672 0x2b8a19cc9250b86 0x13ac768884f096e) (w 0x245c30e855d09a6 0x246c58a891f0d6a 0x6a41ff8af10e2e 0x170c19c890911ae)) (q (w 0xce648988c5124a 0x64a14cc2990335 0x1c5c76a41939ea6 0x13ae21b89b0871b) (w 0x11746fe89b90336 0x3e3c09c839b074a 0x287409d8a2307e2 0xaf453c87170c62))) (q (q (w 0x11443a5865a8af3 0xfec22184988bd7 0x17d61b2837d1392 0x13542718e610e35) (w 0x9ec13487651056 0x2c7401585f518c2 0x39f431882cd07c2 0x1984253904314f2)) (q (w 0xaf453f861d0e2e 0x4ec6fe819b0d6a 0xe9427589b887c3 0x32e45ed802b0736) (w 0x66c53c863107c2 0x9ec63044eb9bfa 0x272405b837d0576 0xe9c4dc8473039a)))) (q (q (q (w 0x13ac22e8bdb074a 0x129c5268a790276 0x1c5c15e8a7f0cc2 0x29e452586b50c3a) (w 0x73653f8ce50db2 0x2fbc07e888b02b5 0x1f446358dfb13aa 0xb64131827b1442)) (q (w 0xe944dc847118c2 0x288c1f88f8f0272 0x287c17f813b00b6 0x29348218a79039a) (w 0xaf453f8661094e 0x66c35a861d0e2e 0x17ac015405b9bfa 0x37f40cd8ded073a))) (q (q (w 0x1b6450f861d14f2 0x115a0e6ca7f19ca 0x10dc036857d0332 0xe941ce89b90056) (w 0x11741f042ff8e22 0x37f40cd82ff07da 0x287c0e68a1d00b6 0xaf438b813b14f2)) (q (w 0xdac36f86ee80b7 0x285435a8d7f0576 0x27220e6c2bd0ab2 0xd5c4dc88a5091a) (w 0x55c131880308a2 0xb641698885132e 0x1c5c1b58a4d1d3a 0x17dc0cd88130c3a))))) (q (q (q (q (w 0x225c0e68a1d057a 0x277402d87c910e2 0x11747c641578276 0x112c6208d33132e) (w 0xd944e4815509aa 0x2f3c76182d718b6 0xaec6fd882904d2 0x28740ab85490a0e)) (q (w 0x17dc2ac819b039a 0x1fb44388897142a 0x12c15e805b0f92 0x16e09d89dd026e) (w 0x55e55c81071ec9 0x22ec18f8d491231 0xf0c3f98a5d0fc6 0xc00080230042))) (q (q (w 0x41c448c40018092 0x245348729073e 0x143c3bd831e8007 0x1e2a487d7000e) (w 0x124c39389d90ee1 0x352400180070043 0x1f5c00088531166 0x123c10080490a92)) (q (w 0x1fcc6224003890e 0x22ec001402384e2 0xe841dd800394ba 0x1f8c3eb8001000e) (w 0x9c401185490a0e 0x80475d84871166 0x6024836f091e 0x43f1800314d1)))) (q (q (q (w 0x9c41b782e10046 0x18b425140019d76 0x1e6a480208007 0x12ba010cddb14d1) (w 0x8e00d80110032 0x15fc2be8541008d 0x11e7988fcf0e22 0x319a134c2910335)) (q (w 0x339c51c42918426 0xbfe1538dce85c3 0x3daa18fc6bd1bbd 0xeda1c4c9b90712) (w 0x175c18243a181de 0x8dc2bd83ea874f 0x1bdc1a186ec876f 0x2ce41a284148687))) (q (q (w 0xf862348a79100a 0xfae2e789791af9 0x66a20ac8bb02c9 0x18bc263444b960e) (w 0xa8c0cd448d854e 0x1a9c35e86510547 0x175c2f381668927 0x128e39589a682cf)) (q (w 0x1ebc3e58a571951 0xd840f544a7857a 0x1d3c3a58615105a 0x141a0b3c92702ce) (w 0x1f0c231883d06da 0x131e35c8ba683d7 0x66a26ac37313cd 0x11440cd44eb963e)))))))) (q (q (q (q (q (q (q (w 0x143e2ab870a88a3 0x1506450881d1395 0x167a2acc3af1ead 0xd6c2c9459f950a) (w 0x17ae1fc812518a2 0x29ba2c1c5830335 0x1fe03f80391bea 0x5ea2fac5e501a1)) (q (w 0x2752075c17901d6 0x4ec49e466188be 0x31f44e446d5920e 0x1c2e4d3841c8dbf) (w 0x4ac29f8d5d0a39 0x1334256451d8eae 0xfe45888b270bd6 0x17d62fa819a8bd7))) (q (q (w 0x164a053c0a70335 0xccc0cd4715895a 0xd1e34783468667 0x1a3e1a6834f1671) (w 0x66a005c00b1111 0x8841f3430d861a 0x66a058c4030162 0x794283422193d6)) (q (w 0x215c2d241e58dd6 0x60407f857701d2 0x14e430c40e98756 0xe4405740cd819a) (w 0x10bc1fe82091366 0x8260308370815f 0x66a1b8c4430335 0x10f40cd43ab889e)))) (q (q (q (w 0x110e224819a887b 0x66a1c7c38f0335 0xa940cd4295852a 0xa86150819a854b) (w 0x66a147c28f0335 0x10dc0cd42898512 0x10fe21f819a886f 0x116a224c6cb0335)) (q (w 0xc6c22c444f8636 0xc5e18d831688b3 0x66a155c31b0555 0x25c0cd445b8d9e) (w 0xc5618d8314812f 0xab21cac31b0729 0xe2c0cd42ad8636 0x115622a819a8717))) (q (q (w 0x66a04ac0950335 0xcc40cd432f865e 0x14e618d86d68663 0x66a04dc31b0135) (w 0xc2c0cd4387870e 0x24e049819a8617 0x66a2d2cb0d0335 0x2e340cd46cb96a6)) (q (w 0x1b5e3a4819a8d9f 0x66a398cc6b0335 0x12c40cd474991c2 0xca6194819a8963) (w 0x66a3b8c31b1b01 0x37e40cd477b953a 0x140e281819a9007 0xe4a0cac31b0329))))) (q (q (q (q (w 0x2e640cd43938636 0x14fe29f819a907b 0x66a427cc190335 0x3c0cd48579f2e) (w 0x22167de819a801f 0x66a329c6530335 0x3ba40cd456f8ade 0x1dde3bb819a9113)) (q (w 0x66a445cff10335 0x37740cd4897a05e 0x1996332819a913f 0x66a3dec7bd0335) (w 0x1b440cd40918122 0x229684c819a8da3 0x66a210c31b0841 0x14bc0cd48d595c2))) (q (q (w 0x211e423819a8a5f 0x2b7246dc31b14ed 0x1d5c0cd48e18636 0x23967df819a8eaf) (w 0x66a34bc6970335 0x342c0cd490d9352 0x13f627e819a9233 0x5ca480c9010335)) (q (w 0x31c0cd41738636 0x6660cc819a818f 0x66a496ca950335 0xe140cd406d80da) (w 0x24e66b3819a870b 0x66a061c0c30335 0x21040cd496f9d1a 0x14e029819a9083)))) (q (q (q (w 0x66a068c0d10335 0x29bc0cd49759e26 0x6b60d6819a92f3 0x66a448c8910335) (w 0x43c0cd47458e8a 0x11ae235819a821f 0x66a012c0250335 0x5740cd497fa082)) (q (w 0x260e18d8a2a82bb 0x49a04cc31b0131 0xbdc0cd41278636 0x1fe03f819a85ef) (w 0x4420cdc51d0335 0x4ac2c8431b91b6 0x20441ee451d8bca 0x14fc388857f0b2e))) (q (q (w 0xeac28e85e50256 0x261614788108a3b 0x25d24c3c4570b25 0x17844e340b5816a) (w 0x213c11f8f1692eb 0x114484a49898cfe 0x18742448a3d131b 0x138c5fd86931462)) (q (w 0xffc4b489f108d6 0x100428e8949124e 0x1584289448997ce 0x6b416c86f702b6) (w 0x9ec3d087cd0f76 0x205c40c89b904c6 0x1ad455e8bd314ea 0x6b603389f106fa)))))) (q (q (q (q (q (w 0x8fc76c8ab1143d 0xb6649389691402 0x19fc51881ad0109 0x25242448a0105b2) (w 0x11ac4b489270a3a 0x1c7c1ff840117ce 0xdc40ae8502835b 0x3c5a0aec1ad07f6)) (q (w 0x3c470b448994be 0x262411f85a90b5e 0x6b438f840117f6 0x7360e683f081e3) (w 0x5b2281cb2d00a9 0x15f40cc89b90e52 0x1784854416d8ae6 0x21bc0b6858f0baa))) (q (q (w 0x315c1e4812d0232 0x3bac31c8263096a 0x1ad438f83ff12a2 0x43520b6c61d02ba) (w 0x6b40b6887114fe 0x57438f83ff12a2 0x270c57f89c882db 0x5b44e68bfb01e2)) (q (w 0x1c7c1ff89510c22 0x23c44dc416d82ba 0x41407f8159151e 0x69c0cf81a501fa) (w 0x1f4c0b0892102be 0x26fc30887730f62 0x2a7a2d7c3ff12a2 0xf744dc8e2f0e52)))) (q (q (q (w 0x273435a8263151e 0x262615084568def 0x3af425a8c570b26 0x21ec4e688d50dee) (w 0x23f423849919182 0x168c28f81e30eba 0x1c141b5837f07de 0xb6c25c84b70e0e)) (q (w 0x1c6475e863b1abe 0x3a4a0f1c6b51afe 0x1ca43c887390ae6 0x1584478436b874a) (w 0x1b6420e86f10302 0xb3c130862905f6 0xe9439483f1056a 0x78c13d892d1372))) (q (q (w 0x21bc3cf87a30eda 0x4b408c815f0006 0x264407e83d50792 0xacc2d7887b1142) (w 0x23744df8a79100a 0x2544033851d1262 0x19fc4e686b507fe 0x184438f813b0e32)) (q (w 0x166426e815d1386 0x5620f1c16d0d26 0x69407e80ff0dee 0x24840af81a7033e) (w 0x1eac3e488b502c2 0x26fc09d81e30f3a 0x19c33f851d1262 0x25440b686931386))))) (q (q (q (q (w 0x574308871f07fe 0x1384244871282b3 0x27240cfcab10af6 0x5744e9816d02b2) (w 0x620acc1ad0e36 0xd641a981190e92 0x16ac0f8847d0292 0x5b62bd8d9b0ea2)) (q (w 0x81422f86b51515 0x1ca448d893d142e 0x1384244816c834b 0x26e40d28ab10cd2) (w 0x147438f840102ba 0x6b433f81590e36 0x7fc22b8efc82db 0x5b41d6806d125a))) (q (q (w 0x16ea0b6c6930cfe 0x6b41d689db08f2 0x1dc2c941e382da 0x13ec27c801d0b56) (w 0x1c6c0d28ab10af6 0x1c6c20083ff1cc2 0x3c44cc895c803b 0x5b40f189b9003a)) (q (w 0x56428e871f07fe 0x3c64cc85b0803b 0xa8414784571b49 0x1004078416d87aa) (w 0x5640d6871f07fe 0x30ec616891e83c7 0x204c40a8a79150a 0xe9422f81f19a1e)))) (q (q (q (w 0x1ca40f1867f059f 0xffc20081590b62 0x7600e81ad0e3e 0x24b40b681ff0e61) (w 0x2441d6871f0d26 0x12fc2f0801883c7 0x1b40cc84570caa 0x8ec00e89b9075a)) (q (w 0x1f2200ec1ad0e3e 0x98c5588ec30af2 0x164c1ee8efd09f2 0x2440ff8457145e) (w 0xeb403681e30332 0xffc0ac85b10e36 0x7449281ad0476 0x34320f1c71f0802))) (q (q (w 0x117c1b38a791026 0x3dfc0cf8a1c86a7 0x78c4dc835306fa 0x8141ff85b10e36) (w 0x24940d6851d128e 0x56438f8401003a 0xdf4706401da12a 0x4c409d86de82b3)) (q (w 0x168c6c589ae833f 0x15cc4e48fe91b76 0x165c2c88b83096a 0x1ce42e185c90ba2) (w 0x29e41598b2d150a 0x26fc0af879d0f3e 0x2e0a0f1c6b50e52 0x25d42c8435392ea))))))) (w 0x230453c85ae86b3 0x471916a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,792319407653467446512659537929),(1,124804368728166),(3,67798335892999504806327216739344293894),(4,974901),(5,1139516821147558041),(7,102815277228076),(8,14631403653),(9,729663412841750553),(10,1121495274537287745),(11,120960373399699),(12,14631403667),(13,14631403683),(14,1121499673455755308),(16,563000534916046884),(17,14631403719),(18,1144020420774830124),(19,17946626629894065510107665866214940700),(20,6085386449600359341903236829511696),(21,140204444123188),(23,97934355033536117044846642),(25,30528992835895347489480709),(26,37782916814591226429120548),(30,125357748953229),(32,14765670533),(35,130307497468052),(40,5977434210898090623004),(41,4645147224734799024778822619799596),(42,8438113775672696861977305472507910),(43,119697676230352541602906178),(45,75263527941400503521583127),(46,1062183687125771556168535318534),(47,136902151053414),(52,125908175495301),(53,563000534916046868),(54,102816484991020),(56,7416352316138152099973),(58,7416460411876802764945),(59,10805764245),(61,1878068671827189796),(62,900803498022609028),(63,584376916925326742867382706220),(64,6912745519),(66,1143982481851809865),(70,1148556447806980121),(71,463906499304202281),(72,125906632220716),(73,86321394720812),(74,86321126219820),(75,112710479093804),(76,9335083928977941962797),(77,918820095353978925),(78,1031423831812808851),(79,16711630906),(80,71335072781293328414834732),(81,1017934476763349170),(82,1823983139865886726),(83,869297544768987180),(86,11678236816),(87,869297544567791769),(88,7932969239342593810580),(89,846779546229547167),(90,544750443698973219149466198060),(92,4612172457768638652436),(94,1144052850595635241),(95,158475367750248630369571250182),(96,4612172460518826811417),(97,139100771057708),(98,402910274813403923555219794054312712437766),(99,869299193835233324),(102,990901879922860128),(104,120958829699116),(105,110511187435616),(106,140192094945305),(108,77072599997581419688042528),(114,427414925790639929054189556803002207272983),(115,1787978535659577367),(116,292180145990736261702691766291),(117,828750302635253896),(118,855787295843983507),(120,9408596165899066023995),(121,9335119975916029411356),(124,1139522868528611368),(125,13577366643735498661936),(135,9408681737044121247788),(136,828761848245592211),(138,139100838756392),(147,139098757529645),(151,6641512495602214141981),(156,16711581748),(161,131403519107230),(164,86871620378770),(165,117657945956501),(166,117658348617879),(167,117658348609682),(169,1121501872412491801),(171,3579060192606708539417),(172,563005483121074217),(174,1121502422234824748),(178,7708107968794144530410048858595334),(179,139098422247448),(181,9372067513853161553973),(182,8412616119254003261484),(185,8043699249428670226477),(187,7896035210001697095816),(195,11400650844137551470637),(196,8560307172579944472678),(201,46524947409624087877944256064777158660),(202,986391685037711405),(204,8043627195683594068012),(205,66497856869818022646489132),(207,105557411438615),(208,6936818032816577216659),(209,136904768495769),(210,564565341201551554880836476987),(212,16711868585),(214,1144051206697254956),(215,89464237222583958740738065),(222,170428463366166),(223,3726679192189721223193),(230,33618507613255424523005066531505542319996599058457),(233,20771378172080639769551527132409298950),(237,1967574491958584748830081520222233),(240,837738257415938096),(241,2141073006991393212370911137529911980335464456),(242,539026877283313507914537162855011343007750),(245,14611262511589399945222),(246,415961757322706005379592093700),(248,4624765761187956872623595337433129),(251,7416419872882147139732),(253,3813571725621935590526700506198746183715913734),(254,68726255165481),(255,99517749018773),(260,10920675176161690722321),(261,1585320401322614801),(263,1441292072853413913),(264,10330613570575056158737),(266,14462684238689358585862),(267,237698391407338813264566026246),(268,140202498064480),(271,88521357631584),(272,1121499123700539436),(273,8707894628272793878661),(274,106113677910112),(277,88521223381088),(279,88521223315552),(280,106113677893728),(282,95668317397088),(283,106113677860960),(284,106113677795424),(285,1148538313919340640),(286,864779649611399265),(287,13423403111),(288,7084274890716094791777),(289,21475369007),(291,1711436584387452957),(295,139102650966112),(299,1396163717401845785),(300,12483649703),(301,124258908168355),(303,125359560679527),(306,2150158270166174178968100162125830),(308,125905155678252),(309,463926290916220973),(313,1062975417483559014),(318,66497856896837970941870227),(322,1338767792904755849467804898082820),(324,92919806844972),(325,869294245227552916),(327,99516876611628),(328,3579060199204583579656),(330,99517145063468),(331,2693463350283608498201),(332,125905424130092),(336,99516876365868),(337,125906229436460),(338,125905155432492),(340,3166831053069703132748883200831401373210902534),(341,1026919682362613805),(342,8412471993069535789101),(343,5111714436770267279301932461924377),(344,112710814679172),(345,3383639),(349,19948973277232295430979588),(351,4612140935320965455897),(353,1474612),(354,10847144907794660253730),(355,92919941062758),(356,96218610196582),(357,8560307172579944448102),(359,564546601707514266677684953129),(364,1144024267790418023),(367,1117020815994978407),(368,16644538492),(373,1891547580375212057),(378,5679238111011813100623778199838740),(379,623988579851262892081410744364),(383,1117018613817434277),(384,169328347652115),(386,125358956970084),(389,96218744381484),(390,102816082649132),(391,3579082721601907925017),(392,1031442525389733990),(393,4612172442925432832022),(394,102266259726381),(395,102266058326061),(396,1121522214786998420),(397,68915560935096889872900141),(399,4612235486722341052452),(403,136902688047206),(404,71636086706040582014279724),(405,120409074065540),(406,463906499304169508),(407,130304812916780),(408,130304812621868),(409,6936768498718703976492),(410,136901815607449),(411,1062977070777532518),(412,623997043586378784896853745688),(413,170435509919766),(414,125907571744870),(415,8449514118697630974054),(416,66497930688332160468033684),(417,202317387923503),(419,1031434826929086567),(424,1891570674280390701),(425,8043748795620298326080),(426,116009349562500),(427,1396180759630700585),(428,8043726277622161473600),(429,1031440325292630162),(430,138555109965933),(435,1396172513696243753),(436,16979853408),(437,1032556847948557230763466833979),(440,106115557138476),(442,8449626709787021615250),(444,1657384043010170897),(445,13134568224770857803821),(449,37782510891611376148725768),(450,7121289988697903636524),(451,106114751782956),(452,6789217052025824952348),(453,106114751733804),(454,124829523920974710569320486),(455,106114751537196),(457,105564995911725),(458,797232802831663149),(459,7084401006900703100973),(460,563009333827641380),(464,837768498751226005),(465,1387137825039917061),(467,9335079443521799487584),(468,1396180758221201427),(469,103915996815404),(475,68916704718811598559584352),(486,563009333827641389),(488,1139531664420413589),(496,1860019085254189082),(497,563003284097818653),(499,64986551989824697889136788),(500,120407396073604),(501,37782732329121248021127197),(505,463906499908247593),(518,16980082866),(522,8519404352940211347367938910035974),(525,1414184712981143578),(527,119695093388915505841176582),(528,8412580081103282741285),(529,14021128846212858224676),(533,208915598368813),(534,169878908936224),(536,106115557187628),(537,16782842217052440998541063226107428868),(539,103916399665196),(542,103916399468588),(543,139100906020908),(545,106115556941868),(548,139104127590444),(549,1139536614571606060),(551,9298010295745849294893),(552,139100905971756),(554,139100905775148),(555,14161297540),(556,9298023808194401501229),(557,139104127393836),(561,1441205211435065375),(565,9372067485261832224801),(567,5608481266640972120088),(568,518631704033743838351890885397525072887816),(575,1878069770868596777),(577,75264044932165365841166468),(580,1148546012513984614),(581,1661864000788758560),(582,8449626709787826757734),(585,8449626707039047622765),(586,68726255165485),(593,2494924568084579732527707745992708),(595,56628405968937),(597,30529029805961730265759748),(598,108312768168068),(599,109412279795844),(600,106114751643692),(601,986391133604241540),(605,1459208065542299652),(606,484578873824468207698594153199282591760390),(607,97867407704196),(608,900819443223175321),(611,1657380193578623017),(612,15369789542),(615,1031425481885646996),(618,1657385142790234153),(619,179227241021511),(620,179227241136199),(621,188591534416799174445111364469933215176770368964690017),(622,14362935495),(623,75263011833430791116292137),(626,8449577170191053504614),(627,16711590057),(629,139103590424620),(630,136350314766485),(631,14430052454),(633,14611532742963090702365),(635,995415372738592796),(638,8449559135450303594540),(640,12987070831176628543513),(641,7241451609057248306964417646632966),(642,1071984269831225446),(643,1783450743219552262),(644,1540295950055694355),(646,1783494180170465346),(647,30528992943999333685575725),(649,19948788832309556472315908),(650,77072599997581419688042521),(651,1824016129241743426),(652,106114751733918),(653,106114550341785),(661,107605466447052119063502884),(663,842272647127654444),(664,128452353245149422426816524),(665,1396172512890789910),(666,1044959371652808806),(668,138554371571757),(671,99516742344748),(672,13614845597633304985629),(673,41375304604580800375408490047114346520),(675,1751925545827958790),(676,1765436344710070278),(677,1841997538375368710),(678,1837526928123854914),(679,114912656949392),(680,1769972933713297474),(681,1116992224732946578),(684,1031427680908894356),(687,3578997151557035933713),(690,3542139693309100163076),(691,1071984269830963302),(693,114912455172192),(694,114912656949345),(695,76473708504447704422883372),(696,950360688593019028),(698,292183471311629576360560050198),(704,1062975421309206692),(705,8449590678240888119340),(706,968384432145899622),(709,76773726350062515630915730),(717,120959769149573),(718,124258908037267),(719,1032535084664100760854926172166),(720,495452590638014505),(722,7121258456904314716204),(723,990893083360133256),(726,7121204404911485362199),(728,1148510274157289512),(730,1585320401255923744),(731,1121522214786859156),(735,3726481016212118749192),(745,32040076413534073833144348),(746,14832853088),(747,139103053766752),(748,121510732996704),(752,14832738400),(753,110629847076477989730943022),(754,14832345184),(755,139103053652064),(756,121509793472608),(757,1031430430157873305),(761,11068816619138860818468),(762,102814874075180),(763,1333121018059104294),(765,215421515808933400127878594564),(766,1576312652513886238),(767,30528070485173716035747845),(768,7674714822310257369228),(769,1121506821087338598),(771,12987070831177568067609),(772,2398315445104255696916),(773,139100771754080),(775,990912328974876824),(776,1121501872478748696),(777,1031434827734351974),(778,14765260896),(779,869287647083921553),(780,120960239009888),(785,4624884595875019473766474712424473),(786,1139536613565079654),(787,14905446649199623692322),(788,1071980969417031782),(790,15235047526),(791,128108474212454),(793,1950094376940511273),(795,125908175773859),(799,121508920787008),(802,16980336836),(804,1139547607808114752),(809,1044961021389996076),(810,120960373399714),(811,4612140914428902522921),(812,11363649242107526488089),(813,17047724220),(814,16979828794),(815,136904835670118),(816,139650862145595),(817,262470491963644309505084358662),(818,8449599693685741731884),(819,128106594902118),(820,131407277514854),(821,12482781247),(822,1477295581642129416),(823,13577299087540454170665),(824,563017031013466160),(825,1117023015085490220),(826,136904835407974),(827,128108473950310),(828,136904835899494),(829,16980418765),(830,140203772993638),(831,16711983206),(832,968389382095683686),(833,125907571605606),(834,1062975417483550822),(835,115460667629670),(836,71938096822548198619160678),(839,170431751823407),(841,16711753830),(842,1139536613296283801),(843,842266049990410284),(845,900822741959385241),(846,16980574444),(847,15237542090670196015154),(848,115462211281029),(850,623986463087249807526976823355),(853,25502392427),(855,1711436585059000412),(857,15053106174029839482925),(863,11068393247788337758237),(864,1711436584656314445),(867,864790645331632192),(869,1139510222467006508),(870,9297888682060953976929),(871,58337459959424590225145900),(872,5111630262893700981303894502055980),(873,120960708943974),(874,963856092365029399),(875,1139540462862344236),(878,76171477247671636823859248),(880,1648378493627318318),(881,1121526064956604518),(882,4612172441275964211226),(883,1144051209919316070),(884,1328587180855132166),(885,1783460091014545414),(890,1927609366770057252),(894,1116992224263086229),(900,463918595274227737),(901,3501383071578177821897209424914972315098333188),(906,945844992122962052),(910,130869946512859810582732806),(920,842272647127662636),(930,1139531665762648108),(937,574464933872088024874136838246),(938,2028404381750012634529708617285636),(939,8117414157133615767596),(940,14499438098204019703812),(941,35666890738840109945397256),(943,19345137664821423367127046),(944,1261061224058265608),(945,32039744327097051387052036),(946,15089733908562725355524),(947,7707625163716342494809781101002758),(948,120960373244061),(949,120959433875609),(950,3481897),(951,3514653),(952,105556404969513),(953,3547417),(954,4612122918173140164633),(955,1139536611148349484),(956,14647039066893768007684),(957,8707732487689481625644),(958,3219725),(959,126033542186047456325828627),(960,51176616607988650182734148460234194948),(961,129660319644891343849947155),(962,169328347684889),(963,127242468005662085500534803),(964,9335174022961124778153),(965,124824616366432827151122451),(966,3800484181233398816803),(967,1022575348745992497062811754541),(968,15385134061506068627506),(969,274854729019052312896213467140),(970,15938536383717355175986),(971,163418362088262686699541282820),(972,3252501),(973,208915598630941),(976,3449113),(978,1955580069388444942356),(979,97019876021209605655961620),(980,19948788832312304915841028),(982,3416349),(983,1333094629780037670),(984,3547421),(985,3481929),(986,119988322805682997972582406),(987,208915598680155),(988,3481959),(989,3481969),(990,9187293793159180615724),(991,6247232241761881723086555094056966),(992,3252517),(993,175928370536465),(995,3252519),(998,3449129),(999,2531625),(1001,3547433),(1002,3186987),(1003,3219755),(1004,139101107355712),(1006,10920972451124988944420),(1007,3416365),(1009,3481901),(1010,3547437),(1011,3514697),(1012,158471136067117589551607054342),(1013,1117018613012013202),(1015,2398315446753187594260),(1016,4612235516962333802532),(1019,16040583271),(1020,35665156524189462820978696),(1022,3449143),(1025,842272647127703596),(1026,3383611),(1027,3416379),(1029,309517654397503338270586961926),(1031,7707625161601091249870353375412230),(1032,108312969625746),(1038,3547457),(1039,108209781818949938201305124),(1041,32039854976034099578814468),(1043,1121501867177214016),(1044,3252551),(1046,14765138016),(1048,3449161),(1049,3514711),(1050,262473817026188621641226010630),(1052,119697676230361337964535874),(1053,11437512786193435320342),(1054,855787295844098092),(1055,10920688689159931633669),(1056,846776246687965228),(1057,14610114065644726231046),(1058,139648849559684),(1059,1067479020399124524),(1060,129757741654118),(1061,1026909785281298532),(1062,139102919360660),(1063,8449455562006669197356),(1064,309054435489309510021877967085213273018297121681571846),(1065,15089873537195483340806),(1066,729668911339962396),(1067,1031427131152957484),(1068,139098489774176),(1069,139104060178496),(1070,1603336997244936237),(1071,4706086063828190778430120910037028),(1075,2804112281281264459785),(1076,3514721),(1077,810737003167514676),(1078,1148554254622400552),(1079,864780198695960640),(1081,140202497744992),(1082,3449189),(1083,119997251088368065889673222),(1084,6490633545776634918179284158095366),(1086,29015916919841163728584713),(1088,3449191),(1089,136350314676356),(1090,16979828780),(1091,729666712316706840),(1092,6789217060828159877164),(1093,1116992224464355372),(1096,7121285486749086908460),(1099,5030582332148390820089589350416428),(1102,14832345235),(1103,139103590375468),(1105,37783433399989785114329138),(1106,614076294861681139664433610796),(1107,170428463489046),(1108,8412471988114417819676),(1109,120959433859220),(1110,22065331362853739311546377),(1111,1072086601833347573243160272902),(1112,1026913082406707240),(1113,1441205211434975261),(1115,13134568224770857803817),(1116,124826092412248034099478578),(1121,119989614136321549866778630),(1123,262470491963644302907209203716),(1125,16644726870),(1127,17114341479),(1128,16980082716),(1129,1031433177661751398),(1130,846776246687924268),(1131,136901345747046),(1132,16643203095),(1133,1026913085091373101),(1135,130306222432404),(1136,138554371711021),(1137,7708107968794513469805570184945670),(1138,139102986395692),(1140,9187550529676975063142),(1141,69217792367483099657945190),(1142,6641571046246063448210),(1143,136900540309606),(1144,51509978324424639326387677559229906948),(1145,1121524407165583400),(1147,262470491963644311155090112518),(1148,1783485382601162818),(1152,1031432078149599276),(1154,105561103065152),(1157,139103523528904),(1158,70124191552760394246045740),(1162,2548021),(1164,846777897163448364),(1166,9335083937775377088659),(1168,10330361344806667599889),(1173,139101174472748),(1174,6936818042712584142892),(1175,1387164214527172653),(1178,34088417411092),(1180,6936804533562298638380),(1181,119860458913820),(1183,29319144665567884027920409),(1185,1333090231464960005),(1189,4612172457769041379369),(1194,8154316667875465863315),(1196,85837127659278206108901395),(1197,119860459012136),(1199,125908779868256),(1201,1657393387718156329),(1205,4612172460517820334109),(1206,9408686257138100986026),(1207,614072969946683763468274925612),(1208,139100771164261),(1209,869294244623491222),(1211,1612353544966168646),(1212,1062975421308510252),(1213,14020246140687303409760),(1214,6003843326518430612886709919227927),(1215,842272647463206956),(1216,18278852516533342874463074383915425798),(1217,13135225820142958862381),(1218,887308643468460076),(1219,107763012370564),(1220,950359038251778092),(1222,139100368404524),(1223,106114550341728),(1228,56629211389993),(1235,2150123604822501335320604474130436),(1237,1338740556712291516172859351285764),(1238,828749752879448200),(1241,7121298999747731169449),(1243,175926222757905),(1244,1523770),(1248,3800484175185682210836),(1250,250093207080289873112565391392),(1251,119860459208768),(1255,125908175700070),(1263,11585951426612830773289),(1264,463906499706855465),(1265,10920927381589718278152),(1271,13577258555143807836205),(1273,32644576126734451198951449),(1274,8620291507129364616734062768422916),(1276,9408960999797530468393),(1281,17047036057),(1282,139650124718204),(1283,17047134377),(1284,139652808572956),(1285,16644784332),(1286,391848905668821017),(1287,2089063),(1288,17614319690371376648154070331187961862),(1289,1031432078150107238),(1292,70126146975193350909665413),(1297,170427859386390),(1298,9371792767341615661188),(1299,14430044263),(1300,1144051208040226940),(1305,563006585048694843),(1306,139102986444987),(1307,1441205211434917913),(1311,175926223028269),(1312,2150123604822501389363800002658310),(1313,125908847050953),(1314,12986944727088997072925),(1315,1585320400316006429),(1316,14832148576),(1318,196819494387759),(1319,12618104419007622332441),(1320,1540298698364862489),(1321,4612140908381051625480),(1322,563000536325267497),(1323,3416373),(1324,139103523274797),(1325,208915598770235),(1326,3449141),(1328,8781668110262699606118),(1330,20669964308),(1331,1139536063003795501),(1332,169328750534692),(1333,3481957),(1334,6973684497164993396764),(1336,1139531116207931488),(1337,1878069770600275997),(1340,3383607),(1341,2629943),(1342,3800322045598559969312),(1343,3383655),(1344,124259512311955),(1345,10738204765),(1346,3416445),(1348,37783433305410892592562201),(1349,4612235516959917588512),(1350,169328750534676),(1352,1116998823077912616),(1353,1387164214124494889),(1355,140199074471961),(1356,15237573619715274326075),(1357,1387137825644060713),(1361,14832074780),(1362,15237560108916392214578),(1364,14765203603),(1365,1441205211434917917),(1366,2531609),(1367,30527332484802529967898632),(1368,1761478),(1369,3547445),(1370,124809335488713),(1371,118211594494054),(1374,1441187617638162457),(1375,10403119255),(1377,15168061587),(1378,3984960646211776692265),(1379,103366442524819),(1381,88521357598816),(1383,4612172457769041264672),(1384,1071984266005733478),(1386,2089023),(1388,983017482207241834321506705414),(1389,125908175700131),(1394,8560118009301034098824),(1396,1044961020786016419),(1397,2548009),(1399,1139536064144801888),(1401,16711491686),(1403,101716973527080),(1405,37782658411531216999448588),(1406,1878170376182603821),(1408,101716168220736),(1409,101716168220724),(1412,1391648022005620768),(1417,846777897163366547),(1421,64683287197444554772152345),(1424,1139538264443166822),(1425,14765744276),(1426,17114341563),(1429,391842306787057684),(1430,3416421),(1432,37783433354926297895436300),(1433,2150175607069896720337866078683142),(1435,9335119974268372779052),(1436,170428463489062),(1437,1441187617906696224),(1442,1044961022799585444),(1444,208915598639163),(1445,13154549907),(1448,1441187618846277664),(1450,16980222149),(1451,1121506820281802854),(1454,16980336794),(1456,13134568225872584024105),(1464,1661881593176129561),(1465,136902688022697),(1466,15235514516),(1467,1139547610291896384),(1469,136902687924377),(1470,139102986395805),(1473,14765711508),(1475,139102650605721),(1476,1121499673456353443),(1477,15237708729900702588978),(1480,1414197357566189594),(1481,1062977070778040521),(1482,16711688345),(1486,15369715909),(1487,196266382737444),(1488,1116981778567078037),(1489,4612172462717044957220),(1493,1657384043010334737),(1495,1603340847884836900),(1496,1333105624627855377),(1503,1044961022799323269),(1504,15168364722),(1506,37783433354953237272592409),(1507,125908847050957),(1510,170978420703280),(1513,563009331411771440),(1515,10847144907794593128457),(1516,68723839295533),(1519,1477234008990990344),(1520,1387141124380270633),(1527,3514649),(1528,119859250946199),(1532,10330505466592283009044),(1533,16711983305),(1534,84628386370159656615223316),(1535,47283362398233),(1536,7416329789343385321605),(1537,1603338098971156525),(1540,14508622630536774728990728),(1541,84628386370166254490329113),(1543,391847255998701593),(1544,1585320401322975264),(1545,3578997150460208816153),(1547,250085953230210760012963512345),(1550,463899901898891305),(1555,14765736140),(1556,16711491737),(1557,198092471690864723261254696968),(1558,208915598884965),(1560,1603350193599430724),(1563,1387164214527172649),(1564,9372067513856114532461),(1565,1396163717401821209),(1566,563009333223882800),(1567,563017030879019056),(1568,1387164214124421140),(1570,20669964324),(1573,4612172462718655569956),(1575,13154803860),(1579,882808893205676180),(1585,84628238598039886771691528),(1586,1657385140911210513),(1588,10920927384338698674184),(1590,292768064196624416),(1593,13134644787066249257001),(1595,1711436584387567645),(1596,15385147560757058314260),(1597,139103053545536),(1598,1761430),(1599,16980476000),(1600,9187325324954447282220),(1602,16980476109),(1605,1261055726097432584),(1606,22972247214591635689095172),(1608,982944339723124794798035222532),(1609,66497856896837421186056339),(1611,56631627259949),(1614,1657384043010400304),(1618,169334790332466),(1620,169328347815977),(1621,1026913077574344741),(1622,1396220894757929001),(1624,16020112000496532172603412),(1625,7121289985950198530201),(1626,554002134572900388),(1628,1396172513494868009),(1630,16711688373),(1633,202326180470864),(1634,17113669695),(1636,136904566972569),(1637,140203706032315),(1638,8412471985915394564120),(1640,169331569106985),(1643,463926290513543213),(1645,8449410519962276364451),(1649,136350314733717),(1650,1612349146651205673),(1651,16980574396),(1652,3984960646211441106985),(1653,13134568225872583958569),(1658,12101501001654193168409),(1659,9298280537558256238664),(1662,1441187619047579689),(1663,1121501872412491928),(1665,2150098839976533167854894152990724),(1666,262472608100405034160608231430),(1671,175926223028265),(1673,2398355981899552628777),(1675,869295893689606294),(1677,1603406818917769252),(1678,9335119980317432512564),(1679,90673421170501635002310673),(1680,855786745685557292),(1683,10920801280799883427865),(1685,115462211051653),(1687,13208400238163696074790),(1688,3984857048028190998536),(1693,4612172462718655569965),(1696,1441205211434975257),(1699,13134568224772871004201),(1700,208915598762029),(1702,1711436585126076507),(1703,16980336788),(1706,1391638675888308232),(1707,94905178111042243969392659),(1708,2398315447853504561184),(1709,13135027634266732011556),(1711,195720251220004),(1713,1860053724232704050),(1716,1441187618846269481),(1721,175926223003689),(1723,153933775577095),(1726,1441205211435089949),(1727,1603340847750127651),(1730,1441205211435089945),(1731,138553096503420),(1732,1765472083938951214),(1733,1396180759630569497),(1736,10920927381589449711621),(1738,1333091881000968227),(1739,8052849493102017217186781439606790),(1746,1026936177184514196),(1747,1657381293090267177),(1749,1441187617638129681),(1751,7971749565248537874576325514248198),(1758,96725650673923516201844767),(1760,7221275663808132390701008557531177),(1761,208915598762085),(1763,124259512262803),(1764,37782658542144952981594137),(1766,85837127659277656353087508),(1767,136351590015108),(1772,13134644785966536302633),(1777,563017031013466192),(1778,563017030543646756),(1779,463899901697531912),(1780,7121289990348245041297),(1781,2892057),(1783,7748299112429587832930),(1786,15235317908),(1790,56631627194409),(1792,1603336998922854436),(1796,1139536064815972552),(1799,1657385142522028080),(1801,16711688361),(1802,176480005865580),(1804,4612235493320216125472),(1805,3023169),(1809,175928370536479),(1810,14056968488198980911154),(1815,14765416596),(1816,1139513522411446420),(1817,16711753897),(1821,20804255751),(1822,10920801290145732263961),(1825,16711590041),(1827,10330613578271906013204),(1832,3984960646212581957673),(1833,169331569106989),(1837,13134581735571753148452),(1838,11363649242107258019859),(1840,1049464070926041191),(1842,11806353092076257017881),(1844,16980222140),(1847,16980476123),(1848,16980336828),(1850,2398355981899418304534),(1852,14765711556),(1856,10920711208807604494344),(1858,1603389776487817314),(1859,882806694182420633),(1863,7416437893877994782853),(1866,176479871082532),(1869,990912328639144093),(1870,10920927384338698674214),(1871,9187347846801680384164),(1872,114861087508179586625798212),(1874,13135468948546837192740),(1875,4612140911130032021512),(1879,119997251088368065889640454),(1883,4612172460518357205021),(1885,1441205211434917905),(1886,1603350193599184932),(1889,1333122118912909348),(1893,119860459159732),(1896,436896997308899359),(1900,463918595274252313),(1901,120960977117331),(1902,1117018613817319570),(1903,1139547061073256666),(1904,574464631308560197744541761668),(1905,128106528039079),(1906,84628386370172851560062996),(1909,1603350193733672996),(1912,1042421682784182024677563334681),(1913,1657456061760274480),(1917,13577938670708035428397),(1918,1026936177184374916),(1919,208922041360492),(1920,292768064196550681),(1925,4612172460518357049369),(1931,14430027955),(1936,124258908332179),(1940,64684320512398094186463377),(1941,4612140932570844381229),(1944,125908175888532),(1946,9187293798107452743828),(1952,1116996073828982937),(1953,9150413822408183152772),(1954,90673421260580225223573545),(1964,37783433323401100503883788),(1966,1031445272960598149),(1971,29319144589002841736323097),(1972,3726535069304258691113),(1973,846779546632364180),(1978,176478394687529),(1979,3726535070953526132777),(1982,4612140932571649671200),(1983,3210026235240055545881),(1987,16980353120),(1988,10920927384338228887560),(1993,11806353092075116109849),(1994,454899300653506601),(1997,16980025501),(1999,1441205211435065373),(2000,1387137825308483604),(2001,4058644019924580040736),(2009,208915598516253),(2011,208915598680141),(2017,139104060186811),(2019,1135028062309548118),(2020,16980353052),(2022,136354273919004),(2024,9150332714179885711432),(2025,1523763),(2028,1932057985513848840),(2030,855787295844245674),(2032,16980574429),(2036,117660630048832),(2054,195720318328899),(2057,1144051210186719272),(2058,10847144907794861588519),(2061,1441205211434950681),(2063,130307430383661),(2070,136351589875861),(2074,973114566983057902888948908036),(2076,1116996065170882584),(2082,1441256888481456169),(2083,815240603197677592),(2085,11843264599019292565545),(2093,1441187617638162449),(2101,3726535061606871859208),(2105,1026930676136566916),(2108,279252315901468694),(2119,31132238197543403268579353),(2122,16980082784),(2126,454899300653506605),(2132,14631403698),(2140,10994736881380318601255),(2145,1860034479557951513),(2147,94905178124557991190765603),(2148,11843372710152917991446),(2153,15385147566807594008612),(2156,292768064196575254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac0b087730f29 0x1ce42e485d1034e 0x3fc1ac857308e2 0xd4c7f481e3020a) (w 0x270c4e680670d6a 0x237411d86930cfe 0xe9439483ff12a2 0x416308871f033e)) (q (w 0x187435a8e8506d5 0x137a0d3ca85165a 0x69c4e681e397f6 0x241415e83f10ff6) (w 0x25441d2819f020a 0xffc30889d31262 0xf4c07881058e3e 0x11441d584371372))) (q (q (w 0xffc721815d003a 0x2502078c1ad0e3e 0x5661d58a6d02b2 0x2e0c61685e10609) (w 0x7c440a81a5150a 0x1ca422f83a51a1e 0x17840088efc833f 0x3dfc50e8fc70af6)) (q (w 0x5640cf892506fa 0x16c407886930cfe 0xffc1e9823b020a 0xeac4dc8e430e3e) (w 0x57400e843708a2 0xabc5c1401d835a 0x11441e986a5124a 0x122438d40f1803a)))) (q (q (q (w 0x1a946a78010820b 0x38bc77e853b020a 0x741ee8c570e22 0x1c7c349867f02da) (w 0x1d0c2c48712820b 0x27fc3d38f9e82bb 0xc0ae8947124a 0x3f41e4812d0232)) (q (w 0x1a4c00e80f1020a 0x14544ff40f18e3e 0xdf40788f9b124a 0x259c078c01d0d26) (w 0x3c408a41059c86 0x3c6721845109ce 0x3c44928a970209 0xdf406c40f19c86))) (q (q (w 0x8842d8869313fe 0x390c49282131372 0xeb421b840d003a 0x166a06cc0f11372) (w 0x1954388845703fe 0x26e433c815881e3 0xa8403682cb07ba 0x15ec22b81ff09ba)) (q (w 0x1cbc046870d0e22 0x3c432a8a9701b2 0x241c13e81a0820b 0x1b425f833503fe) (w 0x242208ac3ad086e 0xe9422f884f03e2 0x241c48d83ab0f7a 0xa8442a41598e52))))) (q (q (q (q (w 0x10041d583db1552 0x26e406c8159066a 0x38bc5c18105022a 0x4540929046822b) (w 0x49479a4105820a 0xebc21b892c822b 0xc446e4862282b3 0x15ec73c8ab7096a)) (q (w 0x5644dc8a0d127a 0x4544838213011a 0x4141d7828f0a7e 0x41600e80d90e5e) (w 0x36408ac3e30039 0x150c484415d820a 0x4c443416d923e 0x21ec40e820e833f))) (q (q (w 0x69618789fa8343 0x12d40b681a10c7a 0x165430d85b104c6 0x7fc38980f10a5e) (w 0x56419a8457097e 0x88421b806d0122 0x173c0ae89b9075a 0x24606c801d020a)) (q (w 0x694082c37d1ef9 0x23410986930b86 0x740488e430672 0xc12048c0d90e5e) (w 0x3664a085dd0bde 0x2ad2048c67f0121 0x1c342d4823f0c1e 0x24dc58d890682b3)))) (q (q (q (w 0x246507809082bb 0x1c4a0b6c4510819 0x440cf41a188ae 0x26241ee41a58032) (w 0xa8c2c041ad91aa 0x1b40cc845683e3 0xa3c22b420f886e 0x176c00842218542)) (q (w 0x4b41508e8e8477 0x244228865a84fb 0x287c50689b8855f 0x1c442be857b041e) (w 0x24419a892708d6 0xf744278da48623 0x13bc5008ee501fa 0x205c53c87a106ce))) (q (q (w 0x198450f8d851026 0x742358481141a 0x281c4b48335124e 0x136a19cc0910622) (w 0x4c32a8119113a 0xabc24082a3051e 0x24419a8927003a 0x21121a9c06d0622)) (q (w 0x1b41a9852f0332 0x66604883391372 0x205c268883109e1 0x361425a80671e2e) (w 0x19842c98a01143e 0x26e409686a1141a 0xebc1d883ad108a 0x281c4b489270902)))))) (q (q (q (q (q (w 0x369426284da8673 0x7fc6fa83dd109e 0x120432a85dd0e26 0xcd418883390332) (w 0x74048846b055e 0x20f422e83ea8333 0xf8c4dc41ff925a 0x66429f894903fe)) (q (w 0xabc51e846b0672 0x281c4b48335003a 0x25220ccc0910622 0x10dc1d589b9022a) (w 0x2441578a3d0332 0x27541b88e9e8123 0x275208ac091075e 0x2b1c2c541998122))) (q (q (w 0x4540cc83fb06e2 0xfec1b88a24822b 0x454150828f0332 0x6660488c7a822b) (w 0x7fe38883af0ca9 0xa866088deb17f1 0x20f2157c4fd1485 0x26e4381892d195a)) (q (w 0x29e45428c770e66 0xc462e7879d0f3e 0x15ec55b81591781 0x1ad41888e471392) (w 0xa844e182af139a 0x2e2410385cf12a2 0x18444e986c71262 0x4ac0ff8cbd0d9a)))) (q (q (q (w 0x7407e812d0232 0x5663a183350122 0x7fe45581ad0b29 0x66c0e782a30079) (w 0x20dc3b9816103ea 0x19c1c1893109ea 0x27244e1813b0aba 0x7430889d312a2)) (q (w 0x2e0c64087430122 0x7fc25a88d501e2 0x26141ef40f182b2 0x7fc07883fb158e) (w 0x140c75e40f182b2 0x138c0b689d30d26 0x20446d289cd0762 0x161c25a82630546))) (q (q (w 0x32f446e89bf0c22 0x3a820acc091022a 0x2cb4542863f0d6a 0x157403384f5105e) (w 0x9f426689c3139a 0x5641ee83b110de 0x12d465e861112a2 0x3c42e18091003a)) (q (w 0x313c0accc8111aa 0x5840d6859282c3 0x69c02a415982b2 0x1a4c5fd8905139a) (w 0x26e44a882a11386 0xbdc4e98b89040e 0x1b1c0cc886f1262 0x32f430889bf11ba))))) (q (q (q (q (w 0x3f409681190256 0x7407885c302b2 0x1c7a02ac1150122 0x732078c05507a6) (w 0xe943498905057a 0x2dcc4a889bf0c22 0x23043e988b514f2 0x22f43dd88bb10ea)) (q (w 0x3c418c89cd185a 0x274c21b89b90e52 0x24402a837108a2 0x3044539886281e3) (w 0x81c2e780f11386 0x26e44e986111262 0x10dc22883710756 0x7600e809100aa))) (q (q (w 0x28dc5e2807b1029 0x10dc1eb405586fa 0x1124328407b875a 0x49c44240918546) (w 0x45600d81a481e3 0x31e2093c16f0c31 0x115c7904159820e 0x205c00082da82c3)) (q (w 0xeec3f98a5d0eda 0x1a000c27106de 0x50441d400790a6 0x20e4360850c8283) (w 0x6661388f6682db 0x13da0cdc54b0d65 0x3b6450041a58bae 0x19c55742af92d2)))) (q (q (q (w 0x165a17bc1070276 0xc4607e81071412 0x213a132c0ff04c9 0x213a19cc3b10232) (w 0xd4e09689790e1e 0x160a1acc4b50cd9 0x1b0c869436b84d2 0xf542c9438384ea)) (q (w 0x1ad43f842218442 0x2e8464988968793 0x12ac3aa43eb801e 0x2a5c4a4424b8496) (w 0x102420289071262 0x3f4557446b8e3e 0x12d425c85970a26 0x24ea238c0671266))) (q (q (w 0x278a23ec6d708b6 0x11f41b98be10f9e 0x3e1c4858a35013e 0x11f64a0846b1252) (w 0x11ac1dc88cf0815 0x289c0ae44899292 0x24a46fe894117f6 0x1224015801d08d6)) (q (w 0x57633f802b9292 0x11c42f085d51275 0x3e2463488b706fe 0x33443f9876d14d6) (w 0x250423e89470d6a 0x24a4349893700ce 0xdfc219447188d6 0x13d47c48c690972))))))) (q (q (q (q (q (q (w 0x2fbc3f3876d0ec2 0x157403387f50fe6 0x1ea43b1875a8867 0x357c1bf84d9096e) (w 0x29ac6348bdf09ea 0x24033876d0f66 0xadc3b2882b0aba 0x11f621983a31cba)) (q (w 0x1ea426c813b0421 0x11f43d1876103b6 0x19c15b87651056 0xade2198e5d0746) (w 0x4dc55884d103b5 0x11c415b85bf0daa 0x232409c840b1152 0x19c0ae89411266))) (q (q (w 0x241c0158693126e 0x165a09bc46b1252 0x76e84a8f8707a6 0x12d40ed847f128d) (w 0x2cb444d864113de 0x24c469387cb0f9a 0xfec1b986b904ea 0x1a4c49b8137003a)) (q (w 0x5744a0802b120e 0x152015c46b1252 0x251a02ac6b504ea 0x4de235892903fa) (w 0x8d20aeca5715f9 0x1cf443941db86c2 0xade84a802b1292 0x1cbc15b81a50e7d)))) (q (q (q (w 0x4dc4fc8940834b 0x4e42358929034a 0x101c49889490802 0x33144c041a58056) (w 0x19fc15e832d07e6 0x4dc4a08bfb126e 0x11ac49489331192 0x24c44a484010272)) (q (w 0x4de0d2802b080e 0x27c22f8bcd06cd 0x4e433f808f113e 0x11ac494837d0802) (w 0xac2038931026e 0x101c1968930856f 0xadc23588a91252 0xd8601584010272))) (q (q (w 0x23921d1cf69013d 0x22845598e531546 0x24dc1d18971193a 0xadc4a083610d26) (w 0xdf40d281370e5e 0x100409c846b1252 0x1c7c01584071262 0x69635d88c6826f)) (q (w 0x1eba15bce69203d 0x1c3c3284361857a 0xf4e39588b88747 0x7ea205c9710c75) (w 0x1bc0bd41fb8572 0x14f429c41218242 0x132432783370867 0x1a0219bc29d0cee))))) (q (q (q (q (w 0x4c823446b8af6 0x11c60928119025a 0x1614380050219 0x2b6a028c01900a1) (w 0xa1e27e810d875e 0x3232107c57d041d 0x18ec31c828104da 0x12261fe8e8688fb)) (q (w 0xd6a03ac0ab00e9 0x10c421340ab8afe 0x136649588d0897f 0x26e209bc1371289) (w 0x32f451d44db986e 0x171c6e6830889bf 0x208c3ea854701fe 0x9343518821191a))) (q (q (w 0xc8468f84bb069a 0x14ac32085f709aa 0x9d435c89ef1b22 0x205459687df0f5a) (w 0x20643dd88170f9a 0x2ba2126c3731166 0x130c391847107aa 0x9921eac68b0632)) (q (w 0x38f42da85cd0d5a 0x15741878c9d17fa 0x93451883d51402 0x1e843e687bb10d2) (w 0x22cc40b88191036 0x741b989f11206 0x84c50389691476 0x262132c4df13aa)))) (q (q (q (w 0x386c64e409988a6 0x26451e86bd1f26 0x25a41b983191402 0x266095801d140e) (w 0x26451880551409 0x137c4ea8265026e 0x28ec00e8a0712d2 0x27c847865e8133)) (q (w 0x3e6c38d8a010056 0x1cbc042871f0c16 0x54400e8a0712d2 0x15942928afa8057) (w 0x38f441f8963018a 0x36ac687848f157a 0x11fc40a87cb1132 0xdcc481802b147a))) (q (q (w 0x25a400e82750132 0x2752015ca3b140e 0x28ec0158099997a 0x137415786e68057) (w 0x27e11f8ab1143e 0x2641ea8a070cfe 0xae51d802b1462 0x28ec0158e43124d)) (q (w 0x26611881368057 0x2294208891908e1 0x4ae09581368463 0x8fe1b982710d7d) (w 0x13a430d88e91401 0x31a431d82b50db2 0x260c1bd84c709aa 0x9e41b986b90f5e)))))) (q (q (q (q (q (w 0x99601589a31462 0x167a157c20d0c11 0x7f44d1430f94ae 0xa5c50043198056) (w 0xdee01589a31452 0xf561b986bd1939 0xac4d188850179 0x17c422540bd826e)) (q (w 0x3edc02b444b88aa 0x295c5428eaf0d56 0x12ee1be8d41102a 0x137e1cf8729063d) (w 0x29fc55289770ec5 0x1ca451988b5096e 0x134c30e86b514b6 0x13c62f2813689c3))) (q (q (w 0x141a27bc92b0cb5 0x25402244f99c46 0x145600781368a07 0x130c1ba81131695) (w 0x4da1a3c3470992 0x2bac74e4375910a 0xdf415c84651672 0x147e5fd8a3a8a3b)) (q (w 0xe748098ac50cbd 0x1ad401589a31402 0x110c09b452f9476 0x2b143498a008887) (w 0xac4d1839d010a 0x28f451d8c7f0d4e 0x325c22d8114810b 0x102434886751216)))) (q (q (q (w 0x268c518808512d2 0x28f463f871f0056 0x25a2042ca3b0e36 0x1a3433f8449011e) (w 0x31fc01589a3010a 0x21651d871b147a 0x4dc493837b12d1 0x3c45ca84051256)) (q (w 0x1c7c84a808513aa 0x57a042ca3b147a 0x12d425c83110a26 0x1db45358f891d7a) (w 0x1fd43f9837f17de 0x19c13c8cd11d4e 0x1a4c33f8a011462 0xac4d18a3b13e2))) (q (q (w 0x2fec2978a308623 0x249c18882d909c6 0xb3451d871b010a 0x2304559887685b3) (w 0x416c0b285070623 0x17d409b830f102a 0x26641f989bd08ce 0x27540b58081011e)) (q (w 0x27c448182d9172a 0x1c6c01589a3010a 0x8143d242d99476 0x4a43684513820e) (w 0x1794007876908ae 0x13844de8513026e 0xe6409d828304de 0x27545188a1f092a))))) (q (q (q (q (w 0x6a417482e7124e 0x1a3461c867505da 0x25a48098409080a 0x240c38f871b05b2) (w 0x1cbc51d839d0012 0x21601589a3010a 0x119c23288170829 0xb663c28f0114ba)) (q (w 0x3ecc0b2846711c5 0xb9e40b88bb0486 0x2752174c843091d 0x2f2176ca3b172a) (w 0x29ac3b68a3b04ca 0x28c466887f30f76 0x2aaa05ec02b1346 0xbb405e82659eea))) (q (q (w 0x268c5188a0312d2 0x152205ec0850056 0x32e40408bb108ce 0x1d643718a01057a) (w 0x98c13384490b6e 0x2a6c07e810b0206 0x295c3e68a650776 0x204c40a881714f2)) (q (w 0x27c448182ed1556 0x28ec01589a3073a 0xc4463b4415810a 0x2ec40ef875f0a0e) (w 0xaf465c85331b4e 0x2aac4ea81a302d6 0x1fec3e588990aba 0x147c1878a01102a)))) (q (q (q (w 0x27c44818415147a 0x21451d802b1346 0x1a9c3bd807e83bf 0x26f41dd8a5b04c6) (w 0x1fec0128a57150a 0x4c402c85331bce 0x8a468b816b02f6 0x25a41ce81a3080e)) (q (w 0x268c08f8a3b1992 0x14c42240258056 0x3c21e80d112aa 0xcb44de845d04c6) (w 0x433f899907e6 0x28f428f802513aa 0x21401589a3073a 0x25a40ef8137023e))) (q (q (w 0x605e8a3b1992 0x2e1c04784dd0dcd 0x4176844b0d2a 0xac4d181df026e) (w 0x28ec05e8cc912d2 0x4dc1bd84f68003 0x275451d872f01e2 0x28c45fd809e804b)) (q (w 0x9451e831902d6 0x1c7c38d840512d2 0x249c51d802b1346 0x1e02012c00113aa) (w 0x17fc2af87f50582 0x1c2476880811462 0x1a3409d84d300ba 0x1c6c5ff8af32026)))))))) (q (q (q (q (q (q (q (w 0xac4d189f11206 0x21401282131476 0x14e4b48001124e 0x120402982cd19fd) (w 0x28ec0158001004a 0x9608f81368003 0xae2e185cf0b2e 0x14e03980eb1e51)) (q (w 0x1f6a03fc22b026d 0x5fc0cd40818a2e 0x106439c82fd030a 0x1ca440488bb082e) (w 0x23e2bd8f30810b 0x12b204fc3771efd 0xebc34340bd821a 0x3ae65e896481a3))) (q (q (w 0x2544078c5b10001 0x259472180eb023f 0x5ae2a0800081d7 0x2d208fc3fb023d) (w 0x3bac4b040b5913a 0xe343e4419b92ce 0xbb65848a9a83bf 0x1de2188c74d0001)) (q (w 0x1eec2838c690cde 0x23fc3f984670eda 0x14740fe8cd11eee 0xdee3a780008633) (w 0xe364d08e8112cd 0xfce2ec85e90021 0xbb424787031c29 0x10567c38c2685db)))) (q (q (q (w 0x105c20c82fd1481 0x187c358863a8897 0x13de11b8cb289c3 0x532283c23507cd) (w 0x1de0f480771706 0x31120a6c5d50431 0x2020c3c27f030e 0x105c20c8307030a)) (q (w 0xfac1f988828103 0x10f4007822b021e 0x23ec4f4871d026e 0x10f411583ea83d3) (w 0x13cc52e8ad88433 0x170c10c813705ce 0x27a40f488c10e76 0x18c41ae839d11f6))) (q (q (w 0x40fe886d0e5e 0x22bc46041e993a2 0xe7422f8a5b03a6 0x198c05d832483a7) (w 0x1c9c39285270fc6 0x1fcc23384651ab2 0xddc795831f1746 0x7a413f8c45213a)) (q (w 0x7f404681d31372 0x18c44e8800106ba 0xe7439788fb13d2 0x7a62f08bc6811b) (w 0x210ccad50001 0x1b2420a422b8cfa 0x964199430798fe 0x4da12cc5a50716))))) (q (q (q (q (w 0x177c09b43eb8bba 0x3bc1e788ec87e7 0xc6a077c25509da 0xa4c5a2431b87f2) (w 0x336c44143cf8c56 0x1e3a279cdcf1dba 0x73c09b45138d62 0x26e41f18a38839f)) (q (w 0xeac21b8451026e 0xa3c09283da8a3b 0xcbc50c428f875e 0x28651686770142) (w 0xa143208d5f1069 0x1884124863a865f 0x201443a8417065e 0x22d445d81850302))) (q (q (w 0x28435a8c2d0dca 0x23ec4f483b912ca 0x28b2050c729003e 0x20545428c2d099e) (w 0x34ac4fe80a11a1e 0x1c444dc872908be 0x1ec09b88830736 0x222408883df07b6)) (q (w 0x78203dc28f0dfa 0x2c4c1ae837d086e 0xa5444582a312ca 0x1ee4e8872f00f6) (w 0x106c20e84691a05 0x373c1ec40a1874a 0x1bf403d8371070a 0x24e46e7407b851e)))) (q (q (q (w 0xf5a088c4510ade 0x2c4c49c8dcf1116 0x20148638284830b 0x1b9401888b50302) (w 0x1ad45198de5185a 0xcc402240318e52 0x1c3c6e7865100de 0x28b44b2829507b6)) (q (w 0x117c1d289990062 0xdc44e884371372 0x1ec0c283ab026e 0x27a447d81111472) (w 0x3d0a124c1250772 0x28b41248125099a 0x26644b282950062 0x27444dc845f074a))) (q (q (w 0xeac1b88437026e 0x44451c807b030a 0xc647d89e90772 0x1ee1be86dd1471) (w 0x4462be85d50b21 0x61619c84cd1105 0x252a124c1251645 0x26e41a9845f0d4e)) (q (w 0x170c19c88571106 0x3f8451c851d1082 0x274409281110492 0xa160188af707f2) (w 0x83414281051459 0x3f842ee8a39026e 0x2bdc08882490b86 0x49401883f913a2)))))) (q (q (q (q (q (w 0x2bdc2e781048493 0x43c09b820d145a 0x274400088031116 0x43e170803107f2) (w 0x43c4dc8ce700f5 0xc41fc89d115ee 0x164471781ac821f 0x6b638881ac850b)) (q (w 0x49414285e11415 0xe8a087c249021e 0xa8c42781850ce6 0x9240928841021e) (w 0x14740f48a0a821f 0x92433981f10e1a 0x43c01883f913a2 0x10dc22889b900f6))) (q (q (w 0x2bdc1fc89d1021e 0x412c45940318062 0x2054243407b86de 0x2742087c36f08fe) (w 0x179c1d3418597a6 0x7c6665800083d3 0x3e82124cb250001 0x2e54516428f820e)) (q (w 0x99c2dc81a485c3 0x1aac39b8a5b0212 0x10641de8a690602 0x20544028a57150a) (w 0xe7c3948d0f1026 0x296c29685d2834b 0xcbe71287348603 0x24394839f1ac5)))) (q (q (q (w 0xe163a580008663 0xa21d1c30d12d9 0x854331877d0606 0x123c1008ebb1ad2) (w 0xf5e21c81368053 0xa220dc43d026d 0x1f0c23186630d5a 0xddc24384611166)) (q (w 0xfb622f83ec8053 0x10e6025804d1445 0x40b446f891d0a71 0x212476e82a308ae) (w 0x338c0774461891a 0x32a44b240ef84aa 0x118e1fc84030586 0x100c28d8ce307cd))) (q (q (w 0x6c404489a6890f 0x40c46341b18356 0xed405a451d8216 0xe8e1d18000816b) (w 0x17b43a2451f815a 0x45422d8c848a4f 0x291c12586388a5b 0xb40818595096a)) (q (w 0x29946688c4501fa 0x206c52b8b2d10d2 0x8347cf891f102a 0x4dc48786a70892) (w 0x1d0c22a843f0e7e 0x16cc0b388c51226 0x92e29685db0afa 0x28dc71e8d9113e9))))) (q (q (q (q (w 0x14be6d5876d06fa 0x9e43f98a5d102e 0x1a9c00080d5186e 0x14ec67f8a2c8a77) (w 0x35416683b90902 0x92e224824b0002 0x176c12588e51371 0x92e2968e6f0a5a)) (q (w 0x92a296c5e10229 0xc045a4453b82a2 0x14fe36c83108603 0xee42408cff1471) (w 0x406a82cd02a2 0x5441dc80148a83 0x5600080d5059a 0x9c419285250189))) (q (q (w 0xc02062c6bd12c6 0x3c1b589b90b66 0x343c24786ab018a 0x1f8c3dd88171176) (w 0x29943f98a5d0eda 0x12ec16c813709da 0x544f488fb145a 0x406a81fd06fa)) (q (w 0x16428140c581fa 0x3c05a81630026 0x5643d08137087a 0x1fbc40a881704c6) (w 0x1824062837d146e 0x26e4109800101aa 0x165c0a6852c816b 0x165a0a6c0010902)))) (q (q (q (w 0x2d40a641598bca 0x56205ac0c502a2 0x41c0a6c137018a 0x1af41764159816a) (w 0x84c00080d506de 0xbb62a2811482c7 0x11746c28e951515 0xbb43538329084a)) (q (w 0x33c06b804504c6 0x2543ab80b30482 0x544240857d08ae 0x4dc21e800f0426) (w 0x58c4dc88ab020e 0x165405a8159018a 0x17bc08a400f818a 0x4dc00785dd02a2))) (q (q (w 0x352007c0b5020e 0x12ea022c001146e 0x205c19887a11aee 0x84c00080d51026) (w 0x1160a6800f008a 0x41c03585c30b2d 0x3e022800f018a 0x3a6c4dc845f0349)) (q (w 0x4dc2f28b9d0afa 0x23ec0fe82d9145a 0x3c00080d513d2 0x5441dc848119fe) (w 0x150400080d5059a 0x3540fe8540808b 0x279425d40b38002 0x406a80b311ea))))))) (q (q (q (q (q (q (w 0x12ea059c0450a82 0x35460989d711ce 0x11400784b50002 0x150400784c30a82) (w 0x41c157400f8166 0x354007853b026e 0x29a44dc40458002 0x9c402285f116fa)) (q (w 0x35459d881514ae 0x84c000800f0a76 0x17ec0c18782808b 0x208c64687630e0e) (w 0x18ec6bf8a1b068a 0x3d1429588b709c2 0x93c6c8820905a6 0x27f43b687e314d6))) (q (q (w 0xa3c14b87f50fe6 0x1a9c1b78271020e 0x3c63f853b13d2 0x5451688fb008a) (w 0x1972059c00101aa 0x28b40598137004e 0x14ec1b7801513d2 0x11463f86a701aa)) (q (w 0x165200ac001001e 0x6ec3f38a7106b2 0x349c09b87d1036e 0x9c44fe8067052e) (w 0x257c2be90951f0e 0x19ec08a8cff16ba 0x14ec1b78045002a 0x406a82cd001e)))) (q (q (q (w 0x3e1dc848102a2 0x1200ac24309f1 0xeec3cc87c1005a 0x207455981eb077a) (w 0x28fa002c39f001e 0x1aec072402794f6 0x2e4452d83ef0b72 0x2422f87290042)) (q (w 0x1fb44028a79073a 0x1166228a5d1176 0x119c05d8007042d 0xddc51f83251ab2) (w 0x1fcc3f1839d001e 0x297440b82431176 0xcf45304007988a 0x7401840b38992))) (q (q (w 0x2d61a290148063 0x47a05dc01d1115 0xeb410740c587fe 0x35e096822281ab) (w 0x142208fc42f1365 0x1324246414d8e32 0x4861fe812082b3 0x208a00bc57f002d)) (q (w 0x1c640a04163894a 0x69639585128283 0x19920dbc3a507d9 0xdcc82541bb8afe) (w 0x83e1cf865683d7 0x40d2074c13501d1 0x38bc1a041359c76 0x90600e88a48447))))) (q (q (q (q (w 0x8c2127c01d12dd 0x1c640f24231803a 0x5ae1bb816a83cb 0x2157c4730001) (w 0x11dc00042d988ea 0xc0623d800085db 0x4da000c4790001 0x64409b418f831e)) (q (w 0x6d60da81368323 0x4da0c5c18b026d 0x6e409b418d831a 0xca62f781368373) (w 0x4da04bc097026d 0x45c09b411d823a 0xd062228136822f 0x4da1acc44d026d))) (q (q (w 0x110409b436b88a6 0x8a6114813687db 0x4da113c227026d 0x70c09b422d845a) (w 0x6ce0d981368387 0x4da094c129026d 0x25409b411b8236 0x7060e08136812b)) (q (w 0x4da049c093026d 0x86c09b421d843a 0x8be11781368437 0x4da10fc21f026d) (w 0xeac09b43ef88aa 0x7260e481368757 0x4da0e3c1c7026d 0x71409b41cb8396)))) (q (q (q (w 0x65e0ce8196826f 0x8f204dc19d0135 0x67422741c5833a 0x10f60ce8458847b) (w 0xe120cec19d072d 0x87c05643978db2 0x24fa220c615105a 0x1fdc1bd444589a2)) (q (w 0x1174188444d870a 0x7f44c5444f8db2 0xe5c43f8ce488a7 0x2cb420584da88ab) (w 0x9e430e845514ae 0x1156580871e8817 0x1746018b3718fd 0x95c861880110e2))) (q (q (w 0x134c4c5837b08ba 0x242c57989cd07fe 0x26fc46e8b770e3e 0x6a44e48e331386) (w 0x54a02ec4551222 0x21720a9c05d0772 0x941f78597096a 0x1f5c6c443ff9f92)) (q (w 0xae427483090de2 0x1ebc16d83210826 0x21743b88d95033a 0x1f8c3b683b90d72) (w 0x1fcc5358d5f0f76 0x216a184c27919a2 0x29ac1ff8309166e 0x242c4e18cd10fe6)))))) (q (q (q (q (q (w 0x1a4c31881531222 0x1f6402e89510816 0x81c7e441538c92 0x57c07e85971f0e) (w 0x57e033813b1812 0x15ec558844515dd 0x190425a815f1392 0x1f2c3e88b2d17de)) (q (w 0x1dc430884e31a4e 0x1ae402e89510842 0xb0c00e8b77139a 0x33a4349415f82a6) (w 0x273435c815f1386 0xb0c00e877116ee 0x17602e895102a6 0x30aa0a9c2070541))) (q (q (w 0x2e0c73c80fd096a 0xc2625a864482bf 0x274c529867f1399 0xffe00e877100ba) (w 0x18441ff8067104d 0x102e2e1838287ff 0x27320f1c1e307fd 0x741ff81e31bfa)) (q (w 0xffe062871e83c7 0x2c8a0f1c1e31c86 0xa64326441387d6 0xd2210c6a70d7a) (w 0x113433f403584f2 0x11565798950888b 0x116613c8b9f116d 0x1744e981e308a5)))) (q (q (q (w 0x11144e6844d08aa 0x5be0b7861480bb 0x27420f1c0251705 0x13c42c8405d80ba) (w 0x24c0e74445804a 0x72e04981ca88a7 0x115620182290941 0x11ce16184472071)) (q (w 0x173404584b70a61 0x18b412d408b8d8a 0x45608a89c684b7 0x11d617682d90159) (w 0x11de04c83410941 0x1c5223cc125099d 0x4400d801906aa 0xd562ea81250037))) (q (q (w 0x3a92011c0230b51 0x22ec559847b90ea 0x297423d448d9182 0x36006907288f7) (w 0xa12238c83d08e1 0xa1609583ab09e2 0x58a238c47112fd 0x1d4c28d44bb8a46)) (q (w 0x13861158310899f 0xc4424f822b0729 0x8ee2f6823a872b 0x21aa274c00f0585) (w 0x1021d9c3b50766 0xebc1d8819f0e22 0x2ffa020c4e902a2 0x7440a4409f813e))))) (q (q (q (q (w 0x239c126809e8293 0x20643dd89ef13ae 0x8ec0cf41d1a036 0x1040a883af0762) (w 0x2384328423b89d2 0x1c3c26682a709db 0x140e3ba8a2e89f3 0xebc1d884f9033d)) (q (w 0x8ec274804102a2 0x27bc35089fe89f3 0x1dd480d88190f76 0x67c38884f90a06) (w 0x170c0a883af0762 0x292411d84e90082 0x5441d783b1033e 0x67a27cc4e90082))) (q (q (w 0x5441d783b11492 0x1ca454484e90082 0x13e400e8a3908be 0x13a41d689b90476) (w 0x26ea020c0410b86 0x3244154419f88be 0x22a11dc4690dd6 0x10dc238408b8aae)) (q (w 0x11c604980ac8553 0x62e20d818b084d 0x1d0c73483f30609 0x149c738830487e7) (w 0x62e180818a884f 0x28b227cc8c114b5 0x11741544503803a 0x4840e08e2e8553)))) (q (q (q (w 0x4861fe829b07be 0x247c0e0ce431459 0xf5c1ec429b8082 0xf62284cbd9136a) (w 0x140c2848a2f06d6 0x28b2284c29b0256 0xb340e08509018a 0x7045e2891e818b)) (q (w 0x1af4062896106de 0x285a284c7290a06 0x14242788b83059e 0x25840e0812b0e52) (w 0x422042cf818a 0x27ea111c4f10446 0x38f476184418d26 0x88c7c988170f9a))) (q (q (w 0x26e41eb83dd04c6 0x247c14d812b059e 0x140c06289610382 0xdac46840c5945a) (w 0x3160628a2f0447 0x28b214dc3290609 0x117418942cf8e3e 0x1af477d86d90622)) (q (w 0x123c40c87bb145e 0x142609d820506ee 0x104284843b0819 0x70448f8f7f1372) (w 0x1036062850306ee 0x3bfc2aa80770c31 0x1af4123896318fa 0x1dc27d86188a13))))))))) (q (q (q (q (q (q (q (q (w 0x31f45588f8715de 0xf445c144fb8af6 0x2ffc2848a2f059e 0x20643dd840d142e) (w 0xddc2478815150a 0x3140e0891f040a 0x17b408a42cf8a06 0x142451782cf0bb6)) (q (w 0x1eec2068a1717fe 0x123c40a8819150a 0x12040e0891f040a 0x3162818377018a) (w 0x7067388e690609 0x2732167c39108e9 0x37a2062c0c5197a 0xe1c4c743d18472))) (q (q (w 0x11d21c3c4990936 0x314516440d871e 0x140e04a884a818b 0x25e1948097039d) (w 0xbd2270c4e10159 0x1dcc6ca8d9701fe 0x129c4b042f58fa6 0x1a4c062899b1c66)) (q (w 0x142612489b8894f 0x109a289c47506f5 0x129c4fd44279256 0x266c84a8359052e) (w 0x28b4170891f018a 0x1a4a253c961084e 0x1fcc4fd876d06c2 0x3144cd828f0332)))) (q (q (q (w 0x258448f88d1051f 0xd84147835886c3 0x109c51682e1123e 0x28b2147c4a712c2) (w 0xa3e14783619c26 0x4421f9c3ef07e5 0x31fc22d830502de 0x247c516871f1f0e)) (q (w 0x266c14789cd001e 0x39a41d34427818a 0x10fc0e043a78e86 0x27ec1cb8e0e8383) (w 0x7044da83670d26 0x204c40c8a790f76 0x30a44b08aab06fa 0x3c48f8a2d084e))) (q (q (w 0xa3c4e680c51336 0x2b2c0cb41c187e6 0x49c2cb43678c2a 0xd8a093c53d0a6e) (w 0x186411a80010456 0x407c190853705f6 0xad40f4873f0d4e 0x1fcc3b687e30f5e)) (q (w 0x25841bb8a9b065a 0x7046148cab0726 0x3c48f8a2d073a 0x3144cd828f139a) (w 0x49e093901e83d3 0x75410b819d074d 0x229c16d8b5100ca 0x205c4fd845f13be))))) (q (q (q (q (w 0x26d453c88050eda 0x1fb43f98a5d0d26 0xe7454d832d03d2 0x28b461489611956) (w 0x266c007891f11ea 0x27340e08377018a 0x14dc285419d851e 0x7a61f68a5883ab)) (q (w 0x295c6148a9b12c1 0x3c48f88b3102a 0x7041bb80c51336 0x67614789cd033a) (w 0x117c6898c2912c1 0xe740ce81e9136a 0x3144cd800f123e 0xa3c4e68a2d0382))) (q (q (w 0x7062788614833b 0x1fc0e042178132 0x2734007891f0383 0x8d6062899b042e) (w 0x7240e7818f0a05 0x46c425418f8836 0x4a442540ed81da 0x126a08dc18f022e)) (q (w 0x36408d418f881a 0x22ac021833281b3 0x6e40da81b31096 0xc341d18429076a) (w 0x8b410e84b1015a 0x110c157883d01b2 0xfac1824043939a 0x27342218097039e)))) (q (q (q (w 0x1fb45c581ca81b3 0x3f40358a8d0b86 0x117423a809301b2 0x10c4da8729073e) (w 0x67451780c51336 0x10e1bd89cd0886 0x2734021822d0a25 0x106c04b83048087)) (q (w 0x3c48f80250826 0x366062899b0086 0x1aec3db80e5114d 0x2f4c4608a79100a) (w 0x35cc1be86331026 0x2794204896108be 0x10c007891f046a 0x1ca4062899b073e))) (q (q (w 0xf2072c19d145e 0xa6c2cb81c709fe 0x1c840ba817b17e2 0x104c06c89b501ca) (w 0x10c007891f004a 0x164206cc0c51336 0x3b421487110372 0x418683a30a2a)) (q (w 0x89c10d80ad0836 0x10c007891f01b2 0x982076c0c51336 0x98c42582b50616) (w 0x117c022803918da 0x67451789e50b4e 0x38bc2cb8b751552 0x10c007891f004a)))))) (q (q (q (q (q (w 0x104c14d80c51336 0x3b44da80e5004a 0x7d4113821b015a 0x10c007891f01b2) (w 0xe651680c51336 0x1a021c3731aa9 0x23d435e8c291956 0x28bc062899b13ca)) (q (w 0xb844e68039033a 0x307422040d9945a 0x1db465583731a4e 0x266c4b08ca90fe6) (w 0x2732072ca2d018a 0x3144cd800f06c2 0x36448f803901ca 0x21dc12182e88073))) (q (q (w 0xb9c1878a5d102a 0x279447a80d986fa 0x3144cd819d145e 0x3964e689610072) (w 0x1b8447b8c650a95 0x9244da83571b16 0x244fd871b1cc2 0x23d418788990ff6)) (q (w 0x1544446854d12c2 0x1aac3cd89e51f66 0x247c3c28a5d1176 0x266c01c80e5172a) (w 0x3b60ce8a2f018a 0x4c409d8c7d142d 0x247c07686930a66 0xc3c3fd80e5172a)))) (q (q (q (w 0x23d44f2819d145e 0x258401c80c51336 0x30a448f4039945a 0x316062899b001e) (w 0xe40628e131399 0xae44334039945a 0x21f2062c2db05a6 0xb6c37781d7069a)) (q (w 0x1f2c44c848f0bee 0x1b0c23f810f102a 0x73a072c36f04ea 0x3b60c583a308e2) (w 0x46e7c383ef0e85 0xb0a0cec36b0e85 0x7f449241b383fa 0xe414282c3001e))) (q (q (w 0x67427441b580ba 0x6d40cecf8702ce 0x8c20dac1c100ba 0x59c49241b98756) (w 0x3960728038838f 0x20544dc90450849 0x4c3ef872904a6 0x236c01d83251662)) (q (w 0x9d40e783dd0106 0x10401c86c306de 0x22f440e852e8027 0x1b0c13a8a5b1182) (w 0x1f7c2f984248397 0x123c05688150002 0x4c0fa821f045e 0x9d40e589b907ae))))) (q (q (q (q (w 0x13c401c86c306de 0x6d407280410256 0xe402e81fd0586 0x349c7618cf68027) (w 0x12d4320887b0fa6 0xb0c35c812b0b2e 0x71c278871b001e 0xdbc0ce80131472)) (q (w 0x6d413a81c100ba 0x3ac4a640138072 0x70407840e5801e 0xdea009c01312a2) (w 0x3c61c2861503b6 0xc420dac5e106a9 0x370419041c186be 0x22ec3f28875030a))) (q (q (w 0x2940b287db1182 0x123c2fb81f90696 0x11fc40a87cb136e 0x27a447d8275021e) (w 0x1ad41618e430062 0x5320b2c37d03fa 0x21843c581830bfa 0x152c0818577027e)) (q (w 0x31a416982b9115a 0x536159839d04f2 0x17400981650071 0x60e22786ee82cb) (w 0x3f1c0a6c1410299 0x27fc0d78d870bc2 0xe7451c89ed0d26 0x1db43f68a790872)))) (q (q (q (w 0x42a20c2ccd10fe6 0x3e1c63f8e2f08b6 0xcb41be8111030a 0x53450e41cb84f2) (w 0x5a44ff8c7d035e 0x28e44f6871f0d26 0x9e4196839d06fa 0x29e421c87f30eda)) (q (w 0x10520a6ccd10fda 0x1a9c22d84590612 0xe740e5814d18fe 0x165c7c3818482d3) (w 0x9e4196837d0222 0x5a435c8459096a 0x98422b4185873a 0x5347c3858f0e22))) (q (q (w 0x186c25a81850246 0xc846a3845905f6 0xad40b482ab0d72 0x1db43f18a6b05a6) (w 0xdf4668839d0fe6 0x53601c82c304f2 0x4a0b4cb550829 0x53602e8165029a)) (q (w 0x4447c381690ed5 0x53472181251472 0x13a40e3414d82ca 0x10dc11841658366) (w 0x14fc26a4169875a 0x43c44c818588ba 0x2f4c4dc816908fe 0x53435a837d02ca))))))) (q (q (q (q (q (q (w 0x28e20b4c05d0072 0x6be00e823108a2 0x12143498ef1102d 0x1ae41b782751ca2) (w 0x75e30582190397 0x305c0e584fb13ed 0x81401c845f1efe 0x1a4c38d836f038e)) (q (w 0x8140eb89b914fa 0x5a40e38041035e 0x4c0a6803902ca 0x1b4c50d41cb80ba) (w 0x182c4dc8f7f14fa 0xdbc1028a391f0e 0x71c02081af0396 0x4c01c816502d2))) (q (q (w 0x28e20a6c05d029a 0x23020b2c01d131a 0x1e6c28e41698e3a 0x23045328fb30d56) (w 0x11ec38e8a5d04de 0x23344a988b105ce 0x5bc6a741cb8072 0x3e1c63f845b12b6)) (q (w 0x242438f81cb12ce 0x4c0758139001e 0x5344b2814d12a2 0x3ac1e681388027) (w 0x4c0a689650d86 0x49c38f416f8072 0x2534007890912ca 0x259c7c38c7f01d6)))) (q (q (q (w 0x5344a8801302de 0x15c40da85908027 0x21641b34127824a 0x23451c414d9f0e) (w 0x106c0c5851e811b 0x33606681ce82df 0x2341618b03024d 0x49e00980391852)) (q (w 0xf40b7822f039d 0x13c423785971c5e 0x1e6c508403d8836 0x23041de8c3112ee) (w 0x1c7452e88751102 0xe64137803d05ce 0x74c30e84d31372 0x38cc35a8af3122e))) (q (q (w 0x71c48988c51236 0x24007839d011a 0x49c02e80130072 0xeac0958240807b) (w 0xc4c15489b88317 0x6d609d86b5141a 0x286c020818b040a 0xb0c00e81651246)) (q (w 0x1740098039007a 0x2ffc491403d824e 0xb3401e85990352 0xf6093805d0026) (w 0xe740468cd715e5 0xf7400b8552811b 0x5e1eb84f10256 0x1f6c1f890b90645))))) (q (q (q (q (w 0x198c28b8703010e 0x1f7c5428dc30e6a 0x119c2e885c9102a 0xc4c567848f08ca) (w 0x5c17382050ffa 0x27a45ec83771372 0xe4361804111f6 0x28e450d813b0e32)) (q (w 0xb0c16683ff1246 0xf401c8127011a 0x2ffa00bc01300ba 0xffc49180170b32) (w 0xb3401c808d0586 0xf4093805d0026 0x10540a68b5c802f 0x116c161824b007b))) (q (q (w 0x1cbc08d81650186 0x3e1c078408798fe 0x182c4dc408d802e 0x67400782c3013e) (w 0x4c166808d02ce 0x4e02e8017010e 0x31fc22d80c30079 0x740188922802f)) (q (w 0xf654180348063 0x3a9a043c2170025 0x362c2a488f700c2 0x17244dc855106ae) (w 0x40346af8e010492 0x9e400486b51896 0x29e421c87f314d6 0x1422030ccd10fda)))) (q (q (q (w 0xae4236408d8172 0x24d4511818103ba 0x154409f878b101a 0x1c14255891b01fa) (w 0x39e42cb8d5f0972 0x29e453589170c76 0x17242e88693096a 0x11643f687f30b86)) (q (w 0x334435a8c4b158a 0x23144848ccd073a 0xe45ca84811226 0x30e0098cbd0586) (w 0xb0c06180610071 0xb0a030c013197a 0x15dc1e9408d811a 0x11a40318663097a))) (q (q (w 0x362c1ce82571916 0x1852031c00914f2 0x2fa03bcc7d00ee 0x288c12b810700c6) (w 0x1e52031ca790276 0x58c64687250aee 0x66c16086390506 0x288c03188f30c3a)) (q (w 0x174403b895d0276 0x2e5424085c30b92 0x23344a980090e36 0x29e4559839d1162) (w 0x29ac3fa8bef0fda 0x30c03087850fe6 0x4c65e82c3010e 0x184458808d0072)))))) (q (q (q (q (q (w 0xb0c04380c3020e 0x1ea2030c013197a 0x269c040897d0f16 0x362c1ab8f8906fe) (w 0x19c25b8d270972 0x1a4c12489ff1372 0x22dc6bf86ff0e0a 0x23fc004863b16c2)) (q (w 0x201453c839d13da 0x29ac6af876d0fda 0x71c0838c410fe6 0x32f41618279172a) (w 0x16cc2f0802280c7 0x287447b857b00ee 0x23fc4ff82f71a4e 0x29ac6af876d13da))) (q (q (w 0x18c35b82790fe6 0x29e412489b91b16 0x71c0838c410fda 0xe44b38087172a) (w 0x18465e82c30012 0x1f742d040238026 0x9e403180230d26 0x41c62087f30eda)) (q (w 0xb0c0438b95038e 0x1844b38013197a 0x1a4c4ff40238072 0x1ae4675829700c7) (w 0x31043f98a6b0046 0x1844b381c7020e 0xe45ca8cbd0586 0xcea011c0870026)))) (q (q (q (w 0x137441a8535027e 0x23ec01c89fd0d32 0x8dc01e40619436 0x259401c80131246) (w 0xd7401882c3007b 0x522046c0231472 0x20d463e88f701ba 0x27a44fe80611a4e)) (q (w 0x259413c815111f6 0x362c4dc40618072 0x36441b288f71122 0x174403084e302c6) (w 0xd46bf861b0b92 0x4c75e863b1abe 0x9e400488fb13d2 0x29e40a883b9081e))) (q (q (w 0x1fcc535876d0fda 0xe41ce8ac50f0a 0x28e4043835d12ca 0x322a01ac023011a) (w 0x286a030c13b18c6 0x1ce42e1806100ee 0x21ec43a87731176 0x3fc3c340bf82a2)) (q (w 0xb5c04080a107ca 0x1fec3e5880506ae 0x1ce486988b51176 0x1c1437d8729074a) (w 0x1e7c6454081934e 0x3f450d81330efe 0x17240ff8e79106a 0x1c144d380810b86))))) (q (q (q (q (w 0x357c25a84b70972 0x23ec4f48ebd0c76 0x2066bf8067074a 0x322c49080ff11e1) (w 0x29e4033813b0e32 0x2864608773116a 0x1dc2f085d51415 0x18b481683dc8187)) (q (w 0xfc415a85350e1e 0x1ce4030879d14f2 0x98c13d84dd0142 0x1a6403380bf0102) (w 0x259401c89e913fa 0x26e439483a506e2 0x286c38c813b0492 0x20600981510186))) (q (q (w 0x26e443a88bb14b5 0x7cc25840a18492 0x10744c7817d093a 0x52c13082fb0616) (w 0x186c11083dd205a 0x1ca475e863b096a 0xdc41c382491372 0xbec6ab88f0817f)) (q (w 0x56c00182610406 0xf7407e8119205a 0x2fc131827b05a2 0x30ec1f8845d056a) (w 0x230453c88050ee6 0xe941b889e9116a 0x4ec12489b90e52 0x5440618a1b0e32)))) (q (q (q (w 0x9f452d80a11b9e 0x9244dc83710102 0xe4b280390026 0xaf41f881a70ff5) (w 0x259401c80030e2e 0x4c12489b9074a 0xd4161835d11b2 0x2340118a39010e)) (q (w 0xe4361803c8007 0x190425a876a806b 0x1b0c13a8b2d0816 0x20623a8394807b) (w 0x2a403a83b7029d 0x20203ac23712e6 0xdcc16a8075057a 0x5ec02c803d0f96))) (q (q (w 0xb0c1fc81250636 0xe44b28275006a 0x28e44918013046e 0x18201ac0030046) (w 0x1f2c3e8838317de 0xdcc4f1403d80ce 0xe44fe8067007a 0xf60a880c31436)) (q (w 0x11741578fd31875 0x1d62178fdc80c3 0x15ac3fd840b0c31 0xdec23a80610472) (w 0xf40a880c31436 0xd44b280130072 0x21c0118a390006 0x8e181844a8007)))))))) (q (q (q (q (q (w 0x20243f08417047e 0x1ae413a847b196a 0xf62018052806b 0x2ac411e8ee30d9d) (w 0x70c6718ae5024a 0xabc16c8507105a 0x146427b80730806 0x384c23a80d305da)) (q (w 0x248c01e80130006 0x11d411c80031c26 0x236483c40538026 0x384c06140818586) (w 0x5f40e4408782a2 0x201c07e841909e2 0xb0c3fd8c0f126a 0x11741fb849100c2))) (q (q (w 0xe9439484750472 0x18609d82af1372 0xb0c12b8915125d 0x8a046c44308ee) (w 0x201c04284170ba2 0x8e39487fb0ffa 0xbf405a817f0dd1 0x30ea042c4170832)) (q (w 0x23404083710046 0x21c50d806107a2 0x146405b83a500a6 0xabc17684751372) (w 0x384c47d89e908ba 0xdec00180390026 0x126411281428047 0xb1c81640538936)))) (q (q (q (w 0x3b6c0cb85c080c3 0x21e2ea857d0222 0xc0118e131471 0x124484a40038026) (w 0x3f0a011c0130006 0x8c1bd408d856e 0xb0c14b89fc8047 0x12441bd40a192ca)) (q (w 0x2fe52c8002816b 0x23ec161839d0069 0xe44dc896513d2 0x128405f838e81a7) (w 0x4c23a82390046 0x14e0298310817f 0x2fe0118013017e 0x111c06980230e3d))) (q (q (w 0x2fc21a83591256 0x11d405b845d0006 0x14a05fc37b0026 0xda2029c3d108ea) (w 0xc0098167046e 0xd6422e808081a7 0x2fc02984471c26 0x4c00180d30046)) (q (w 0xf5c212400386f6 0x89c0b74013875a 0x14e0d980388047 0x21e440a8b2d1bb1) (w 0x1cd46a686c10dfe 0x4a040c6c31a92 0x33f4190845d05f6 0x204460881d0fca))))) (q (q (q (q (w 0xf5c19a89e911f6 0xdbc361896b04ea 0xc41b786c303c2 0x12d42e188aa8027) (w 0xc0098038817f 0xc92009c05300ba 0x1f943e98467018a 0x25ac460810f0ab6)) (q (w 0x9d436180811016 0x2314489803106de 0x17400180390026 0x7c028401380a6) (w 0xc6420d8515012e 0x22540fa86e109aa 0x67c24780250826 0xcb46af82430a96))) (q (q (w 0x3aec7ca837d1556 0x9e449288ff1c46 0x205c3f987bb14d6 0xc4d08cd114ba) (w 0x7ac4ff401f8072 0x67c4f08cfd16ae 0xc9a028ca391372 0x205c4ff87cd1d86)) (q (w 0x1441eb88b300f6 0x100419a827506de 0xc01c80311472 0x4c492805d003e) (w 0x1c342bd8a608027 0x8c04b895a803f 0xca44ad4051804a 0x9420980511c5e)))) (q (q (q (w 0x4d406f8a6480a3 0x85453c8ab303da 0x9bc45a88c10402 0x2a2c1b683810506) (w 0x117c5e9804514b6 0x2446689530e52 0x253c20d805080a7 0x2534001803900a6)) (q (w 0x38442840519162 0x1f0c1de879701c6 0x201440e8ab31b7a 0x1ca452d88b51182) (w 0x9bc029c009073e 0x17203dc3990506 0x4c484896700a2 0x259c4a68039092a))) (q (q (w 0x5a439d40518026 0xe445880510b9e 0xc4b388cd12a6 0x3ac009894d00ba) (w 0x5440dc40138026 0x15400782c30082 0x3a82028c0030072 0x353430686af0976)) (w 0x4c028805c80ab 0x84c082803880a3 0x17402880030b9e 0x518026)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12819325103),(1,1867872),(2,71946493752998951630847978587239448582),(3,2535568615454618784219269924356102),(4,974901),(5,1139516821147558041),(6,125357748551827),(7,4362510361),(8,14631403653),(9,1135032463309209624),(10,14611262511589399592966),(11,1139494824807071773),(12,14631403667),(13,14631403668),(14,16711589932),(15,1071972723214041190),(16,563000534916046884),(17,6899884012821998305308),(18,10268876828),(19,170978420703277),(20,435611277676259751311662625511887413256198),(21,882789647993544797),(23,97934355033536117044846642),(24,12147064856),(25,30528992835895347489480709),(26,137485043624679853166306025953582033010694),(28,1867876),(30,7896075751195241816209),(32,12013019161),(33,1391637026620866568),(34,37781367125941306299547676),(35,130307497468052),(40,9298185939429046067241),(41,93545971051549443411344964880578346570135504265723908),(42,517288355505356591360606765806250658889732),(43,119697676230352541602906178),(45,75263527941400503521583127),(46,1572928),(47,136902151053414),(48,9150400305012432609382),(49,1135044003617357896),(52,125908175495301),(53,563000534916046868),(54,102816484991020),(56,7416352316138152099973),(58,869299194237984938),(59,120960708706400),(61,1393943593674144795706048084506069817291374598),(62,900803498022609028),(63,88520954478620),(66,3501383070913279852936419547511231571638222854),(67,986390583579508765),(69,128452095013248739093880861),(70,9335079428127563669549),(71,125908511432852),(72,9335083949869669720108),(73,79724055724060),(74,77524495597596),(75,7564011834921724510236),(76,106113677393948),(77,918811848412078109),(78,1031423831812808851),(79,2398342466701952786457),(80,74960780324476787575988249),(81,1017934476763349170),(82,1823983139865886726),(83,869297544768987180),(85,125908242833573),(86,11678236816),(87,869297544567791769),(88,7932969239342593810580),(89,8781681621060306649190),(90,12953559225),(92,4612172457768638652436),(93,99516876472364),(94,8449554649994765680772),(95,98416223559749),(96,4612172460518826811417),(97,136353871495264),(98,732883474618589899148662898701),(99,869299193835233324),(102,66498299623198789238259740),(104,115460868956262),(106,116011027570732),(107,1062975418490331269),(108,37781367125938006959300614),(114,92363339137049),(115,1787978535659577367),(116,35666521727384797571129363),(117,12148080680),(118,544750443698973220798732795932),(119,136351455682709),(121,9335119975916029411356),(124,1139522868528611368),(125,13577366643735498661936),(134,125908175724707),(136,14698053728),(138,119860459208856),(139,10000424988),(142,99516071190556),(143,869299194237984937),(144,54710498033132817773273116),(148,10000310300),(149,12147925020),(151,6641512495602214141981),(155,6936696432327499284508),(156,16711581748),(160,1396163717603147807),(169,29319845655349634776899604),(171,3579060192606708539417),(172,1031434827734229094),(174,229254952820781),(175,544758600000179450980495294472),(176,1017916330995769476),(177,3911115109379162546180),(181,1661881593176104989),(182,14611532742962621194306),(185,8043699249428670226477),(187,7896035210001697095816),(193,202317387784240),(194,1657380192437772329),(195,563006585048571949),(196,8560307172579944472678),(197,7084364973703757660188),(198,120407194820636),(199,7121289990348781912108),(200,120406926319644),(201,46524947409624087877944256064777158660),(202,986391685037711405),(203,837756402512576541),(204,29319144589005041095122969),(208,124256760643716),(209,136904768495769),(210,124825649640847370432765997),(212,16711868585),(214,950362887616102444),(215,475423685546721166080623517740),(216,3166850113202586542088909032765238270226497542),(218,3671534599776889302376324087939097),(219,1396180760033452070),(221,1031445275108122668),(222,170428463366166),(223,3726679192189721223193),(224,12752117927),(226,864779649342513181),(228,8117414157133414563868),(230,33618507613255424523005066531505542319996599058457),(231,8117414157133011845148),(232,495206544670058496060356272153),(234,8744801638765309755528),(239,89770675152150464502841382),(241,120960708714524),(242,65798753400507615135191978435238035462),(244,1139536062600028188),(248,15973490875),(251,7416419872882147139732),(253,31240779576294896357594730546780128734253529825286),(255,8117450201325408256044),(260,10920675176161690722321),(261,1585320401322614801),(263,563005482718371881),(264,10330613570575056158737),(266,14462684238689358585862),(268,63),(269,88521357598748),(270,106113677910044),(273,16980025372),(276,106113677860892),(277,16040452198),(278,106113677795356),(283,106113677860960),(285,25942679986747672941148068486619007466936899518468),(286,9298010295745848385565),(291,1711436584387452957),(292,1581243),(293,1139494272970956844),(294,2048763550286114379647491600752646),(295,54710461135147118309310508),(300,3914970575181272789438627425878060),(301,115459929432166),(303,125359560679527),(306,3726679187790869372957),(308,125905155678252),(309,463926290916220973),(313,1062975417483559014),(318,905326891342274604),(323,69217681632972162196340780),(324,92919806844972),(325,869294245227552916),(328,3579060199204583579656),(330,99517145063468),(332,125905424130092),(336,29319845655349634978226196),(337,125906229436460),(338,125905155432492),(342,8412471993069535789101),(343,12953575611),(344,112710814679172),(345,3383639),(349,19948973277232295430979588),(351,4612140935320965455897),(353,1474612),(354,10847144907794660253730),(355,92919941062758),(356,96218610196582),(357,8560307172579944448102),(359,106115691323561),(367,1117020815994978407),(373,1891547580375212057),(374,12953575583),(378,589435023785114135157846633184146078507014),(383,1117018613817434277),(384,12819325087),(387,139103590629472),(391,126035128678110234067312646),(392,1949886),(393,4612172442925432832022),(394,102266259726381),(395,102266058326061),(399,4612235486722341052452),(404,14832738332),(405,120409074065540),(407,37783433399995283075121202),(408,1860055370077528117),(409,6936768498718703976492),(410,136901815607449),(411,9298190436981426405421),(412,1031427680908763180),(414,125907571744870),(415,8449514118697630974054),(416,106115557138460),(417,202317387923503),(419,125907571646617),(424,1891570674280390701),(425,8707894630471817011244),(427,1396180759630700585),(428,139101174472732),(429,1031440325292630162),(437,139100905971740),(440,106115557138476),(442,16978903068),(444,1657384043010170897),(445,190),(449,15385147562958698946601),(450,238),(452,6789217052025824952348),(453,106114751733804),(454,732936672225165383824067371016),(459,111),(460,563009333827641380),(464,837768498751226005),(468,1396180758221201427),(473,842272098378350644),(484,563017030409404452),(487,1044961021121700003),(488,7121289990348244918368),(490,13577366641534864564265),(491,103916399665180),(496,1860019085254189082),(497,563003284097818653),(499,64986551989824697889136788),(500,120407396073604),(501,14832853020),(503,139100904849436),(521,14698053660),(525,103916398542876),(527,119695093388915505841176582),(528,8560320698772056154221),(529,14021128846212858224676),(533,208915598368813),(534,169878908936224),(536,106115557187628),(537,138554371514413),(540,20804182023),(542,9298023808194400591901),(543,139100906020908),(545,106115556016156),(546,115458989359132),(548,139104127590444),(550,103),(552,139100905971756),(553,66497856775233633371127836),(554,7121289985950198472732),(555,14161297540),(557,139104127393836),(560,614087478827555198228912947302),(561,11364311348227960152109),(565,118210990096486),(567,5608481266640972120088),(569,9335169500110983069720),(570,12953575568),(572,1031425481885647001),(573,1896074823529308196),(574,7220805244477473162485590520905734),(575,1878069770868596777),(577,75264044932165365841166468),(579,74961333785349100875825305),(580,882805044109672601),(581,1661864000788758560),(582,1715930838434488356),(585,8449626707039047622765),(593,2494924568084579732527707745992708),(598,108312768168068),(599,109412279795844),(600,106114751643692),(601,986391133604241540),(607,7121298999197371154476),(608,900819443223175321),(611,1657380193578623017),(612,15369789542),(615,574464933872088021575065084006),(618,1657385142790234153),(619,179227241021511),(620,139101173284892),(621,1387210946589925417),(622,14362935495),(623,562982392571469860),(624,104464209018982),(626,8449577170191053504614),(627,16711590057),(629,139103590424620),(630,76170776262442421956411437),(631,14430052454),(632,14831845404),(633,74961850240137769990111364),(636,237502901092411),(638,8449559135450303594540),(640,12987070831176628543513),(642,1071984269831225446),(644,1581114),(646,1783494180170465346),(647,30528992943999333685575725),(649,1581200),(650,102815276302364),(651,1824016129241743426),(652,106114751733918),(653,106114550341785),(659,139101979770924),(661,107605466447052119063502884),(665,1396172512890789910),(666,1044959371652808806),(668,138554371571757),(676,1765436344710070278),(679,114912656949392),(680,1769972933713297474),(681,1116992224732946578),(684,1031427680908894356),(691,1071984269830963302),(694,114912656949345),(696,950360688593019028),(698,292183471311629576360560050198),(704,1062975421309206692),(706,968384432145899622),(718,124258908037267),(723,990893083360133256),(726,7121204404911485362199),(735,3726481016212118749192),(746,14832853088),(753,110629847076477989730943022),(757,1031430430157873305),(763,1333121018059104294),(768,7674714822310257369228),(769,1121506821087338598),(771,12987070831177568067609),(777,1031434827734351974),(778,14765260896),(779,869287647083921553),(780,120960239009888),(786,1139536613565079654),(787,14905446649199623692322),(788,1071980969417031782),(791,128108474212454),(795,125908175773859),(802,16980336836),(809,1044961021389996076),(812,11363649242107526488089),(819,128106594902118),(820,131407277514854),(821,12482781247),(824,563017031013466160),(825,1117023015085490220),(827,128108473950310),(828,136904835899494),(833,125907571605606),(834,1062975417483550822),(836,71938096822548198619160678),(839,170431751823407),(841,16711753830),(843,842266049990410284),(845,900822741959385241),(846,16980574444),(847,15237542090670196015154),(853,25502392427),(869,1139510222467006508),(880,1648378493627318318),(882,4612172441275964211226),(890,1927609366770057252),(901,3501383071578177821897209424914972315098333188),(910,130869946512859810582732806),(920,842272647127662636),(940,14499438098204019703812),(945,32039744327097051387052036),(946,15089733908562725355524),(947,7707625163716342494809781101002758),(949,120959433875609),(950,3481897),(951,3514653),(955,1139536611148349484),(962,169328347684889),(964,9335174022961124778153),(966,3800484181233398816803),(968,15385134061506068627506),(969,274854729019052312896213467140),(976,3449113),(983,1333094629780037670),(984,3547421),(986,119988322805682997972582406),(987,208915598680155),(988,3481959),(989,3481969),(991,6247232241761881723086555094056966),(993,175928370536465),(995,3252519),(1001,3547433),(1007,3416365),(1010,3547437),(1011,3514697),(1012,158471136067117589551607054342),(1013,1117018613012013202),(1020,35665156524189462820978696),(1026,3383611),(1029,309517654397503338270586961926),(1031,7707625161601091249870353375412230),(1038,3547457),(1039,108209781818949938201305124),(1044,3252551),(1049,3514711),(1054,855787295844098092),(1055,10920688689159931633669),(1059,1067479020399124524),(1060,129757741654118),(1062,139102919360660),(1063,8449455562006669197356),(1071,4706086063828190778430120910037028),(1075,2804112281281264459785),(1076,3514721),(1082,3449189),(1088,3449191),(1089,136350314676356),(1091,729666712316706840),(1105,37783433399989785114329138),(1107,170428463489046),(1109,120959433859220),(1113,1441205211434975261),(1121,119989614136321549866778630),(1123,262470491963644302907209203716),(1125,16644726870),(1129,1031433177661751398),(1130,846776246687924268),(1131,136901345747046),(1132,16643203095),(1136,138554371711021),(1138,139102986395692),(1141,69217792367483099657945190),(1143,136900540309606),(1148,1783485382601162818),(1152,1031432078149599276),(1158,70124191552760394246045740),(1173,139101174472748),(1175,1387164214527172653),(1185,1333090231464960005),(1196,85837127659278206108901395),(1197,119860459012136),(1199,125908779868256),(1201,1657393387718156329),(1205,4612172460517820334109),(1211,1612353544966168646),(1212,1062975421308510252),(1213,14020246140687303409760),(1219,107763012370564),(1237,1338740556712291516172859351285764),(1238,828749752879448200),(1244,1523770),(1248,3800484175185682210836),(1250,250093207080289873112565391392),(1255,125908175700070),(1263,11585951426612830773289),(1271,13577258555143807836205),(1273,32644576126734451198951449),(1285,16644784332),(1289,1031432078150107238),(1297,170427859386390),(1313,125908847050953),(1314,12986944727088997072925),(1318,196819494387759),(1319,12618104419007622332441),(1320,1540298698364862489),(1322,563000536325267497),(1323,3416373),(1324,139103523274797),(1325,208915598770235),(1326,3449141),(1330,20669964308),(1331,1139536063003795501),(1333,3481957),(1340,3383607),(1343,3383655),(1344,124259512311955),(1346,3416445),(1350,169328750534676),(1352,1116998823077912616),(1353,1387164214124494889),(1356,15237573619715274326075),(1361,14832074780),(1364,14765203603),(1366,2531609),(1367,30527332484802529967898632),(1368,1761478),(1369,3547445),(1371,118211594494054),(1375,10403119255),(1377,15168061587),(1379,103366442524819),(1381,88521357598816),(1384,1071984266005733478),(1403,101716973527080),(1424,1139538264443166822),(1429,391842306787057684),(1430,3416421),(1433,2150175607069896720337866078683142),(1436,170428463489062),(1454,16980336794),(1464,1661881593176129561),(1465,136902688022697),(1469,136902687924377),(1473,14765711508),(1481,1062977070778040521),(1482,16711688345),(1486,15369715909),(1493,1657384043010334737),(1495,1603340847884836900),(1503,1044961022799323269),(1504,15168364722),(1515,10847144907794593128457),(1516,68723839295533),(1527,3514649),(1528,119859250946199),(1535,47283362398233),(1536,7416329789343385321605),(1537,1603338098971156525),(1540,14508622630536774728990728),(1541,84628386370166254490329113),(1544,1585320401322975264),(1556,16711491737),(1566,563009333223882800),(1567,563017030879019056),(1568,1387164214124421140),(1570,20669964324),(1588,10920927384338698674184),(1590,292768064196624416),(1593,13134644787066249257001),(1595,1711436584387567645),(1599,16980476000),(1605,1261055726097432584),(1611,56631627259949),(1618,169334790332466),(1620,169328347815977),(1624,16020112000496532172603412),(1626,554002134572900388),(1630,16711688373),(1633,202326180470864),(1649,136350314733717),(1650,1612349146651205673),(1651,16980574396),(1658,12101501001654193168409),(1662,1441187619047579689),(1666,262472608100405034160608231430),(1677,1603406818917769252),(1678,9335119980317432512564),(1679,90673421170501635002310673),(1680,855786745685557292),(1683,10920801280799883427865),(1687,13208400238163696074790),(1688,3984857048028190998536),(1693,4612172462718655569965),(1696,1441205211434975257),(1702,1711436585126076507),(1703,16980336788),(1709,13135027634266732011556),(1711,195720251220004),(1713,1860053724232704050),(1721,175926223003689),(1726,1441205211435089949),(1733,1396180759630569497),(1738,1333091881000968227),(1751,7971749565248537874576325514248198),(1761,208915598762085),(1763,124259512262803),(1767,136351590015108),(1777,563017031013466192),(1778,563017030543646756),(1783,7748299112429587832930),(1790,56631627194409),(1796,1139536064815972552),(1804,4612235493320216125472),(1809,175928370536479),(1815,14765416596),(1816,1139513522411446420),(1817,16711753897),(1825,16711590041),(1827,10330613578271906013204),(1833,169331569106989),(1837,13134581735571753148452),(1840,1049464070926041191),(1842,11806353092076257017881),(1847,16980476123),(1848,16980336828),(1850,2398355981899418304534),(1883,4612172460518357205021),(1893,119860459159732),(1902,1117018613817319570),(1903,1139547061073256666),(1904,574464631308560197744541761668),(1909,1603350193733672996),(1913,1657456061760274480),(1919,208922041360492),(1925,4612172460518357049369),(1936,124258908332179),(1944,125908175888532),(1952,1116996073828982937),(1964,37783433323401100503883788),(1966,1031445272960598149),(1971,29319144589002841736323097),(1973,846779546632364180),(1988,10920927384338228887560),(1999,1441205211435065373),(2001,4058644019924580040736),(2011,208915598680141),(2022,136354273919004),(2024,9150332714179885711432),(2028,1932057985513848840),(2032,16980574429),(2054,195720318328899),(2061,1441205211434950681),(2070,136351589875861),(2101,3726535061606871859208),(2126,454899300653506605),(2132,14631403698),(2148,11843372710152917991446),(2153,15385147566807594008612),(2156,292768064196575254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26840a880410315 0x3992040c9d3001e 0x21d440e889b030a 0x165a069c36f10f6) (w 0x190206fc4b51546 0x268409580df01a6 0x20413a86b9001e 0x4c4e980030072)) (q (w 0x7451c408180a2 0x37e00789a101a7 0x934028801313a6 0x274c47f89ed0102) (w 0x4c001803900a2 0x144072895080a3 0x8c07640138026 0xe413282c28047))) (q (q (w 0x1741ba80518006 0x1f2a040c0310026 0xd3c4338c6902ba 0x135419282010ab6) (w 0x1f8467e848f098e 0x1ae423d88171136 0xc161827506de 0x14402e80390102)) (q (w 0xdac52c405180ba 0x14600980510102 0x1b6422e848b09a9 0x8341b7838506f6) (w 0x20401c805d00a2 0x5440d740518006 0x1cbc00782c30082 0x20602e80510026)))) (q (q (q (w 0x17400782230585 0x934252864081c3 0x41ac40a8049165a 0x9d435c80e11166) (w 0x4c01c837d0102 0x14402e80030426 0x114400e8ce68093 0x1d04079874280a3)) (q (w 0x149c07c408187de 0x39622d895a81c3 0x39439f85ed12b5 0x295c1de80fd1a9e) (w 0x26e41ce8f9f102a 0x4c04080e1087e 0x3ac09c89510006 0x1a4a009c04912ca))) (q (q (w 0x2060758139192e 0x255c4f7847b1135 0x4c13f86b90102 0xe44b280eb0272) (w 0x4e02489510006 0x12621c88c30029 0x15ec22b806f02ed 0x102430e800d1bde)) (q (w 0x203a006c03911de 0x22ec7118d4d1f6e 0x20643d8875103a 0x230c10a813d0625) (w 0x370c3b38551101e 0x1ad46a68fb702da 0xbca070c38106da 0xb1444182df00de))))) (q (q (q (q (w 0x230c1d480dd056a 0x2acc00a8a650f8e 0x22d44608a79103a 0xd941b6838101c2) (w 0x98c00482cd1016 0xe435a839904de 0x23ec4f4855d09c6 0x1ad40018515001a)) (q (w 0x1be27180250072 0x13447d8d2f11dd 0x29fc1988053009e 0x1bc4dc8a5b116a) (w 0xe6413782830012 0xc416180030d6a 0x2dec006404f8072 0x947178022801b))) (q (q (w 0x25460040238836 0x1f0c02480dd1106 0x22d44608a79103a 0x1e401185c30e76) (w 0x145400689e913fa 0x1ad41cc82630026 0x9401c805d0006 0xcc421c8052801b)) (q (w 0x26e452d88b514f2 0xe641378283001a 0x13c01882c30d6a 0x4c02e80390006) (w 0xcbc3938550801b 0x178c34f861d096e 0xea444980e3058a 0x152405287c71186)))) (q (q (q (w 0x388c00a83bd0dda 0x29e440e8ab30f76 0x20445a88c1117a 0x202c1b6838101c2) (w 0xe641378009073a 0x221a011c55d0d6a 0x170c06e8597098a 0x1cec7db8dc3118e)) (q (w 0x231448986b51a9a 0x221c04a80708093 0x1f0c00a88c301ba 0x245c02488c1103a) (w 0x26e423785150046 0x3448988c500f6 0xa0c1318013059a 0xc35a839904de))) (q (q (w 0xe401882c300ba 0x29e421c871c801b 0x21d480688c1116a 0x1ad42e7873b1176) (w 0x17401882c3001a 0x282a006c0390006 0x30a4009401587d6 0x360068a39124a)) (q (w 0xb3416181b517fd 0x340098213001e 0x37c02e80030072 0x1e42006c00d00ba) (w 0x18d447c87630e5a 0x722011c6a90d6e 0x32024c21b031a 0x30a4673404f86ea)))))) (q (q (q (q (q (w 0xb0a029c00d0026 0x34029824b00a2 0x2eac3df405380ba 0x105c2ad84a280df) (w 0x1a3c1f083450de6 0x504011806f06da 0x230c7f08b831436 0x3f4085810304de)) (q (w 0x1eec4f48a8d188a 0x30a453c880514ae 0x205440c804b0496 0x35f486c8c6d1026) (w 0x117c10682c30012 0x114421f89b9074a 0x4c01c804f00a6 0x3602e8003001a))) (q (q (w 0x8e42688ab2151 0x27fc51c8b7b1249 0x10e468d89ef000e 0x1fcc53c8a6b0f76) (w 0x3c35c8e530fda 0xb0c01c827f00ba 0x12e00680130006 0x1302027c3351e81)) (q (w 0x15c45bd84830242 0x27f2029c0130256 0x1eec0fa89ef03ee 0x296c39488bd1c32) (w 0x26e422f80531472 0xb3457b804f07ae 0x1ae402e80030026 0x12c095800d0072)))) (q (q (q (w 0x4ec10c90c880a7 0x248c5ff8d410e32 0xb3402984e71472 0xddc01c80030026) (w 0x12e025805d001a 0x19aa029c2b507e9 0xe4161909d03d2 0x88c02e804b001a)) (q (w 0x10b4622404b8096 0xe4161827f041a 0x1be025800d0006 0x30a4038cfe10b4d) (w 0x4c1fe8079024a 0x117c4e2407b80de 0x30a471889fd1372 0xff41bb807b024a))) (q (q (w 0xc10680130072 0x1ee037804b001a 0x2ffa040c09f1245 0x205c3d080fd1c8e) (w 0x1ec5b989232036 0x4c166800d0096 0x282a04ac06f0006 0x405680db0ad2)) (q (w 0xbec04184250602 0xb941908325032a 0xf7413182e30aa6 0x26e421d80951c62) (w 0x406c40a87df0102 0xb345b989230082 0xddc01c86b9038a 0x4c025806f00f6))))) (q (q (q (q (w 0x27f2000c00d0006 0x27ba040c923037e 0x26e40e8891702d6 0x1ec00080810f12) (w 0x3400180130072 0x28e2000c06f0096 0x1ae41bb8b7312d6 0xc00680130072)) (q (w 0x1ee000806f0096 0x2064fe8eb71471 0x13e027869b0879 0x24944ff8b7113dd) (w 0xddc027896b06ee 0xe4000807b0d72 0x12c00680030026 0xebc256400180de))) (q (q (w 0x6000805c801b 0x1152009c575118d 0x100c1ac849b059e 0x940fb404b8452) (w 0x28e2027c4030452 0xf0412380fd00e2 0x21ec43a8ab31176 0x100c13f8c03073a)) (q (w 0x1be5bd804f00f2 0x18e413184b50911 0x91c45d8875175e 0x1bc16184731472) (w 0x13c5bd81510c3a 0xb3435c80030002 0x8cc01e404f8072 0x1be5338000807b)))) (q (q (q (w 0x2592029c13100a5 0xe46fe8071972a 0x28e2027c04f0002 0x68a03dc04b030e) (w 0x28e2041c9651cc2 0x1ea04ac9fd01f6 0xe40008071172a 0x430b851280f7)) (q (w 0x2c4dc89c101fa 0x20c00082c30072 0x28e2005c04f0002 0x91c0058083972a) (w 0x300c43a88bb00f6 0xb0c00080030072 0x299c005c0391bfa 0x2e544fe407b8002))) (q (q (w 0x126c16784a0813f 0x2961fc82290682 0x201404588fb0e15 0xa0418e86db0952) (w 0x22d445e8e4304da 0x379461f8de31146 0x20c39482470b9e 0x2bc4dc83a5014a)) (q (w 0x157438b86b90c3a 0x13c005807b013e 0x3ac01c80030002 0x226c1ea40838016) (w 0x27f451c8c7310ea 0x2c03d80831c86 0x2e01c8003009e 0x26e2027cc450585))))))) (q (q (q (q (q (q (w 0x4161824904d6 0x4533807b8072 0x128411684748107 0x2961a0809f8932) (w 0x36e4dc82af023d 0x146423a821d0935 0xd041fb80a50722 0x6a448d40a581d6)) (q (w 0xd0c30286db1666 0x157404583790dda 0x22fc48b87bb10d2 0x91c2e78b73117a) (w 0x248c48988c5124a 0x5fc2a440dd8d72 0xde411d87590dca 0x9b41408a4d12b2))) (q (q (w 0x379453f87b10f76 0xe9445a88c1117a 0x28e412385cf0e52 0x1ae430e89e911f6) (w 0x22044bb40df840e 0x143c00940e186a2 0x1e3407080e90066 0x27fc50e813b09a6)) (q (w 0xe9438b861d11fe 0x15dc43a847c8027 0x22ec47389f70ab6 0xafc39480c1065e) (w 0x18740d48013048e 0xe9438b8b730d72 0x27b415f89d68027 0x37406f8b730026)))) (q (q (q (w 0x3ac06d80eb014a 0x2c03d80831bfa 0x2e01c80030002 0x4e000835914b1) (w 0xce201840712c9 0x161401ec03d0a25 0x232c7f08e0880f7 0x403d803d0b32)) (q (w 0x29e40428b38807b 0x32d423d87ed1012 0x1ee1cf827f0776 0x1c400588ef0079) (w 0x3f343a1403d8002 0x11d405b807a8107 0x1ae4005800108ba 0x4c47d837b0072))) (q (q (w 0x10d4046407b8586 0x403d89b9011b 0x6c40f889b880f7 0x357c31085c30cd2) (w 0x18ec704871b0116 0x1a4c558857b12ae 0x55c3b78a6b12ba 0x9fc32c87f50fe6)) (q (w 0x23344a980390d72 0x24240838003040e 0x1ec000800b00be 0xf6161803d0026) (w 0x297453588bb0845 0x9fc51c804f0fe6 0x17c01e80390586 0x26e2027c00b0002))))) (q (q (q (q (w 0x13c4b3824909be 0xe4161827f0002 0x1464267403d807a 0x1e433381f7135a) (w 0x17e3978082809f 0x28e401c820f0079 0x428482c30026 0x219a03dc001172a)) (q (w 0x14ac1c682fd1b16 0x1db453583250642 0x1fb43f987e114f2 0x24492892f08f6) (w 0xdcc35c82cd04fe 0xf4009807b041e 0x428480390586 0x347c10c80348027))) (q (q (w 0x9fc1ce847b0fc2 0x23400040358d72 0x1ec01a89b880f7 0x23ec4f482c30026) (w 0x34ea041c03d0072 0xc2e780390d86 0x4c16180831472 0x17dc02680348107)) (q (w 0x1fb43f98d630eda 0x1ec4dc84db073e 0x9fc00486b9196a 0xb0c009803d0072) (w 0x1365ca8000806b 0x91c492819900c5 0x13435c827f091a 0xf40098083006a)))) (q (q (q (w 0x2c00180390586 0x201ac06f0027 0x6f201ec013014a 0x117423a80850b5a) (w 0x1a2428d404d874a 0x1b64026849f062e 0x15746f1837906ca 0xa2c02789fd0102)) (q (w 0x29e440287bb024a 0x91c39488b5117a 0x2bc47d8a391372 0xd4005800311ae) (w 0x4c00080eb07ee 0x13601e80390d72 0x13e1d2808507e9 0x341436c861f0349))) (q (q (w 0x13c22e84690622 0x1c6409d8a450bf2 0x26e427787291436 0x82c3068607085e) (w 0x29e440288691522 0x3c2c45a88bf13fa 0x248c2e78247040e 0x235c4f488fb1472)) (q (w 0xf402680eb0d72 0x2c00080030072 0x2fc201ec0350026 0x5c40e781370b7a) (w 0xebc15680370076 0x4741ec8f6b07be 0xde1fc83410452 0x401a8cbd1471)))))) (q (q (q (q (q (w 0x172c0b140358026 0x20fc6af86411a9a 0x1f4c5968a850706 0x1ae413a88a11132) (w 0x362c062403b86e6 0x3d6437d87fb0f96 0x26e439483c908fe 0x13542ad86d903e2)) (q (w 0x180c491803b12c6 0xee271837304ea 0x13649189f313f9 0xe2439483970ce1) (w 0xdc01d804d07f6 0x2c00084810256 0x1ae413a82cd0026 0xc01c803d06e6))) (q (q (w 0x2243c94013806a 0xc946af86410692 0x1f9443a84d50642 0x22ec44c855d0ab6) (w 0x91c23f8c3d1182 0xc01a80130b9e 0xe435c82750016 0x27a005c03d06e6)) (q (w 0x259c51c838b080a 0x2e5467340138886 0xd600580011256 0x24ac73885270035) (w 0x4400c8035025e 0x24ac26c85271ce2 0x2872008c00b0002 0x81c08381a91656)))) (q (q (q (w 0x2e54492801312ce 0x396c67240139472 0x1fb43f98a7f14d6 0xe7413c8c411962) (w 0x18ea00dc2bd0c3a 0x2cb43b687b9103e 0xd630e87fb0ffe 0x16c7c4857b03bd)) (q (w 0x6c01a853302aa 0xe7413c861d057a 0x33d42688ab0806b 0x1fd409d87e7143a) (w 0x19c01c8c41155e 0x57a01bc92513fe 0x15741ce82791546 0xd434989ff00ce))) (q (q (w 0xe40058013124a 0x268451c8001172a 0x2a4a01dc0030022 0x16fc0c9879f14ae) (w 0x42401d8a1d0276 0x27fc03380370202 0x27b41ce80350d26 0xe4001800b0026)) (q (w 0x451c8b95124a 0xe201ac0111342 0x3d9c4ff401b8036 0xd4083801b0d26) (w 0x2e54492801304f2 0x2c00080031472 0x4601c80111342 0x4e59c89ab114d))))) (q (q (q (q (w 0x96200dc00b00a1 0xabc23a80cb019e 0xfdc1b880c70942 0x126a01ac2950716) (w 0x8a40c7403788ea 0x6c069403b813e 0x248a008c00b0022 0x6e0198909080a)) (q (w 0xec04f838b1211 0x4005801b0886 0xbbc02981788067 0x127c22e847500e6) (w 0xf605389b88077 0x7dc01d828919c5 0x704177403b8716 0x133a027ceeb04c6))) (q (q (w 0x146c23a804f0cce 0xe2c03c803b0466 0x2dc0bf87e88077 0x120422e84750832) (w 0xd0c37686d90622 0xec4fe80950aba 0x201453c872f11f6 0x1eec45d8875116a)) (q (w 0xe435a873b117a 0x400580030b9e 0x45ca80110e52 0x401e8009073e) (w 0x400d80710016 0x18340ec87e88037 0x82c3028343187a 0x22fc2ae87bb10d2)))) (q (q (q (w 0x1ad439d8917117a 0x231448489231c66 0x424082c30036 0xcc2e780390016) (w 0x142200dc0110006 0xe40088001041e 0x1bb200dc2c30036 0x329409b40338dc2)) (q (w 0x1b94460817d1566 0x26e41ce809314b6 0x11741578475092e 0x4435a837b0886) (w 0xee00580010072 0x110c17684b1013d 0x8742588498807b 0xf6221803d0936))) (q (q (w 0xee00580010076 0x12fa027c1291105 0xef44dc839b055e 0x1ec40d5817d0172) (w 0x1ad439d88c11566 0xec08382070b9e 0x2c00080030072 0x6e161801b0022)) (q (w 0x3aa01dc00b0062 0x4005801b006a 0x11d424b8452806b 0x14404b801480a3) (w 0xf41b884970256 0x1eec0e64051803a 0x22f453c87d310ea 0x1c5c45a88c11176)))))))) (q (q (q (q (q (q (q (w 0x1441bd4053857a 0x146005801b0002 0x16e1ef8ac70175 0x14e1d2805318ed) (w 0x1d41d6825f0e25 0x14c4dc80d5055e 0xec01a805113d2 0xe400180010022)) (q (w 0x14e00d800b003a 0x18e50d88cb156d 0x434c432827b00a9 0x1e7c3d08b2d150a) (w 0xa844fe80631c8e 0x81c2e786b501fa 0x98c1e38d5a80ab 0xf7413e8dce80df))) (q (q (w 0x22ec4fe887500de 0x6b435a8c77057e 0x293a038c01d00b6 0x11ac4148a1b09ae) (w 0x27f437c87010a1a 0x21a445d8c110e66 0x1bd443a85211066 0x2afc131806f1416)) (q (w 0x348403687310966 0x235403889b9055e 0x14c02a81ad00b6 0xd40a8800106e2) (w 0x2c00d801d13d2 0x442e780390d6a 0xc01d8051040e 0xca426581fe8003)))) (q (q (q (w 0x45c02740038256 0x4631880008017 0x3b8200dc3370001 0x373c34183db00c2) (w 0x19dc5df829d07ee 0x54426482c312ca 0x2ac389401d8002 0xd600083ad07ba)) (q (w 0x220c7ae80030029 0x4ac2ac8339109e 0x118434140038002 0xf7200ac0010992) (w 0x98c52a8d31017e 0xdcc35e804d0aba 0x264066403993fa 0x27f4033803909e2))) (q (q (w 0x4ac2ac8003002a 0xe00081510682 0x157426684930181 0x156426483391106) (w 0x175433940158002 0x213c44183531eba 0xe600085590672 0x27f415080fd0029)) (q (w 0x173c10382a30d06 0xf3c23040158002 0x3c2c4fe86830c5e 0x426480150d7a) (w 0x4b427e80d0802b 0x41518039205a 0x13342768f5c8073 0xe426483dd1b9e))))) (q (q (q (q (w 0xbfc561403b8002 0x132401d804d9dba 0x8ac18a403b8002 0xad40598261009f) (w 0x40b43fc8293075e 0x1c6401c803b01fa 0x26e40338a1b074a 0xcf412489fd0186)) (q (w 0x544264801511b2 0xbd40f240158002 0x36542688a1b0576 0x62427289df1286) (w 0xf3c53c88050fa6 0x23042b186830c5e 0x91c52a89fd116a 0x132410385cf1e16))) (q (q (w 0xdcc35e88fb059a 0x2d41ed40398002 0x3d7447080d68077 0xec0008dcf078a) (w 0x4264804d06e2 0x2cc02784f28077 0x4b408c87f9056a 0x286c38c803b01fa)) (q (w 0xcf44fe80c300ce 0x26e41d2803911b2 0xc00a8371085e 0x40a8801d0586) (w 0x15f46e380bc8007 0x2efc4808653022a 0x415184c90cee 0x40b40968286802b)))) (q (q (q (w 0x41518015049e 0xf6c5618edc802b 0xbaa00ec0010256 0xf6c07e815b0f42) (w 0xcf44fe8067040a 0x6c4b284c9003a 0xe600089d10082 0x19c01c82631811)) (q (w 0x81419e88d913fa 0x2594208836f003a 0x274402080150036 0x54426480030586) (w 0x15f405140038002 0xc51c40158baa 0x6e66183108007 0x7600084c90b01))) (q (q (w 0x14640a282c911d5 0x8a4058817507ce 0xe60008403004a 0x115c26e82c711a5) (w 0x19dc5df84450072 0xe600083470992 0x17ac22b83cb0e25 0xfe423c82a70526)) (q (w 0xb0c00184c91246 0x341ed403b8002 0xff414e809d0c9e 0x4942648677177e) (w 0xc018400d8002 0x49430940318586 0xf5c01a404d8002 0x20743f280291372)))))) (q (q (q (q (q (w 0x22842e785cb0b8a 0xa62ae83d514aa 0x20743dd818319f9 0x1af41b788c1117a) (w 0x3bfc5ce876a806b 0x49408886bd006a 0x27f44b280290002 0xc402688fb13a2)) (q (w 0xec4918125001a 0x400184c90586 0x130c00040039472 0xa614e8000801b) (w 0x2018c64b0001 0x1b2400040358c8e 0x13614f80008077 0x2027c28d0001))) (q (q (w 0x193c00040518c86 0x1565df800080a7 0x202dc0110c4d 0x2e4c00040619a3a) (w 0x1be76f800080db 0x2038c0111fa1 0x1a40004075973a 0x1e60dd800080d3)) (q (w 0x203dc33f0001 0xd6c0004081908e 0x21642f80008107 0x2044ca130001) (w 0x1a0c000408b8cf2 0x2563178000811b 0xba04cc8d30001 0x2c84000402f8022)))) (q (q (q (w 0x27e3428000813b 0x2051c4c90001 0x19dc00040a584e6 0x2ae3128000814f) (w 0x2057c95f0001 0x273c00040b19092 0x2d631b80008167 0x205bc7eb0001)) (q (w 0x240400040b982b2 0x2f679880008177 0x205fca430001 0x9a40004047808e) (w 0x31632980008183 0x2063c9790001 0x13ac00040cb8ce6 0x33e3bb8000819b))) (q (q (w 0x2068c4490001 0xa9400040d38532 0x246048800081ab 0x206bc10d0001) (w 0xd1c000408f811e 0x37619c800081b7 0x1206fc3cf0001 0x3d7400040058022)) (q (w 0x38618380008023 0x12b2000c4210001 0x22c38d40e381ae 0xbca001c0030117) (w 0x8b403e80ad0592 0xfac0c881c9043a 0xe2c05180550886 0x45c05d80a700ea))))) (q (q (q (q (w 0x3a603a805281cb 0x28c052843300a5 0x13c403c4053814e 0x6442e04079888a) (w 0x3ae22b83eb07d2 0x12bc04080750061 0x30406980a30312 0x324199408181aa)) (q (w 0x1c4c486825d00fa 0x3c2c2be844301d6 0x1541c5800101d2 0x27f449180a3014e) (w 0x32c00e407d811a 0x173c0a940c98826 0x1f44b280c9020e 0x1f604689fd1246))) (q (q (w 0x288c453834b0a91 0x2a646c580e70422 0x91428a805b1372 0x2c2a8851700ae) (w 0x14043db8fb70d56 0x29e45f788691176 0x29943f687f514ba 0x3f42ae88fb0012)) (q (w 0x2344fe892300fa 0x1fcc3dd83d480af 0x14c02dc9651952 0xc04689fd00ae) (w 0x165c1948a0a80af 0x3040758081006a 0x23c50d407d81aa 0x1f47b3815713fa)))) (q (q (q (w 0x98c49180d312ca 0x1344528831e80fb 0x4ec51182b50a6a 0x28c04a808f1436) (w 0x1fb41598a79073a 0x3c844dc408f988a 0x16c05b857f09be 0x248c051808f13fa)) (q (w 0x27f203ec07d04c6 0x2c605815700c6 0x248c06980c112ca 0x1d8c0fd400b84c6) (w 0x250c3d78fb70d56 0x259402d820900e2 0x23ec122804f04a2 0x22ec00581a104c6))) (q (q (w 0x29741598bef0eda 0xefc3f687f50fe6 0x1f407e803f01de 0x28c491805704c6) (w 0x2742005c003073a 0x2c007c923001e 0xb1c256400b8006 0x15405d80e50a6a)) (q (w 0x1dc20784dd014e 0x23405184f1007a 0x18e07b819680af 0xcac1bd85c105da) (w 0x3a42be80150baa 0x5605180a700aa 0x25943fa80671fb1 0x15c00a8785020e))))))) (q (q (q (q (q (q (w 0x27f400788d90772 0x10a00ac923011a 0x2594654827100ce 0x248c4fe801500a6) (w 0x56046800b0006 0x10e04a80af0101 0x1e1450d8aad1915 0xf403380c3020e)) (q (w 0x248c4fe800f12ca 0x34c02183b9081e 0xf600a800b0006 0x137403688e1017d) (w 0x134053809908ae 0x14e2021c0a3009e 0x34058809503aa 0xb6c693805913fa))) (q (q (w 0xad4021896506e6 0x30c53c876d07e2 0xe7446c87ed0fe6 0x98c0048923188a) (w 0x54005803d0006 0x1b2a005c9e90e5e 0x3743a384ad0b1a 0x31c04880d108a2)) (q (w 0xecc1d0401581a2 0x2134059803f04aa 0x2c400680610afa 0xec403d403d811a) (w 0xa422b81890166 0x23401e80b901be 0x6201ec0a3012a 0x371c07140199cde)))) (q (q (q (w 0xa404480750afa 0xa605180a700aa 0xdec5ae81ef00c5 0x28e42238ce6807f) (w 0xa440378c7e8087 0x2f040598a1b0afa 0xdcc02189d10082 0xa44fe896500ce)) (q (w 0x28c161803d002a 0xa60058a391246 0x15f442680ef0165 0x34058808d00de) (w 0x115c037809e807b 0x28c05380550afa 0x29400c80b68083 0x17a00cc0a7013a))) (q (q (w 0xcac01f404386b2 0x10400c80b300de 0x10c05080a700aa 0xee400780cd007a) (w 0x28c51c89230052 0xa005c08b0016 0x3d40f9400f93d2 0x2b428d83e901ee)) (q (w 0xb24163871308ea 0xbe4178857d00e6 0x154069838b01d2 0x2c0518403014e) (w 0x12bc08980bc8033 0x62406080d50afa 0x28c04a808d0102 0x28c16540298016))))) (q (q (q (q (w 0xfe2ea8614807b 0x1a5c0748a810959 0x29c02a80d30176 0x153c30c40418146) (w 0x21c2e080a903ce 0x3a403c857d0baa 0x29c0698041018a 0x10e00580a301b6)) (q (w 0x2a0405a806907d1 0x6c063404d8afa 0xabc41e8a8107d2 0x2f5c20f401b8862) (w 0x15e004835700ca 0x73c049847509c1 0x8a401283eb0092 0xc3c44c40498016))) (q (q (w 0x10c4051801b0092 0x31c0b088828037 0x20f400d80cb00b3 0x23ec05182af0862) (w 0x6e020896513d2 0x202c28a86a700b1 0x6c02e837d01b2 0xa44b289fd0aba)) (q (w 0x23ec00780a30082 0x12200dca3913d2 0x14a401940418886 0x15c27a802f0a22) (w 0x1d9444787c5104a 0x2acc1ab87b51b5e 0x226401682670206 0x1ac46087fb105e)))) (q (q (q (w 0x173c63b830f0042 0x862ae839d0012 0x110c02080971d95 0x27f401080250452) (w 0x2c00c802912ca 0x26e44f488fb0772 0x400284f88033 0x23ec05182cd014e)) (q (w 0x295c0098a648003 0x9dc409881514f2 0x11400089651ae6 0x644e883e308be) (w 0x2c0a8801b1372 0x28e44f488fb001e 0xd467189868003 0x31c00e80810182))) (q (q (w 0x28c11b803f0196 0x36403c40058016 0x10c4b2800513a2 0x23ec4f48a390002) (w 0x11a000c00b001e 0x2340158263010a 0x2c00680b1012a 0xac429c8030800b)) (q (w 0x1c4c19583b500ea 0x154029804f08ae 0x27f2009c0a3014e 0xc009805b000a) (w 0x160008a3913d2 0x2b4426e82c9090d 0x36c05185050ace 0x5c200cc0a70016)))))) (q (q (q (q (q (w 0x137404c82dd0b3a 0x146c2438ce308ae 0x14c115804f016e 0x2c06d84630032) (w 0x32a44b280a700aa 0xe05189e90006 0xc00ccbd913a1 0x26e421588c11566)) (q (w 0xe0008a39000a 0x1af413880d9000d 0x23ec4f48a3912ca 0x4009824900ba) (w 0xf4401b4005801e 0x8dc01c8403047a 0x22ec4bd40078016 0x1af4654872914ba))) (q (q (w 0x1c51c89651372 0xee40058001046e 0xe0018005001e 0x1400080191371) (w 0x334000ca390006 0x47f088e48007 0x7c2d584dc800b 0xad409886d90c52)) (q (w 0x15746368e751f46 0x26e422f837d041a 0x25944e882c313fa 0x2c0018005002e) (w 0x3440588015019e 0xe00083750146 0x26c2b686010a25 0x29c02a804b013a)))) (q (q (q (w 0xc00580a301b6 0x19140b940058002 0x4006808d0156 0x96c01e40078006) (w 0x51c0cb400d8a6a 0x78c5548b5d0b56 0x3e2bd85db009a 0x1e00580db000d)) (q (w 0x32009c1230021 0x441f4400d8146 0x176c6e380b301ae 0x2c09280a30afa) (w 0x20c01d801c8023 0x4942ca80230afe 0x46005801100ea 0x134565808700fd))) (q (q (w 0x6da00ac0e1007e 0x274415a845f004e 0x2400180050132 0x28c00784dd0586) (w 0x4c19589b9000e 0x15f4059800b0bb6 0x1eec77940058002 0xf0c12d87f30c52)) (q (w 0x14442680fd19c6 0x400580a30d4e 0x9c41b98e6f0afa 0x13740028965001a) (w 0x2c051857d001e 0x4161855d0006 0x1a72001c00713fa 0xe000800300de))))) (q (w 0x160008fe10021 0x28c00280030029 0x113404580010016 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h106 h108 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R Z4113 u63 63),Z768,Z768⟩,Z1436,Z2435⟩,⟨⟨Z191,Z3787,Z191,Z191⟩,Z883,Z1606,Z2676⟩,⟨⟨Z443,Z3936,Z443,Z443⟩,Z1030,(R Z1865 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z605,Z4012,Z605,Z605⟩,(R u56 Z1202 56),(R u121 Z2102 121),Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,Z4147,Z790,Z790⟩,Z1487,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z315 7),Z3832,(R u7 Z315 7),(R u7 Z315 7)⟩,Z907,(R Z1658 u128 128),(R u37 Z2714 37)⟩,⟨⟨Z480,Z3955,Z480,Z480⟩,(R Z1098 u30 30),Z1905,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z654,Z4032,Z654,Z654⟩,(R u57 Z1244 57),(R Z2191 u44 44),Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,Z809,Z1536,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u27 Z932 27),Z1750,Z2770⟩,⟨⟨(R u27 Z512 27),Z3974,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u7 Z1137 7),(R u101 Z1939 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z694,Z4066,Z694,Z694⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2325 u111 111) u125 125),Z3491⟩⟩,⟨⟨⟨Z158,Z3757,Z158,Z158⟩,Z859,Z1555,(R Z2618 u52 52)⟩,⟨⟨(R u1 Z392 1),Z3912,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1005,Z1817,(R Z2832 u63 63)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3993,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u71 Z1175 71),(R u56 Z2030 56),Z3324⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u27 Z1353 27),(R u106 Z2366 106),Z3530⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z772,(R Z4126 u60 60),Z772,Z772⟩,Z1440,(R Z2459 u64 64)⟩,⟨⟨Z264,Z3805,Z264,Z264⟩,Z891,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2683⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,(R Z1049 u5 5),(R Z1869 u108 108),(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z4018,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1213,(R u106 Z2150 106),Z3390⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z796,(R Z4152 u63 63),Z796,Z796⟩,(R Z1497 u125 125),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,Z911,(R u37 (R u1 Z1677 1) 37),(R u56 Z2754 56)⟩,⟨⟨(R u106 Z484 106),Z3960,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1109,(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨⟨Z670,Z4052,Z670,Z670⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z817 1),Z1540,Z2586⟩,⟨⟨(R u71 Z361 71),Z3897,(R u71 Z361 71),(R u71 Z361 71)⟩,Z950,(R u106 Z1755 106),Z2796⟩,⟨⟨(R Z540 u91 91),(R Z3979 u63 63),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z701,Z4071,Z701,Z701⟩,Z1317,Z2339,Z3508⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,Z868,(R u27 Z1564 27),Z2626⟩,⟨⟨Z410,Z3916,Z410,Z410⟩,Z1014,Z1831,(R u56 Z2863 56)⟩,⟨⟨Z575,(R Z3998 u63 63),Z575,Z575⟩,Z1187,Z2050,Z3331⟩,⟨⟨(R u71 Z736 71),(R Z4097 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u27 Z1360 27),Z2370,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,(R Z4130 u63 63),Z776,Z776⟩,(R Z1445 u91 91),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,Z897,Z1633,Z2693⟩,⟨⟨Z469,Z3945,Z469,Z469⟩,Z1060,(R u37 Z1876 37),(R u121 Z2944 121)⟩,⟨⟨Z632,Z4022,Z632,Z632⟩,Z1225,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3405⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z800,(R Z4157 u63 63),Z800,Z800⟩,Z1528,Z2541⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,Z915,(R u101 (R u65 Z1703 65) 101),Z2760⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,Z1122,Z1931,Z3166⟩,⟨⟨(R Z678 u30 30),Z4057,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u121 Z1271 121),(R (R Z2222 u111 111) u123 123),Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z840 65),Z1544,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3901,(R u71 Z366 71),(R u71 Z366 71)⟩,Z973,Z1765,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,Z1151,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z705,(R Z4076 u60 60),Z705,Z705⟩,Z1325,Z2349,Z3514⟩⟩,⟨⟨⟨Z183,Z3775,Z183,Z183⟩,Z875,Z1582,Z2636⟩,⟨⟨(R u65 Z422 65),Z3925,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1018,(R (R Z1842 u44 44) u52 52),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z593,Z4003,Z593,Z593⟩,Z1194,(R Z2061 u120 120),Z3338⟩,⟨⟨(R u71 Z748 71),(R Z4101 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u27 Z1365 27) u28 28),(R u106 Z2374 106),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,Z4142,Z782,Z782⟩,(R Z1470 u30 30),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R Z296 u69 69),Z3827,(R Z296 u69 69),(R Z296 u69 69)⟩,Z903,(R Z1654 u128 128),(R Z2699 u120 120)⟩,⟨⟨(R u106 Z476 106),Z3949,(R u106 Z476 106),(R u106 Z476 106)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1890 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z647 u69 69),Z4027,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1234 u120 120),Z2170,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z804,(R Z4165 u60 60),Z804,Z804⟩,Z1532,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u27 Z922 27),Z1728,(R u56 Z2766 56)⟩,⟨⟨Z500,Z3969,Z500,Z500⟩,Z1127,(R u101 Z1935 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z682,(R Z4062 u60 60),Z682,Z682⟩,Z1288,(R u37 Z2285 37),Z3477⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,(R u65 Z849 65),Z1550,Z2613⟩,⟨⟨(R u71 Z370 71),Z3907,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z995 u28 28) u52 52),Z1791,Z2806⟩,⟨⟨Z557,Z3988,Z557,Z557⟩,(R u71 Z1169 71),(R u56 Z2023 56),Z3319⟩,⟨⟨(R u7 Z714 7),Z4080,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1337 u122 122),Z2359,Z3521⟩⟩,⟨⟨⟨Z187,Z3782,Z187,Z187⟩,Z879,Z1594,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z431 65),Z3930,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1022,Z1847,(R u57 Z2919 57)⟩,⟨⟨(R Z597 u108 108),Z4007,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u56 Z1198 56),(R Z2086 u42 42),Z3353⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1432,Z2389,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z769,Z4116,Z769,Z769⟩,Z1437,Z2437⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,Z884,Z1614,Z2677⟩,⟨⟨Z446,(R Z3937 u63 63),Z446,Z446⟩,Z1032,(R Z1866 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z606,(R Z4014 u60 60),Z606,Z606⟩,Z1203,(R u121 Z2106 121),Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,Z4148,Z791,Z791⟩,Z1490,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,Z908,Z1659,(R u37 Z2716 37)⟩,⟨⟨(R u106 Z481 106),(R Z3957 u60 60),(R u106 Z481 106),(R u106 Z481 106)⟩,(R Z1100 u30 30),(R u37 Z1906 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z659,(R Z4033 u63 63),Z659,Z659⟩,(R u57 Z1245 57),(R Z2193 u44 44),Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z810,Z1537,Z2579⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u27 Z935 27),(R u106 Z1752 106),Z2771⟩,⟨⟨Z515,Z3975,Z515,Z515⟩,(R u7 Z1139 7),(R u101 Z1940 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z697,Z4067,Z697,Z697⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2329,Z3495⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,Z864,Z1556,(R Z2619 u52 52)⟩,⟨⟨(R u1 Z396 1),Z3913,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1007,Z1818,Z2850⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3994,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1177,(R u56 Z2031 56),Z3325⟩,⟨⟨(R u7 Z725 7),Z4090,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1355 27),(R u106 Z2367 106),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,(R Z4127 u60 60),Z773,Z773⟩,(R Z1441 u91 91),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,Z892,(R (R Z1630 u30 30) u64 64),Z2687⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,Z1050,(R Z1870 u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z628,Z4019,Z628,Z628⟩,Z1219,(R u106 Z2152 106),Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z797,Z4153,Z797,Z797⟩,(R Z1498 u125 125),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,Z912,(R u37 (R u1 Z1678 1) 37),(R u56 Z2755 56)⟩,⟨⟨(R u106 Z485 106),Z3961,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1112,(R u37 Z1912 37),(R u57 Z3123 57)⟩,⟨⟨(R Z675 u30 30),Z4053,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u57 Z1254 57),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3701,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z821 1),Z1541,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3898,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z964 u91 91),(R u106 Z1756 106),Z2797⟩,⟨⟨(R Z543 u91 91),Z3980,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z702,Z4072,Z702,Z702⟩,Z1319,Z2343,Z3509⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,Z869,(R u27 Z1565 27),Z2627⟩,⟨⟨(R u65 Z415 65),Z3919,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1015,(R (R Z1839 u44 44) u52 52),(R u56 Z2875 56)⟩,⟨⟨Z578,Z3999,Z578,Z578⟩,(R u56 Z1189 56),Z2055,Z3333⟩,⟨⟨(R u71 Z739 71),(R Z4098 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R u27 Z1362 27) u28 28),Z2371,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,(R Z4131 u63 63),Z777,Z777⟩,Z1447,(R (R Z2483 u108 108) u111 111)⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,Z899,Z1635,(R Z2694 u120 120)⟩,⟨⟨(R u106 Z470 106),Z3946,(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1879 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z635,Z4023,Z635,Z635⟩,(R Z1230 u120 120),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3408⟩⟩,⟨⟨⟨Z61,Z3656,Z61,Z61⟩,⟨Z801,(R Z4159 u60 60),Z801,Z801⟩,Z1529,Z2547⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,Z916,(R u101 (R u65 Z1704 65) 101),Z2762⟩,⟨⟨(R u27 Z496 27),Z3966,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1123,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z679,Z4058,Z679,Z679⟩,(R u121 Z1279 121),Z2276,Z3463⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z843 65),Z1545,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3902,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z992 u28 28) u52 52),Z1773,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4077,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1326,(R Z2351 u42 42),Z3515⟩⟩,⟨⟨⟨Z184,Z3776,Z184,Z184⟩,Z876,Z1583,Z2639⟩,⟨⟨(R u65 Z424 65),Z3926,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1019,(R (R Z1843 u44 44) u52 52),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z594 u108 108),Z4004,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u56 Z1195 56),Z2064,Z3339⟩,⟨⟨(R Z754 u111 111),(R Z4102 u63 63),(R Z754 u111 111),(R Z754 u111 111)⟩,(R (R u27 Z1366 27) u28 28),Z2375,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,(R Z4144 u60 60),Z785,Z785⟩,(R Z1471 u30 30),Z2488⟩,⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,Z904,(R Z1655 u128 128),(R u37 Z2703 37)⟩,⟨⟨Z477,Z3952,Z477,Z477⟩,Z1076,(R u101 Z1891 101),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4028,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1235,Z2187,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,(R (R Z4166 u60 60) u63 63),Z805,Z805⟩,Z1533,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z336 7),Z3876,(R u7 Z336 7),(R u7 Z336 7)⟩,Z924,(R Z1734 u42 42),(R u56 Z2767 56)⟩,⟨⟨(R u27 Z503 27),Z3970,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1128,(R u101 Z1936 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z684,Z4063,Z684,Z684⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2307 101),Z3479⟩⟩,⟨⟨⟨Z155,Z3752,Z155,Z155⟩,(R u65 Z851 65),Z1551,Z2614⟩,⟨⟨Z386,Z3908,Z386,Z386⟩,(R (R Z996 u28 28) u52 52),Z1799,(R u56 Z2807 56)⟩,⟨⟨(R Z567 u28 28),Z3989,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u71 Z1171 71),(R u56 Z2025 56),Z3321⟩,⟨⟨(R u7 Z716 7),Z4083,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1338 u122 122),(R u106 Z2361 106),Z3524⟩⟩,⟨⟨⟨Z188,Z3783,Z188,Z188⟩,Z880,Z1595,(R Z2645 u123 123)⟩,⟨⟨Z436,(R Z3933 u60 60),Z436,Z436⟩,Z1023,Z1850,(R u57 Z2920 57)⟩,⟨⟨(R Z598 u108 108),Z4009,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1199,(R u121 (R u106 Z2093 106) 121),Z3372⟩,⟨⟨Z762,Z4108,Z762,Z762⟩,Z1433,Z2395,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z4118,Z770,Z770⟩,Z1438,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z259,Z3792,Z259,Z259⟩,Z885,(R (R Z1627 u28 28) u30 30),Z2681⟩,⟨⟨Z451,(R Z3938 u63 63),Z451,Z451⟩,Z1038,Z1867,(R u57 Z2926 57)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,Z1209,(R u121 Z2109 121),Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,(R Z4150 u60 60),Z794,Z794⟩,(R Z1495 u125 125),(R u57 Z2503 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3835,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z909,(R u37 (R u1 Z1666 1) 37),Z2722⟩,⟨⟨(R u106 Z482 106),Z3958,(R u106 Z482 106),(R u106 Z482 106)⟩,(R Z1102 u30 30),(R u37 Z1909 37),(R u57 Z3110 57)⟩,⟨⟨Z663,Z4050,Z663,Z663⟩,(R u57 (R u27 Z1248 27) 57),(R Z2194 u44 44),Z3437⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,Z811,Z1538,Z2580⟩,⟨⟨(R u7 Z343 7),Z3895,(R u7 Z343 7),(R u7 Z343 7)⟩,Z940,(R u106 Z1753 106),Z2772⟩,⟨⟨Z523,(R Z3977 u60 60),Z523,Z523⟩,(R u7 Z1141 7),Z1957,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z699,Z4068,Z699,Z699⟩,Z1315,Z2332,Z3500⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,Z865,(R u27 Z1558 27),Z2621⟩,⟨⟨(R u1 Z398 1),Z3914,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1010,Z1819,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z573,(R Z3996 u60 60),Z573,Z573⟩,Z1182,Z2033,Z3327⟩,⟨⟨Z728,Z4091,Z728,Z728⟩,(R u27 Z1358 27),(R u106 Z2368 106),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z4128,Z774,Z774⟩,(R Z1443 u91 91),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z269 u5 5),Z3820,(R Z269 u5 5),(R Z269 u5 5)⟩,Z894,(R (R Z1631 u28 28) u64 64),Z2688⟩,⟨⟨(R Z462 u42 42),Z3942,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1051,(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨⟨Z629,Z4020,Z629,Z629⟩,Z1220,(R u106 Z2161 106),Z3401⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,(R Z4155 u60 60),Z798,Z798⟩,(R Z1499 u125 125),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z327 71),Z3854,(R u71 Z327 71),(R u71 Z327 71)⟩,Z913,(R u101 (R u65 Z1692 65) 101),(R u56 Z2757 56)⟩,⟨⟨(R u106 Z486 106),Z3962,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1115,(R u37 Z1913 37),(R u57 Z3124 57)⟩,⟨⟨(R Z676 u30 30),Z4054,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z823 1),Z1542,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3899,(R u71 Z364 71),(R u71 Z364 71)⟩,Z970,(R u106 Z1758 106),Z2798⟩,⟨⟨(R Z544 u91 91),Z3981,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z703,Z4073,Z703,Z703⟩,Z1320,Z2344,Z3510⟩⟩,⟨⟨⟨Z179,Z3764,Z179,Z179⟩,Z871,(R Z1577 u63 63),Z2630⟩,⟨⟨(R u65 Z418 65),Z3920,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1016,(R Z1840 u44 44),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z583,Z4001,Z583,Z583⟩,(R u56 Z1191 56),(R Z2058 u120 120),Z3335⟩,⟨⟨(R u71 Z742 71),Z4099,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u27 Z1363 27) u28 28),(R u106 Z2372 106),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,Z4140,Z778,Z778⟩,(R Z1468 u30 30),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,Z901,Z1637,(R Z2695 u120 120)⟩,⟨⟨Z472,Z3947,Z472,Z472⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1880 37),(R u57 Z3013 57)⟩,⟨⟨Z644,Z4024,Z644,Z644⟩,(R Z1231 u120 120),(R (R u106 Z2168 106) u122 122),Z3410⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z802,Z4160,Z802,Z802⟩,Z1530,Z2548⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3873,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z917,Z1712,(R u56 Z2764 56)⟩,⟨⟨Z497,Z3967,Z497,Z497⟩,Z1124,(R u101 Z1933 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z680,Z4059,Z680,Z680⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z845 65),Z1546,Z2594⟩,⟨⟨(R u71 Z368 71),Z3903,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z993 u52 52),Z1787,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,(R u71 Z1165 71),Z2011,Z3317⟩,⟨⟨(R u7 Z710 7),(R Z4078 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1328,(R u106 Z2356 106),Z3517⟩⟩,⟨⟨⟨Z185,Z3778,Z185,Z185⟩,Z877,Z1588,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z427 65),Z3927,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1020,(R (R Z1844 u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z595 u108 108),Z4005,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1196,(R u57 Z2076 57),Z3341⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,(R u27 Z1367 27),Z2379,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z787,Z4145,Z787,Z787⟩,(R Z1472 u30 30),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,Z905,(R Z1656 u128 128),(R u37 Z2710 37)⟩,⟨⟨Z478,Z3953,Z478,Z478⟩,Z1077,(R u101 Z1898 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,(R u57 (R u27 Z1239 27) 57),Z2189,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z807,(R Z4167 u63 63),Z807,Z807⟩,Z1534,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z338 7),Z3877,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u27 Z926 27),(R Z1737 u42 42),(R u56 Z2768 56)⟩,⟨⟨(R u27 Z505 27),Z3972,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1129,(R u101 Z1937 101),Z3204⟩,⟨⟨Z685,(R Z4064 u63 63),Z685,Z685⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3488⟩⟩,⟨⟨⟨Z156,Z3753,Z156,Z156⟩,(R u65 Z854 65),Z1553,(R Z2615 u52 52)⟩,⟨⟨Z387,Z3909,Z387,Z387⟩,Z999,Z1813,(R u56 Z2810 56)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3991,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u71 Z1172 71),(R u56 Z2028 56),Z3322⟩,⟨⟨(R u7 Z719 7),Z4087,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1339 u122 122),(R u106 Z2362 106),Z3525⟩⟩,⟨⟨⟨Z189,Z3784,Z189,Z189⟩,Z881,(R Z1600 u91 91),(R Z2646 u123 123)⟩,⟨⟨Z440,(R Z3934 u60 60),Z440,Z440⟩,Z1025,Z1856,(R u57 Z2922 57)⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,(R u56 Z1200 56),(R u121 (R u106 Z2096 106) 121),Z3373⟩,⟨⟨Z764,(R Z4111 u60 60),Z764,Z764⟩,Z1434,(R Z2406 u63 63),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,Z4120,Z771,Z771⟩,Z1439,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z261,Z3801,Z261,Z261⟩,Z887,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2682⟩,⟨⟨Z452,Z3939,Z452,Z452⟩,(R Z1046 u5 5),(R Z1868 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z615,(R Z4016 u63 63),Z615,Z615⟩,Z1210,(R u106 Z2148 106),Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,Z4151,Z795,Z795⟩,(R Z1496 u125 125),Z2511⟩,⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,Z910,(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨Z483,(R Z3959 u63 63),Z483,Z483⟩,Z1105,(R u37 Z1910 37),(R u57 Z3111 57)⟩,⟨⟨Z665,Z4051,Z665,Z665⟩,(R u57 (R u27 Z1250 27) 57),(R Z2195 u44 44),Z3439⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,(R u1 Z814 1),Z1539,Z2583⟩,⟨⟨Z360,Z3896,Z360,Z360⟩,Z947,Z1754,Z2773⟩,⟨⟨Z526,Z3978,Z526,Z526⟩,(R u7 Z1143 7),(R u37 (R u7 Z1962 7) 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z700,Z4069,Z700,Z700⟩,Z1316,Z2333,Z3501⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,Z866,(R u27 Z1559 27),Z2623⟩,⟨⟨(R u1 Z402 1),Z3915,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1011,Z1825,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z574,Z3997,Z574,Z574⟩,Z1184,Z2048,Z3328⟩,⟨⟨(R u71 Z733 71),Z4092,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1359 27),Z2369,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,Z4129,Z775,Z775⟩,(R Z1444 u91 91),Z2476⟩,⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,Z895,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2689⟩,⟨⟨Z467,Z3944,Z467,Z467⟩,Z1054,(R u37 Z1874 37),(R u121 Z2943 121)⟩,⟨⟨Z631,Z4021,Z631,Z631⟩,Z1222,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z799,Z4156,Z799,Z799⟩,Z1527,(R Z2537 u117 117)⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,Z914,(R u101 (R u65 Z1698 65) 101),Z2758⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,Z1117,(R u37 Z1914 37),Z3158⟩,⟨⟨(R Z677 u30 30),Z4055,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u121 Z1270 121),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z833,Z1543,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3900,(R u71 Z365 71),(R u71 Z365 71)⟩,Z971,Z1761,Z2799⟩,⟨⟨(R Z545 u91 91),Z3983,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z704,Z4074,Z704,Z704⟩,Z1322,Z2345,Z3512⟩⟩,⟨⟨⟨Z181,Z3773,Z181,Z181⟩,Z873,Z1581,Z2632⟩,⟨⟨(R u65 Z421 65),Z3924,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1017,(R Z1841 u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z584,Z4002,Z584,Z584⟩,Z1193,(R Z2060 u120 120),Z3337⟩,⟨⟨(R u71 Z745 71),Z4100,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u27 Z1364 27) u28 28),(R u106 Z2373 106),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,Z4141,Z780,Z780⟩,(R Z1469 u30 30),(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,Z902,Z1638,(R Z2696 u120 120)⟩,⟨⟨(R u106 Z473 106),Z3948,(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R Z1074 u69 69) u117 117),(R u37 (R Z1888 u5 5) 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z646 u69 69),Z4026,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1233 u120 120),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z803,(R Z4161 u63 63),Z803,Z803⟩,Z1531,Z2560⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,(R u27 Z919 27),Z1724,(R u56 Z2765 56)⟩,⟨⟨(R u27 Z499 27),Z3968,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1126,(R u101 Z1934 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,(R Z1282 u91 91),(R u37 Z2284 37),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z847 65),Z1547,Z2607⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z994 u28 28) u52 52),Z1788,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z551,Z3987,Z551,Z551⟩,(R u71 Z1167 71),Z2022,Z3318⟩,⟨⟨(R u7 Z713 7),Z4079,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1336 u122 122),Z2358,Z3519⟩⟩,⟨⟨⟨Z186,Z3780,Z186,Z186⟩,Z878,Z1589,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z430 65),Z3928,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1021,Z1845,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z596 u108 108),Z4006,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u56 Z1197 56),(R u57 Z2080 57),Z3351⟩,⟨⟨Z759,Z4106,Z759,Z759⟩,Z1431,Z2383,Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z788,(R Z4146 u63 63),Z788,Z788⟩,Z1476,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z314 7),Z3830,(R u7 Z314 7),(R u7 Z314 7)⟩,Z906,(R Z1657 u128 128),(R u37 Z2712 37)⟩,⟨⟨(R u106 Z479 106),Z3954,(R u106 Z479 106),(R u106 Z479 106)⟩,(R Z1097 u30 30),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z653,(R Z4031 u60 60),Z653,Z653⟩,(R u57 Z1242 57),Z2190,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,Z1535,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u27 Z928 27),(R u106 Z1749 106),(R u56 Z2769 56)⟩,⟨⟨(R u27 Z509 27),Z3973,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u7 Z1135 7),(R u101 Z1938 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z690,Z4065,Z690,Z690⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),Z3489⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,(R u65 Z856 65),(R u27 Z1554 27),(R Z2616 u52 52)⟩,⟨⟨(R u1 Z389 1),Z3910,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1001,Z1814,(R u56 Z2813 56)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3992,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u71 Z1174 71),Z2029,Z3323⟩,⟨⟨(R u7 Z722 7),Z4088,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1340 u122 122),Z2365,Z3528⟩⟩,⟨⟨⟨Z190,Z3786,Z190,Z190⟩,Z882,(R Z1604 u91 91),Z2675⟩,⟨⟨Z441,Z3935,Z441,Z441⟩,Z1028,Z1860,(R u57 Z2923 57)⟩,⟨⟨Z602,Z4011,Z602,Z602⟩,(R u56 Z1201 56),(R u121 (R u106 Z2100 106) 121),Z3382⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,Z1435,(R Z2408 u63 63),Z3577⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
