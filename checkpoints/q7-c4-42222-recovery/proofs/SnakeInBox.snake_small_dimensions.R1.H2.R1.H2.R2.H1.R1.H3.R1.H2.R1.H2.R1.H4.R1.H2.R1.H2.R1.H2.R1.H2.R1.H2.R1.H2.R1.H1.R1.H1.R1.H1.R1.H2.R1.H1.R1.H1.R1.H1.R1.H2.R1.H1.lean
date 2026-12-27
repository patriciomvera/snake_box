import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 175926223028256) (lf 13208400242012121219110)) (node (node (lf 9887797121271134789636) (lf 15033171975) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8412526037914533249156) (lf 14027432133) (lf 202317522141232)) (node (node (lf 46730922074117) (lf 98967589650476) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 12618104419007622332438) (lf 3195149)) (node (node (lf 972865490711117960) (lf 123158187999296) (lf 972865490711117960) (lf 972865490711117960)) (lf 169328347856916) (lf 139103053717709) (lf 3244351))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (lf 2885984291) (lf 1614019) (lf 136904835915945)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 6715398561535624495238) (lf 6510223437) (lf 15168323762)) (node (node (lf 117108257235077) (lf 12215287860) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 136904298930389) (lf 3408153)) (node (node (lf 981886983952621714) (lf 2031683) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465887019158) (lf 1585320401457348688) (lf 3375433))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 29139809902627) (lf 1026937276964839618) (lf 7315693645)) (node (node (lf 11879456909) (lf 12215091228) (lf 11879456909) (lf 11879456909)) (lf 792726454291169416) (lf 14698586323) (lf 208915598884972)) (node (node (lf 87421443301523) (lf 12886392896) (lf 87421443301523) (lf 87421443301523)) (lf 3288702993) (lf 120960977617050) (lf 3359011)) (node (node (lf 2214846491) (lf 2080847) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 6913024035) (lf 3424597))) (node (node (node (lf 1677860873) (lf 12080701492) (lf 1677860873) (lf 1677860873)) (lf 125905424130211) (lf 647245) (lf 138554371571884)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 102266259726498) (lf 119311307530389) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 12482895930) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959857203) (lf 68725718491165) (lf 3326251)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 125909316706469) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938201) (lf 106115691323553) (lf 131407277777123)) (node (node (lf 112711552868493) (lf 15435874311) (lf 112711552868493) (lf 112711552868493)) (lf 25841275035683) (lf 15906480325) (lf 974931)) (node (node (lf 46732801122309) (lf 11543273516) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 119311441649815) (lf 3211535)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 9298167940976811344076) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (lf 87650737709102135901454371) (lf 1613893) (lf 136355080093864)) (node (node (lf 1695903) (lf 10201194520) (lf 1695903) (lf 1695903)) (lf 1384489) (lf 6510223377) (lf 2040040)) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 1117015867454570708) (lf 3522841)) (node (node (lf 10478164982626875768844) (lf 2080835) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1531963) (lf 1585320401323032608) (lf 3490121))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 29140078370853) (lf 1630279) (lf 7315497005)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 1044931881915941000) (lf 14698569875) (lf 16980476124)) (node (node (lf 100615985488019) (lf 1695926) (lf 100615985488019) (lf 100615985488019)) (lf 4362477585) (lf 53332555816989) (lf 3211559)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 15504007331) (lf 3359063))) (node (node (node (lf 84122371432581) (lf 12483354682) (lf 84122371432581) (lf 84122371432581)) (lf 99517413531813) (lf 876635) (lf 7449927727)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 11068532859376786292748) (lf 990910679573217476) (lf 3285391)) (node (node (lf 1261025489527668744) (lf 123157785346106) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12282405043) (lf 123709890978005) (lf 3522861)) (node (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 1062977070778040516) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 106113677861009) (lf 106115624206496) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 16912539772) (lf 918828891648401540) (lf 918828891648401540)) (lf 10847144907794593103878) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 118761685827734) (lf 3326223)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 99517749035156) (lf 9298167940976408625308) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3228023) (lf 10000343173) (lf 10000343173)) (lf 15235063971) (lf 5704818693) (lf 1941613)) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (lf 1333091880732508168) (lf 1728595) (lf 16712007896)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288719405) (lf 6376104027) (lf 3326235)) (node (node (lf 121506572230797) (lf 14362001487) (lf 121506572230797) (lf 121506572230797)) (lf 11585104751532957843482) (lf 123709823778976) (lf 3244363))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (lf 55528894308389) (lf 1035941177349128326) (lf 68726792233005)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 46734814781461) (lf 16980476124)) (node (node (lf 7895918115861830975622) (lf 15302312036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783081) (lf 53332555767885) (lf 3408169)) (node (node (lf 10805829783) (lf 17047388244) (lf 10805829783) (lf 10805829783)) (lf 106115691405495) (lf 1603340847750594628) (lf 3490135))) (node (node (node (lf 684626317392527492) (lf 1105987) (lf 684626317392527492) (lf 684626317392527492)) (lf 125906229469349) (lf 1794243) (lf 131407076245678)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 130303739125925) (lf 990910679573102740) (lf 3416479)) (node (node (lf 119307817394327) (lf 138550948364346) (lf 119307817394327) (lf 119307817394327)) (lf 12550856883) (lf 121510733455517) (lf 3424565)) (node (node (lf 53328528744465) (lf 16644882534) (lf 53328528744465) (lf 53328528744465)) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 565315) (lf 1071984270166769830)) (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 127005338443943) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 86321931657349) (lf 126455380754476) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 119311441764505) (lf 3178773)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 100617327796375) (lf 12913153249393756454942) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 97926681115943859833552900) (lf 68726792478821)) (node (node (lf 5436088337) (lf 17046896664) (lf 5436088337) (lf 5436088337)) (lf 128104984289447) (lf 6107619411) (lf 8255266875)) (node (node (lf 47830433718291) (lf 16644472884) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 3178785)) (node (node (lf 990879889489084564) (lf 2031695) (lf 990879889489084564) (lf 990879889489084564)) (lf 105015911211163) (lf 6913040483) (lf 3457357))) (node (node (node (lf 13745036271621) (lf 11275395112) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275589) (lf 1477224662940811272) (lf 139104127393965)) (node (node (lf 5570256915) (lf 16644276252) (lf 5570256915) (lf 5570256915)) (lf 102816082665643) (lf 1531270608053633044) (lf 17114710206)) (node (node (lf 18143619768341) (lf 2080950) (lf 18143619768341) (lf 18143619768341)) (lf 106114751733905) (lf 53332555702301) (lf 3522857)) (node (node (lf 12819095703) (lf 16644751446) (lf 12819095703) (lf 12819095703)) (lf 106115691372719) (lf 1603340847750348836) (lf 3244381))) (node (node (node (lf 24740957921293) (lf 14227767303) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 5167947789) (lf 202317522370640)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 65427317907479) (lf 3547567)) (node (node (lf 720660063086346376) (lf 12885549120) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 123709890928797) (lf 3359035)) (node (node (lf 88521357631641) (lf 2081016) (lf 88521357631641) (lf 88521357631641)) (lf 1581121) (lf 65428391780391) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 1441187619047604256) (lf 13208400238163494748198)) (node (node (lf 86321394720901) (lf 15033491552) (lf 86321394720901) (lf 86321394720901)) (lf 8412526040113556504708) (lf 14832771277) (lf 202317387923504)) (node (node (lf 46732801155093) (lf 12215222316) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 12618104422856248573974) (lf 3244301)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 121510330736797) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 6644080675) (lf 1630403) (lf 136904835899561)) (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (lf 8486285992611741450374) (lf 663629) (lf 7986798679)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 123709622493337) (lf 3424537)) (node (node (lf 1286173) (lf 2031811) (lf 1286173) (lf 1286173)) (lf 100617260679318) (lf 12986944728738600452128) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969251) (lf 954875284410613892) (lf 7315693613)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957412) (lf 14295916691) (lf 208915598884956)) (node (node (lf 100615582834835) (lf 1491011) (lf 100615582834835) (lf 100615582834835)) (lf 35737416572945) (lf 1810525) (lf 3457315)) (node (node (lf 4228128799) (lf 2080975) (lf 4228128799) (lf 4228128799)) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3473749))) (node (node (node (lf 2751602697) (lf 1490951) (lf 2751602697) (lf 2751602697)) (lf 99517413499043) (lf 630851) (lf 1957999)) (node (node (lf 14161191059) (lf 12215189544) (lf 14161191059) (lf 14161191059)) (lf 1417261) (lf 121510330785941) (lf 3227907)) (node (node (lf 1261025489527685140) (lf 13893058618) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187619) (lf 105180088500219139439820828) (lf 3391789)) (node (node (lf 53330676293663) (lf 16644833376) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309487) (lf 130307766132933) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 106115624206496) (lf 128108608643239)) (node (node (lf 95118293049477) (lf 2031623) (lf 95118293049477) (lf 95118293049477)) (lf 56627600613411) (lf 13758931085) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 118761685926086) (lf 3244303)) (node (node (lf 50031738740763) (lf 17047224384) (lf 50031738740763) (lf 50031738740763)) (lf 12148162724) (lf 8265136760400524181660) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 5704884293) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920688686960707141640) (lf 663569) (lf 2040024)) (node (node (lf 117110136283269) (lf 12080242740) (lf 117110136283269) (lf 117110136283269)) (lf 8781505959783715651750) (lf 1008925627905638552) (lf 3195163)) (node (node (lf 88521223397525) (lf 2080963) (lf 88521223397525) (lf 88521223397525)) (lf 11584834533905444192282) (lf 123709890961569) (lf 3539273))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 24741763391493) (lf 6912925767) (lf 68726792429645)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 8043744303020015894674) (lf 2072812)) (node (node (lf 118209782145171) (lf 14228570196) (lf 118209782145171) (lf 118209782145171)) (lf 91880723694654925561987088) (lf 68725718605909) (lf 3227943)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 1035953273856082082) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 12885426183) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11068532859376786243596) (lf 990910679573217428) (lf 3293443)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 139103322218715) (lf 3178801)) (node (node (lf 53328528777233) (lf 16644866148) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866527) (lf 1062977070778040484) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 106115624206496) (lf 1071984270166999238)) (node (node (lf 139271) (lf 2080775) (lf 139271) (lf 139271)) (lf 100616656707747) (lf 663631) (lf 811091)) (node (node (lf 99516339626131) (lf 117659287601196) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 118211594469526) (lf 3457297)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 12148048020) (lf 53332690034775) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 11476983971) (lf 6778560517) (lf 7315742821)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (lf 1333091880732491784) (lf 5839167571) (lf 8389615723)) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622121) (lf 6241869907) (lf 3440925)) (node (node (lf 121506840682645) (lf 15033172047) (lf 121506840682645) (lf 121506840682645)) (lf 11585104749883086422042) (lf 123709555343520) (lf 3260747))) (node (node (node (lf 1368199) (lf 10469212167) (lf 1368199) (lf 1368199)) (lf 55528088969221) (lf 4765294601) (lf 139104127590605)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 58827831894059) (lf 51132995510293) (lf 2089198)) (node (node (lf 7896026202252887867526) (lf 15436529766) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106114751766697) (lf 68725987057749) (lf 3424553)) (node (node (lf 12819112095) (lf 123159664394326) (lf 12819112095) (lf 12819112095)) (lf 106115691405487) (lf 1603340847750594596) (lf 3539287))) (node (node (node (lf 756683911430455428) (lf 1597575) (lf 756683911430455428) (lf 756683911430455428)) (lf 125905424130181) (lf 119860593524930) (lf 139654017433774)) (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125901) (lf 1761367) (lf 3449251)) (node (node (lf 119307280507017) (lf 17047175226) (lf 119307280507017) (lf 119307280507017)) (lf 12282388643) (lf 139103053766813) (lf 3473717)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751483038) (lf 1892455) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (lf 8265006124671624741008) (lf 581699) (lf 1071983720075411622)) (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875314855) (lf 1695943) (lf 1859795)) (node (node (lf 99516339658901) (lf 16644407340) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 136904298930391) (lf 3211543)) (node (node (lf 120409073868947) (lf 15301640259) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 12913148743045081579550) (lf 3342661))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 8338730055520019054755) (lf 125908377247941) (lf 59930565189677)) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (lf 128104447402121) (lf 5839151123) (lf 8255135803)) (node (node (lf 47830836387863) (lf 138550545711156) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 14832853203) (lf 3244321)) (node (node (lf 990879889489084556) (lf 2031823) (lf 990879889489084556) (lf 990879889489084556)) (lf 102816351084699) (lf 7181475939) (lf 3227987))) (node (node (node (lf 22541666164741) (lf 11543085063) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 180324605132808) (lf 138554371768524)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 12544200348022960848916) (lf 17114710206)) (node (node (lf 13745439023113) (lf 105565599039546) (lf 13745439023113) (lf 13745439023113)) (lf 797232803100295312) (lf 68725987057693) (lf 3195179)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 130307766132963) (lf 3277149))) (node (node (node (lf 24740957888517) (lf 14228185172) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436549) (lf 7315628109) (lf 202317522370608)) (node (node (lf 29139004497941) (lf 16644374568) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907596) (lf 65426780905495) (lf 3383707)) (node (node (lf 972865490711134356) (lf 13893107776) (lf 972865490711134356) (lf 972865490711134356)) (lf 1482805) (lf 139103322218701) (lf 3391803)) (node (node (lf 106113677910173) (lf 17047715964) (lf 106113677910173) (lf 106113677910173)) (lf 35738356162593) (lf 61029808136231) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (lf 88521223381137) (lf 1441187619047604256) (lf 13208400242012120989734)) (node (node (lf 95117487743109) (lf 15301640199) (lf 95117487743109) (lf 95117487743109)) (lf 8412526040113757855876) (lf 15906513101) (lf 1007735)) (node (node (lf 29139004465157) (lf 102266124582956) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 103367511432038389123694614) (lf 3326221)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 139103053717661) (lf 3326271))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 1728707) (lf 136355080093924)) (node (node (lf 1433735) (lf 10201096216) (lf 1433735) (lf 1433735)) (lf 8486322024707362447494) (lf 6510223437) (lf 205616661184598)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 136903762026649) (lf 3473689)) (node (node (lf 51129237020685) (lf 16912449603) (lf 51129237020685) (lf 51129237020685)) (lf 104465886920854) (lf 1585320401457348640) (lf 3424585))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 29140078338083) (lf 1026932878448541828) (lf 8389501005)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 1044928033423917192) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 100615985504407) (lf 1597622) (lf 100615985504407) (lf 100615985504407)) (lf 4362477609) (lf 53332555817045) (lf 3178789)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 15504023779) (lf 3490133))) (node (node (node (lf 2751668233) (lf 1491079) (lf 2751668233) (lf 2751668233)) (lf 125905692565667) (lf 745551) (lf 7449960551)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 11068262641749675245580) (lf 121510599237781) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 116560715481146) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187603) (lf 105181121531399715726917660) (lf 3440941)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 130307766132901) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 12953567408) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 2031751) (lf 112710479093893) (lf 112710479093893)) (lf 56628003282983) (lf 15906611405) (lf 1007715)) (node (node (lf 86321931657363) (lf 11543371820) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 118761685926038) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 1597519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148162708) (lf 9298167940976811344028) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 11476967587) (lf 6778626117) (lf 7315742763)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 1333091880732508196) (lf 6510223377) (lf 16712007896)) (node (node (lf 6641530511650192507012) (lf 13893009460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 1117015867454570648) (lf 3244315)) (node (node (lf 88521223397517) (lf 14227767375) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957909034) (lf 123709823844560) (lf 3162443))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 55528357437477) (lf 98531217821735768159698950) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 1744981) (lf 2072796)) (node (node (lf 118209782210711) (lf 14362787926) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 51133398294557) (lf 3326247)) (node (node (lf 6375858207) (lf 16644735060) (lf 6375858207) (lf 6375858207)) (lf 1432179870104141854) (lf 1876069) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 12886007872) (lf 92919001325701) (lf 92919001325701)) (lf 125905692598437) (lf 1679555) (lf 140203773452463)) (node (node (lf 1220629) (lf 11274936360) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 972894631594852500) (lf 3326211)) (node (node (lf 119307280507029) (lf 126456320278586) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 123709890977949) (lf 3375413)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833775) (lf 1044961022799544484) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 12953452704) (lf 1071984270166999206)) (node (node (lf 647185) (lf 2080903) (lf 647185) (lf 647185)) (lf 127004935774371) (lf 647239) (lf 811059)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 123709622509781) (lf 3490067)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841255) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (lf 12013854883) (lf 55531042086981) (lf 8389501035)) (node (node (lf 5435957257) (lf 16644243480) (lf 5435957257) (lf 5435957257)) (lf 92919941079177) (lf 6107603027) (lf 8389615707)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 6241869851) (lf 3490077)) (node (node (lf 720662262378037388) (lf 15301640271) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178124557991190806554) (lf 1013430876934635680) (lf 3293515))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (lf 29140078338053) (lf 5436383241) (lf 139104127590573)) (node (node (lf 5570207763) (lf 125354795368476) (lf 5570207763) (lf 5570207763)) (lf 10994736874783114616866) (lf 1531274456545771588) (lf 17114710206)) (node (node (lf 7896026205551422750854) (lf 2031798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318390276241) (lf 53332555767837) (lf 3457321)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 1603336999258325028) (lf 3359067))) (node (node (node (lf 756688309476966532) (lf 1105999) (lf 756688309476966532) (lf 756688309476966532)) (lf 99517413499013) (lf 5436448837) (lf 7449976913)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 130304007577765) (lf 65427317907527) (lf 3482023)) (node (node (lf 88520954912905) (lf 12885450816) (lf 88520954912905) (lf 88520954912905)) (lf 12282388627) (lf 123709890928845) (lf 3506485)) (node (node (lf 53330676293649) (lf 17047535718) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588483047582) (lf 61029808365607) (lf 3228003)))) (node (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 680003) (lf 136904835916005)) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (lf 127005875298467) (lf 1958095) (lf 1859763)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 123709622509721) (lf 3277079)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 1843297) (lf 3260743))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 117111747289221) (lf 68726792478765)) (node (node (lf 82209907429036952849055752) (lf 94568469331996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128104984289445) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 10256524826167014998022) (lf 17047126068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3288703017) (lf 14832853147) (lf 3277089)) (node (node (lf 990878240020267148) (lf 16912449615) (lf 990878240020267148) (lf 990878240020267148)) (lf 104466155454634) (lf 6778806307) (lf 3375445))) (node (node (node (lf 1677795333) (lf 11543830572) (lf 1677795333) (lf 1677795333)) (lf 95119098552483) (lf 180325276237832) (lf 138554371768492)) (node (node (lf 10134659219) (lf 17046929436) (lf 10134659219) (lf 10134659219)) (lf 95669055742114) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 18143619768329) (lf 12482797626) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912512144) (lf 68725718556749) (lf 3244331)) (node (node (lf 35736342749213) (lf 17047404630) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117047) (lf 128108474425509) (lf 3342685))) (node (node (node (lf 42334217805837) (lf 14362001415) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855906) (lf 6241755149) (lf 1657385143260282928)) (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 1062944631225090188) (lf 12618104422856248672326) (lf 3178761)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (lf 29140480991253) (lf 123709890863261) (lf 3440955)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 65427854647335) (lf 3424613))))) (node (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (lf 106113677893785) (lf 175926222913568) (lf 108203214782563297027211302)) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 14832738501) (lf 974947)) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 119311441748119) (lf 3162383)) (node (node (lf 32437539397651) (lf 16644571200) (lf 32437539397651) (lf 32437539397651)) (lf 169328347742228) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 6644129827) (lf 1859779) (lf 128108541542568)) (node (node (lf 1433759) (lf 13087473688) (lf 1433759) (lf 1433759)) (lf 8486322024707295297670) (lf 794705) (lf 16712007896)) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 136904298930329) (lf 3490073)) (node (node (lf 10478164982626875818004) (lf 16913031292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 855784546461073558) (lf 1585320401457250336) (lf 3457353))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 55528894275619) (lf 1026937276495052932) (lf 8389500973)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957384) (lf 14430134419) (lf 208915598770268)) (node (node (lf 118209782161559) (lf 1491023) (lf 118209782161559) (lf 118209782161559)) (lf 3288670225) (lf 68725987057755) (lf 3227941)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 15369789603) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 12482723847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125906229436579) (lf 876623) (lf 7449960495)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 11068532859376786292772) (lf 119311307415701) (lf 3260675)) (node (node (lf 1261025489527685128) (lf 117660227125306) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840803) (lf 105181121517887267174711324) (lf 3457325)) (node (node (lf 53328528777241) (lf 17047486560) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 130307497435301) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 12953567392) (lf 131407277777063)) (node (node (lf 112711552966797) (lf 16912449543) (lf 112711552966797) (lf 112711552966797)) (lf 10846892702916925472774) (lf 14832738445) (lf 1007699)) (node (node (lf 99516071190675) (lf 13892943916) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 972895731106496662) (lf 3293455)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 99517749035156) (lf 9298167940976811278492) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3211639) (lf 4630814725) (lf 4630814725)) (lf 12013838499) (lf 6778691653) (lf 7449960547)) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (lf 1333088032240467976) (lf 123709085556881) (lf 16712007896)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 26941189365801) (lf 1794139) (lf 3277083)) (node (node (lf 121506840682651) (lf 14228774996) (lf 121506840682651) (lf 121506840682651)) (lf 11585104751532957909018) (lf 123709823844512) (lf 3195211))) (node (node (node (lf 1122439) (lf 10200743943) (lf 1122439) (lf 1122439)) (lf 29139809902597) (lf 963883583311200390) (lf 59930162339885)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 32438613270563) (lf 51132995624981) (lf 16980476124)) (node (node (lf 6715326495144419672198) (lf 15033876576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783085) (lf 68725718605853) (lf 3375401)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 1432179320012783646) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 92919001391241) (lf 1597447) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 1794253) (lf 139654017630414)) (node (node (lf 15944596496403) (lf 13892911144) (lf 15944596496403) (lf 15944596496403)) (lf 97318390292621) (lf 990909030104334484) (lf 3350935)) (node (node (lf 88520954929289) (lf 16644522042) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 139103053766869) (lf 3391797)) (node (node (lf 35736342700049) (lf 17047519332) (lf 35736342700049) (lf 35736342700049)) (lf 140200551833759) (lf 1062975421309026468) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1597507) (lf 1044962122311188646)) (node (node (lf 647199) (lf 85772107743256) (lf 647199) (lf 647199)) (lf 100617059377319) (lf 778319) (lf 679987)) (node (node (lf 117110136283283) (lf 125355869110316) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 136903762043093) (lf 3522835)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841239) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (lf 15235080355) (lf 55531042021381) (lf 7315742765)) (node (node (lf 3288604689) (lf 138548666662936) (lf 3288604689) (lf 3288604689)) (lf 128104447402149) (lf 5704933395) (lf 8389615675)) (node (node (lf 17044108140563) (lf 126455917625396) (lf 17044108140563) (lf 17044108140563)) (lf 4362477615) (lf 6376087579) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 15435874383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911276699) (lf 1859683) (lf 3342667))) (node (node (node (lf 1122313) (lf 11274616839) (lf 1122313) (lf 1122313)) (lf 55528894341157) (lf 180325276237892) (lf 130307497500845)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318601250) (lf 1531274456545771540) (lf 2089150)) (node (node (lf 1253401) (lf 16912924796) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 68725987057741) (lf 3506473)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 13134568224772871192612) (lf 3490139))) (node (node (node (lf 1155085) (lf 1695879) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 6241755205) (lf 7315529777)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 792728653582860428) (lf 52232641372183) (lf 3514795)) (node (node (lf 119307817394325) (lf 13087801408) (lf 119307817394325) (lf 119307817394325)) (lf 12550824099) (lf 139103322218709) (lf 3522869)) (node (node (lf 87046200935750735069642768) (lf 16913465468) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9371806279240076607646) (lf 65428391780423) (lf 3309923)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 811075) (lf 128108608659625)) (node (node (lf 1302673) (lf 12215058456) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 1712209) (lf 1728691)) (node (node (lf 99516071190661) (lf 17047060524) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 136903762043033) (lf 3375385)) (node (node (lf 981886983952629915) (lf 15435874371) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465887019174) (lf 53332690051105) (lf 3342663))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 125908377182341) (lf 8389501029)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (lf 128104447385737) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 10256777031044682629126) (lf 12483739706) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362477613) (lf 14698569883) (lf 3326241)) (node (node (lf 990879889489035404) (lf 16913129596) (lf 990879889489035404) (lf 990879889489035404)) (lf 104466155454618) (lf 7181492323) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 12080021511) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 180325276221448) (lf 130307430383788)) (node (node (lf 10403094675) (lf 94569274638376) (lf 10403094675) (lf 10403094675)) (lf 102266259734699) (lf 119311307530437) (lf 3187075)) (node (node (lf 18143619751945) (lf 13087752250) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 68725718556701) (lf 3309867)) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 130307497681093) (lf 3211615))) (node (node (node (lf 9887797112474236461060) (lf 14362402902) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412490009117514285188) (lf 100344827939109294114897932) (lf 1657385143260282928)) (node (node (lf 29138736029701) (lf 17047027752) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693858444) (lf 12618104422856248672278) (lf 3178765)) (node (node (lf 972865490711134344) (lf 117660629778496) (lf 972865490711134344) (lf 972865490711134344)) (lf 169328347856932) (lf 139103322218653) (lf 3522875)) (node (lf 106113677910169) (lf 175926223028272) (lf 13208400242012121219142) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16924fec33f07fd 0x13522a4c5490b26 0x25ac4b289ff885e 0x8340fe80aa9403) (w 0xee61dc82fa9407 0x1dae383883b0ed5 0x1b02502c8430edd 0x1bcc3b84a078d6e)) (q (w 0x282e2bb86c89413 0x11ac37188330f61 0x2841f84a0d8012 0x210c3df4a0f813e) (w 0x1e4e37c87929423 0x144a509c7c707fa 0xd841bf4a15898a 0x286640f87fe942f))) (q (q (w 0x28762e98a1b8ee6 0x24371c6e50dc5 0x1b8441e87088dcb 0x61450fc0090136) (w 0x6a40d3807b030e 0x288641c878c8353 0x9fa511c2310b95 0x2012512c00d002e)) (q (w 0x28a63fc8a27909a 0x2102515c5250d55 0x28be3c58a2d9086 0x1e2a518c4010d86) (w 0x28bc2004a339086 0x28c60f98a30946b 0x1f1251bc3610701 0x28244224a398dee)))) (q (q (q (w 0xd8436283811477 0x28fe128837e947b 0xdfa520c42909b1 0x9241bf4a4384ae) (w 0x26c3778710948b 0xbfa3cfc79f0e23 0x4a41c84a47810e 0x292e41286989493)) (q (w 0x1b0a526c2130155 0x28e43ba4a4f8abe 0x2094426883e94a3 0x1b5a412c6990d86) (w 0x18c43604a5387ba 0x295e421872094ab 0x12fc2854a598ede 0x297637c877694b7))) (q (q (w 0x297e2be856d08e5 0x1a82530c6310d95 0x16143684a638982 0x299e0f2840694cb) (w 0x17aa534c3690741 0x45c1c64a6b8c46 0x28b440c4a6d86de 0x29c63c5840694df)) (q (w 0x2104539c8430fd1 0x1ab253bc5a514eb 0x1fc43f74a798a4a 0x101a53dc7910fdf) (w 0x18743544a7d945e 0x2a062ee86a094ff 0xf1c36b4a838d52 0x2a1e2c286cc950b))))) (q (q (q (q (w 0x1a82544c57909d5 0x137c2f64a8b8b8e 0x7640a84a8d8d36 0x1982547c39f0746) (w 0x20f43d74661891a 0x2a4604d846b0e12 0x213440b4a938cca 0x2a5e11886a0952b)) (q (w 0x1aaa54cc4e50d99 0x176c3504a9b8a2e 0x1ac631186b0953b 0x7254fc61d0d4d) (w 0x1ff24afc95f10d2 0x175c3b287fd9072 0x130c0754aa185d6 0x21ec4d780aa9547))) (q (q (w 0x26464c8801c954b 0x1d6a553c6550da1 0x28143c5475b907a 0x2aae32a86ca9553) (w 0x1efa519ca330ff5 0x2ab62d48a7394e6 0xe32557c8390ec9 0x1dc2558c36f021e)) (q (w 0x210c3b14aaf955e 0x1caa559c78b0ec7 0x150c367472b907a 0x1bc43f485a8956b) (w 0x2ae625984d8956f 0x13aa55dc6f30fd5 0xf5c36b4abd8982 0x2b061b6838a957f)))) (q (q (q (w 0x1fea561c25f0715 0x2b1e40c8ac59086 0x2b2e3418ac98bb2 0x1d9a566c3510155) (w 0x2b3e4238767903e 0x1dca39bc6f90e6d 0xdcc1d14ad18dea 0x74c0554ad38526)) (q (w 0xe7256bc31b15ab 0xe9256cc29306e6 0x1a0a56dc29707b2 0x207c3e14add9032) (w 0xf540554adf8ffe 0x1bdc3ba838687ab 0x17523e2c4d90f8a 0xf7436a4ae19436))) (q (q (w 0x1bd43b9838495c7 0x207c4234ae58ffe 0xbac56786c095cf 0x2ba61ba83a0959f) (w 0x1b0a575c68f0d85 0x2bbe2af8aed8d6e 0x29c2578ca290c05 0x20443ce46f18de2)) (q (w 0x1bc6378876e8f3b 0x1b5c4f3476f870e 0x2bce14d82c494e3 0x2bd624484870d91) (w 0x2ad257bc3ef0741 0x2aa41c34af98c62 0x2bf6131838a95f7 0x17a257fc2630721)))))) (q (q (q (q (q (w 0x1dcc1c345e98b8a 0xb12580c7ff0dea 0xc840554b0384c2 0xde41bb801c960b) (w 0x2c265288384960f 0x2aa585ca5109b1 0xf441d04b0d852e 0x201654a8804961f)) (q (w 0xb2254ac5530b51 0x2aa588c2c70456 0x103c589c3df07c2 0x2c5e2bf86cc962b) (w 0xb94175862d05ad 0x2c6632686c685af 0x2c6e14b83e30739 0x27e258ec3e70741))) (q (q (w 0xd340554b1f8dae 0xf0c0e98b049643 0x2c8e0e78b05877e 0xf52592c3510819) (w 0x1bbc3db43d587a6 0x2c9e16d83c28ddf 0x1bee37d8779075d 0x2aa594c25d0581)) (q (w 0xe12595c3e907d6 0x74c5384b2d86c2 0x1bdc39a4a718402 0x1cd61f183bc8def) (w 0x1a0a3d7c7af08d5 0xb6439a4b2f958e 0x6441f283be8e6b 0x2cce39a80ab1663)))) (q (q (q (w 0xef259ac6910d85 0x20e43e04b3785b6 0x260259cc8450f83 0x27aa59dc2070412) (w 0xdfa59ec93904a2 0x2d062ea8b3f9436 0x13625a1c68d0d22 0x2d1608183810d2e)) (q (w 0x2d622d80b508ad 0xef25a3c4b309fd 0x2d2633983290646 0x1b025a5c8391089) (w 0xd841c28b4d9476 0x2d462568682969f 0x20f43704b538692 0x2d5e2dc85d296ab))) (q (q (w 0x1eb636f87ad08d5 0x2d66063831d0155 0x13a25adc12109d9 0x5140554b5d8982) (w 0x9cc21f85ec96bf 0x2d8e25f86a096c3 0x1c625b2c4c109dd 0x2408586dd1076)) (q (w 0x1c6606380aa8217 0x2d9e31182730589 0xf3c38688110f05 0x1940fb47838136) (w 0x26c38386df0e72 0x2e415682b30622 0x2da61b5838a8dbf 0x2dae10883590825))))) (q (q (q (q (w 0x9f613e800f0509 0xa161b883d1077d 0xe1a3e4c84d0f91 0x14842784b6d8206) (w 0x15bc5b24b6f8aee 0x7cc53e86c096cb 0x174c34686c096e3 0x1fee3fd884116e7)) (q (w 0x94448c862111bd 0x17442ec85b904ae 0x2dde0a383a296eb 0x29325bcc4a708b9) (w 0xd422142018402 0xb142f585ed0912 0x2912526cb6104e6 0x112430d4b7b86c2))) (q (q (w 0x2df634084570cc6 0x1b145bfc68d0ba5 0x1bd442287ff1703 0x1bce3b887730de6) (w 0xff45c1ca210e45 0xe7c09a83c702c6 0x1fc43934b858746 0xc7c11982e0970f)) (q (w 0x11ac37487b29713 0xaca3d9c7db0dd3 0x10ec2f74b8b8496 0x2e3e149839e971b) (w 0x285a0b7c16f0581 0x40c26c4ae195c2 0x2e4e0a383a09723 0x5a25cac5270d55)))) (q (q (q (w 0x2e660f38b9780ca 0x13725cdc51f0d55 0x10bc55c4b9d885e 0x175434984d8973f) (w 0x16e432185d29743 0x2e962aa8b9c9747 0x7cc0b14ba7820e 0x2eae21785d89753)) (q (w 0x1742287c1470a1d 0x2b143a84bad8b72 0x1efa5d8c5d9175f 0x207c3924a5794ae) (w 0x19415981690eaa 0x1ec42354bb3868a 0x2ed60a583a28f63 0x1e925dbc4a70b51))) (q (q (w 0x28843a94bb99442 0x2e625ddc4051443 0x9dc1c84bbd81fa 0x2f06138838a977f) (w 0xaca3a9c8390ea5 0xa6c1cf4a219442 0x2f1618b82de9787 0xbf237ac6f50ea9)) (q (w 0x4a41c64bc7811e 0x2f2e52c81689793 0x1002384c7090135 0x1be43944bcd8f16) (w 0x1ca641c87228df3 0x2eda5e7c63f0d81 0x1c8c41c8bd18fd6 0x1ffe57387fe8e47))))))) (q (q (q (q (q (q (w 0x1742573c1e70b51 0x2f563608bd38ffe 0xd2e1a5876b0135 0x2aa3b5c63f0ba1) (w 0x180a5ebc357069e 0x188c2f64bd98896 0x2f761498a8e97b7 0x1b045efca6f0d05)) (q (w 0x2f8e28d86aa97c3 0x1b145f2cb3909ad 0x1d56568875497cf 0x1f243a74ad196da) (w 0x2fae09a851297d3 0xe0c5f6c69709ad 0x2eb62178bac97df 0x1e8a5f8c2870745))) (q (q (w 0x1efe3df845b1086 0x135a5f9c68f09ad 0x17045064bf58aa6 0x19945064bf78b7e) (w 0x2fee56f85d097f3 0x2ff6259842f09b2 0x1b143ffc7ff0ba5 0x5a25ffc6910d2a)) (q (w 0x15c42394c0181f6 0x300e4d589c30b06 0x30165fa8b390d85 0xe8c1d0832515a9) (w 0x301e254845c95ab 0x1c9c3f887750701 0x300660080fb0e4f 0x1fea604c72702d1)))) (q (q (q (w 0x2e0c20347fb9086 0x9441594c0b82ce 0x303e1b58390981b 0x11aa608c1031811) (w 0x156c36147b78f6e 0x12fc2964c138d6e 0x1614296c4ef09e2 0x305e52884d6982b)) (q (w 0x5d40384c198702 0x21020bac0c30062 0x2ade2538841956e 0x1f3260dc6210d51) (w 0x1f243d047cd9576 0x307622b84fd1577 0x17243504c1f8896 0x308e09a85009843))) (q (q (w 0x223ccc8330f31 0x6fa612c83b0dba 0x13f2613c087040a 0x8ea614c4b90b26) (w 0xb6c17b4c2b85b6 0xf9c36b4c2d84ba 0x1dc45a586c2985f 0x2d2e43480aa8ee3)) (q (w 0x30623b8c7710701 0xe92618c68b0d12 0x11bc2c64c338536 0x129c341458d8b22) (w 0x30d625985008b23 0x30de361868f09a9 0x1b5a61cc6470d8d 0xfbc0554c3b9626))))) (q (q (q (q (w 0xd645664c3d87da 0x95c12488f6987f 0xf6c1ec80aa9883 0x311601e81329887) (w 0xe841cf81451619 0x311e25984d6961b 0x134634984d10ba9 0xdfa624c68f0d7d)) (q (w 0x6d23bbc7950eee 0x14f41df4c4b810e 0x6d40458b06989b 0x245a583c53d189a) (w 0x20443864c4f84a2 0xf5c4e183d48e1b 0x21cc43b847298a3 0x21de331868090e7))) (q (q (w 0xfda3b8c1070ee1 0x297a1fbc0a1013e 0x17c252fc9451292 0x20ec39c4c5384da) (w 0x198c30d47398e0e 0x1ce639c809a98ab 0x1cfa62bc53d0369 0x1b6a62cc46b0dde)) (q (w 0x134426a4c5b8cc6 0x317e1eb86d898bb 0xe9a599c3711665 0x14c028837107a2) (w 0x318e1ee83a498c3 0x319644c82511161 0x310a5a5c9631695 0x319e1ee88951386)))) (q (q (q (w 0xe7602880530739 0x22e2634c1470a21 0x1adc3b84c6b8dae 0x2f943614c6d86c2) (w 0x123424782fa98df 0x2fb65f6838098e3 0x247a0a6c14d0741 0x1b8c3964c7394a6)) (q (w 0x292a371c18d0012 0x64c1df472d909a 0x1b7441d87449497 0x174a36ec00904b6) (w 0x171c11d4c758d2a 0x2b5e0638ad698ef 0x1d323bcc84d0ef1 0x1dfa377c46b0dde))) (q (q (w 0x1ac160477f8f2a 0x31ee17082f698f3 0x1b92370c6e10011 0x31f61b28363049e) (w 0x1c6a3b8c55f0ee1 0x26a38dc00916aa 0xf74209470d8e1a 0x31fe5f986c296ab)) (q (w 0x5d2640c5b90c01 0xc8c16e4175809e 0x1d602780749907 0x11420a9c05102a5) (w 0x108c22744518846 0x172e21385ca889f 0x19ca511c4271445 0x12743374673893a)))))) (q (q (q (q (q (w 0x111e21084468cdf 0x1102222c4210889 0x109426544418842 0xa9e02982a68997) (w 0x19c2150c0530541 0x14c1514671893a 0xa9602982a48547 0x5520a7c051029d)) (q (w 0x1440a8415580a2 0x1c6027807082a3 0x110a039c04f00e5 0xdb457e44438842) (w 0x2d6624e8b5895fb 0x4fa642c3e70db5 0x134226413f8092 0x19e0238066889b))) (q (q (w 0x166221cc4190871 0x125c2cd4599892e 0x19ae24c866a8b37 0x12f22e1c41f0b85) (w 0x12409e44bd883a 0xa3e025828e827b 0x2c6a148c04b0521 0xdc439a4b1b86e2)) (q (w 0x321e1b883a08e6b 0x2c8a644c3ef0dad 0x12745a440a98152 0x2d2620f8bf69647) (w 0x307a526c0111499 0x11c45834bf78d46 0x1b7e24986de960f 0x22376c6ed0011)))) (q (q (q (w 0x1bac00446e78dce 0x1bae385809a8013 0x26a383c7070135 0x1c4c05e409b8e1e) (w 0x1c2e38a80da817b 0x8a206dc71701b5 0x1d04114470f8e86 0x11ae3da846a8453)) (q (w 0x12f223fc7b908fd 0x1f5c29c44bd8f76 0x14e63ea85388e27 0x170a38ac7f50b85) (w 0x209c34c45c38fee 0x1d0641486988e2f 0x1a623a1c82d0d31 0x20bc35246999056))) (q (q (w 0x1ee641a86a48f6b 0x1a923ddc8370d49 0x213411446a59062 0x14e642685388453) (w 0x20223d3c81f0f4d 0x207c40e47d5903e 0x2f640f80bc8faf 0x11fa387c81f0e1d)) (q (w 0x1fc43d4447f903e 0x1f463f887d08f53 0x1c4a385c7f10e15 0x210c3bd47138fe2) (w 0x1c5e42187168ef7 0x1d023d2c8390f49 0x1e543b447419072 0x1d663ca87588ed3))))) (q (q (q (q (w 0x203a06dc79501b5 0x20ec38347959076 0x1c0641e87008e0f 0x1eba370c83d0dc1) (w 0x20cc3a347af907a 0x1d2e419874a8e8f 0x1c5225ec8330979 0x20cc35247159066)) (q (w 0x1b9e40886e68d4b 0x26a004c7e30011 0x1f8c235409b8fc6 0x1c163c3870488d7) (w 0x1cfa398c7870e61 0x1e1c3a6473f8f0e 0x1d863c387608e9b 0x1bb23c2c7870f09))) (q (q (w 0x109c00e46ed8f0e 0x1086210801c884f 0x72236c46d0039 0x105c00e4425884a) (w 0x108e211801c882f 0x72238c4710039 0x263400e478790de 0x1fc6485801c8fc7)) (q (w 0x723fac8eb0039 0x267400e47f79356 0x203e464801c9013 0x72408c9950039) (w 0x25dc00e481d9252 0x209e4a2801c903f 0x72414c9a30039 0x269c00e482b914e)))) (q (q (q (w 0x764cc801c905b 0x11ca00cc01908e5 0x6c23940118022 0x125420d844c8037) (w 0x114624d8450889b 0x105a227c49b089d 0x154211441790e2 0x11602287868847)) (q (w 0x1fc2239c8750fc5 0x21643fa449b90ba 0x1f8e44a87f68f0f 0x203a3f8c8871011) (w 0x21fc40847f590aa 0x202643d89908fef 0x207a407c8611039 0x2194413481190da))) (q (q (w 0x207e4468828903b 0x20b2413c8511055 0x220c00e48299122 0x2a605180a8803b) (w 0x1b7a415c6b7169d 0x192c12d46df8386 0x309437287450f62 0x20b621084ee8e8b)) (q (w 0x44417c0191011 0x11c2418c9af05b6 0xde41e1419b8336 0x23520cdc4710336) (w 0x13ba419c8bb04a2 0xddc1e148358d3e 0x1ec20cdc53d0336 0x1b042a785610d66)))))))) (q (q (q (q (q (q (q (w 0x6441e048378d8e 0x3aa41cc3d50156 0xde426181410332 0x66631f88f68283) (w 0x20ee1a783571071 0xef241ec06b0199 0xf02421c37107ce 0x1b92426c19107ca)) (q (w 0x10a42ac36306ca 0x11c2179c2f305e2 0xf1242ec37906ee 0xbfa1e2c37107ce) (w 0x196e21f80410cb6 0x102c5eb8145190d 0x1bc055486f87a2 0x50c0a081791636))) (q (q (w 0xd5416041418222 0x5141f180ab00de 0x97414983a3073e 0x1c443f2487186e2) (w 0xcdc31a8a9090eb 0x26cc4408a1e90f7 0x21c17b48a7932e 0x75407281549193)) (q (w 0x23b44748a1e82ab 0x242e12682b291d7 0x5a2494c1ed176d 0x122422149459706) (w 0x1714221c5ed0bd6 0xcfc34149778c3a 0x12543cf844c931b 0x26463a9881a8f3f)))) (q (q (q (w 0xcf434149958d06 0x26761268b569333 0x268e00d8019103d 0x20ba4d3c6d71279) (w 0x1945bc482f8036 0x6c00c87f49357 0x6c00c895e9637 0x307e19c83fe969f)) (q (w 0x2e5c22f84d30b51 0x126a643c065094e 0x321a645c0190036 0x1d7c16a4c8783e6) (w 0x12945484c8d8012 0xdbc089838c991f 0x1c92649c01d1923 0x2ee422f4c958f4e))) (q (q (w 0x32663218baa992f 0xe0264dc34507fd 0x28145224c9d8206 0x207a64fcc1f0f16) (w 0x2042650c1250226 0x328e00d80190022 0x6c00c8011101d 0x329e25b84d6994b)) (q (w 0x16ba645c0111915 0x1e41754ca98a36 0x17041144cab8676 0x1941594229859e) (w 0x268e00889a2995b 0x32be20a83571629 0x2c7a658c6310d91 0x445a74b1f878e))))) (q (q (q (q (w 0x32ce2178ba0969f 0x206a65ac5b90c05 0x16742954cb78f4a 0x32ee076838c9973) (w 0x127c2d84cbd89b2 0x1b4c19486d6997f 0x198c33d4cc18546 0x15443db4cc38c62)) (q (w 0x10bc2ea4cc58a8a 0x332618e8670998f 0xcf432184a71595 0x185c19386729597) (w 0x9dc1c54ccb8c26 0x333e1b4838a999b 0x1e343d28729190d 0x4ba643c7910fde))) (q (q (w 0x18742f54cd1801e 0xc941514cd38b8a 0x335e07386a099ab 0xa8a66cc7ef1041) (w 0x336e1d183250456 0x207266ec7c90e3d 0x252400d80110032 0x7cc0f288d299bf)) (q (w 0x338e33186d299c3 0x3740a84ce58cf6 0xe7c1d181d919cf 0x3b409a816499d3) (w 0x8f4143838f0746 0x33ae1b482b30562 0x3292676c24d0ba5 0x1be4675492d925a)))) (q (q (q (w 0x32fc22e4ca58eb2 0x1c845088b9c99df 0x1f0c50c85d499e3 0x33d656287a299e7) (w 0x3f42aa8cf11779 0x33c6124876e977b 0x28da67bcaa90801 0x9246564cf98de2)) (q (w 0x33f609c86e499f7 0x190c3b98a191755 0x124023816499ff 0x313e1248c4e9a03) (w 0x2e5a58dc0111635 0x328a681cb6d14b2 0x4dc385497b92f6 0x1b9438884b7030e))) (q (q (w 0xb3416887b10f6e 0x4de0818361059e 0x1c2e3b986f51959 0x32b43a88a05070d) (w 0xf6c5eb4ca38206 0x1bfa682c415081e 0xb9c03f82d10f5a 0x1ec09b4d0785d6)) (q (w 0x32ac17582e700fa 0x2db43b987670eea 0x1a5c5c841378492 0x200452e8a390706) (w 0x33aa684c5d51006 0x342e394875300ca 0x20ba686c3c718b5 0x2aa41bf482f8022)))))) (q (q (q (q (q (w 0x344602b81689a1f 0x344e053809f06b9 0x345625a854509ad 0x345e31985bb0ba5) (w 0x27e268cc7d70ee5 0x34764aa8d1b94a6 0x327268fc74b0521 0x294c4fd4d2186c2)) (q (w 0xf1c36b89fa9a47 0x28143c583ff1a4b 0x348c4c48345146e 0x22dc4e7893b0206) (w 0x333a691c95712e2 0x2e1414382ad047a 0x101c3c6875306d2 0xda465d834503e6))) (q (q (w 0xcb420a4cbb9312 0x34a61ee840e9a4f 0x12cc65e4d2b93f6 0x10bc4f2851b13b6) (w 0x101a65dc3691976 0x321e1a281f3190e 0x146c4ed844b19dd 0x29fc4f98c8713ca)) (q (w 0x1eac3e38cbb13da 0x26241a28065194a 0x273c69186ab1a56 0xeca65dc957116e) (w 0x32ec4fb4225844a 0x643c34cbb8d9a 0x1ec265ec0110036 0x9d41c94d238c82)))) (q (q (q (w 0x31561438c549a57 0x10a477c8ef1979 0x1b3447e4cbd8852 0x10d43d74cbb9976) (w 0x1cb221acd170bb2 0x34b612185bd09a2 0x34be20e841f0e59 0x135a09fc71b027d)) (q (w 0x58a698c4b50a62 0x27ba699c1df0396 0xffa69ac91f154e 0x100269bc3330792) (w 0x136269cc1df0796 0x14e269dc41d0832 0x12d40c4854d1a62 0x135c23b84d88a73))) (q (q (w 0x124c24b85a688ef 0x109421386a09a7b 0x124c24c86809a7f 0x350e1b4838c9a83) (w 0x3516024804702cd 0x1b9438486670f61 0x941584d478dc2 0x7b42004d49855a)) (q (w 0x7ae0f585a89a97 0x353602f81ef02d1 0x1ec26a7c2430ba5 0xd144834d5190aa) (w 0x1f5c6724d53867a 0x355609a8bf099cb 0x20ba19dc33b0565 0x7cc200482f935e))))) (q (q (q (q (w 0x355e529894a935f 0x6c00880191051 0x3cc26c49bf937e 0x173c3db86ed096e) (w 0xe826acc6410c66 0x4d41b48d5b87ba 0x19043d74d5d92ae 0x19ea21acd17086a)) (q (w 0xa4415846678cce 0xacc10f82b09abf 0x35766ae89fa9ac3 0x1baa6b1c5c70bdd) (w 0x16c5c54d6583de 0x359e52988e29717 0x26d44cd88851521 0x340469d8a909ad3))) (q (q (w 0x353e2de8d4e9a77 0xed60e481c70769 0x35ae24984970b41 0x15746b6c6450d7d) (w 0x44c092801c9adf 0x1ecc2b14d7191a6 0x35ce0f784068f67 0x9043704d758686)) (q (w 0x2e826bcc7091aef 0x2b14508843704a6 0x77c18a8a909af7 0xffc35986b50aba) (w 0x35d436086c7080e 0x1ec42de86e49afb 0x199e19a86668b7b 0x35fe1b7836d1039)))) (q (q (q (w 0x281a6c0c6930c05 0x7041d74d83945a 0xc4c18482ac8383 0x49408988089b0b) (w 0xf2c0e084009b0f 0x362625b84d88383 0x35f61a28d7d0cf5 0x13526c5c357148d)) (q (w 0x13726c6c8450f82 0x1a826c7c8450f82 0x2dc26c8c4c906de 0x1b0a6c9c6b7068a) (w 0x1adc0f9834514fa 0x28c62a98a309b2b 0x1a4c1c980ed09b1 0x1ff42ec85d1047a))) (q (q (w 0x310c2074d978f82 0x366e1ab84149b33 0x117c6cec7a51089 0x10bc2a984a70d7e) (w 0x36526cfc63f00ca 0x79c54a4d958aa6 0x18bc3964a95894e 0x2bbc53a8a948c5f)) (q (w 0x299e1a28a66952b 0x106449387bf1721 0x11723dfc41b083a 0x124c24a8d41196e) (w 0x35061b4838e996f 0x363e2a98d8f0d7d 0x20726d0c1130721 0x2f826d1c8c1024a))))))) (q (q (q (q (q (q (w 0x103a6d2c647067a 0x369e289814f03b2 0x12d42a58d8d0d85 0x3f40f28b969b53) (w 0x174434984d49b57 0x1a9a6d7c42f1b5b 0xc9c1504db18a36 0x33b2150c6170c26)) (q (w 0x28ec5764ced8c9a 0x1bb26dacd211b67 0x13443db8d2d04a6 0x18e434b8689096e) (w 0x36bc6d484d50c96 0x1f0441f842f173a 0x154c36188450ffa 0x34542158a9089a3))) (q (q (w 0x9dc6674d2d89ba 0xa1c11e82aa9b5f 0x4d407683a31a82 0x36de1b4816702d2) (w 0xdfa6c9c63f1b25 0x9446dcc6c11476 0x29bc33c4dbb8c7e 0x211c3604dbd8d82)) (q (w 0x33b43268dbf9432 0x333c1318d869b83 0x17fa6e1c369071a 0xa2c6a34dc58cc6) (w 0x10ac25581390276 0x30d430185ff0862 0x1f4c406845b08ba 0x371e22580650f56)))) (q (q (q (w 0x1f5c3c588451af9 0x2db43b98a051412 0x1bb26e4c63f04a2 0x35840b2824f0272) (w 0x1943ac86f9195a 0x13f409d85989b97 0x1f7c6e587d3186a 0x12cc08187af0f6e)) (q (w 0x1b0c59c8c469b97 0x373e537867a9b9b 0x1a342e88cf508bd 0x19431f8d9f085e) (w 0x297464e4d9f894e 0xfc4af4dd18f8e 0x1a741b7836d0bde 0x374e66682770726))) (q (q (w 0x287a53eca7d0d8d 0x1baa6eac13b0272 0x10822cbc7b10b2e 0x165a6ebc37306ea) (w 0x140428184bb0dca 0x12e425d8a0c8b2f 0x376e1b483a29bb3 0xe7c1d0829f16bd)) (q (w 0xfc2224b5f9886 0x377e0e8814e9bbb 0x129c556caad1739 0x2e5a6f0c62313da) (w 0x23f45db87f30df2 0x336e66d8a689bc7 0x79c07e8de11bc5 0x2fe26f0c9e50aaa))))) (q (q (q (q (w 0x378e30185ff0516 0x3562684c2511a11 0xe1a6f2c5d10486 0x76c2d74de794ba) (w 0x37ae2f986269bd3 0x1a543498b0b0705 0x276a585c2511a12 0x28e455c8d0997c6)) (q (w 0x94c6f24ded81fa 0x1364659854d0d26 0x32ce21780fd09ba 0x76c6938ceb12ad) (w 0x2624693c065172e 0x32cc3e386f91b56 0x24ec6f687571002 0x2694447842f1616))) (q (q (w 0x32ce6f080fd137a 0x16c26f1cb491bc5 0x349a6f2cc470a86 0x30d2693c75701fa) (w 0x349c38f87c91aba 0x2f8c4ed86a30896 0x27b430e89f31bc2 0x2e12693c93b1966)) (q (w 0xac4143895706d2 0x349c4c481e5068a 0x1d5c03280fd1276 0xd1469283fc9a4f) (w 0x2d246e34d2583ca 0x30d42a684310272 0x112c6238ab908ee 0x1be407e86a30966)))) (q (q (q (w 0x1c84508871f0f92 0x35e61278d789abb 0x26944478d5d1a11 0x146c2884d5d937a) (w 0x2c3e1b88b0e9b8f 0x4d44ab8d2112e2 0x34944c48d5d02ca 0x3f43c887751a4e)) (q (w 0x19430e89f31bc2 0x32fa692ccb313da 0x112c623845d0a86 0x32fc6e389da997f) (w 0x2e5c0b281db026a 0x1ea451c806501fa 0x27cc2288d25170e 0x224465989ed0c3a))) (q (q (w 0xf40974cb39bc2 0x28145088b449a4b 0x35761348b689a4f 0x1e9c2ff867508ad) (w 0x2ae43de87c3144e 0x16e4351844b17fa 0x27b46848675885e 0x23f4310862313e6)) (q (w 0x32ce07e8de11966 0x292a684c51714b5 0xddc59b4a4b86f2 0x371e12c8382966f) (w 0x25126f0c02f1721 0x3fc3b78407004a 0x2e7456f85d8928b 0xc9c36a4ded885e)))))) (q (q (q (q (q (w 0x10045548d209bdf 0x37ce51786c09be3 0x2f962af8be515dd 0x1f5c3c74df581fa) (w 0x191c20186831bef 0x7cc6084df9867e 0x37f60ed81809bf7 0x37fe5fa8a510701)) (q (w 0x255a700c1e30801 0x1b42701c93f0d6e 0x13aa702c4ef0bce 0x28842034e078d3e) (w 0x38262e286169443 0x1b4a705c963169d 0x101a6e2ca271b8a 0x383e3418e0d9bee))) (q (q (w 0x1a0a708c3451959 0x257a66cc5a919b2 0x1aa2709c26f04be 0x1f444054e158c46) (w 0x386666e85009c2f 0x58a70dc36d17b9 0x336270ec4ff19ba 0x33662aa84a703da)) (q (w 0x1aaa70fcdf70cf5 0x4ac4af4e218a42 0x43c4af4e23822e 0x16e46634e25823e) (w 0x38a6396876c9c4f 0x2c2a52bca5702c5 0x15ac5a74b0b8206 0x1d646564e2b8af6)))) (q (q (q (w 0x149c4504e2d9006 0x116c24f815b0b5a 0x1f243d4850108ae 0x2ff42e887f91002) (w 0x1a8c25985b9085e 0x9246514e2f8896 0x38c656f84d49947 0x38bc21785430ba2)) (q (w 0x3272717c5b90966 0xca43384e33940a 0x25cc71ac6d70da6 0x2c2e2178b0a9c6f) (w 0x36c271cc5210d4d 0x38ac3664e3b8c3a 0x28443e54e2b92c6 0x12cc26b84fd1c7b))) (q (q (w 0x15cc2c38b4e9c7f 0x294c4b9496392c6 0x258e4b186cc969f 0x1052720cb4f127d) (w 0x39161058e4386b2 0x310c0fd8acd0819 0x2ab2566ce451b32 0x129c07e81e70aaa)) (q (w 0x1b4c1ef8670955b 0x2c042e94d998dae 0x17fa580c6430b72 0xfb43384805900a) (w 0x391e36986d71c8b 0x383a724c793080d 0x383e0f98345094e 0x39044ad8e2b12d2))))) (q (q (q (q (w 0x33644b188c29c97 0x392c4508a2b12ca 0x256c1a28e2b12d2 0x2de24b1ca611c82) (w 0x19434082b10bf6 0x17ee30e896d094e 0x1b32715c3150f05 0x1b2c32f8e41891a)) (q (w 0x3936321867a9c97 0x1a02727caa90701 0x20143404e51894e 0x395622585fe9ca7) (w 0x58a71bcc1b1c6d 0x114468447278e4e 0x38dc4724e578c42 0x1a5c1c0496392c6))) (q (q (w 0x1fcc3e48a5d09fa 0x2d5a71bc5a70fce 0x3ec5cc4e5984a2 0x340e0818d029cb7) (w 0x1e0a72eca270bfd 0x12b46474e5f861a 0x398634985fe991f 0x13a2731c42d0ba1)) (q (w 0x19047314e65897e 0x348e3198d229cc7 0x17fc733ca270f41 0x12cc27e4e6988ae) (w 0x2fc61af8bf09cd7 0x19fa539ca7309a9 0x1fa736c4051bee 0xe2a383c7070dfe)))) (q (q (q (w 0x29ec2d34e6f84d2 0x392672487f29ce3 0x1032739c4a70b4d 0xf740fd8e7597ae) (w 0x378c4724e779a52 0x188c068842b005a 0x30a45008bf509aa 0x1f245138a11186a)) (q (w 0x25744b087a10f46 0x12cc22586a310ce 0x258c4b889650aa6 0x39e634686c29bc7) (w 0x188c47283450bf5 0x1f5c3c687a50ea6 0x38946a045fb8f1e 0x7d40e187829c4b))) (q (q (w 0x1e0a73dc40707fe 0x1a4435f4e7d8b2a 0x3a063e684fc9cff 0x4f2741c44b08b9) (w 0x19a47294e8581a2 0x28141bf4e878896 0x3842744c78b0d22 0x18fc5f04ad195a2)) (q (w 0x17c401a80709d17 0xd4c13682c91b16 0x374c4b54e8d8c46 0x18c4323863f120a) (w 0x11726e9c96312e2 0x1f243d2850302b6 0x39cc71b87e70fd6 0x19a473e4e37894e))))))))) (q (q (q (q (q (q (q (q (w 0x17fc2008b531cfb 0x1fb451387930fae 0x1fb635187e70fe6 0x1e4c2ff8e7d0801) (w 0x1a8c40b8823144e 0x19e419b8a9296a7 0x16a42ab8b530d06 0x1fb62ca85930fda)) (q (w 0x2a4e018803d0589 0x1b0a53aca750d85 0x154c6024a7794ee 0x31f41c04b538966) (w 0x1acc3604c05870e 0xcdc43d8a9118fb 0x31f631a8c7c9cfb 0x248a747c6690d01))) (q (q (w 0xd140328ca5181a 0x9441564e918eb2 0x38be717896c9d27 0x1e0a74ac63f0ba5) (w 0x101c1ff831103be 0x1bd43c682b11aea 0x3a5e1a287250e52 0x259c2a9851b12d1)) (q (w 0x258c4b88ab909ba 0x32743478c169d33 0x305e0818b350d86 0x211452e87c117d9) (w 0x305e0818c171096 0x21142e8868d0d7d 0x28043e187c11432 0x18fc2e684cd0aa6)))) (q (q (q (w 0x306c7174a01885e 0x149c4508b0b11ca 0x259c2598a0112d2 0x258c4b8863f0d56) (w 0x28043478d8e9c5f 0x146c45089690206 0x1aac2178e2f0a3e 0x363e4b189710c7e)) (q (w 0x25a4717c553182d 0x2f7c3634e9b9142 0x1f5c7478e7a97bf 0xd1442588470f26) (w 0x3a766718e529cf7 0xd1473d86c30d1a 0x23944b98b4f12b6 0x25b431186a30896))) (q (q (w 0x154c2538a7f0d52 0x25c4433896112d2 0x259c6c7896b12c6 0x9041278cfc9cf7) (w 0x1945688e9702ca 0x29bc3334cfd8206 0x35346ea863518fa 0x594120824f0f62)) (q (w 0x15745688cfd1d2e 0x1940818c170a96 0x1ea41078cbe8ccf 0x201c40588c31422) (w 0x16fc5f385ff0abe 0x12cc31a86b30cca 0x2d5265fc44b0d46 0x83c4b98dcb065a))))) (q (q (q (q (w 0x1a8c2ce855f1186 0x29fc4b68cbf0896 0x2574433866712b6 0x2284081806512c2) (w 0x23944b38e7b0a4e 0x1aac6c7896b1c2a 0x30d267ec96312e2 0x1ef42cc87c90276)) (q (w 0x1f7c67e8c471c7e 0x112c351859d0f5e 0x256c53f896d197e 0x25844ae88670cce) (w 0x149c450810300ca 0x385447289671cf6 0x25c43558d8f12d6 0x1e9c741466792c6))) (q (q (w 0x152c60b4cbf8f86 0x128c65f847699fb 0x29fc4b68cfd0cce 0x259c259896312e2) (w 0x385447280650206 0x149c4508d8f12d6 0x3a6a333c6ab1cf6 0x1aac333851f0a36)) (q (w 0x39d2333c96312e2 0x32fe10581fb1886 0x1f5c4b5863f0d05 0x25c4203878f0bf6) (w 0x38da2fdc1f312c6 0x16e4351844b0fda 0x306c4b5896d0c7e 0xd141a488e50c46)))) (q (q (q (w 0x25a40f984a70bf6 0x28ac29089671142 0x25843558a9b0d52 0x199c4b2886712ba) (w 0x2d3c4ad896312e2 0x199e31f8e588bf7 0x2b143f6cc7506fd 0x9446068751140a)) (q (w 0x3c41c04cfd8c7e 0x1c2437586e110aa 0x372e07f88549b1f 0xe1a71bc38706fe) (w 0x45c70d4bcb9796 0x37e2434c8691c46 0xf744ad4df983e6 0xe7c48283c71bf2))) (q (q (w 0x21a46a082b704d2 0x22844b484a712e6 0x25c45158a9b0a42 0x1aa4355836912c6) (w 0x1402434c5fb1246 0x1a1434789670896 0xe8c36081350296 0x3b46a082b71c26)) (q (w 0x10bc35583691d32 0x200451c87f90f92 0x25945d687fd108a 0x258c4b8863f10d2) (w 0x25b43548e1512d6 0x21a62fd89231836 0x24146fcc33d17bd 0x21a44728d4104ee)))))) (q (q (q (q (q (w 0x28044b584a70aa6 0x259428f89670966 0x1aac29389691456 0x258c4b885fb1246) (w 0x256c1a28cd89c27 0x384c08d8b4f1186 0x28ac4b2886911ca 0x248c355852712d2)) (q (w 0x358c71248c38bf6 0x18c4323890504ee 0x378c22b84291186 0x25ac53f896d0896) (w 0x25a425984a71402 0x147c293896512ce 0x1aa44b189711456 0x230e2fd89230d56))) (q (q (w 0x25b62fd8dd31245 0x2806253855b17bd 0x2d3e2fd8ccf1245 0x25cc1ee8cd714d1) (w 0x335e2fd892306d2 0x212c3c68d7d12c9 0x32943a985211046 0x256c7078e1112d2)) (q (w 0x257c482833d19ae 0x99c13b827b0bba 0x25744b08b4f047a 0x1aa44b1897110ce) (w 0x25b42fd89230d56 0x239446188a100ca 0x1a342e8486790d2 0x212c4b286c1085e)))) (q (q (q (w 0x25a474885211006 0x1aac4b189711c1e 0x230c450886911ca 0x183c1cf48a192da) (w 0x256c4b983dd15c6 0x219c4b586271142 0x17ec49186a906d2 0x1f543e145fb90d2)) (q (w 0x16542c98a9090cf 0x228674085a090d3 0x5e2461ca2d0f95 0x2aec281490583b6) (w 0x257e2178c1c92bb 0x25861a181f5080d 0x13424b1c63f0bb1 0x1346128842f1686))) (q (q (w 0x13524b6c3450559 0x17ec49f4abb9422 0x11ec2a387b08bf7 0x1b0a571c6c30d82) (w 0x30762a38b4f8d6a 0x1aba66bc63f1759 0x1a4c5e94d7d8c42 0x230c3614bd38d8e)) (q (w 0x115a6e9c6b51852 0x1b1a67ac5d119ea 0x1a443604de38a8e 0x1b641e383fe9c1f) (w 0x40437046d98cc6 0x388e0b28e1381e6 0x131c0a781d90dad 0x1b020a7c50b0a22))))) (q (q (q (q (w 0x155c3d74e25945a 0x1f7c2cc4e758a8e 0x191443d4e7b8f5e 0x91c1bf487b8692) (w 0x154c5758bf49d03 0x1052575ca2d1422 0x76c2094bf583b6 0x3a5e0f984069d23)) (q (w 0x3a66359863d0d81 0x3a6e25f851709d5 0xb1274fc2451b1d 0x145c3564ea1850e) (w 0x57467b83809d47 0xa9c1604cf782b6 0x10341b6817507be 0x32bc134838b0726))) (q (q (w 0x1b1a0bacc1b06a6 0x17ec4b742a79082 0x25be01384389083 0xe7a752c1fb0155) (w 0x82c7524ea786ea 0x3aa612885d89d4b 0x1752755c2470dc9 0xe02756c37f0d2a)) (q (w 0xc1430040f581ea 0x7343754eaf8612 0xc1c2d485a50176 0x3ace0a2817e9d63) (w 0x7a475ac349080d 0x19b41ef86d49d6f 0x3aee3188a0a9d73 0x95c3268e0f06fd)))) (q (q (q (w 0x2d3e2a78b4e9c1f 0x3af60a385190a21 0x2ac75fc1450749 0x310e1ac83511886) (w 0x17422dec5bb0b79 0x1b02760c4d90d26 0x1afa31cc6b30c72 0x12743694ec397e6)) (q (w 0x2b061338ac09d8b 0x3b1e19083250475 0x268a0e7c1cf0e31 0x168238cc9bb0ca6) (w 0x233458d4ec994e6 0x28b473f837e919b 0x2b145d04b1b940a 0x108c30b4ba19422))) (q (q (w 0x39fe2e2827304c2 0x29da5dac3751769 0x3ec4554ecb8ab6 0x3141624ecd820e) (w 0xdcc2114ecf8586 0x3b4e2af8c469da3 0x282451c884518fd 0xc40bf4ed58eea)) (q (w 0x1cc0bf4ed782f6 0xdcc14e83a29db3 0x1ec416986ea9db7 0x3fc02e816885a7) (w 0x3b7e0ea81509dbb 0x6da770c1f3172d 0xeba046c119011a 0x1cbc548818d0d72))))))) (q (q (q (q (q (q (w 0xc0c50f46b98e1a 0x7d41fd83ad0442 0x1b843ef859a8607 0x107420c84da87f7) (w 0x3b8e31f8b568e5f 0x1032772ca5312ad 0x294c46e4ee787a2 0x13a408b84209dd3)) (q (w 0xcac7524eeb89d6 0x3a94205432b8816 0x260c19f89169ddb 0x261419f89189ddf) (w 0x25f419f89109de3 0x25fc19f89129de7 0x21143fe85d69deb 0x3be62a186cc9def))) (q (q (w 0xe2c1c6825f1b45 0xe4a77dc8c11922 0x44c46a4efd84de 0x49477e4eff8fe2) (w 0x2b0e1b68ac29dfb 0x3c066488efd0fee 0x3c0e12f826f0fc5 0xd4c1ac82dd1071)) (q (w 0xe7c14b82931dda 0x3b7a41cc37107a2 0xa6c1d140e581ca 0x3bb652989809dbf) (w 0x13ba6c0cd810a01 0x3c165b081270d36 0xb225c7c373171d 0xd540358f0784d6)))) (q (q (q (w 0x2f761b98bdc9e13 0x3c2e1618033058d 0x3c3631f8dbf1dc5 0x1402787c0571d05) (w 0x28b43e886c10d1e 0x16e430188071016 0x1402788c6a30c7e 0x1a3434786031c2e)) (q (w 0x1e644b74f138d46 0x2b8c74184570c8a 0x28b43d486c118fa 0x112c25388071016) (w 0xa5c1f6839e9e2b 0x79c2ad82a69e2f 0x36861b78da09e33 0x3c6e02880530745))) (q (q (w 0x13b427584870889 0x3c7e21e80429e3b 0x3c142c185710021 0x28b461b4f05887e) (w 0x7b41534c379422 0x9bc21242a78ab6 0x1a7c1c74f2184be 0x1ef2791c4c31e42)) (q (w 0x201433c4f259b8a 0x1b5a793cce3100b 0x20c0da4f29987a 0x3cb612b83849e57) (w 0x21143e087fd1b59 0x30bc2fd4dad8d8a 0x3c62798c6b71e5f 0x14c1d24f19894e))))) (q (q (q (q (w 0x19c436a4f3380a2 0x3cde07e86749e6b 0x190c12b8ae516ad 0x3ce633886d295cb) (w 0x1b4a79dc7d11001 0x3f45f34e459c8a 0x3a9279ec4b30abe 0x3cfe20a840d07be)) (q (w 0x1a6628087d10d31 0x3c9e22584a71e4d 0x3d0646a81251dfd 0xe7a6d6c42f1b59) (w 0x28320ecc3a303b2 0x2b8a7a1c42d0866 0x16e45ec4f458c72 0x3d1e3e6850297b3))) (q (q (w 0x16a27a4c1930379 0x144a7a5c4a903ea 0xfca7a6c4c70296 0x5c5ee4f4f83ae) (w 0x3d4607e8ba497bb 0x2e8a72bce571d45 0xf8c1cf4ba384ae 0xb127a9c371052e)) (q (w 0x113a038cecf00e2 0x1714665444f80aa 0x2a3e78d8a8e9997 0x3d5634f83990a25) (w 0x16dc3498a410bd9 0x3d5e32389ec9483 0x1af465d83d1081d 0x382630f8e089977)))) (q (q (q (w 0xe7a63cc26b18f1 0x246a7acc3d106e2 0x49c40f4f5b84ae 0x3d7e7a6881e9ebb) (w 0x207a7b0c29b1c11 0x39842804f6386ea 0x672730c7c9144e 0xefc0668491035e)) (q (w 0x10401982ed05e2 0x2762178c085001a 0x1f8a7b2c9cd097e 0x3d9e6488ac31dfa) (w 0x270c00d80190fc5 0x3dae14380709ed3 0x3db621982590ba9 0x32d27b7c4a708ad))) (q (q (w 0x32540b34f71944e 0x12a625481f108ba 0xe3a55dcabb0f45 0x5f27b9c11f04de) (w 0x136409a805701da 0x1ea451c850108b6 0x17543fc88010f92 0x112c25985b9085e)) (q (w 0x37f602b8dfc9eeb 0x10bc301886709b1 0x219e2dc84b30896 0xa8a3aac75506fd) (w 0x447b442338466 0x7d43754f699386 0x3dde1ff84070792 0x6e404581930fc5)))))) (q (q (q (q (q (w 0x1542284f79837e 0x268e4dd89a288a3 0x361a487c90f1915 0x27c05449bb8252) (w 0x1e7e026879e8153 0x8a263cc35518f1 0x1ad46d4422986ce 0x361e19a8e8e9917)) (q (w 0x39fa5eec01517b9 0x3c6c56a4da98c3e 0x23ae42b88ea95ab 0x386a6ecc41d1bb1) (w 0x1a8c7304e1b802e 0x14e635d85389cc3 0x3a1a35dc0491ba9 0x125c4344dd58d46))) (q (q (w 0x323e2498c8e90d3 0x3dd273fc4191e85 0xec32d4e878d46 0x3a3e69e8eb08cb7) (w 0x351a61dcec51875 0x1cbc6964d478932 0x34b61a48e7c8e5f 0x386a438c01510e1)) (q (w 0x4c0a04e1b802a 0x12a603084a88283 0x2b2a32dc43d0cb5 0x2843384acb849a) (w 0x3ac62b786c89cfb 0x3062762c1970a81 0x15540838f438966 0x3dee0cb81bc9eeb)))) (q (q (q (w 0xddc2e4825d1855 0x2ebe5d78baa9857 0x3df613182751051 0x3dfe32b84af0921) (w 0x16ba39cc73903ed 0x9043724f818a3a 0x46c1c64f83849e 0x37362af8dcc9f0b)) (q (w 0xe1c1bf8dcb1e89 0x2a426e5ca05145a 0x155c3634f878a8e 0x1d127c5c64b1f13) (w 0x65c1df4f8d84a2 0x3e4616c82f69f1f 0x3e4e08982631039 0x3b0e5088a2d1d85))) (q (q (w 0x1bea6d6c64d1b59 0x17c0b346fb8306 0x99c1c841f183e2 0x19341268ace9f2b) (w 0x3e661b08f2c9f2f 0x36d27cdc43f1069 0xdb46d14db58aa6 0x2b2a7cec3930716)) (q (w 0x6840da4acb885e 0x2d627cfc40907c2 0x3e8636a840f03f6 0x10247cf8c57037d) (w 0x25244ac8f3f1f42 0xe41b5838910ca 0x68c6488f9d1afe 0x37043498be68813))))) (q (q (q (q (w 0x252632186b70aa6 0x315e0768ef91bd9 0x190c076894912ae 0x297c2d84949927e) (w 0xd6c0658949129e 0x254420a840f0636 0x3e4c4818da31582 0xe3477d88e3024a)) (q (w 0x32447ce823d0812 0x25244a7435b8346 0x240c11e835b041e 0x238c7ce81251f26) (w 0x368c56089511df6 0x68c6488409071a 0x25261e983c086b7 0x256452fc3d70779))) (q (q (w 0x368c116835b1b83 0x32447ce8409071a 0x129c6d2435b8346 0x253c4ab8e030813) (w 0x20d447185790b0a 0x9d4020826f1206 0x3e741c6836b1afe 0xd6c4a58a6d0252)) (q (w 0x40c26b435b8346 0x65c42e8b269b4b 0x2e6452c8386964f 0x41442a4a5981f6) (w 0x15bc2c08cde820b 0x3e4e1b5838c9df7 0x28145168b350701 0x6f405f80909f3b)))) (q (q (q (w 0x18c60340918372 0x3e8634286c09f3f 0x113a7d1ce410d95 0x7943b74fa58a3e) (w 0x7cc45c4fa781f6 0x32b27d4c93d0ede 0x239c31f8bb19762 0x3eae45189891306)) (q (w 0x11142448a97178d 0x2a5e16d8377001e 0x13a45e3c5830035 0x3c5938a971f5b) (w 0x10ec00d4a97802a 0x3c5938a971f5a 0x20ec1fa4a97802a 0x195c00d4fad8636))) (q (q (w 0x3ec61318a489f5f 0x1b447d9c6590035 0x540078b270b0a 0x3c593801a9f6b) (w 0x23c00d4fb7802a 0x3c5938c2d1f73 0x2c9c7dc4fbb802a 0x113a7dcc015001e)) (q (w 0x186a7dec61b097e 0x2c8c7de4fbf889e 0x3f065958fbd8d42 0x129c4a083451cd9) (w 0x198c0ed88e3129e 0x12fc1f3844f0c36 0x33475286a11f7a 0x6c7e084850142)))))))) (q (q (q (q (q (q (q (w 0x179411582310c4e 0x1d417d82f70c62 0x3c59386a91f76 0xf1c1bb82db002a) (w 0xffc4a040759f72 0x129c34188230f26 0x3eee5e381be9cdb 0x3c5938bc70375)) (q (w 0x1f5c2c84fc1802a 0x3f161ff8fc38f1e 0x253a736ce6d1301 0xcb41e38e6d1f8a) (w 0x18c403a82db1076 0xa747de4e6d802a 0x1aa27e2c3770b92 0x210c7e28fc78c4e))) (q (q (w 0x3c5938faf1cda 0xc6c055835505b6 0x3ee456b8fc103ae 0x3eea736c075002a) (w 0x3ea64f38fa901da 0x1d4c4718cad113d 0x3ea41f383ff0f1a 0xddc7d8800f164e)) (q (w 0x2ac1aa832d078e 0x2b5c7e081d70636 0xbf411e8075002a 0x3ea67dc82db1cda) (w 0x265665684a71329 0x26244c188e70c7e 0x9947d489811146 0xd5473682fd047a)))) (q (q (q (w 0x20ec7e081d70156 0x1d41968ad70636 0x3ed416d80151f72 0x39b61a288f480eb) (w 0x2e3613286571719 0x3eb203ac075166d 0x30b443883551656 0x3ea67dc82db002a)) (q (w 0xc6c05580c50301 0x1a9a7dac1d715ae 0x3eee2928fbd0c4e 0x309a7dec34511c1) (w 0x8ac7dd8b2b178e 0x3ed417d82f71f5e 0xf0c7dc81d71f52 0x149454b869b077a))) (q (q (w 0x3c5938075023a 0x1d61bb82db002a 0x1e2c562866713dd 0x3ebc17e46679936) (w 0x388403a4a9784ca 0x2f1e6fb83fe80eb 0x25527d4c3d112b1 0x199c49e4fb587ce)) (q (w 0x27e27e0c98b1f77 0x18fc4fb4fb59f6a 0x1d47da4fc593d6 0x30b41aa8b2080eb) (w 0x1d459b4b21802a 0x30ae14a8c2a80eb 0x3ed664d87fb0f15 0x3f260768543037d))))) (q (q (q (q (w 0x255a7e5cfb51281 0x3a127e6c9fb1086 0x1c6e08480f90e36 0x6a7e7c1031169) (w 0x540078b270b0e 0x2c2c4514fd18d9e 0x3f56339861a9fa7 0x3f327ebc31d0ce5)) (q (w 0x2cda7e8c2db1fa2 0xb6c7e64fd9878e 0x3f6e24681ba9f9b 0x2c9c7e88fb31f99) (w 0x6a7e6c00f002a 0x98c49e4fd198e2 0xef41e38fca9fbb 0xbec41d8fcb8c7e))) (q (q (w 0x3f3411e80151f72 0x3eaa7efc37705b6 0x3ed27d5c97d085e 0x2ddc7d58fe19fb2) (w 0xddc7eb861b089e 0x18fc196825d0d7a 0x8f41188a9705f6 0x20ec7ef82db1086)) (q (w 0xb6c7dc8fcd05f6 0x1d400a800f164e 0x198c5bb8fbe9f57 0x206c708867b113a) (w 0x2eac40187fd0eb2 0x3f7e492892f1f7a 0x3f4e7f08fd312f9 0xe7c22783e31fa9)))) (q (q (q (w 0x3f7c7e98fd596ee 0xb6c1bb88431eb2 0xddc6104fd38c62 0x29743e08bee9fbf) (w 0x154c35f884b108a 0xf4c59b4bef8206 0x37027f1c0151d4a 0x6fa6e0c37705b6)) (q (w 0x21bc00d813118e2 0xbdc1318fe31b82 0x3c59380171076 0x1d47dc82db002a) (w 0x6fc7ea81309b83 0x3ee44218075002e 0x172414e823b04c6 0x3f5600782db06ee))) (q (q (w 0x30ac49a8fd311c1 0xa7411d8263047a 0xb6c17d83770b92 0x2c9c7e88fd49fc7) (w 0x3f4616d8015001e 0x22c230dcb230c35 0x3f8c47f8fd31a06 0x8ec11e826305f6)) (q (w 0x210c1bb85c9053a 0x2722591cc2b05b6 0x2c8e591897d1fc2 0x172414e88430c35) (w 0x23fa30dc2db06ee 0x210c6158b771646 0x172414e823b047a 0xb6c17d863106ee)))))) (q (q (q (q (q (w 0x3f440ed861b089e 0x3c5938fb9152e 0x37047e68075002a 0x3eac4f7461b85b6) (w 0x2a5c4218c2b11fe 0xbd40078b271f72 0xddc2e4829d0476 0x186e16d80150c36)) (q (w 0x2542591cc2b11c6 0x21145b94d039f96 0x3eae3b98a091432 0x370430d8d031645) (w 0x2c9c7dc8a971f9a 0xddc16d8015001e 0x340c12889509a07 0xb6c7dc8a971646))) (q (q (w 0x186c00a800f164e 0x3ee454b89509647 0x540078b2705b6 0x1d641584d038c36) (w 0x27c1fa8b369f97 0xfd630d8dc10142 0xbdc11d831906b9 0xb6c1bb83f51fba)) (q (w 0x370461585c91f72 0x367c4a743f59646 0x255461084cb1952 0x12340df811b113e) (w 0x31c00d894b002e 0x186c490826305ee 0x1d47e68d031646 0x2cac0078b271f72)))) (q (q (q (w 0x541bb82db077a 0x1cee39d81f69a07 0x10de129843712c5 0x98c17e8d0307e9) (w 0x27a21fac2db1f72 0x340e1fc8fc11f6a 0x3eec4f48251126d 0xa9442188fe9b3f)) (q (w 0xb6c1bb823b1d8e 0x3c34348837e854b 0x3b8c470880314ba 0x23e4152823d04c6) (w 0x94449242a591ee 0x8f417b883b1306 0xe1c7e48b349b83 0x1e2c5028a2d06fe))) (q (q (w 0xf1c56b89411936 0x18fc4f44fb59242 0x2cda333c6671a06 0x547dc8fcd1f6a) (w 0x25047f089509f6b 0x3f347da82fb0c62 0x2c9c16d8fb9152e 0x24827dac015001e)) (q (w 0x2a5c7da895104a2 0x3c59382db1f72 0x3ce47d64fb5802a 0xbdc68983bd0636) (w 0x3ee41bb8fb504c6 0x344e154801505b6 0x30b417b82310549 0x344c47142a585b6))))) (q (q (q (q (w 0xbf40c88fda985b 0x2b5c616825d1642 0x2a5c6898b37054a 0x3c59382db1f72) (w 0xa967db8fcd002a 0x20ec17b822b0655 0xbf616d8fb9002a 0xbf41ea820b0829)) (q (w 0xa9441d8a5f0cde 0xa9600a82db06ee 0xbf2195cfc11309 0x340c19542fd87a2) (w 0x367c6e0432b91fe 0x199c49a43d591fe 0x23fc195898b0c7e 0x76c202432b87aa))) (q (q (w 0xcac1318cce87ab 0x2c9c54b866f05fa 0x210c7e68015001e 0xb6c152884d1642) (w 0x40c45842a59f72 0x7240b142fd9392 0xa967ec82a48657 0x30ac30d83f511c5)) (q (w 0x186c5918921054a 0x3a8c22743f5854a 0x199e1f389fa8c37 0xddc4ab8293073e) (w 0x21361308a6a8cdf 0x127624e86d31385 0x3e8c36685730035 0x2cba337c66f093a)))) (q (q (q (w 0x97432f49c3894e 0x171c4264a6b84c2 0x94459f8e58909b 0x2c8650d8a16952f) (w 0x2c8e19c824905cd 0xe82593c21f1cfd 0x2bc45d64b2f826a 0x350a578c5b90896)) (q (w 0x144a615cccf1a4a 0x7d43884c2d828e 0x344e19c8e969a07 0x1b92607c277181d) (w 0x9241c34d259d02 0x37060a183a29b3f 0x2832600c1e71801 0x93c06986450a6a))) (q (q (w 0x1b043618c7d0442 0xebc1d68a170702 0x1e2c3bc8a05145a 0x3e0a72ccc9b0f12) (w 0xe4a740cae301e2 0x2ce435f4f398236 0x2ce6217863f09aa 0xe4a7d6c23d1441)) (q (w 0x130c2124fb5823e 0x3ee67248e729f6f 0x350a7ddc1f3068a 0x4141c34fc18236) (w 0x3f2632386c0820b 0x3f3632285610d8d 0x1b1a7e8c29d0475 0x19147c44fd38c8a))))))) (q (q (q (q (q (q (w 0x3f5619b8d8e9f13 0x13f27ecc53510f5 0x9bc7da4fdb8896 0x3f86530867a9fbb) (w 0x3ad20f5c4ad03d5 0x91c6c744ad83ea 0x3f962258f6e9fc7 0x19e27f3c42b09a9)) (q (w 0xda45e04fe9958e 0x3fae2178b909783 0x23327f6c3710745 0x3fbe2c2856f0b02) (w 0x273446c858513ed 0x275432a89129fe3 0x1a143458dba9fe7 0x1a2c68784069feb))) (q (q (w 0x3ec7278a669a1f 0xaca7fbc68b1c9f 0x276a3aac68b0eaa 0x3fe64fb89e50a36) (w 0x3fee2bd856b1345 0x2c2c4f64ffd8d9a 0x18fc50e83829fff 0x4006343868b04a2)) (q (w 0x1dde128868b0eed 0x23da801c33d0ea9 0x2fea802c6210c3a 0x23dc0cc8feb085e) (w 0x1a2434388f111fa 0x2c243448da497f7 0x32726d2c68b0206 0x18fc6de46f18de2)))) (q (q (q (w 0x402650c85d0a00f 0x13a42758af51bb9 0x15bc2c089a29bbb 0x13a401f84eaa017) (w 0x403e5288feaa01b 0x2362808c0350889 0x404e07680fb1512 0x32725d4c1031751)) (q (w 0x15cc7b45015a01e 0x15ac46650179f46 0x444398d3ea033 0x313624e8c4d0032) (w 0x406e093843d09e1 0xbdc638803d037d 0x40c800501d811e 0x238c4a8894b203f))) (q (q (w 0x3a561288e94a043 0x6d40df853d0341 0x409680b86cca047 0x1a14813c5531671) (w 0x28741bf50298d12 0x18c44f782512057 0x1a1c34586cb1556 0x29564228a54a05b)) (q (w 0x2aa501c49d1405 0x127459940ab893a 0x2c5624e8b149667 0x802582c49d1609) (w 0x127456a4201893a 0x2c3624e8b0c95ab 0x2caa589c49d1625 0x127461e4b2b893a))))) (q (q (q (q (w 0x2b5e24e8ad6987b 0x6a437c49d10dd 0x127441d401b893a 0x21c624e88709077) (w 0x5025ebc49d17ad 0x127400c4141893a 0x4624e80108033 0x2d7a682c49d1a09)) (q (w 0x12746574b5f893a 0x3a9624e8ea4995f 0x32fa73bc49d1ced 0x12740ba4cbf893a) (w 0x2b3624e8acc82eb 0x3ca2782c49d1e09 0x127441c4f29893a 0x310e24e8c429073))) (q (q (w 0x1d20e7c49d039d 0x127479f4075893a 0x3ebe24e8fae9e7f 0x30fa7d9c49d1f65) (w 0x12741524c3f893a 0xfd624e83f4854b 0x27ba24ec45114b5 0x7347394a5b9fea)) (q (w 0x273c1a286f0a05f 0x28b474083808de3 0x343c31a878b140a 0x21e44c78b711d2e) (w 0x1bc47178345135a 0x1bc6342868b03e6 0x1bc447e8e2f11e1 0x23d47fa89de8de3)))) (q (q (q (w 0x2542818c9e51d03 0x1002819c6c10c7e 0x7cc504878d150a 0x310462788dea06b) (w 0x40de35189f2989f 0x253281cc521129d 0x1a8c48c503b8d46 0x40dc4ed503d9226)) (q (w 0x7cc7388400a07f 0x1a2c0328c089ce3 0x275435189e8a083 0x278435189d2a087) (w 0x23e435188f2a08b 0x41260088d3ea08f 0x1a02825c01b0fed 0x28243eb878d0db2))) (q (q (w 0x264415846d98ee6 0x19143cd8438a09b 0x13ec36086ed08b6 0x302c51687a501e2) (w 0x1e3412782412082 0x101c68780650f16 0xd14442899b13aa 0x410a820c6851fea)) (q (w 0x1a82827d0471fea 0x6542a05051951a 0x234435188d6a0a7 0x20cc54389eca0ab) (w 0x72c3cf483384a2 0x59c4d58e7309f6 0xcd45c387a90fde 0xdfc3aa8775068e)))))) (q (q (q (q (q (w 0x1a2c60480fb1066 0x15dc6ee505780ca 0x25fc35189849bbb 0x40ee81d8952a0b3) (w 0x414282dc58112f5 0x306211ac2350456 0x27b417e89c91df2 0x55c344868b04a2)) (q (w 0xbf41a2875485fb 0x2a141fe505180ca 0x2ad655a8c18a0bb 0x272c4f981030caa) (w 0x2ad282fc6890d16 0x27144ed81031fe6 0x1a2c81e905f0d46 0x244255ac5cd0d12))) (q (q (w 0x24527f9c9cf1556 0x194158505f954e 0x34ee0818d3b0622 0x1b5c3698e7d1879) (w 0x2c2c821506180aa 0x252c5858950a0c7 0x1a2c6dd89c8a0cb 0x9247f950678d0a)) (q (w 0x41a60f983451a1e 0x41ae12483390ea9 0x271268fcd1f0e05 0x34ea836c9cb0d46) (w 0x1e3442283ff18fa 0x77c5c38a390dea 0x15742a5906f83de 0x30243ba87731412)))) (q (q (q (w 0x11742fe82aea0e3 0x1dd43b987a90dea 0xeb22fec68b06fe 0x3a5a185c6b90616) (w 0x77c69d46b9867e 0x34ee20383ff18fa 0x1bd48008345136a 0x2824422878d0ee6)) (q (w 0x2e1c6a68a3908ee 0x30642a58c9d0eea 0x4006344868b0206 0x255a839c553129d) (w 0x1a9437550758d9a 0x34f420083370392 0x41de0f98e97095a 0x26aa83cc0e5077d))) (q (q (w 0x13e427a8167192a 0x1a8c4ee4c9580ca 0xa1c1e383a4a0f7 0x2be42d4507d826a) (w 0x1f0450c87eb175a 0x41fe0f98feb0f86 0x72c2cd833710e9 0x1e345d48e731d2e)) (q (w 0x28242a28b870fde 0xe0460c80610eea 0x40c344868b1bf6 0x41ec4fa508183e6) (w 0x225460d8e572107 0x155c19b88689caf 0x39cc74b84ad18fa 0x1fbc3c688450b52))))) (q (q (q (q (w 0x129c0f987751412 0x10048178d8ea10b 0x21243c98a5d0fde 0x91c1a483371096) (w 0x3c347458fa104b2 0x26c44c990878c7e 0x7cc342904310fa 0x27ba844c4a70d46)) (q (w 0x1a2434289d1204e 0x3fdc4198d0ea04f 0x13e47394833868a 0x1dd45c387ef02c6) (w 0x22ea845c68b0702 0x23f484580fb150e 0x29fc0f9883311e6 0x1aac28b86a90c42))) (q (q (w 0x23ac81784009067 0xcdc12387930fde 0x3c442588490692 0x3e845b8837f01fe) (w 0x23cc0cc90852116 0x41044748857200a 0x7cc342868b1066 0x13343548a7f0c42)) (q (w 0x23c2419c6ab0a2e 0x15cc47748eba102 0xbf4687502f9f46 0x215c47542fd868a) (w 0x1af417e88eb91da 0x188453f81f30de2 0x55c419852b09e6 0xbf6355859d0d52)))) (q (q (q (w 0x90407881cb027d 0x17f44a28c091816 0x325443e89d71326 0xd1403284a71f76) (w 0x17f60f9868b208e 0x1af44758c8720d1 0x17f42798a9b0de2 0xbf4354862705fa)) (q (w 0x409c83f89fa8bfb 0x27bc2538e5713a2 0x385417e868913ea 0x2a1c82a46f18bfa) (w 0x40d41c080fb1067 0x16546c748eb8d16 0x3fc1bf8e73048e 0x212484590850fde))) (q (q (w 0x26dc4eb8349066e 0x3a2c7d08889133e 0x23ac81f863f2112 0x1a2c28b9043094e) (w 0xbf40f986ab0d0a 0x23ae37885fd1c2a 0x1b3472bc573105d 0x3ec4678fa19f46)) (q (w 0x409e3458c9d0702 0x1bc647586f1206a 0x273c4de888f2101 0x272484389caa083) (w 0x38bc4d6898f10f2 0x7cc34284a72082 0x23ac29584f30de2 0x167417e85fd1c2a)))))))))) (q (q (q (q (q (q (w 0x233a17ec6ab02ae 0x1d522fec9c70afe 0x39b44ef806504a2 0x414447846f191ea) (w 0x3fac82888f691d7 0x409c3ba8a3911d6 0x188453f86f11c42 0x1af417e86a90d12)) (q (w 0x27d428d907a91d7 0x3884822504193ce 0x41ac82f50698a2e 0x40c60c80650a86) (w 0x1a2434589c711ea 0x411c032906aa0bf 0x1af482f851b156a 0x1aac17e88eb20d2))) (q (q (w 0x271c7f589de956b 0x41b48319046a0bf 0x1dd451c905f0a36 0x41a43448ab5204e) (w 0x2ad635582fd11d6 0x146c8368feb2085 0x409c3ba8a3920be 0x23ac8348ab51c2a)) (q (w 0x23ae17e86ab0d12 0x419a55ad05111f9 0x1bc47108ab52002 0xbf4475862114fe) (w 0x1bc47108bfb0d52 0xbf4354862114fe 0x40dc7fc46f191d6 0x32740329070956b)))) (q (q (q (w 0x23d47368103182e 0x3fe634589b3138e 0x15742a58cb720dd 0x30243ba87731412) (w 0x327460c8065068a 0x146c83690470206 0x1a243458e151ff2 0x23ac3788ab520d2)) (q (w 0x417a475c6ab05fa 0x1a2434589c71ba2 0x41b480a9042956b 0x41a44758ab50a36) (w 0x1a2434582fd0de2 0x296c47f42fd8d56 0x29fc354862113f6 0x27bc58589d08de3))) (q (q (w 0x1ddc40148eb91fe 0x1a1c4e482510ba6 0x1dde4e489cf0c7e 0x1941289003123d) (w 0x296e47f89ef205a 0x2ad64c18a5312a1 0x16840f088690f3d 0xd1c4d58d1720ae)) (q (w 0x1dd43f787a9094e 0x1bd415783050096 0x10b420c80650eaa 0xdfc3b98a190baa) (w 0x150c34382510d16 0x28642e986310d92 0x1a2c128837f0ee6 0x239a65bc6bd0d0e))))) (q (q (q (q (w 0x296c55a8cb71ace 0x3a4482b4a5b8be6 0xcb44c4895707ba 0x18fc03282510eaa) (w 0xdfc3b98a190ba6 0x32de343868b04a2 0x359e1ee832d0819 0x129c4718dd197c2)) (q (w 0x32dc47e819911ce 0x17cc34286f1156a 0xbf43108a7f14b6 0x1e743dc46f18d52) (w 0x23c252dc9ab089a 0x28e452d90051fd6 0x1a2481387750f52 0x14ac27986210be6))) (q (q (w 0x1aa42ce81570de2 0x154c7ff4a5b8d56 0x2fec3bb81031832 0x188453f86f114b6) (w 0x1bc635486890d16 0x274448f82491b49 0x38545558d9911fe 0x1dde7e386cd0a86)) (q (w 0x296e5d68adf1fd5 0x38544fa89ef13a2 0x341265bc68911fe 0x76c65d4cbf997e) (w 0x1946188c110a86 0x40c0ab868b11fe 0x298465b4c1193a2 0x277454d8c110552)))) (q (q (q (w 0x262c4fa86a312b2 0x30c2608c6f105fa 0x32ee0818cb79df2 0xbf482c8a9b12fa) (w 0x1a2c6004da58de2 0x411c03288331803 0x1ddc37886ab0a2e 0xfea3bbcda50de2)) (q (w 0x13e429b8419048e 0x17442e980d7038e 0x28640b181a70b46 0x1dcc5c386f70fde) (w 0xe04023805d0eea 0x415407d81e71802 0x1b3454386310a86 0x129c343868b0d96))) (q (q (w 0x16740ab852b2086 0x252c7f5895081af 0x409c3ba8a3914a6 0x38546d280d71536) (w 0x1aac3448c110eee 0x154c61840d78de2 0x3ccc73b41c78206 0xcb43aa8249207a)) (q (w 0x300482a83dd081a 0x420c17e905900ca 0x37421fdc6f12076 0x385482184a70c7e) (w 0x420c81d83fb208e 0xbf43429059207e 0x27421fdc6f101ae 0x25f227cc9fb038e)))))) (q (q (w 0x252a2d1c989038e 0x168c5298957038e 0xbf41fd8a9b09f2 0x388447540d781ae) (w 0x388477641c793ce 0x359c60643fba072 0x23c44be806520ca 0x1dcc51c86f51fd6)) (w 0x2ad41fd90270eea 0x71c17e86ab0d12 0x35c354862114fe 0x7f7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(34,89070240825351),(51,9740061028098951421956),(56,8560050449808729768068),(57,92368641532036),(58,959369536578281629),(70,66498483964537087903080581),(72,66498447125092136012382340),(77,14942214005766452543494),(84,102816283893919),(85,95668115996806),(90,180324605132817),(94,128451320029296518781566984),(107,1121461734667100185),(109,130869245464505973024653331),(114,117658147291287),(122,1387137825643929619),(130,983017480915911201266231123974),(133,1703885825068828578298268649308164),(155,9866139701226494640779349021149481066978768789510),(158,1252017190694215698),(159,212945635287622766310694371332),(160,64382199801014222205427859),(166,968378385771675807),(167,9408812373322172383384),(168,963857191877664914),(169,963870386017198226),(170,117659959255191),(183,53198971810228306418278551),(186,631424682789077917966160699526),(204,1026913082406707240),(205,8154447271713762754692),(212,25942680003081725013854013281011702741382419578886),(224,96725650673923516201844767),(227,76775977050990740410638361),(231,797232802361991302),(236,100617260679327),(245,1585320401322614801),(248,10330613552982870114321),(256,1013405584475758726),(274,94905178111042243768115226),(276,124825391170226766032961571),(281,1035923583283822759),(282,70126147164367078200500387),(318,1026919682631073957),(322,106115422937242),(327,1324083581899038754),(328,1324114368627269666),(336,70126220951332925597876386),(337,1035923583082487970),(338,1035930730243580061),(339,4612172460518827106333),(361,65798611401359282513404559324264660998),(363,6085460710890110692861538700902412),(376,2431064375634437656085536154981390103377748101),(377,71636086715060426458071173),(382,1121461732519616537),(385,1924905699427054138844654218362020541764606029068599607300),(389,1924905698787647186123845082854432114437705965966068940806),(405,10330460425648139870228),(413,10920675176161690656776),(421,1582186420220897410657437207363590),(429,106115087376541),(462,104465887019143),(474,94905178111042243969409047),(476,71333670855769177309012108),(482,1148520721598988442),(490,1441240395807178800),(506,102815948365981),(507,1144019321196298385),(509,9335174024605827768345),(516,563017030140534825),(523,89070240825411),(528,887298196832829572),(529,109412279795844),(530,950348591616016516),(531,1022406185653944452),(538,973128469002902271657532473380),(539,13134644785965663854597),(540,11953940565911115702276),(544,125358554316997),(545,8560320698774942154884),(546,125358017388676),(547,125358554259588),(550,179227241136199),(551,1753287),(552,1884359),(565,14942340130748496445506),(566,923326993851793540),(568,986377388634980484),(569,89070240825423),(571,1531270608053706772),(575,128452353245149422426816524),(589,774708206148550700),(590,126458334470357),(596,436887648439812113),(598,175928370536465),(606,14647120165776485146642),(613,981902380739747986),(616,2535551293663981873273282519965702),(647,7969961829224420925593),(662,74961665948361059875356820),(668,124834135071054884078067732),(676,12986944727088997072925),(710,1135030266232471708),(712,202317388062768),(715,255925562459823666745485889574633388269659750064504836),(716,1576312652513886238),(717,1576312102422495262),(734,2048768509300306193827614299308036),(737,14905446649199623692322),(741,126459139874978),(756,1062977070912282820),(765,16711630906),(766,9335047913369357680668),(781,136904768659655),(791,124826092412250233525387314),(796,208915598762085),(813,9298118388183951843461),(816,138554371711148),(819,1135012122008674428),(821,1648378493627318318),(823,842266049990860924),(824,16040902830),(825,17047609518),(826,463926292795531284),(844,302093036513265115335368261654),(850,218261044904022),(856,136904567357609),(860,1441205211434950681),(861,1764762774112797123438590556241924),(876,1391752477959266352),(878,2028404381750012634529708617285636),(879,49183383155929166574764193563919220742),(880,14499438098204019703812),(881,1825580282690812405835944039596036),(882,14647012050793696116740),(883,14794586003383372529668),(884,14794766178158820032578),(885,14610172612439680614406),(886,15089733908562725355524),(887,10884056434532395089986),(889,11400650846886330859556),(890,3481897),(892,3547417),(893,15237708729900702588978),(896,3219725),(898,3350797),(899,1582216129874555527191914881269764),(900,14462598659850004201478),(901,1391638675888308249),(902,14794640053176776130566),(903,128451984121095870547787811),(904,15089787958356128956422),(905,129661795582611912733114394),(906,14647192232167689969698),(907,15385134061506068627506),(908,1139547061073256666),(909,1724168240415099279843836362399750),(913,154487894016032),(915,1955580069388444942356),(916,3449113),(917,3219739),(918,15237560108916392214578),(919,462801633251041998659497548712663824072710),(920,3350811),(922,102816619552941),(923,3547421),(924,1947304454500553425822304321011718),(925,119687198065345722786709520),(927,3350817),(928,15532708014095745040434),(929,15938536383717355175986),(930,11419197076555677939049360733958707010131013451780),(931,3252517),(933,3252519),(934,3350823),(937,3449129),(938,4390563806714154745864),(940,3547433),(941,3219755),(944,3350827),(945,3416365),(947,3481901),(948,3547437),(949,1603350193599430724),(951,2398315446753187594260),(952,4612235504314728464413),(956,3383611),(957,3416379),(959,3547451),(961,23576378033472625478598662),(962,3350847),(963,756693807639068712),(969,3547457),(970,3187055),(972,3252549),(974,3285319),(975,3763523139640452431888),(978,3449161),(979,3481929),(980,3514697),(982,14352044320389790793794),(983,14499618272979467206722),(984,14610298737421724516418),(985,2150173130585465956269840052797468),(986,215512265834582),(987,15053020595190753755202),(988,219910312345686),(989,224308358856790),(991,810694666667368456),(992,3449173),(994,3136315825087020564500),(996,3383639),(998,2892119),(1000,3514711),(1002,3481959),(1003,3481969),(1009,139648849559684),(1014,13135468948546837192740),(1015,3514721),(1016,1026909785281298532),(1018,729668911339962396),(1019,963859390498111574),(1021,1878069771338817572),(1022,3449189),(1023,1715930838434856996),(1026,35667370448773167937355846),(1028,954852191243370580),(1031,810737003167514676),(1032,864780198695960640),(1038,100066430959748),(1039,136350314676356),(1042,37783433399989785114329138),(1043,729666712316706840),(1044,1134996176338190460),(1045,4612172439626294001684),(1046,544758000333823975430472908932),(1047,119860996178004),(1048,65894279507321682803384404),(1050,990909029164671124),(1051,119697676230353639839383581),(1052,7121285486198861832326),(1053,58337570675921678262050950),(1054,62870636635070970534658181),(1056,1523770),(1057,140200283398314),(1062,1121526064956645539),(1066,14647012061241271173124),(1070,986391134744920196),(1075,35667112162822141646258196),(1076,2150175607069896720337866078683142),(1079,58337570702943275355152518),(1080,6899906537418279641241),(1081,14631403655),(1082,12949965645805820968966),(1083,202326179184688),(1085,2535571098588731946571302363709446),(1104,292183169190877664491053121606),(1107,554626153516774707917492453380),(1121,3121495),(1124,6494033130150792765585),(1126,119860458913820),(1141,9371972926718999961625),(1143,119860459012136),(1154,689133216292995105),(1157,10920927381589718278152),(1159,119860459044908),(1172,1585320401322909725),(1174,119860459110452),(1186,2398315446752919101445),(1188,869297544165146778),(1198,12138489076939800231958),(1199,292184378116674760022579347526),(1200,1441205211434917905),(1201,1603350193599184932),(1206,1333101226581344292),(1207,11953940565911115702281),(1211,9187519006129589092484),(1213,119860459208768),(1222,1657384041869484077),(1224,3023145),(1226,3984933595476148912153),(1228,1657384041869320233),(1230,13134568225872583958569),(1233,16644784332),(1235,12752158772),(1237,1477234008789426201),(1239,1441205211435089945),(1245,815240603533221972),(1247,138553096503420),(1249,196270074110000),(1278,175926223028269),(1279,1531279404817883218),(1280,563009333559164957),(1281,1013405584475791494),(1282,3416373),(1283,208915598770235),(1284,3449141),(1285,139104060448981),(1286,2150158270771006118228631549427716),(1287,864796144299327633),(1288,3416405),(1289,1535763211222384672),(1290,120410953269398),(1291,169328750534692),(1292,3481957),(1293,2924853),(1294,1391671665264181284),(1295,1582191371073917402547305542893572),(1296,2398292924906760044552),(1297,126459139874981),(1298,1026915284316102803),(1299,3383655),(1300,2941285),(1301,16711852185),(1302,3416445),(1303,3121473),(1304,37783433305407044301864985),(1305,2924865),(1306,209461327675424),(1307,169328750534676),(1308,3514709),(1309,3121461),(1310,37783433354950488090910740),(1311,1387164214124494889),(1312,102767254987908162347769876),(1313,1387164214124494893),(1314,1387137825644060713),(1315,8707655931444088512657),(1316,959366238378950813),(1317,104466155282579),(1318,8560320698772056490117),(1319,1711436586065502237),(1320,2793781),(1321,17114341559),(1322,230913347657850),(1323,1535745066797285396),(1324,3578907063622308175897),(1325,32644797613784468996661273),(1326,3547445),(1327,1148524020402372778),(1328,2072685),(1329,124259512524978),(1330,139104060350621),(1331,1441187617638162457),(1332,104465887043734),(1333,1067465273215590563),(1334,14295670931),(1335,3121521),(1336,88521357598816),(1337,1589821251701588036),(1338,194072191909980),(1339,4612235510914550038560),(1340,136904768659609),(1341,2892097),(1342,4612172457769041264672),(1343,16711999717),(1344,1049464621353025701),(1345,1121522215390953637),(1346,2089023),(1347,16980287645),(1348,8302007727800892760212),(1349,125908175700131),(1350,8560320693827207323812),(1351,7896030720147173081234),(1352,2150158270771006118235229424582662),(1353,1044928033423794309),(1354,4612122914324446683161),(1355,3984960646211776692265),(1356,139102785282197),(1357,16711868629),(1358,1067481220161093810),(1359,136904701681880),(1360,267425577478455518377904734220),(1361,7859114700806403817619),(1362,954858789118541908),(1363,139103590645933),(1364,2629941),(1365,16980418733),(1366,454916894382858265),(1367,2531629),(1368,12147957907),(1369,2629933),(1371,209463475404832),(1372,1531271707766587412),(1373,1481734860644696132),(1374,990912329042010260),(1375,17114341563),(1376,15369412771),(1377,12148088995),(1378,3416421),(1379,3023205),(1380,1661887642906165284),(1381,454916894382989353),(1382,869295344739131526),(1383,37783433354926297895436300),(1384,3136239255646212751385),(1385,100616656674966),(1386,824256599149428880),(1387,105015240040582),(1388,855784545857069206),(1389,869295345141883030),(1390,228705666990128),(1391,2924885),(1392,3726683693040166936612),(1393,980563363679120083354257047618),(1394,3800484171886946000916),(1395,12986944727638283100185),(1396,104465886789779),(1397,1878069770600488980),(1398,208915598639163),(1399,1711436583582261277),(1400,35667296639277774712512550),(1401,8560329682331811217544),(1402,16980222149),(1403,1148518522240098454),(1404,16979435613),(1405,176475173322772),(1406,12148121763),(1407,815249400700100756),(1408,3800484171886610382868),(1409,8560320667435773747336),(1410,6899884012822066233478),(1411,4482954797575102453441908524089478),(1412,1535756613347213332),(1413,454910295165706265),(1414,57430728741759516167766150),(1415,106115422937238),(1416,1044931881915932808),(1417,1148524020670529670),(1418,1148524018590154886),(1419,16980385949),(1420,1711436584656273453),(1421,15385147566806989709348),(1422,1148520721599053974),(1423,2031679),(1424,196266785415204),(1425,90673421260580225223573545),(1426,106115624198313),(1427,2150185509078721655928410628833286),(1428,6494033129601171218568),(1429,1148522920890466438),(1430,1387141124380196884),(1431,104465887019031),(1432,842273747578904733),(1433,6899906537417474179206),(1434,208915598639155),(1435,104466155413667),(1436,4612235513113439019090),(1437,725165861937872960),(1438,1117018063993380901),(1439,196266382737444),(1440,3726683693039764258852),(1441,553998284067610660),(1442,12545173125541533229081),(1443,12618104422856248696854),(1444,255045572327589054522597621764),(1445,837765198806908986),(1446,169882936098924),(1447,208915598630941),(1448,1657384043010195473),(1449,4612235510914080219156),(1450,1148524020133920928),(1451,1603340847884836900),(1452,1076457628526428294),(1453,7969952822025031721093),(1454,990912329042010308),(1455,69822587350213885338714246),(1456,8560320698775009304709),(1457,124259244089522),(1458,1139531116543770772),(1459,9187509965941898281093),(1460,12550840484),(1461,869299193029795985),(1462,1387155418031357977),(1463,9335174021313602289812),(1464,37783433354953237272592409),(1465,14021128846213328445476),(1466,881488572200419183259267137589),(1467,968374537145335961),(1468,180326417088520),(1469,1387141124380270633),(1470,911223009354661948752514285616),(1471,1603349094557589540),(1472,114861087508179586625798180),(1473,2629913),(1474,453139857702033824449130864660),(1475,3514649),(1476,12483649703),(1477,10920688689159931633669),(1478,8449626716386507464867),(1479,104465886945443),(1480,12544168821175362166809),(1481,968378385771675801),(1482,16711950489),(1483,1261030437799796756),(1484,10330613552983138574356),(1485,16711868569),(1486,1531279404817883156),(1487,1531279404482338836),(1488,15385039467769938346004),(1489,1603338098971156525),(1490,12544240887016877957140),(1491,12544240887016878153757),(1492,84628386424216047893815318),(1493,1603340847750488100),(1494,1603340847884836949),(1495,1337628469735628836),(1496,32644723678169042738511897),(1497,2398261396960320888852),(1498,118209782268051),(1499,193520556802080),(1500,2695489),(1501,1337604827618082848),(1502,3726679198785180246041),(1503,1031423832416952468),(1504,125906363785385),(1505,1040435979809603753),(1506,102266461061291),(1507,202864257908784),(1508,117110136520861),(1509,1955517018993661739016),(1510,228702781161504),(1511,208915598884965),(1512,230903952146464),(1513,4612172462718655815748),(1514,4612235516962333802564),(1515,869292046472691846),(1516,13208400238163696214054),(1517,9187509997279993208996),(1518,963870936913961112),(1519,563009333223882800),(1520,563017030879019056),(1521,16711950551),(1522,4612068869479650795540),(1523,37783433354950489835978772),(1524,2810153),(1525,118211594469399),(1526,12545173129390964776980),(1527,309521886043776930732528926745),(1528,100615380688935),(1529,1531291499445788692),(1530,12953452577),(1531,3800452665383399850052),(1532,18445127752557667787647279751185350660),(1533,623990696393725849826863939609),(1534,3984951637365536497684),(1535,4612172462718655553572),(1536,4390761967845732720648),(1537,139652809531549),(1538,119997251088368065889599494),(1539,1477234008789229576),(1540,1955580069388444925960),(1541,2398292919958219440136),(1542,10920927384338698674184),(1543,1031427131153162388),(1545,1711436584387567645),(1546,626472621544319245612974538900),(1547,563000536660877337),(1548,3394583760614417907732),(1549,16711999657),(1550,208915598680155),(1551,1441187619047579689),(1552,127007687327907),(1553,12618253054838091432006),(1554,14351864145614343290884),(1555,8117346601489669456017),(1556,12618104424505784590406),(1557,7822243745500931227794),(1558,968389381894627481),(1559,17114292407),(1560,535978938896654356),(1561,1040435979809530006),(1562,12618104419007823659030),(1563,1878069770264944708),(1564,208915598639149),(1565,140200685731974),(1566,1148522920622030982),(1567,869292046204256390),(1568,1026913077574344741),(1569,58337423101966889293914246),(1570,7822230225905956069522),(1571,1531274456680013844),(1572,1711436585126035539),(1573,6383294111765882896529),(1574,8154379719369760850082),(1575,1026915284315185189),(1576,869299743993495686),(1577,8707908163811694452905),(1578,1040455772024987687),(1579,9334723597021917913124),(1580,10662695505647880470594),(1581,17114316911),(1582,881516070392514679996881862677),(1583,140203706032315),(1584,106115422937223),(1585,1148524020133838998),(1586,8412471985915394564120),(1587,106115691372688),(1588,972895730301067417),(1589,12751929368),(1590,4612100396326310027293),(1591,4612235508165166907412),(1592,995408229403304106),(1593,106115154411564),(1594,1603340847750209572),(1595,8449410519962276364451),(1596,779215655408902277),(1597,56221544649715656311455884),(1598,25502392427),(1599,14021056788618216644628),(1600,13208400242012121243686),(1601,131403183644834),(1602,140203705983159),(1603,436895897461530649),(1604,17114259615),(1605,68725584339012),(1606,2150098839976533167854894152990724),(1607,262472608100405034160608231430),(1608,12147990675),(1609,8264956585625412206688),(1610,35969122229775313708253209),(1611,176476985524232),(1612,1603336998385721380),(1613,175926223028265),(1614,1387155418031472665),(1615,2398355981899552628777),(1616,1116992224263118997),(1617,3136185209702173712409),(1618,130872972296792509442629640),(1619,1531274456545263635),(1620,1121520017039089824),(1621,90673421170501635002310673),(1622,1333091880732491801),(1623,1148524019462701190),(1624,16980344941),(1625,76171514163677233965932569),(1626,13208400238163696074790),(1627,1139476132371275796),(1628,977398781111894113),(1629,1139476132371275801),(1630,6051198665896525602885),(1631,869295345007566982),(1632,1148544360092328098),(1633,202326180470832),(1634,123314344747336099095494722),(1635,1603336999258464292),(1636,16040902833),(1637,1144041864204951750),(1638,125906229543085),(1639,12282405028),(1640,7822153659764220010642),(1641,1121526065091354788),(1642,1035932928931324066),(1643,1603350193733673045),(1644,3984933615818724737053),(1645,69519986951421555606069398),(1646,2810137),(1647,14631403702),(1648,1008892082800304153),(1649,2089071),(1650,233663334547504),(1651,963857191877664917),(1652,7896030720147173081237),(1653,732945134816641655683791659016),(1654,13134644785966536302633),(1655,12102077543226641268744),(1656,19647000139807061178581012),(1657,1535783004847767588),(1658,3984951637365066612804),(1659,19647332203721133792616457),(1660,2398342471100536193044),(1661,10920711208807604494361),(1662,4612140911130032021512),(1663,1391667815899308068),(1664,153933305774087),(1665,1012664271464551554390421651462),(1666,869295345007591558),(1667,27404360062709763976092039114932252269254893764612),(1668,136903627808966),(1669,15532982768304275136537),(1670,17113669695),(1671,4390617852658932023328),(1672,1261083214357930004),(1673,11806353092075116109849),(1674,1531277205727518740),(1675,195720251220004),(1676,3023157),(1677,16644579511),(1678,2031809),(1679,1211524377943007266),(1680,1387155418434150425),(1681,14610312254268725903426),(1682,8052879214241725106761782192553988),(1683,1878047778421514265),(1684,140200686051488),(1685,99517413359749),(1686,63140865323836744350787136037151031302),(1687,1860053724232704050),(1688,1531276106215890964),(1689,10330604558978157584404),(1690,1144053408337788972),(1691,1441187618846269481),(1692,1441187618846138393),(1693,19084473708990556293768406954273581072046268248467488773447696),(1694,193520556695584),(1695,801729803912790148),(1696,100617461989524),(1697,12282405012),(1698,153933775577095),(1699,18444864046566870888793636277804122116),(1700,1333091880732508165),(1701,1441205211435089949),(1702,10330469437794794242065),(1703,1603340847750127651),(1704,2150158270771006118239079124484100),(1705,105564659392553),(1706,100617259638807),(1707,140201961201748),(1708,3791275063645512537353416850561782706618810372),(1709,1148524020133937302),(1710,102816485318825),(1711,732949363068038787095003938824),(1712,1333091880732483592),(1713,1062975419295498403),(1714,980472087565787576298069237766),(1716,564532698138107373520033136656),(1717,193520556802127),(1718,1711436586065559629),(1719,1711436586065502285),(1720,8264956585624875040796),(1721,1441187618107891729),(1722,1441187617638129681),(1723,973040820109872077192202076164),(1724,12961311729172319095035640455412973574),(1725,15385039467768126275589),(1726,136904701575337),(1727,100067706298500),(1728,886468435639804847612737404950),(1729,229256563884091),(1730,1333126515751460900),(1731,1657381293090267177),(1732,1531270607113715731),(1733,8707732492637753811089),(1734,1715922041267961924),(1735,419240837358325359305714266051415610802180),(1736,124259512262803),(1737,37782658542144952981594137),(1738,37782510914149167776735257),(1739,15532973720976403112004),(1740,17114644673),(1741,106114483224721),(1742,3121481),(1743,1387137825308483604),(1744,99516809453715),(1745,6715430083433273114652),(1747,532377692804023234221657227410),(1748,8523427179288354660498),(1749,10330559522982555000857),(1750,4612235513113439019053),(1751,125906363785389),(1752,136904768757975),(1753,169882935853115),(1754,4612122914324446879769),(1755,6004286544417928443361621740560392),(1756,4612235516959112183844),(1757,4612235513110821486633),(1758,563017031013466192),(1759,196271215165548),(1760,824256599484997779),(1761,7822243745502072119380),(1762,15238159087667168165958),(1763,11363649242107861958661),(1764,20771236167982662500094916836267859974),(1765,567611759686263561220191520715571594469382),(1766,4612235505416387403796),(1767,209464347951152),(1769,37783285731458304661184582),(1770,3800470679781774852143),(1771,887309743919513732),(1772,262469585527588075253608267780),(1773,100617462005910),(1774,9335079445721628975314),(1775,819743653069250706),(1776,102761830983060319459549189),(1777,1711436585126076507),(1778,102766996638913338410704916),(1779,238047824478228),(1780,123709823844385),(1781,128108406833255),(1782,3984951634066866995220),(1783,140200484659367),(1784,25692072022796068251238425),(1785,176480005865580),(1786,4612068869479650795545),(1787,3023169),(1788,4612172457770047873065),(1789,29319587364910404303265800),(1790,972861642083934217),(1791,37782510914158513222991892),(1792,1441205211435089951),(1793,138550948839547),(1794,76473007690320084378886292),(1795,990910679572963476),(1796,1040457421292904614),(1797,119860459159610),(1798,202864257794080),(1799,14020912673430744506413),(1800,1333101226581327897),(1801,118780098020886115820675078),(1802,16711983273),(1803,2941271),(1804,10367601642015057035286),(1805,7896030721796641939608),(1806,292182262238213470250569220116),(1807,176478999117872),(1808,16711950549),(1809,7971680246349215079729945590693894),(1810,229256563998828),(1811,1603338098971418660),(1812,11400637341584805478450),(1813,33550569470140122663092230),(1814,1607811458002092057),(1815,563003285439946777),(1816,1607835650211070020),(1817,1878047777414856729),(1818,2089190),(1819,119997251088368065554096134),(1820,136904768757973),(1821,1121523316178034903),(1822,2810197),(1823,35666780080896418228256788),(1824,16980484301),(1825,106114214789265),(1826,140203169145015),(1827,17114644663),(1828,194068164771872),(1829,16980410540),(1830,1657385142790258733),(1831,2398315447853034741785),(1832,202317522280496),(1833,35667370426252419813392432),(1834,13208400242012121219159),(1835,9335047913376606036052),(1836,170161455769596328516097280782108167839750),(1837,10330613559581013680153),(1838,15237542090120171896902),(1839,23576378033470976211156998),(1840,15237506057473788264470),(1841,195719848542285),(1842,990910679707459780),(1843,2941257),(1844,35667370426252419813392452),(1845,12618104422856248696902),(1846,1008898681950707761),(1847,99517749108905),(1848,3579091732649453535257),(1849,193520556818464),(1850,118781573940590636859768898),(1851,9408708772936878891142),(1852,208915598696540),(1853,262472306053458110236139733022),(1854,16040902801),(1855,262473817026211139639362863110),(1856,68917036616052349699096629),(1857,1477237308465479688),(1858,1252017190694215701),(1859,65287639426802823352459300),(1860,176479871082532),(1861,563017030409257008),(1862,616565474636954715627227160728),(1863,980554900165229981190756499462),(1865,10920927384338698674214),(1866,13134644785966536368169),(1867,1441205211434975257),(1868,208915598762029),(1869,1121517267924459668),(1870,77073374895958648399904816),(1871,3434420939639401343435736071774076892465905668),(1872,1044928033289469991),(1873,136904768676053),(1874,869290396399935622),(1875,104465886920851),(1876,13134568224770857803817),(1877,982954919004746136508650536964),(1878,13135468944696331903012),(1879,13208400238163494576175),(1880,139104060399829),(1881,7969817686545936883848),(1882,175926222782481),(1883,175926222757905),(1884,140203236270255),(1885,139103322153069),(1886,968391031162069145),(1887,855784545655709849),(1888,107606942218116409841975316),(1889,15385147566806989971476),(1890,990912328639144093),(1891,8338788606713825362083),(1892,29319919527918515348176964),(1893,4612235510914549547037),(1894,954846687443263509),(1895,1044928033423917201),(1896,896316943174353028),(1897,12544348967910376710164),(1898,1391681010508931092),(1899,972865490711134341),(1900,65288193085858804929790084),(1901,127005875265686),(1902,1261037034869563397),(1903,1040432131183288470),(1904,10330613566178083414036),(1905,1603350193733672996),(1906,140204645556348),(1907,106115422937264),(1908,106115154280476),(1909,544758907139085341769740632196),(1911,1026926279700283441),(1912,1035933478955040817),(1913,954868685662224433),(1914,963875884916981809),(1915,14056905428458348773412),(1916,2072669),(1917,139103053717686),(1918,99517144998021),(1919,68915450169053607925415964),(1920,963869837402284118),(1921,1144013822497169554),(1922,8560320691625230835845),(1923,8560081978854747472005),(1924,1044930232648343685),(1925,1044931881915957381),(1926,563017030543646756),(1927,1477256001236951120),(1928,37782732347147741695361046),(1929,4538362960727622598678),(1930,59651641914137059370634910753285062722),(1931,1148518522240229545),(1932,563009333559009305),(1933,12282380423),(1934,8412688192243149996164),(1935,64382863798220936614838405),(1936,7785341243557791547526),(1937,7859263334438789087366),(1938,12581827941052992733254),(1939,77073374918479396524007511),(1940,140200014643334),(1941,5903665253400882323589),(1942,11363649242107862163476),(1943,140204444147770),(1944,1148554806459080827),(1945,12752183431),(1946,140203169136814),(1947,3800484190580992352281),(1948,99516809453721),(1949,2924887),(1950,37783433354947741056475161),(1951,1148524019664003206),(1952,8412530538214551486492),(1953,3394592769462940090388),(1954,980563363679120080605477978178),(1955,13023932792477858709526),(1956,8117409651884117090444),(1957,1585320401322909713),(1958,118210789040275),(1959,9371810785588751483035),(1960,12544240887016877957145),(1961,102816619552937),(1962,968382783818195111),(1963,1135032457738616877),(1964,106115422937254),(1965,1116987272366301221),(1966,9150544416351546679442),(1967,9150553443343755657348),(1968,1040457421293019305),(1969,1116993324915638404),(1970,136353602519124),(1971,139650124816541),(1972,17047437516),(1973,8560050448708412669991),(1974,1603336999258202117),(1975,180326417088580),(1976,15237542086271746752550),(1977,815249400431583365),(1978,3579060210200035606557),(1979,8032626513990533241755717719015430),(1980,628940037776913479627451900052),(1981,8117553783565471350924),(1982,9297974259800998035580),(1983,567044548187548226914440323212),(1984,1013430876867133593),(1985,119988322805682997972582406),(1986,99517748977817),(1987,170158797699037393845380075860786378047494),(1988,208915598680141),(1989,1711436584656314445),(1990,93546062451159088094922321490890741448934485527674884),(1991,986392784549593245),(1992,6899875013320668119180),(1993,12550840468),(1994,1031423832416870548),(1995,37783433323401100503883788),(1996,11363649245406598373396),(1997,8449599694786998206597),(1998,1878069770264682516),(1999,1477234008789426193),(2000,139102449279060),(2001,2072781),(2002,136903761911961),(2003,2398315446753187569689),(2004,139650930303163),(2005,1391681011582804004),(2006,6087718304690961907720),(2007,1067479020399337635),(2008,7859128224800969089181),(2009,1139541012483776675),(2010,99516809420933),(2011,959382729979379844),(2012,436900845263912992),(2013,436900845263855641),(2014,810740296265924657),(2015,1071983720075542694),(2016,100617461932185),(2017,176478864810032),(2018,138555109965933),(2019,136904634564776),(2020,208915598884909),(2021,1950085029682266120),(2022,208915598516253),(2023,1116976276176281621),(2024,69823804835322751310135459),(2025,208915598639181),(2026,3434420939639644749683349256953638294986473476),(2027,17047609521),(2028,20771398447066532342024390612902699014),(2029,12618104427804520800338),(2030,99517144965253),(2031,127007687401635),(2032,202327118954544),(2033,3434452247611263752108058764759410025710010372),(2034,1477237309136625732),(2035,1531274456545771597),(2036,196270208417872),(2037,12544240880419607060505),(2038,102816619479190),(2039,139103053717532),(2040,1117014211944939548),(2041,1031440871222575148),(2042,563015381141594153),(2043,4390617852658462203929),(2045,139104865755357),(2046,16980574433),(2051,563017031013408848),(2052,1914089222039158852),(2053,139104865722581),(2054,990910679573217413),(2055,11400542747849614860313),(2056,125358017388681),(2057,614086269532854761256476942357),(2059,139654957080733),(2060,9335065932722917834780),(2061,8117540287063461699717),(2062,61963942288379895728021637),(2063,37783322642956999748558873),(2064,564564737697944496995398230041),(2065,56220954281838906400981132),(2066,17047724189),(2068,563015381141954645),(2069,3984951637363254509604),(2071,1139532213035180072),(2072,76170739359917933056491573),(2073,1711493214941192314),(2074,1391752479100117017),(2077,126458199982199),(2078,1035945573583085612),(2079,1135033564296872055),(2080,9372067512210068267104),(2081,1035953272983052388),(2082,1035951073959796832),(2083,1035945573314650152),(2084,8043699248328755789958),(2085,8043744298617606799446),(2086,1661854653530554376),(2087,69521647307001476724744245),(2089,990912328638898323),(2090,1035945572509343772),(2092,1035945574925262912),(2093,9335047916675745185856),(2094,1441292072853569568),(2096,140203169210551),(2101,4390617852658730737672),(2102,1035945576267440212),(2105,1008906380478488661),(2106,14765441148),(2107,58492522480270027479679547846105948166),(2108,7896062250293172306071),(2109,139652338999399),(2110,100609542119447),(2113,139653413519479),(2114,765084726789288166804848582662),(2117,35969122193727824387579924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188453f8e212061 0x260a27cc0d70d52 0x168e4c4897d203e 0x273a378d02112ad) (w 0x1bc237bc9ed1616 0x13e45fd85a314a6 0x29fc0e382fd07f6 0x71e06b86a90c42)) (q (w 0x41641fdca532075 0x35c0e3904105fa 0x294c4a744f98d56 0x13e45f189810b47) (w 0xbf406b81c72082 0x1a145e740d78d56 0x274481489e6838f 0x2aa17ec9fb13de))) (q (q (w 0x413c81f44f99cfa 0x1dde06b89f88de3 0x3eea419c4c11345 0x35c0f989d9192a) (w 0x129c64b8e96956b 0x10a45fdc065068a 0x30040768ff109de 0x1a2c55a84bf1812)) (q (w 0x1940f986bd099a 0x35c4c389e301ae 0x17ba55ac0d711f6 0x32563188c11847a) (w 0x2fec5b88d0f0852 0x17140f98685068a 0x359e1b98f62992f 0x268c2e39053084d)))) (q (q (q (w 0x10ec6b38f1b0d42 0x268a6d2c4ef087e 0x3d946d285710b06 0x325c4f886a312aa) (w 0x3b460088d9099a 0x19434581f31812 0x2552600c0d7130e 0xf1c09a8287074a)) (q (w 0x1d442008167055e 0x2cf46e5878b0e42 0x7cc0328c0113d6 0x222c4c389e313ee) (w 0xdec34289b91342 0x1a8255acab501ae 0x4d40b34c0186e2 0x35c55a88fa992f))) (q (q (w 0x161c2b989a2956b 0x37ea6e5c8d91b4b 0x278c4e6868b00ca 0x2ad406b88fb130e) (w 0x37462bb86cc956b 0x35c6e88cbb1399 0x18c450e4cbb956a 0x1a1c3458a0b06fe)) (q (w 0x7040788d46943b 0x1f5c42083810cf6 0x3b143bc879314ba 0x128c255852f0982) (w 0x268c41f884b108e 0x18c432b86c117c2 0x222c4d086850d16 0x1e7a251c57901ae))))) (q (q (q (q (w 0xac464d84fb0622 0x1bd43c6816508b6 0x7bc0ef8b870f52 0x30243ba87731412) (w 0x1941a2868b0702 0x3d9428a901289f7 0x2a3a6fdc9cd13b2 0x130c2128e7d853a)) (q (w 0x25546b386a11e36 0x10fc27d8dfb09e6 0x17cc2e285ef0852 0x1943aa823d02ae) (w 0x13ee06b89cd068a 0x27647b285150a15 0x27344f884510d46 0x93c12084a309f6))) (q (q (w 0x19483587551236 0x27341a28ff711b2 0x27dc47d8ab501ae 0x128e06b89871976) (w 0x152c2ae83451a75 0x1e343b986f51862 0x2e1c6a68a09108a 0x32743ba8a390206)) (q (w 0x23ec4dc84a30d16 0x35c4c38cbb13ee 0x128c7fa89ea8947 0x35c65d89f711f6) (w 0x1b5c1e38c9a8947 0x2ad67d5837e89f7 0x1b3258ec3711639 0x160c80d4cbba016)))) (q (q (q (w 0x10ec32b85f09a77 0x32dc6ff89f68be3 0x3e8c2b78f68996f 0x1a1c74a4d4d8d9a) (w 0x3a4632986c89bff 0x6c2104e958b02 0x10fc21d88730032 0x3d8e21085ec9ddb)) (q (w 0x3ecc00c80110fe1 0x4400d801c9fef 0x157c60c4ff98032 0x1b5c1ee89549fff) (w 0x4400c904aa003 0x1ddc06b9000a007 0x3b42251c4a32003 0x131c3504ed186ea))) (q (q (w 0x404e2b986cca00b 0x6f40e880bf0435 0x2a1c46c50158372 0x7cc4ec908b01f6) (w 0x35c4f1898713ee 0x407e6b386a0a037 0x408630f85c516c2 0x1b44214863119e9)) (q (w 0x3ec46c8ff1182a 0x13340ab868701da 0x58a813c0d713ee 0x2e1c3f7878d20ee) (w 0x409c1c087751412 0x129c0f9888b0d16 0x40844f580d713c6 0x128c3dc879d089a)))))) (q (q (q (q (q (w 0x12fc27985f301ae 0x35c4c3901b12aa 0x402e80589f6a037 0x1dd45c38beb02c5) (w 0x10825f5c68b0702 0x375c35085c71e9a 0x17427a6c88d087e 0x17dc36886311fd2)) (q (w 0x10a47a689eb204e 0x3ec46c8ff1182a 0x11442538beb01da 0x278c0f981570d0e) (w 0x1a8c4ec8f6512aa 0x35c26689f713e2 0x17de06b89872036 0x1bac3f785951ce5))) (q (q (w 0x1b9419b83491092 0x27ac1238e8b038e 0x382407f80f106fe 0x113c253908b210a) (w 0x26844dc86850d16 0x255414d81f31116 0x35c4ec86a313e2 0x40d41c04c158946)) (q (w 0x12fc8104fe98d16 0x3f141238ab4a037 0x3c4376901b13d6 0x1a2c3dd8fe901fe) (w 0x13cc35e888b1342 0x35c2518c150be6 0x261c4f185f712aa 0x2faa3ddc77701ae)))) (q (q (q (w 0x625f5c4bf08a2 0x2eda7f4c5830ae2 0x14b2810c68514ea 0x14b625f81571e9a) (w 0x3c341238bf91b79 0x151c29689eb1f8a 0x129c81085430aae 0x3b407f80f108a2)) (q (w 0x26844dc868517d6 0x305435e81f31116 0x25544c389e30bee 0x14b606b87bb13e2) (w 0x38222fbc2970155 0xe9a3ddc29b1da2 0x3fe25f5c3e706e2 0x286c2eb4bf98b02))) (q (q (w 0x2d843dd86a09437 0x14b260ac61f0b8a 0x3c2c768452da002 0x3d3634e829b0c2e) (w 0x27c2800cefb0d99 0x20e2813c9d90d46 0x1a2c65b483998c2 0x273406b81030d12)) (q (w 0x14b606b89e30a5a 0x3d72630cfe306fd 0x37442964cb7822a 0x3f8e70489ea9ebb) (w 0x35c344844f1fd6 0x32743ba8a39205b 0xa6c3458f5d139a 0x15927aec0d70946))))) (q (q (q (q (w 0x11dc29a82d3030a 0x1de451c83ad075e 0x2b43b687751862 0x1f640818c9d1082) (w 0x27341e383e7187a 0x13cc6e886d70d4a 0x2684445888d1eba 0x1a24342868b1372)) (q (w 0x1af42f9859d01ae 0x4012169c52d0eee 0x17b41398da90f76 0x159614d861f0b8a) (w 0x2a3a352c1c713d5 0x15e427788350986 0x3b407d842911b2 0x29743fe83810ba2))) (q (q (w 0x3f140e3884b108a 0x14b40ab86870d16 0x27dc2278e0913d6 0x71e06b84a30536) (w 0x2824422901b0d49 0x35c3458dfb0702 0x13cc266852d0946 0x71e06b89f7038e)) (q (w 0x1dd451c902d0945 0x1592296c68b193a 0x3fac5c889eb0852 0xa6c06b86890a5a) (w 0x32743ba8a390946 0x35c0e389cd0d16 0x71e06b895505a6 0x71c4aa8e4713f1)))) (q (q (q (w 0x309c59940d781ae 0x10bc3218cf4838f 0x10bc5a042d3894e 0x273c4f684a384a2) (w 0x22e2296c6870d16 0x128c4e8456581ae 0x1a1c34588ff13de 0x147c8418a7f1456)) (q (w 0x420a251c6ab0aca 0x47446c46a59736 0x1dde2a1855b09d6 0x27e23ddc687198d) (w 0x306c84144a38946 0x30c631084508fb3 0x147c0a385110d5e 0x15963ec8565198f))) (q (q (w 0x5f456b803d0581 0x29323ecc06d1dae 0x2b5c0bc4dfb8c3e 0xe941d18f4d1526) (w 0x27e2723c06d0536 0x343a251c4a30aca 0x1a244ff456583da 0x128e251895893ff)) (q (w 0xdfc504878d09f5 0x3fd445844fb8d16 0x3d7606b8899116e 0x1b0280dc3451ca1) (w 0x14b447e502d9b9e 0x9042c98d468a5b 0x1fbc1bf901b0b42 0x78c0fa8a5d0fae))))))) (q (q (q (q (q (q (w 0x3e442588471092 0x191436190210212 0x27245f0855316a6 0xd144ea88851336) (w 0x129c342868b1fea 0x23dc81488f0a063 0x14b4740852d2062 0xc0e0f183028a5b)) (q (w 0x1b62740c0690301 0xdfc36cc345094e 0x22644578c652063 0x3fda81ac0d70d16) (w 0x1b343658fa30ae6 0x27544e48f7511aa 0x1a2c8188251189e 0x1a1c3458b409fef))) (q (q (w 0x22ec81786cc9683 0x23c43458f75205f 0x2d027fbcff711e6 0x271c1289031885e) (w 0x28ac7fb88f513be 0x1aa430e84a3206a 0xc540e18f869fef 0x326c25684070d86)) (q (w 0x1e344228f87a036 0x1a143b98a090fae 0x76c7dc5037868a 0x117c27a80570302) (w 0x21227dcc4a708ae 0x2b8c2c980d30e26 0x1e642a187ad184a 0x10a421c84f10f2e)))) (q (q (q (w 0x3b426686890d0a 0x28b440d8f868e27 0x1eac3d187a50f26 0x14b2389c7131f72) (w 0x18747fb8f5d1456 0x40c44be452d8d52 0x94406b88a31456 0x187429688e71306)) (q (w 0x3e46bb452d8d52 0x1a2c1c0837f0056 0x18745cd90349aef 0x3e1e29684a30d52) (w 0x3e1c7dccb9b1145 0x22ca296c0d70a5a 0x40f27c3c8ad0d46 0x1a2c36c8a451556))) (q (q (w 0x3fde82386a90c4e 0x343680d8d0d1935 0x3bb281ac6d92089 0x40e627584f10982) (w 0x37f415850418a86 0x1f5c80d85f9080e 0x212c42387930eb2 0xd144eb90410d86)) (q (w 0x26dc38950418d0a 0x18d43518889133e 0x1a141a28be10c8a 0x90482080ed094e) (w 0xe041bf80ed049e 0x3e1c2e6868b206a 0x1e7a389d04501ae 0xac422e85f909ea))))) (q (q (q (q (w 0x406c2d08057062a 0x1f5c3f781811936 0x7d43c987590f4a 0x211c42481db03c6) (w 0x4084076884b108a 0x41b42a98c6f0d86 0xd1434486850e26 0x411406b8f87094e)) (q (w 0x1e4c3eb8d0c8e27 0x154c361884b108e 0x1c4c292906d0f3f 0x411406b8f870d0a) (w 0x41147fb903f0de2 0x226a378d04720b2 0x1a2c36c8a451556 0x35c44c88af01ae))) (q (q (w 0x2a5a389c6f11736 0x22cc38988b114c2 0x35c3458b9b1132 0x361c38447138de2) (w 0x211c0f181f50fae 0x154c6bb86c32042 0x18d481b8d091156 0x11442538be10c8a)) (q (w 0x213c45288a90d0a 0x22dc06b88b3068a 0x1bc406b8899115e 0x3ee43788b9b0e26) (w 0x128c06b852d0de2 0x174c75d88aa8a5b 0xdfc3b98a190f76 0x319406b86870d16)))) (q (q (q (w 0x2e5406b8a7f1162 0x1bc453f8f5c8de3 0x3e1a378c52d172a 0x14b406b86f1172a) (w 0x10a296c52d17c6 0x2c0a041c2730106 0x30f458646f18526 0x2be42e847139e36)) (q (w 0x1dcc51c8a1909aa 0x22ce34486870eea 0x3b2467a84f52005 0x1b2c2a185730c62) (w 0x41c82a86cd1f46 0x1a24343868b0702 0x40fc253842f1166 0x28ac821906d2052))) (q (q (w 0x306c7c390451c2a 0x306c7c38b9501ae 0x30f40a644f581ae 0x44413414d8156) (w 0x1b2c2b98fb30032 0x226c44b86cd1f46 0x2d041c082571d9a 0x22bc81488b71166)) (q (w 0x22c44558be3085e 0x2a6c70a80d70d16 0x14b427a8cc709ea 0x152c62c81f689eb) (w 0x31f436180630386 0xac464d84071ade 0x282437a878d108a 0x1a2c3b880d70ee6)))))) (q (q (q (q (q (w 0x1b32459c3450d0a 0x34fa54bc6bd1fe2 0x40c454b4b038232 0x2cf41a2856513d6) (w 0x315480d456586f6 0x1dcc37a87d7055a 0x2a5e1a2868b06fe 0x10ec6b388330d41)) (q (w 0x7da21dc5c5087e 0x1c34548873d169e 0x31f418881c30c8a 0x21141568c9b0d82) (w 0x282403186f50f1a 0xdfc3aa8d0f0ee6 0xd1406b86850d16 0x268c2b48b5c8e7b))) (q (q (w 0xa42419c5ef0cae 0x35bc188854b0dde 0x211464d8c7d0d86 0x1a1450488b30f1a) (w 0x31f46b787b08ddf 0x2c415848b38d0a 0x34dc0e082910e12 0x1de43a486850d16)) (q (w 0x1e4c2038759107e 0x71c42042919096 0x1f0426a82910a86 0x1a2464588b3108a) (w 0x20cc48d48b3868a 0x1cf421d823d0492 0x222c4d089b90a46 0x409c2e280d7116a)))) (q (q (q (w 0x19542f7473d93c6 0x2a5c522823d1236 0x1a2c227843b0db2 0x2f82419d0270b8a) (w 0xd142538a97192a 0x20cc4fb844f0876 0x10ee81385c50d0a 0x20ce1248aab1235)) (q (w 0x1e7c4fb44fb89f6 0x1a1421d89cd09f6 0x374439e89f68877 0x13ee47d843b13c6) (w 0x1cf621d8ffd13c5 0x1cfc0fb80b10ea9 0x31f40e1854b0f6e 0x211464d86c31ade))) (q (q (w 0xdfc6878a090f1a 0xd1406b89a11372 0x7de342868b0ee2 0xa4439fcc2f1081) (w 0x1b9445984d30d86 0xe046bb80ed01f2 0x93c120891b0dde 0x1dc446c81f70492)) (q (w 0x26e4342868b068a 0x22d4446888b1342 0x1cf44fb85f301ae 0x23ec21d84fb139a) (w 0x23ec2b281f7a04e 0x287481889cc8523 0x2cf44f5829113c6 0xa461bd88fb03ee))))) (q (q (q (q (w 0x27ac1488ff513ed 0x261c47d84a303ee 0x10fc80f41f789ea 0x1dda148c9cd1eca) (w 0x154c4e68f650a32 0x4846b3443b89e6 0xa4428c86a109da 0xa4627989cd1eca)) (q (w 0x171414886d91aed 0x17cc3da888b1342 0x159406b88b509e6 0x268c2bd8f808523) (w 0x14341f684c50402 0xa444f1851d0dae 0x35c45a8147111a 0x3d9428c850c8523))) (q (q (w 0x212c52e8d77139a 0x2684342843b0d86 0x35c45a81471116 0x134e27985f30f6a) (w 0x8044d184af0b65 0x131436b83ed187a 0x134c4f1851d0a1a 0x2234251829113ee)) (q (w 0x7dc0a388fb130e 0x80606b84f5116a 0x1f5c4b685f92035 0x1a2c1bf87730dea) (w 0x13162288ebc8523 0x134e4f888330521 0xdec2698b3d0521 0x1144288429193e2)))) (q (q (q (w 0xa444f1851d09a7 0x35c45a814711f6 0x211421d86c28523 0x1a14345837f1412) (w 0x3dda27dc0d7116a 0x34dc0e087090686 0xa8a2b2c6850d16 0x21041528beb0e6a)) (q (w 0x3e446c8f830aca 0x13144e687711aee 0x1de43c98a5d0702 0x246c361883f1096) (w 0x1a2c27d82490876 0x222c4d089b90d0a 0x35c45a814711f6 0x1442148c29113ee))) (q (q (w 0x278c0a3851d20c2 0x128c0fb82010522 0x13d44c380d7116a 0x1724135881e83ef) (w 0xcfc7df82c11236 0x19e43418663065a 0x1a1c2e987fd1036 0x2ca440f4201a04e)) (q (w 0x3efa148cc7906aa 0x2ac34e843b8cda 0x802262c29b0e26 0x129c70489eb0c86) (w 0x6fa100d027089e 0x1f646b344fb9b4a 0x144644683a3074a 0x31e4100c2011235)))))))) (q (q (q (q (q (q (q (w 0x359c1ba8c3d00da 0xa6c44683a3074a 0xa441004565a04e 0x187c12b89ea8403) (w 0x1bc1488ecf1236 0x22340a28143098a 0x27aa2e9c23d0536 0x30f46fd8c791eb6)) (q (w 0xe8c1d2869d1ace 0x174e14d888d0ba6 0x17e62148ef70d81 0x50c262806f0401) (w 0xa6c4468565028a 0x35c45a90270ba6 0x3b43218bfc8403 0x27340bc891b13d6))) (q (q (w 0x1bc10982911bf6 0x1a746b383750a46 0x32241d18511098a 0xa6c4ec888d0d0e) (w 0x32644e64565a04e 0x113c70489eb1976 0x3b41c287731432 0x84c2e9868b0302)) (q (w 0xa6c0a182911236 0x15940a284c500de 0x223406b88b5204e 0x1dc27d88d88db3) (w 0x10bc5fe8aa1020e 0x113c70489eb0c86 0x1b64291816d139a 0x84c148891b067e)))) (q (q (q (w 0x5140a184c500de 0x276444686870aca 0x22d481385d30536 0x13ee10089e301ae) (w 0x27342278c991fc5 0xe1407681810a46 0x212c4228a5d0ffa 0xa4448d86470d82)) (q (w 0x50c262806f0426 0x13ec4fb8565028a 0xa6c2e9820113c6 0x2234342868b204e) (w 0x246a100c0d7116a 0x27344f189eb05a6 0x14742268dfb18f2 0x1a746b38c3d0a32))) (q (q (w 0xe8c1d285110f3a 0x1a1c2f9829b0f72 0xb4e0a384f3111a 0x22d4100814709a6) (w 0x43440f444d81ae 0x8140bc84c58232 0x13ee3e08bd089a7 0x41c2aa856589ae)) (q (w 0x1a2e46c85d383da 0x22d4344806f09a6 0x3d5438946d981ae 0x273422889e30db2) (w 0xb4c0a385190a3a 0xa4c06b88b50402 0x1b644f142d3889a 0x30f428c851d139a))))) (q (q (q (q (w 0xe8c1d2851106e6 0x7dc100814705a6 0x13d444688b5130e 0x1b4a0fbc4a301ae) (w 0x3ac45fc42018c1e 0x3b12169ca0b0d92 0x6c3f8444d960e 0x2aa27ac0110032)) (q (w 0xcdc1ff4511840a 0x1bbe75586ea8db3 0x209a296cc1b0a59 0x2e6c44f473d8032) (w 0x7dc06b852d2076 0x9cc130881e8a5b 0x1dde3d184568eab 0x25523cecce30cfd))) (q (q (w 0x2c3a0fbc52d03ee 0xd478e452d828e 0x3be44ff479f89da 0x9442ea88011472) (w 0x27bc4e888ff085e 0x28ac53f8c1b0d0e 0xbf23dac0d71172 0x1ed4355852714fe)) (q (w 0xbf606b88b91456 0x35c17e8a53113d 0x13542a190748f6b 0x9443dd88011472) (w 0x2544471894b085e 0x1a2435e8c1b14a6 0x1ed417e8a2b14fe 0x1ee477282fc8f73)))) (q (q (q (w 0x28e483984d48f73 0x238c2178dff1002 0x1ee452989511296 0x1aa431086ab0a4e) (w 0x1ed45158a7f0d12 0x1a9445c42fd85fa 0xbf444f8a530d13 0xfec34446a581ae)) (q (w 0xbf4352851f01ae 0x2aa06bc1f70d56 0x5e217ec21103fe 0x17ba1fdc05701da) (w 0x1a9621f868984f2 0x25523dac7ff0d81 0x310c16340d781ae 0x294c25147b98536))) (q (q (w 0x1f417541f783ee 0xf440f44a38c92 0x1ffe6d286cc8f77 0x7dc06b483391b2) (w 0x7de14d8c4281af 0x247a459c14515ed 0x10fc5ad49f19556 0x382476883a293ff)) (q (w 0x2bb250ec29b1c8e 0x127c22b4a978aa6 0x2c1e1438bea9543 0x1cf6008801b0e79) (w 0x316c6de4b298b02 0x2d6e06b893c9683 0x2d7608b812b1a7d 0xe2a5e8c0171cf9)))))) (q (q (q (q (q (w 0x1eee561838d0f76 0x310e12f826f103d 0x2b5262ac2750fc5 0xce46784c59840a) (w 0x319628f89f898b7 0x331e08681191011 0x33c608681190fed 0x343608681191051)) (q (w 0x15cc2c381932091 0x8141fa8c27036a 0x4345814d0f810e 0xdc41fa8b331a1e) (w 0xdc478d8b329607 0x332e30e8cca9a1f 0x16dc156828716f9 0x1cb43d486f50fae))) (q (q (w 0x2d0c3b687750ee6 0x2c0c2fd8361142e 0x9442178acb123e 0x332c1a284a713de) (w 0x27744e884b3112a 0x2d0e53f89ee9607 0x274458189fb09a2 0x27044f3898b11fe)) (q (w 0x3e9449e88931352 0x10bc3e24b038a4a 0x12cc0838b4304a2 0x23fc4ee89d111ba) (w 0x27e449e8b030a4a 0x3f5c30c47c598ca 0x1f1460d89f88c33 0x10bc5398bb68f8b)))) (q (q (q (w 0x27bc25981ed0aaa 0x147c4ee89d111ba 0x279c7d285251996 0x207a539c98b1f82) (w 0x27e2581c10f023e 0x2e723e2c7c514e6 0x10bc5628a1118ba 0x2d0e08e8cc694e7)) (q (w 0x21f2082c10506fd 0x2df6024804d186a 0x1baa082cf830209 0x42a62ec1dd03d2) (w 0x4644074cc781a2 0x15540838c469adf 0x43c08f8d3e9aef 0x361e1b48f1b1a86))) (q (q (w 0x3b2a6e8c339080d 0x9d400e4dfb83da 0x408c0eb81b49bff 0x64c62580aa9c13) (w 0x1342814c4b8026 0x112c46b4e478092 0x3ac605887389cfb 0xef41cf831f0465)) (q (w 0x14944e2423386e2 0x28445f6431f93b2 0x14944674bed940a 0x405c6134ebb91b2) (w 0xa9415183a302da 0xf8c1b88b310156 0x3fb2598c8950466 0x30d41568135050e))))) (q (q (q (q (w 0x1e243c687c90ea6 0xce41248c1f184f 0x8cc1e38b31123e 0x2cc647f89f50896) (w 0x1f2c3018d551869 0x3dd45f68695100e 0x2cc446e8555020e 0x2cc64fa844b06e2)) (q (w 0x93c07c842b1a8d 0x3dbc80d85950482 0x30a41bf8a371f3e 0x28143d287d709fa) (w 0x1e2c3c6878f0f92 0xd8422584b30f12 0x150c2178d349a8f 0x112c25988a117ee))) (q (q (w 0x3c4c34c4d35894e 0x3a1437085c10516 0x167c60c810901f2 0x1c24386871d1a6a) (w 0xffc20384ad0796 0x224c1a28d471a6e 0x112c25989c11352 0x41f460f459f86c2)) (q (w 0x1bd43c68c35055a 0x1db43b98a090f92 0x167c19c8b7b0492 0x274459888410896) (w 0x27d428f852513ba 0x1f140ab89f911fe 0x30d45f482ac8b3f 0xe841cf8135050e)))) (q (q (q (w 0x9246138c1f078e 0xe82598c3710672 0x2fa61b88fed19aa 0x22c13c8cbd186d) (w 0x5cc61a87e30f96 0x2fa409a814302da 0x1a445a942a5854a 0x247a5f4c1071eea)) (q (w 0xa9647f8b31054a 0x3e43e08fe71691 0x2d4c41288450212 0x210435b836115da) (w 0x374c5f488dd054a 0x112c268855313de 0x14944ee89d10966 0x23fc4fd89f50a3e))) (q (q (w 0x27e444989a91382 0xa9649e87c50b3e 0x285a268c5731ff1 0xa944f3459f9c52) (w 0x38c42ea42a59316 0x376a598c5b9085e 0x99c6c34be999aa 0x350411e8b3113de)) (q (w 0x247c19c8402984f 0x1f1c57e83c70f26 0x5b426b8d3f14d2 0x309c076810f023e) (w 0x12cc47f889506d2 0x14944e8851f13ba 0x23740f685551316 0x14944e8898b1f82))))))) (q (q (q (q (q (q (w 0xa944f389f513f2 0xc6c16342a58f8a 0x309e1b8839507e6 0x17de79985f70749) (w 0xb12482c0ed1209 0x7e42884cbd847a 0x1bc10281788a23 0x20b6212882c99ab)) (q (w 0x5e469ac1f90155 0x351e036811919aa 0x20226aac11f071d 0x20426c3c25f04de) (w 0xa3a762c25f04de 0x34d23a4c6e10e92 0xa5c1604d3599aa 0x155427d8ba69d93))) (q (q (w 0x7e461385f6974f 0x309e0bc8cd518b2 0x2aa765cba3123d 0x974160834d06aa) (w 0x3b9656987e29d9f 0x3bde0b68119021a 0x14027adc21f0c05 0x247a7aec4bb01a2)) (q (w 0xb0467a826b0c86 0x2b5c2dc842f094e 0xa5c2fb89ef0fc6 0x34d40fc862306ea) (w 0x22540bc8c2718b2 0x3354569852513a2 0x2f64733845a984f 0x1a6c22189ef085e)))) (q (q (q (w 0xaec055818f01d6 0xe8c1438297056a 0x15c03687e306ea 0x274444a8cd5184e) (w 0xaee569844b0a4a 0x3dba221c4b30ba5 0x174e31189ef085e 0x2c3404184291edd)) (q (w 0x1f8c5b3839b0732 0x20e0a188950de2 0x2f642ea82871979 0x20c4f785b9085e) (w 0x2b143d387d50ba6 0x5cc61a87cb0f9e 0x14944e882bb026a 0x237477b80838896))) (q (q (w 0x262c29289d10886 0x20c2aa88dc8577 0x8f413889ef1662 0x14944e884b31a82) (w 0x3b92041c2bb127a 0x20c087811f02da 0x27744fc82bb127a 0xa944f389f518ca)) (q (w 0x3b4428740838f8a 0xd0c37542a58d3e 0x2ee05d85a68577 0x33b22e9c251142d) (w 0x156c7ce46f18b72 0x4141b280f48f8b 0x41629f84ca81eb 0x416a29fc1c909fd))))) (q (q (q (q (w 0x1a348154b318ade 0xd842cf4b678d22 0x3ccc7f683f28b3f 0x14402980a3014a) (w 0x309e090881e87e7 0xa6c30f8da915e5 0x2e9e0f68ba695e7 0x3166087814302f9)) (q (w 0x97c790842109d9 0x5f41c78f7300a2 0x3edc78e4c658246 0x48c1c7825f04e2) (w 0x319265ec06d009e 0x31661b48cbd18b2 0x247a632cd371af1 0x28dc4b983f51b3e))) (q (q (w 0x27e404186aa997b 0x33b66c288688107 0x1c2269aca2b13f1 0x99c3c34d799cea) (w 0x10bc48b4d8584f6 0x2de05b80ba9b53 0x185c007822b12ed 0x402205dc5c50542)) (q (w 0x1b2a4bbc7c30d1a 0x8f42ea4e678bca 0x3b9605c87389ceb 0x18c42a18e311d51) (w 0x2ea77bc6cb0d9a 0xec22240bb8c3a 0x3dd61b58ccc9e43 0x2fe2681c1e31a05)))) (q (q (q (w 0x9d41c84bf98ade 0x3e1e25b8c189f03 0x2ea7d9c11b1f25 0x47c69540bb889e) (w 0x6760eb819c9a57 0x115a0ebc0f9194d 0xf0a55dc42f1576 0x420cec3bd033a)) (q (w 0x130426184251a76 0x36141c7407580ea 0x3422653c69f0986 0x15bc0ce4d3b88a2) (w 0x3ee63188baa9f6f 0xdfa6ffcdff0725 0x3e42122c855048a 0xa5430b4fd7869a))) (q (q (w 0xcfc4e18c98852b 0x36224e1c2570c86 0x29ec2014d8981f2 0x3f9e19f8fe3976e) (w 0x5f27c3c0f91f0d 0x129c4c64fed80da 0x727fac643131b 0x2b0c7ee8ff79562)) (q (w 0xdbc087838e9fbb 0x400e34e838e9ffb 0x297420380f50575 0x196436742bb8f26) (w 0x172414a46cf8b0e 0x47c3f142958c42 0x3ed43f15009821e 0x3ed65618ab11e06)))))) (q (q (q (q (q (w 0x256280fc27b0725 0x9843f140838106 0x263c5c888a4a043 0xdfa814c41d0832) (w 0xd947c3502b90aa 0x161c2b9873c9f0f 0x188414d82c2a063 0x154425285a88587)) (q (w 0xe042a58d50a06b 0x5a26a8ca051f3a 0x19644bd405b80b6 0x29ee53d8400a06f) (w 0x1c1a737c3691cdd 0x28445f9503f8042 0x41160928786a083 0xfcc01e822d1a7d))) (q (q (w 0x37e6a180df199e 0xfce07583251e9d 0xda45618d710719 0x3a462c38e909ae3) (w 0x324e5618efd1925 0x20a27a7c2cb05cd 0x40402d5047824a 0x131c1f98a6880b7)) (q (w 0x99c69f814b176a 0xda478d838f04f6 0xf41318d3e87e7 0x41261c5838d1922) (w 0x324401e82631051 0x236a825c38b071a 0x132400c5047a08e 0x40547a480eb011e)))) (q (q (q (w 0x7bc38444c98326 0x9d41318786a02b 0x9bc24d504f91be 0x413e827826904be) (w 0x23ea6c2c2711b09 0x385c30250519886 0x1b0a70bc44b186a 0x12cc7ed50538a96)) (q (w 0x416e581838ca0af 0x36fc4b1505f95fa 0x34fa4b1c42f0c7e 0x207a6dfc5c91ee6) (w 0x1402830c27504c6 0x4346b748c39186 0x32d45f8872c9adf 0x39325f8ca270b72))) (q (q (w 0x1bc0c04cb5867e 0x419629c8a0ca0c7 0x1352833c53d033d 0x19d44f65069834a) (w 0x1f043fe8ec0a0d7 0x18fc21786c1108a 0x2a4e5498070a0df 0x3aa838c1251a7d)) (q (w 0x293a075c149031e 0x31f46a84149945e 0x184605418f945a 0x10c40c74a4f83de) (w 0x305c2ae81031a4e 0xe4c1b690449aa3 0x4116648904f0716 0x413e2b6857d0031))))) (q (q (q (q (w 0x26fa839c02f10a9 0x413c0dc50759f1e 0x98c77f504f8326 0x3bfe6678d4304ea) (w 0x18525d7cbaf1c21 0x33aa30accd31986 0x411a661c7290ea6 0x1d42675c8db0226)) (q (w 0x2e862178e111742 0x2db26afcd611abd 0x3592823cc9b1552 0x23c00c4d6583be) (w 0x1aec71150779e92 0x1d646ba8d610e12 0xce45c587930df2 0x38ec05d4e238eb2))) (q (q (w 0x337e32c8cde8177 0x197a71dd0190d99 0x359475a501985c6 0x405275ac8551b1e) (w 0x4042de501583be 0x10bc76085d101e6 0x1f246118bf08203 0x2e7c3de8bf18896)) (q (w 0x39d46a04c238966 0x308c5f880ed0ff2 0x308e259842f0b72 0x79407e8a57173d) (w 0x2a4c8018a4c94af 0x2936311827100e2 0x2a4e2ae864b0d7d 0x3ac273ac08b103d)))) (q (q (q (w 0xd8c75a4eb1808e 0x3ad40178b449d6b 0x29743e08c9d16da 0x268442588450f26) (w 0x58a5a2c9b91116 0x101a0b1c1e501fa 0xd1415841e983d2 0x400e1b283809d6b)) (q (w 0x150c26d507d81f2 0x246c82f8938a0ff 0x420603782c0a0bf 0x3c826bfc3691afd) (w 0xdb47d8448b8916 0x15de2bb8bf89e43 0x2e325fcc11b1add 0x1a8c5ec4b8d8b8e))) (q (q (w 0x35be351905697b3 0x219a075c37501d5 0xdcc5e848678d46 0x3b3e00a8ece97a3) (w 0x3de26a3c00b1a8d 0x187c50e4f7987ea 0x1f6600587d88c3f 0x40fa20fc41f0b79)) (q (w 0x1a8c70b45bd815e 0x385e2498ee4943b 0x374a2cfc0d70b3d 0xda406f4dd38a8e) (w 0xbc604f82f081bf 0x16f2578c6a315e1 0x11bc17845bd808e 0x3b9616d819c85e3))))))))) (q (q (q (q (q (q (q (q (w 0x3f8a7d8ce170d05 0xe8a7f1c55503da 0x6c69f503f8456 0x3a408250578022) (w 0x3b0425a8d5881d3 0x94c5088ac509b2 0x36ac5d087210486 0x2eba082c0fd085e)) (q (w 0x32443dd4243849a 0x13ee2aa84fa84a7 0x324465090510725 0x22da5d0c8fb1586) (w 0x17425d7c9db028e 0x1d3440a4ca18c96 0x3b061e38c1e9ab3 0x421608f827b071d))) (q (q (w 0x421e0958117104d 0x176415984550d05 0x1e3c56287530fae 0x190c126878b0f1a) (w 0x13267f484c888ab 0x2d6e2938b5b0105 0x6a740c1211d01 0x13c40908425171a)) (q (w 0x1082844c4c11dda 0x444613508b8082 0xe2c1b689ba984f 0x423e134908d8726) (w 0x2f22848c28717b1 0x454210509386d6 0x3baa84ac4e9201a 0xce45104eeba01a)))) (q (q (q (w 0x3df67be891ca12f 0x79407d8afb0801 0x454093801c95f7 0xd242558e8aa133) (w 0x4276697876ca137 0x6fa78ec4c31e39 0x4254275509f824e 0x3e0c0788c04a12b)) (q (w 0x3442851ce372143 0x34463c682c90e52 0x185275ac0651d69 0x3844158823d050e) (w 0xd142e2861d00ca 0x42961b88bc88c2b 0x72853c5bf0bfd 0x3442854c12b022e))) (q (q (w 0x3ec57d8401047a 0x109c2f64afb83ca 0x3504273812b022e 0x139e31186ad04e2) (w 0x192c22d8d9d0d81 0x29b43dd464b885a 0x152c25a8c6e8f77 0x194431e87b69a23)) (q (w 0x6fc8278e748c7b 0x3cc3764d9d87ea 0x292202dcb9700b6 0x1f3473940f386d6) (w 0xce45dd890a8f9b 0x324456188089777 0x129c7384e759dfa 0x1eee1b487ba9ce3))))) (q (q (q (q (w 0x34826ceccb71b39 0x2eea807c4b3201e 0x28b45e74bbb80ca 0x2aa65548dd0a09f) (w 0x29c1928ce714d1 0xb9a053c36919d2 0x2d72192ce971566 0x324454745c78b8e)) (q (w 0x15dc3664ab386d2 0x42b6149881ea157 0xcfc47d8e6f1235 0x1a542eb50af868a) (w 0x4c00588268baf 0x42ce0838386a163 0xe1a122c2450dc9 0x91485ac10904aa))) (q (q (w 0xd847148a36a16f 0x41ce8398b6c9c53 0x3f4a829c6b520a5 0x3bfc4a84fd38aba) (w 0x350c4814bbf977e 0x3f4c6964eff977e 0x11dc54850b9a0a6 0x324c47a50bb9a22)) (q (w 0x194632886c69927 0xef436b80df12b1 0xc5433d40df877e 0xb9c014807ea17b) (w 0x206485e402985d2 0x1eb437f80290ec6 0xc543238dcea17b 0x42f618690bc9b9f)))) (q (q (q (w 0x132c64182390d41 0x3e3c52586d5077a 0xdac1e380de8473 0x157423c84d481bf) (w 0x37e1fc80de8997 0x2a42328c55d0ca1 0x321285fc99310fa 0xe7469f50c19906)) (q (w 0x3e026d1c1251b46 0x384c85d4f81824a 0x384e35b82d1059e 0x384c17484cb0051) (w 0x1da40f790150e02 0x1b0442287c11096 0x9bc6a044cb8d6e 0x2e3c69f8da304df))) (q (q (w 0xe760d18369073a 0x9c44f7864d15e1 0x2f0c1ce89f51b42 0x25641b4839f050e) (w 0x212c829863c873b 0x302c71187110996 0x27044498065149e 0xce42598df51352)) (q (w 0x412448f839d11fe 0x27742598df511ba 0x4d444a884117c6 0x25641b489f914d2) (w 0x10bc1f989ee873b 0x166c68a8c8b01da 0x13cc7a587110fca 0x154c4e0889307f2)))))) (q (q (q (q (q (w 0x14ac35643f393ce 0x247c68988ff056e 0x3b446e8d412092 0x27742598b531bea) (w 0x1e4c3e087ef07e6 0x29dc42588451092 0x279c0f985530d86 0x1adc2668157073a)) (q (w 0x27e41cf88951082 0xf2c542895906d2 0x37c1e388410792 0x2a446968d7281bf) (w 0x26c21cecc7d1fa6 0x53a1f9c4951cd6 0x26c485f414f8a36 0x101c0c7878a8997))) (q (q (w 0x40c0f78349128a 0x387231ecc170aba 0x2ae20e4c1c30392 0x29743e08c9d20e6) (w 0x29de081884b108a 0x2d4e49c8e2f13c5 0x322e4908e2f129d 0x35ce5cf8e3d1add)) (q (w 0x34b2195c1c30655 0x21141ce4da1908a 0x368e829839d8f1a 0x41ba709cf9d0f15) (w 0x18fc52dca5b0d1e 0x38760818e1513aa 0x1e0c1ce8a091a41 0x7260e681c8873b)))) (q (q (q (w 0x191c6e78c7d2179 0x152c31e839c9b9f 0x3374680439d982e 0xfca5bec4f316fa) (w 0x2abc5b643f3892e 0x397a557c2491646 0x316c55781df03de 0x63a557c6470206)) (q (w 0x1e2c1278a2d1fa6 0xd14203876f19bb 0x368e4228da29c47 0x2a144ac4e3d9412) (w 0x18041958e2a9cbf 0x7c0c788070e42 0x52c14385b90fc6 0xe841cf89ef13ea))) (q (q (w 0xf1c3588b8f1786 0x35c4d489c11126 0x15744b983710206 0x3dfc7b4414b982e) (w 0x3e3c5258131007e 0x76c5998f79010e 0x2abc71189ef123e 0x23740a588ff1b92)) (q (w 0x18f460b85430abe 0x13340ab8e5f06e2 0x26a444a89c11126 0x25cc4fc851b0206) (w 0x24f471789e7078e 0x2a144ee8a8501be 0x180614388668297 0x16c2557c3071b9d))))) (q (q (q (q (w 0x2ccc7c78f69095e 0x23745018aaf123e 0x152c2ae855f0602 0x18f460b839d0a86) (w 0x12cc0e4895906e2 0x22544e088930296 0x279c08180d71352 0x37c49e89731c5e)) (q (w 0x34820a5ca85078e 0x52c1e483cb1c7a 0x224c4e0893d1352 0x39ca06fc0df150a) (w 0x1c343f08d150b36 0x236c2be89e48297 0xe7612682ac8393 0x135a557c01920ad))) (q (q (w 0x2f8c4f24b33896a 0xe3a6e4c9db13ee 0x23f470d827119d6 0x21cc5574dcf86d2) (w 0x386e40d867c955f 0x52a711c3230ce1 0x1dd43f78a390206 0x2154719414b83e6)) (q (w 0x385483589f29c57 0x38ac3c54e339836 0xf3c25680590f02 0x2cc0a540598f06) (w 0xcac02c8d2119f2 0xf1202cc10302d2 0x385447a40b381d2 0x52e12b824913be)))) (q (q (q (w 0x27e2195c7e90b49 0x1b2c4fd43cf97c6 0x172a3c0ca8501be 0x182c11b87810bb6) (w 0x29a4283839f0d42 0x27744fc86ab0d52 0x2a141e38e5f06d2 0x2c7c5f189e68c17)) (q (w 0x1623c0ca8513ba 0x1e2c3908e97060e 0x2a144d489c11126 0x3be45f6405983e6) (w 0x24f4081878100b2 0x2a1406f89fb0c16 0xc1e1b08c1880b3 0x237406f902513f5))) (q (q (w 0x2cbc0b1460b950a 0x30644ac872106be 0x3ad447f478197da 0x295c37a89ef1c2a) (w 0x4d414381630e4a 0x25641b48a69073e 0x2c7c02c8a85078e 0x150c3c041638c16)) (q (w 0x37c4fd83c70d9a 0x182c07e80590966 0x1665428163127a 0x37e4fb8aeb13c5) (w 0x3e040b1cc911039 0x77c85c460b87ea 0x182a3c0c40107fe 0x182e48188c106d6))))))) (q (q (q (q (q (q (w 0x16c404380cb05fd 0x3f142a1891b04ee 0x1b0436186310c8e 0xd141ff878b145a) (w 0xfb461e86b71406 0x223461786d71082 0x255402c88d91742 0x418411690c08197)) (q (w 0xf9c0768a4b0722 0x1e2c42080df1086 0x7cc51884010d6e 0x32c1b4805913c6) (w 0x3c6a065c95511b2 0x35c447a4a0386d2 0x32e06589f6963f 0x8ea51aca350d81))) (q (q (w 0x183427c42df85be 0xfac1f486d300aa 0x13e636b8db1029e 0x58a597cf0111e5) (w 0x58e4718ac31dfa 0x2c7c57581f31799 0x2cbc6a18be301da 0x8ac69f4b1f80b2)) (q (w 0x350c6488ab3024a 0x2ace5018369199e 0x58c58f84f302ae 0x2c7e46081638196) (w 0x154c53dca7b176d 0x23445f188d319c2 0xf9c1cf4b2f80b2 0x2bc42fd82871743)))) (q (q (q (w 0x2354611863f0d6e 0x235c35183691c2a 0x22ec58f8b2f1836 0x11420b1c0cb02c6) (w 0x28b48194b1f8176 0x1641a283ff0f16 0x55c0a78b1f0d6e 0x13e442084cd0552)) (q (w 0x2534065816302ae 0x240c0768bbe829f 0x1e2c323863f15d6 0x17ec1ff8a7d06d6) (w 0x36541a281f30aa6 0x53c02c84f9929e 0x16620a7c1630196 0x112c6b785010396))) (q (q (w 0x12cc279903b12a6 0x31f437487e10b3a 0x3f4c82989471286 0x2b4187802895d7) (w 0x8e433d8b2b0cd6 0xdac30582e30c8e 0x2ec4a8423990ca 0x17cc11c8e03179e)) (q (w 0x1eb440986ff15d6 0x414c63e8fd308d6 0x1f243b18a2d0fae 0x326c3c4878b0f1e) (w 0x13344a18947068a 0x58c15480cb00b2 0x16427c814f09e6 0x53e46081630196))))) (q (q (q (q (w 0x3792053c0a70545 0x140422e8159093e 0x76c25986a30896 0xc3e02c8c9a8473) (w 0xc3c3c683451a15 0x350c1169070861f 0xf9c1de8a4b199e 0x53a235c3691e36)) (q (w 0x255c0a7c163061e 0x2eb451983fe82c7 0x373c4f989ed0c86 0x1640ab8be31836) (w 0x412c48e88fd067e 0x236c0b183690196 0xa4c675430f829e 0x27b41388a4d1a82))) (q (q (w 0x1ae43c787d71fea 0x55c47e830f13ca 0xda4065904b123a 0xc3e0a788db02c6) (w 0x90a27cc23913e5 0x13e430e89ed0c86 0x1eac3e387d307fa 0x1946618ca50f1a)) (q (w 0x1642ce8dc90d52 0x1946db42438672 0xff43c687290ea6 0xce412189e503e6) (w 0xda4825891d061e 0x32c0a788db02c6 0x3abc43a40cb80b2 0x4e40308b490b32)))) (q (q (q (w 0x3b740b484771a62 0x2e1c51c8d6f186a 0x1db43ba87c9144e 0x53e22584b30206) (w 0xcdc85c8a770dd5 0x1e2c20083ff03be 0x251c4a68d510c7a 0x2f8c490894310c6)) (q (w 0x32c4aa8c8b00b2 0x90e53b8d6482c7 0x340401789b9031d 0x2db43c687291a4e) (w 0x1e2c7ce855d140a 0x2d14696430f8206 0x152c2ae81df066e 0xc3c60b840107fe))) (q (q (w 0x1644dc89a11116 0x1943df430f9272 0x1ff466b44f991d2 0x42e470a8845126a) (w 0x10041ff81df1f7a 0x249c42f892b00b2 0x385466b89348c17 0x16c14690148c7b)) (q (w 0x3ef40328d610562 0x1ebc3db863d11c2 0x1d4c8298fd318fa 0x1e345628a2d0e52) (w 0x217c495860b0f16 0x18fc080405b924e 0x217c4958615126a 0x1f5c8298fd3124e)))))) (q (q (q (q (q (w 0x28445628a2d0ea6 0x326c3c5878d0f1e 0x16c49b8c1b11c2 0x574677405b80b2) (w 0x76c3e587a30a02 0x63a080c44b0966 0x40a45cf8431136a 0x2df40808a111a4e)) (q (w 0x35c26681571c3a 0x15742a18e150206 0x90c696460b982e 0x22244eb83370487) (w 0x18560ef899f136e 0x305c2a5855d0c16 0x2f8c02c840107fe 0x18f664d88f28c17))) (q (q (w 0x326c4768d510201 0x157430a863d16fa 0x305c5f185430a96 0x182c08180d709f2) (w 0x1641ff840100b6 0x3cba080c0cb061e 0x13e63c58a051a42 0x58c187805b0202)) (q (w 0x23a412141018196 0x2df464d833711da 0x152c2ae8ca90c7a 0x40c06b8c170a86) (w 0x77c0ed83ff1836 0xc3c02d80590802 0xc3c02d810109f2 0x28c202dc1630196)))) (q (q (q (w 0x2d4c02c89331e62 0x90e35b8e288203 0x327434b90731721 0x368c6b28a090f82) (w 0x10041ff81df066e 0x22044d9899700b2 0x37840c7430f9c5e 0x2db464e8fd30d2e)) (q (w 0x1e2c5028a11145a 0x265c4d98881061e 0x16c0808e2f0206 0x276a02dc0cb02c6) (w 0x2c1a080cbe31c66 0x59415885fb026a 0x281439487531a42 0x58e081878b0f1a))) (q (q (w 0xc040c7c3e71e69 0xc066908d8f0bf6 0x1f243d48a390471 0x276c180876d0eea) (w 0x26f444789f317c6 0x2b441278241134a 0x58c1fe81ef03be 0x40447e834500ca)) (q (w 0x29fc02c810313ee 0x40447e84cd0dee 0x24ec4ab810313ee 0x2ea409a8b1c8203) (w 0x37c43c685fb0e52 0x7cc4ab89f70802 0x16c49d810113ca 0x38ea02dc0590196))))) (q (q (q (q (w 0x32e02d8b171f46 0x1e3a080cc1b1c69 0xd147fc8e9719ca 0x18c43ff810111de) (w 0x1b343658fa30ae6 0x74c1f8416380b6 0x58e06581628473 0x2eda180cd1f00fd)) (q (w 0x1fbc46986cd0a86 0x338402d84010f22 0x16e065816300b2 0x2eaa065c361127d) (w 0x1344366416384ae 0x94a187c9150d9e 0x24e447d88d906d2 0x5260a4840084a7))) (q (q (w 0xfc61fe8b831b55 0x1cfa27cc4510a25 0x1644fb81490d6e 0x2554366860b83ca) (w 0x25543058ffb00b6 0x1e2c6a5460b80b6 0x278c07e805901be 0x1b4c3318fe081bf)) (q (w 0x2fb43eb8939215e 0x2554200878b0f1e 0x1644f1855501be 0x16c30580fd03ca) (w 0x524820878a81bf 0x52647e855f0802 0x27521f8c34507e1 0x26c44c988f3020a)))) (q (q (q (w 0x4144a8460b90fa 0x250c431894711c6 0x133471a8c1b0176 0x350205dc0df00b6) (w 0x5c007822b025e 0x29a41d183ed0546 0x28cc5d6410586d2 0x244c77a864307fa)) (q (w 0xfe470a8e6f13aa 0xe6c1a28b848c2b 0x1b5c30a810511e6 0x164266815713ae) (w 0x16c07e81e50346 0x37c05d8be306d2 0x17423b90648c2b 0x5a42e085bf0272))) (q (q (w 0x28443948603186a 0x1e3414387c9144e 0x2e1422587890f16 0x410c4f489b507fa) (w 0xfe4442899b1dde 0x12cc07e81e500b2 0x2e7c7788a128c7b 0x1641fc863d0cea)) (q (w 0x385473780fd03ca 0x39c540463d86d2 0x41467381511a82 0xfbc420863d0c4e) (w 0x55c30a86d7185e 0x2f8c02d81a3099a 0x2ec06f83690d52 0x79402c83f081cf)))))))) (q (q (q (q (q (q (w 0x4d410083a287e3 0xda41f888f714ae 0x1aa430e8be30c16 0x37c05d80e71836) (w 0x349c5e640e780b6 0x2f8c4ea8931085e 0x16c0f280591c2a 0x23ca305c0e701be)) (q (w 0x37c02d8be307e2 0x3f4769460b8c16 0x238480788f68c2b 0x34845cf89348c4f) (w 0x36ac3908a051422 0x24d2313c0fd0c4e 0x53a31ec9370cea 0x1e346b783fd1a66))) (q (q (w 0x27a44da87c9170e 0x2df43b687751412 0x18f406b8d21201e 0x210407e81e500b2) (w 0x167402d8e15185e 0x182c07380bb01be 0x1641f88148829f 0xc1a0a4c0fd03ca)) (q (w 0x21041f888e11df2 0x16c07e8149185e 0x182c25980e70176 0x29fc3134149829e) (w 0x306c3058c2f1082 0x16c05d80e70292 0x384c20040bb81be 0x306c1f888f481cf)))) (q (q (q (w 0x38d405d80df00b6 0x79402c8a7a8177 0x16c05d80df8aaa 0x2ee31f8a7c80b7) (w 0xe2c365823d1f71 0x1e4c42287808293 0x53e02c88030ffa 0x1aea183ca2f0d8d)) (q (w 0xfc66b082b1051a 0x24f2305c5f30ce1 0x16c1e746279c5e 0x326c66e9046879f) (w 0x26a44e0889300b2 0x27c231ec10300b6 0x13344758ad10492 0x247a338c05b11fe))) (q (q (w 0x1641ff833f1b5e 0x290430146cf80b6 0x1e243c58a271422 0xa1c6a080ed0d9e) (w 0x55c52682710c46 0x27ba367c05b13f2 0x420c22586cf19ae 0x53c4ac8c1b13ea)) (q (w 0x27744d489c11126 0x53e02d89f9079e 0x23744f78f3713e9 0x27ec58b8e151836) (w 0xf3c4ee89f9029e 0x342c4ac414f80b6 0xd1402c8c9b0f1a 0x53e02d814f11fe))))) (q (q (q (q (w 0x19d4367ce1513dd 0x40c4fc8c1b13ea 0xf3c4ee814f127a 0x19c44fd43cf80b6) (w 0x24f41e788ff0c7a 0x2eda0a7c05b029e 0x114c30343cf8aaa 0xa1c14d89f50cca)) (q (w 0x4d45c88a0d0746 0x1a5c1b1802512b2 0x5a468a835f0d2a 0x32745b6907d1752) (w 0x3d9c49e80d70206 0x270444980df11ba 0x28143c48a271352 0x1e34394878b1422))) (q (q (w 0x10043c887ef206a 0x53c4f381f300b2 0x321c47f402580b6 0x16c0a789e7004a) (w 0x1ac1358042804b 0x2b145168b8080b3 0x6f405f81b880b7 0x37e2c384d080d7)) (q (w 0x53e14b83ed074d 0x6f609281130fc5 0x361a1d3c2591d55 0xdac648908d1792) (w 0x32d47ab867a89a3 0x388447a4587867e 0x18f6012894a8c0f 0x255431e8e21129d)))) (q (q (q (w 0x19d612b8b568ce3 0x1ae237bc6b71f91 0x243a3c0ca090f1a 0x2dc23dfc5830ae2) (w 0x1344323833f1c06 0x134601288e312ae 0x1ffe1c080f10489 0x151c34886b30f62)) (q (w 0x2dc44a28a050aae 0x191c19f878b14fa 0x250c409c1f30d72 0x255c481894710c6) (w 0x28143488a4291d7 0x1ae419f878b16e2 0x23ac490490f8c9a 0x1346338890309a2))) (q (q (w 0x1b342c28e7511e1 0x129c3eb879c8ce3 0x2a1c4a5479d8f1e 0x2dd2268c02509a2) (w 0x23ae71c8b6f0852 0x27ac11e85f909dd 0x273435085b71fd2 0x9c44f5864d004a)) (q (w 0xe3c79186b71886 0x42941b481291082 0x17e601289cd111a 0x12fc28a8c150939) (w 0xf2407f8e9e893b 0x27f451b8a1703de 0x1e4c52e81c1080e 0x1b0441f884b0ef2)))))) (q (q (q (q (q (w 0x1adc1b08647067e 0x26e44458c2f1082 0x27dc2fc89391342 0x21543ff45f99236) (w 0x1ec435a8ae28fff 0x13442fc88fa9257 0xb9c1868d648bf3 0x1e4c3b4840707fe)) (q (w 0x19347078e371096 0x3d84722493784ae 0x127624e844f0dae 0x1ae43c787d71319) (w 0x159a4a2c9e3127f 0x2edc29886e90fb6 0x267e0f980251ce6 0x1fbc4a286370c92))) (q (q (w 0x12744f186b90f22 0x1af44d089b90346 0x1c1a24ec025139a 0x176433e84750866) (w 0x7bc38888150cd6 0xb44166905d03be 0xcfc5ab82eb05ce 0x1d9c50c87d70f1a)) (q (w 0x210450b87731412 0x68c5058c2f0c62 0x944e689b91116 0xcfc192481584ae) (w 0x285a192c8430596 0x95c19288410f02 0x12744f5881513c6 0x944e687bb1272)))) (q (q (q (w 0x246c2fc85851962 0x134401288fb139a 0x2f8c559892e864b 0x95c5b38f0c893b) (w 0x272460d89cb093a 0x1adc2358840893b 0x271c4878b71125e 0xfe40ab8ef3093a)) (q (w 0xc9470a80251392 0x11ae01289cf09a2 0x13bc776819500d5 0x3884649449d8986) (w 0x1e067d589368bf3 0xcfc2fc893304ae 0x277c4cb89b31102 0x11ac70a8e2113ca))) (q (q (w 0x37dc7fa446b864a 0x11aa40ac6b90bf3 0x190c4f6446b927e 0xc942358e150c8e) (w 0x9471088f088d7 0x1a842f084ee921f 0xda4094838f194e 0x1b1c2a1881311c2)) (q (w 0x23d435c878b145a 0x215c47488ed121e 0x1786323802511e2 0x1adc47a833f16e1) (w 0x23c485288411c42 0x178447b864d004a 0x23b419f87809027 0x23dc326885711d2))))) (q (q (q (w 0x313c40988e10bc2 0x23f42f0881311c2 0x11ae19284d108d6 0x4c05587bf0939) (w 0x3c5c261811501d6 0x3a8c5ee849b06ea 0x127648886231e0a 0x3c422f0c3691791)) (q (w 0x91c506828f0272 0x1ec43a68855156a 0x1994219842d0f6e 0x374c4028cf50cd2) (w 0x16e454d89130896 0x242442d86211232 0x388448a84a7121a 0x3c423c0c0d711be))) (w 0x4d448c82870896 0x1efe1d08bc3073e 0x10044208d830f15 0x409c3c707ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(18,5704785945),(20,6085386449600359341903236829511696),(34,89070240825351),(44,59243748495756043683463301),(45,15385147566807594008612),(51,9740061028098951421956),(53,990878240020267153),(56,8560050449808729768068),(57,92368641532036),(58,65289853522527713026613382),(65,1144037463540572278),(70,66498483964537087903080581),(72,66498447125092136012382340),(77,14942214005766452543494),(83,4665484102491733065686049713488021),(84,102816283893919),(85,95668115996806),(89,77076917161775289605742762),(90,180324605132817),(91,1585320401456996369),(93,4612140932571649671200),(94,128451320029296518781566984),(101,102266795630643),(107,974901),(109,130869245464505973024653331),(111,1139533865859391584),(114,117658147291287),(115,37782326356634788463640596),(116,117661972979867),(117,7748456757111532191891),(121,959369537115160733),(122,119997251088368065889673222),(128,17114800297),(130,5172583965429067996183228631416982),(133,1703885825068828578298268649308164),(155,9866139701226494640779349021149481066978768789510),(158,1252017190694215698),(159,212945635287622766310694371332),(160,64382199801014222205427859),(164,13135221290704674005077),(165,9187487407804002967589),(166,77076953924640905016508550),(167,9408663734191960432790),(168,963857191877664914),(169,963870386017198226),(170,117659959255191),(177,13134568224771998654509),(183,53198971810228306418278551),(186,631424682789077917966160699526),(199,1148544361367527598),(204,1026913082406707240),(205,8154447271713762754692),(206,8043622687135627444370),(212,25942680003081725013854013281011702741382419578886),(222,1144013822027341973),(224,96725650673923516201844767),(227,544750141319921844904694808710),(228,9298154421375527026716),(231,797232802361991302),(235,1531274456545533971),(236,100617260679327),(244,1441187618107924497),(245,1585320401322614801),(248,10330613552982870114321),(251,69822587350213336656715910),(256,140203370799271),(274,94905178111042243768115226),(276,124825391170226766032961571),(281,1035932380450709672),(282,70126147164367078200500387),(284,7084410014100092207265),(289,37783285735956404582653972),(290,983017480915911197966488092676),(297,1116993316391813148),(311,824258248953725061),(318,1026919682631073957),(322,106115422937242),(327,1324083581899038754),(328,74959784150756118626443400),(330,1121523314097201315),(336,70126220951332925597876386),(337,1035923583082487970),(338,7969961814379738636420),(339,4612172460518827106333),(349,589382020818824303714407374620712511971334),(353,9187518980838405775524),(361,139104060350560),(363,6085460710890110692861538700902412),(367,559605119375428575655932231843),(376,34564086254850300066267488124841107589),(377,71636086715060426458071173),(382,869290396399902854),(384,2068993960362527685788170719436804),(385,234973840262091569683185329389895085664624758602383364),(387,176480005750876),(389,1924905698787647186123845082854432114437705965966068940806),(391,1139533861563924524),(399,977398777151930452),(402,77078171360198621758029849),(405,1873550777609060384),(413,10920675176161690656776),(421,1582186420220897410657437207363590),(429,106115087376541),(462,10920927381589718278182),(467,119989614136321549866778630),(474,94905178111042243969409047),(476,71333670855769177309012108),(482,1148520721598988442),(487,1585320400852877341),(490,1441240395807178800),(504,3300650500174640297126871971063377574643171332),(505,1540348728224424015),(506,102815948365981),(507,1144019321196298385),(509,720660063085305865),(516,563017030140534825),(523,89070240825411),(527,250093812170447533423001124868),(528,887298196832829572),(529,109412279795844),(530,950348591616016516),(531,1022406185653944452),(538,973128469002902271657532473380),(539,13134644785965663854597),(540,11953940565911115702276),(541,9408879933364970578086),(544,125358554316997),(545,3579060210200840937501),(546,125358017388676),(547,125358554259588),(550,4442367695447091975749065837281414),(551,1753287),(552,1884359),(554,1445711008944726057),(565,631425588708566724071290896409),(566,923326993851793540),(568,986377388634980484),(569,89070240825423),(571,1531270608053706772),(575,128452353245149422426816524),(581,15302434957),(589,774708206148550700),(590,42374193252667355410137104115523289132),(593,11068393247788337758237),(596,436887648439812113),(598,175928370536465),(606,14647120165776485146642),(610,1116981778567078037),(612,37222704510648721182580007225554796691),(613,529870376669163829950157144080),(616,6715389548282209697817),(617,74959378268336154930716808),(627,616563358426429548069238620294),(634,125358956970084),(636,126458267320470),(637,1535780804951801885),(647,7969961829224420925593),(648,783714856385847430),(662,968380035307593881),(668,124834135071054884078067732),(671,103367511432038389123637279),(676,12986944727088997072925),(690,3579082728200118468628),(699,139103053717600),(707,13577938670708035428397),(710,1135030266232471708),(712,202317388062768),(715,255925562459823666745485889574633388269659750064504836),(716,1576312652513886238),(717,1576312102422495262),(719,4501446951832549498916),(721,140202766508128),(734,23576857594766550171230217),(737,14905446649199623692322),(739,69219378954113222767190150),(741,126459139874978),(745,1387164214527172649),(747,13134568224770857787428),(752,117110270763165),(756,1062977070912282820),(760,8560320691627646886052),(763,7010586999660775391376),(764,1445711012233224237),(765,16711630906),(766,9335047913369357680668),(768,6161676446911785771028),(771,1121513416478687272),(773,16040444007),(778,12544348967910376710169),(780,9371990951564884189350),(781,136904768659655),(783,69823915515782244624154758),(787,9371756706103365902361),(791,124826092412250233525387314),(796,208915598762085),(798,116560446890009),(805,4612235513112432263176),(808,1711436583582408749),(813,9298118388183951843461),(816,138554371711148),(819,1135012122008674428),(821,1648378493627318318),(823,842266049990860924),(824,1139510222063829032),(825,17047609518),(826,13134568225872584024109),(836,8707894651363544899717),(837,74959156637153904814465077),(844,302093036513265115335368261654),(850,8707894651364685750405),(856,136904567357609),(860,1441205211434950681),(861,1764762774112797123438590556241924),(871,139654688219236),(876,175926223028271),(878,2028404381750012634529708617285636),(879,49183383155929166574764193563919220742),(880,14499438098204019703812),(881,1825580282690812405835944039596036),(882,14647012050793696116740),(883,14794586003383372529668),(884,14794766178158820032578),(885,14610172612439680614406),(886,15089733908562725355524),(887,137487037547788311558150771558505498329092),(888,13134644787066249257001),(889,11400650846886330859556),(890,3481897),(891,208915598368813),(892,3547417),(893,15237708729900702588978),(896,3219725),(898,3350797),(899,1582216129874555527191914881269764),(900,14462598659850004201478),(901,1391638675888308249),(902,14794640053176776130566),(903,128451984121095870547787811),(904,15089787958356128956422),(905,9408663734191557648528),(906,14647192232167689969698),(907,15385134061506068627506),(908,1139547061073256666),(909,1724168240415099279843836362399750),(913,154487894016032),(915,1955580069388444942356),(916,3449113),(917,3219739),(918,15237560108916392214578),(919,462801633251041998659497548712663824072710),(920,3350811),(922,102816619552941),(923,3547421),(924,1947304454500553425822304321011718),(925,119687198065345722786709520),(926,119860458881048),(927,17114259514),(928,15532708014095745040434),(929,15938536383717355175986),(930,11419197076555677939049360733958707010131013451780),(931,3252517),(932,163421989308510949497330778116),(933,3252519),(934,3350823),(937,3449129),(938,1117018613012013202),(940,3547433),(941,3219755),(944,3350827),(945,3416365),(947,3481901),(948,3547437),(949,1603350193599430724),(951,2398315446753187594260),(952,4612235504314728464413),(955,228703787860036),(956,3383611),(957,3416379),(959,3547451),(960,338959955539211080018556218067786974691353),(961,23576378033472625478598662),(962,3350847),(963,756693807639068712),(969,3547457),(970,3187055),(972,3252549),(974,1445795675367022640),(975,8412688192243149996169),(978,3449161),(979,3481929),(980,3514697),(982,14352044320389790793794),(983,14499618272979467206722),(984,14610298737421724516418),(985,2150173130585465956269840052797468),(986,4612235516962333802532),(987,15053020595190753755202),(988,574474000815766656490729963654),(989,1117009817858646185),(991,3854110964551741243720008465047596),(992,3449173),(994,15385147560757058314260),(996,3383639),(998,188572754493472),(1000,3514711),(1002,3481959),(1003,3481969),(1004,65289041676625739242455173),(1009,139648849559684),(1014,13135468948546837192740),(1015,3514721),(1016,1026909785281298532),(1018,729668911339962396),(1019,963859390498111574),(1021,1878069771338817572),(1022,3449189),(1023,983017480915911197966957854724),(1026,35667370448773167937355846),(1028,954852191243370580),(1031,810737003167514676),(1032,864780198695960640),(1033,77076068480896225470062624),(1034,454916893040812057),(1038,100066430959748),(1039,136350314676356),(1042,37783433399989785114329138),(1043,729666712316706840),(1044,1134996176338190460),(1045,4612172439626294001684),(1046,66498779121444518171295876),(1047,119860996178004),(1048,65894279507321682803384404),(1049,16980574236),(1050,990909029164671124),(1051,119697676230353639839383581),(1052,869297544702009501),(1053,58337570675921678262050950),(1054,62870636635070970534658181),(1056,1523770),(1057,140200283398314),(1062,1121526064956645539),(1066,14647012061241271173124),(1070,986391134744920196),(1075,3800484190580992426004),(1076,2150175607069896720337866078683142),(1079,58337570702943275355152518),(1080,6899906537418279641241),(1081,14631403655),(1082,12949965645805820968966),(1083,202326179184688),(1085,2535571098588731946571302363709446),(1104,292183169190877664491053121606),(1107,554626153516774707917492453380),(1113,1148518522240098457),(1121,14056950456756967358486),(1124,6494033130150792765585),(1126,119860458913820),(1141,59155777878620629717397048535177535541),(1143,119860459012136),(1154,689133215486844949),(1157,10920927381589718278152),(1172,1585320401322909725),(1173,980563363679048020811141709890),(1174,119860459110452),(1183,486442090432405529),(1188,869297544165146778),(1198,12138489076939800231958),(1199,292184378116674760022579347526),(1200,1441205211434917905),(1201,563017030409297956),(1206,1333101226581344292),(1207,11953940565911115702281),(1211,1535795100147032132),(1213,119860459208768),(1222,1657384043010334765),(1224,3023145),(1226,3984933595476148912153),(1228,1657384041869320233),(1230,13134568225872583958569),(1231,58488547095799758872560738506211819545),(1233,16644784332),(1235,12752158772),(1237,1477234008789426201),(1239,1441205211435089945),(1245,815240603533221972),(1247,138553096503420),(1249,3726679198786791055405),(1278,175926223028269),(1279,8449581680390569140357),(1280,563009333559164957),(1281,12282404999),(1282,3416373),(1283,208915598770235),(1284,3449141),(1286,2150158270771006118228631549427716),(1287,864796144299327633),(1288,3416405),(1289,1535763211222384672),(1290,120410953269398),(1291,169328750534692),(1292,3481957),(1293,11400574281844173340708),(1294,4058747614812180889622),(1295,1582191371073917402547305542893572),(1296,2398292924906760044552),(1297,126459139874981),(1298,1026915284316102803),(1299,3383655),(1300,2941285),(1301,16711852185),(1302,3416445),(1303,3121473),(1306,4612235516959917588512),(1307,169328750534676),(1308,3514709),(1309,3121461),(1310,37783433354950488090910740),(1311,1387164214124494889),(1313,1387164214124494893),(1314,1387137825644060713),(1315,8707655931444088512657),(1316,959366238378950813),(1317,104466155282579),(1319,292760365736050705),(1320,2793781),(1321,17114341559),(1322,230913347657850),(1324,3578907063622308175897),(1325,309517654618958853191831330836),(1326,3547445),(1327,1148524020402372778),(1328,2072685),(1329,124259512524978),(1330,139104060350621),(1331,1441187617638162457),(1332,104465887043734),(1333,1067465273215590563),(1334,14295670931),(1335,3121521),(1336,88521357598816),(1337,1878056576125411364),(1338,194072191909980),(1340,136904768659609),(1342,4612172457769041264672),(1343,16711999717),(1345,1121522215390953637),(1346,2089023),(1347,16980287645),(1348,8302007727800892760212),(1349,125908175700131),(1350,8560320693827207323812),(1351,7896030720147173081234),(1352,2150158270771006118235229424582662),(1353,14020088513049668526157),(1354,4612122914324446683161),(1355,1711436584387780667),(1356,139102785282197),(1357,16711868629),(1358,1067481220161093810),(1359,136904701681880),(1360,180333933281348),(1361,7859114700806403817619),(1362,954858789118541908),(1363,139103590645933),(1364,1391648022005620768),(1365,16980418733),(1366,454916894382858265),(1367,14631403698),(1368,12147957907),(1370,4612172462716038299684),(1371,209463475404832),(1372,1531271707766587412),(1373,3726656680789795274822),(1374,990912329042010260),(1375,17114341563),(1376,15369412771),(1377,12148088995),(1378,3416421),(1379,3023205),(1380,1661887642906165284),(1381,454916894382989353),(1382,869295344739131526),(1383,37783433354926297895436300),(1385,100616656674966),(1386,824256599149428880),(1387,105015240040582),(1388,855784545857069206),(1389,869295345141883030),(1390,228705666990128),(1391,2924885),(1392,3726683693040166936612),(1394,3800484171886946000916),(1395,12986944727638283100185),(1396,104465886789779),(1398,208915598639163),(1399,1711436583582261277),(1400,3984960646214058680358),(1401,8523427186985137225864),(1402,16980222149),(1403,1148518522240098454),(1404,16979435613),(1405,574457377199771756214905708569),(1406,12148121763),(1407,815249400700100756),(1408,3800484171886610382868),(1409,1116992224263086229),(1410,6899884012822066233478),(1412,1535756613347213332),(1413,454910295165706265),(1414,57430728741759516167766150),(1415,106115422937238),(1416,1044931881915932808),(1417,1148524020670529670),(1418,1148524018590154886),(1420,1711436584656273453),(1421,15385147566806989709348),(1422,140200283398294),(1424,196266785415204),(1425,90673421260580225223573545),(1426,106115624198313),(1427,2150185509078721655928410628833286),(1428,9335047916675744858136),(1429,1148522920890466438),(1430,1387141124380196884),(1432,1139532216055365696),(1433,1531274456948449300),(1434,208915598639155),(1435,104466155413667),(1436,4612235513113439019090),(1437,725165861937872960),(1438,1117018063993380901),(1439,196266382737444),(1440,9408695230248736620624),(1441,729669461565677652),(1443,12618104422856248696854),(1444,255045572327589054522597621764),(1445,837765198806908986),(1446,169882936098924),(1447,208915598630941),(1448,1657384043010195473),(1450,1148524020133920928),(1451,1603340847884836900),(1452,1076457628526428294),(1453,9372067505061565464729),(1454,7859128224800230776966),(1455,69822587350213885338714246),(1456,8560320698775009304709),(1457,124259244089522),(1458,1139531116543770772),(1459,554002134572900388),(1460,12550840484),(1461,869299193029795985),(1462,1387155418031357977),(1464,37783433354953237272592409),(1465,14021128846213328445476),(1467,968374537145335961),(1468,180326417088520),(1469,1387141124380270633),(1471,1603349094557589540),(1472,114861087508179586625798180),(1473,2629913),(1475,3514649),(1476,12483649703),(1477,10920688689159931633669),(1478,1031441426414936227),(1479,104465886945443),(1481,968378385771675801),(1482,16711950489),(1483,1261030437799796756),(1484,10330613552983138574356),(1485,16711868569),(1486,1531279404817883156),(1487,1531279404482338836),(1488,1148520721599053990),(1489,1603338098971156525),(1490,12544240887016877957140),(1491,3726679198786791055389),(1493,1603340847750488100),(1494,1603340847884836949),(1495,9297983254902872915992),(1496,32644723678169042738511897),(1497,2398261396960320888852),(1498,118209782268051),(1499,193520556802080),(1500,2695489),(1501,30527775301246887563362329),(1502,3726679198785180246041),(1504,125906363785385),(1505,1040435979809603753),(1506,102266461061291),(1507,202864257908784),(1509,1955517018993661739016),(1511,208915598884965),(1512,1040449173949014168),(1513,4612172462718655815748),(1514,4612235516962333802564),(1515,869292046472691846),(1516,1612345298226176038),(1517,9187509997279993208996),(1518,963870936913961112),(1519,563009333223882800),(1520,563017030879019056),(1521,16711950551),(1522,4612068869479650795540),(1523,37783433354950489835978772),(1524,69520282108335583481053334),(1525,1148520721598955670),(1527,309521886043776930732528926745),(1528,1022593785307508511724207267922),(1529,1531291499445788692),(1530,12953452577),(1531,3800452665383399850052),(1532,729669461565677620),(1533,436886551612694553),(1534,3984951637365536497684),(1535,4612172462718655553572),(1536,124258908332215),(1537,139652809531549),(1538,119997251088368065889599494),(1539,1477234008789229576),(1540,1955580069388444925960),(1541,2398292919958219440136),(1542,10920927384338698674184),(1543,1031427131153162388),(1544,1062975421309026341),(1545,1711436584387567645),(1547,563000536660877337),(1549,16711999657),(1550,208915598680155),(1551,1441187619047579689),(1552,127007687327907),(1554,14351864145614343290884),(1555,1117009816449130645),(1556,12618104424505784590406),(1557,7822243745500931227794),(1558,968389381894627481),(1559,17114292407),(1560,136904835653801),(1561,1040435979809530006),(1562,12618104419007823659030),(1563,1878069770264944708),(1564,208915598639149),(1565,140200685731974),(1566,1148522920622030982),(1567,869292046204256390),(1568,1026913077574344741),(1570,7822230225905956069522),(1571,1531274456680013844),(1572,1711436585126035539),(1573,463042169349179571497212215443),(1574,8154379719369760850082),(1575,1026915284315185189),(1576,869299743993495686),(1577,8707908163811694452905),(1578,9371761236095836373138),(1579,9334723597021917913124),(1580,7969952807180618244249),(1581,2398315445104255696916),(1582,119686534126683053747314694),(1583,140203706032315),(1584,3434452247611263752109268022620417981656645636),(1585,1148524020133838998),(1586,3568225410830828503389053222119651370225238022),(1587,106115691372688),(1588,972895730301067417),(1589,12751929368),(1590,4612100396326310027293),(1591,4612235508165166907412),(1592,995408229403304106),(1593,106115154411564),(1594,1603340847750209572),(1595,8449410519962276364451),(1596,779215655408902277),(1597,56221544649715656311455884),(1598,25502392427),(1599,14021056788618216644628),(1600,13208400242012121243686),(1601,131403183644834),(1602,140203705983159),(1604,17114259615),(1606,2150098839976533167854894152990724),(1607,262472608100405034160608231430),(1608,12147990675),(1610,1031448572636012581),(1611,1261090910939324424),(1612,1603336998385721380),(1613,175926223028265),(1615,2398355981899552628777),(1616,13134644785966536564804),(1617,3136185209702173712409),(1619,69218862436271958973906984),(1621,90673421170501635002310673),(1622,1333091880732491801),(1623,1148524019462701190),(1625,76171514163677233965932569),(1626,1657385142790397997),(1627,1117009816449163413),(1628,977398781111894113),(1629,16980574421),(1630,93096659790488945385873428),(1631,869295345007566982),(1632,1148544360092328098),(1633,127246194837948621918511112),(1634,123314344747336099095494722),(1635,1703885825068828578299368362262532),(1636,16040902833),(1637,1144051210053787846),(1638,125906229543085),(1639,12282405028),(1640,7822153659764220010642),(1641,1121526065091354788),(1642,6235706646178032681105),(1644,3984933615818724737053),(1645,69519986951421555606069398),(1647,1139541012483850413),(1648,1008892082800304153),(1649,2089071),(1652,7896030720147173081237),(1653,9297974253752610160668),(1654,3300661392367683694741657975685453377106477062),(1656,7895936133009253769302),(1657,1535783004847767588),(1658,3984951637365066612804),(1659,19647332203721133792616457),(1660,2398342471100536193044),(1661,10920711208807604494361),(1662,4612140911130032021512),(1663,1391667815899308068),(1665,123616244075262640916799494),(1666,869295345007591558),(1667,27404360062709763976092039114932252269254893764612),(1668,136903627808966),(1670,9297888682611179692156),(1671,842273747243344016),(1672,563017029738209300),(1673,11806353092075116109849),(1675,195720251220004),(1676,3023157),(1677,16644579511),(1678,2031809),(1681,14610312254268725903426),(1682,8052879214241725106761782192553988),(1684,140200686051488),(1685,99517413400709),(1686,63140865323836744350787136037151031302),(1687,1860053724232704050),(1690,17047396505),(1691,1441187618846269481),(1692,1441187618846138393),(1693,136904634458325),(1694,193520556695584),(1695,801729803912790148),(1696,100617461989524),(1697,12282405012),(1698,153933775577095),(1699,6420228132309881241733),(1700,1333091880732508165),(1701,1441205211435089949),(1702,17047724245),(1703,1603340847750127651),(1705,105564659392553),(1706,815249400096039045),(1707,140201961201748),(1708,3006759),(1709,1148524020133937302),(1710,102816485318825),(1711,89471357796391453502808072),(1712,1333091880732483592),(1713,1062975419295498403),(1715,136351724232836),(1716,564532698138107373520033136656),(1717,193520556802127),(1718,1711436586065559629),(1719,1540287703718486101),(1721,3800484194429417725972),(1722,1441187617638129681),(1723,12544222867120810532893),(1724,20771337609745775615846075549136060422),(1725,15385039467768126275589),(1726,136904701575337),(1727,12148170884),(1728,886468435639804847612737404950),(1730,1031423831544315944),(1732,1531270607113986067),(1733,8707732492637753811089),(1734,1715922041267961924),(1735,419240837358325359305714266051415610802180),(1736,124259512262803),(1737,37782658542144952981594137),(1739,15532973720976403112004),(1740,17114644673),(1741,106114483224721),(1742,5030594721222071920310876749693085),(1743,1387137825308483604),(1744,69787005302761323715306171338552754182),(1746,139104865722525),(1747,532377692804023234221657227410),(1748,1026915278745280556),(1750,4612235513113439019053),(1753,169882935853115),(1754,4612122914324446879769),(1756,4612235516959112183844),(1757,4612235513110821486633),(1758,563017031013466192),(1759,571996911368631905544590999686),(1760,824256599484997779),(1761,7822243745502072119380),(1762,15238159087667168165958),(1763,11363649242107861958661),(1765,139104865722396),(1766,4612235505416387403796),(1768,1441187617906696224),(1769,4612217496515839189062),(1770,3800470679781774852143),(1771,887309743919513732),(1772,262469585527588075253608267780),(1773,100617462005910),(1774,9335079445721628975314),(1775,819743653069250706),(1777,1711436585126076507),(1779,238047824478228),(1780,123709823844385),(1781,128108406833255),(1782,3984951634066866995220),(1783,140200484659367),(1785,176480005865580),(1786,4612068869479650795545),(1788,4612172457770047873065),(1789,4612235510914549817373),(1790,972861642083934217),(1791,67706524398985722551484512),(1792,1441205211435089951),(1793,138550948839547),(1794,76473007690320084378886292),(1795,990910679572963476),(1796,57733070796056225020788876),(1797,119860459159610),(1798,202864257794080),(1799,14020912673430744506413),(1800,1333101226581327897),(1802,16711983273),(1803,237708969987889299084955287558),(1804,10367601642015057035286),(1805,1891572323883548720),(1807,176478999117872),(1808,16711950549),(1809,16040902827),(1810,229256563998828),(1811,1603338098971418660),(1814,1607811458002092057),(1815,563003285439946777),(1816,1607835650211070020),(1818,2089190),(1819,119997251088368065554096134),(1820,136904768757973),(1823,35666780080896418228256788),(1824,16980484301),(1825,106114214789265),(1827,1540295950055694343),(1828,194068164771872),(1829,16980410540),(1830,1657385142790258733),(1831,2398315447853034741785),(1832,202317522280496),(1833,35667370426252419813392432),(1834,13208400242012121219159),(1835,9335047913376606036052),(1836,170161455769596328516097280782108167839750),(1837,10330613559581013680153),(1838,15237542090120171896902),(1840,15237506057473788264470),(1841,195719848542285),(1842,990910679707459780),(1843,139103859155109),(1844,35667370426252419813392452),(1845,12618104422856248696902),(1846,1008898681950707761),(1847,100617462063273),(1848,436900845264027673),(1849,193520556818464),(1851,9408708772936878891142),(1852,208915598696540),(1853,262472306053458110236139733022),(1854,1035913682041233436),(1855,262473817026211139639362863110),(1856,7969952794534355280005),(1857,1477237308465479688),(1858,1252017190694215701),(1859,65287639426802823352459300),(1860,176479871082532),(1861,563017030409257008),(1862,616565474636954715627227160728),(1863,980554900165229981190756499462),(1864,139103590523037),(1865,10920927384338698674214),(1866,139103590588621),(1867,1441205211434975257),(1868,208915598762029),(1869,1121517267924459668),(1870,77073374895958648399904816),(1872,1044928033289469991),(1873,136904768676053),(1874,869290396399935622),(1875,104465886920851),(1876,13134568224770857803817),(1878,13135468944696331903012),(1879,13208400238163494576175),(1880,237708063293524588113074257929),(1881,7969817686545936883848),(1883,175926222757905),(1884,140203236270255),(1885,977366891314708508),(1886,968391031162069145),(1887,855784545655709849),(1888,1441256888481456169),(1889,15385147566806989971476),(1890,7084364968756828586048),(1891,8338788606713825362083),(1892,6752301060730723270792),(1893,13135225789351465885749),(1894,954846687443263509),(1895,6383334649110935617672),(1896,109413689352324),(1898,1391681010508931092),(1899,972865490711134341),(1900,65288193085858804929790084),(1901,127005875265686),(1902,1261037034869563397),(1903,1040432131183288470),(1904,10330613566178083414036),(1905,1603350193733672996),(1906,65893357053016709761564818),(1907,106115422937264),(1908,106115154280476),(1909,66498890031626628634001542),(1910,125908712857797),(1911,1026926279700283441),(1913,954868685662224433),(1914,963875884916981809),(1915,76468284715779237496660009),(1916,2072669),(1917,139103053717686),(1919,6678523076787101335580),(1921,1144013822497169554),(1922,8560320691625230835845),(1923,8560081978854747472005),(1924,1044930232648343685),(1925,1044931881915957381),(1926,563017030543646756),(1927,1477256001236951120),(1928,37782732347147741695361046),(1929,4538362960727622598678),(1930,59651641914137059370634910753285062722),(1931,1148518522240229545),(1932,563009333559009305),(1933,12282380423),(1934,8412688192238989238404),(1935,64382863798220936614838405),(1936,959366238043398301),(1937,7859263334438789087366),(1938,12581827941052992733254),(1939,77073374918479396524007511),(1940,140200014643334),(1941,5903665253400882323589),(1942,11363649242107862163476),(1945,12752183431),(1948,99516809453721),(1949,2924887),(1950,37783433354947741056475161),(1951,1148524019664003206),(1952,8412530538214551486492),(1953,3394592769462940090388),(1954,980563363679120080605477978178),(1955,13023932792477858709526),(1956,8117409651884117090444),(1957,1585320401322909713),(1958,8560329682332482404521),(1959,11068816619138860818468),(1960,12544240887016877957145),(1961,102816619552937),(1962,968382783818195111),(1964,106115422937254),(1965,108203214751035348977229859),(1966,12618104419006816624659),(1967,9150553443343755657348),(1968,1040457421293019305),(1969,574473397570256385799292502148),(1970,136353602519124),(1972,17047437516),(1973,8560050448708412669991),(1974,1603336999258202117),(1975,180326417088580),(1976,15237542086271746752550),(1977,815249400431583365),(1978,125906632220845),(1979,8032626513990533241755717719015430),(1980,76774906955189633609343124),(1981,8117553783565471350924),(1982,9297974255401676275756),(1985,119988322805682997972582406),(1986,99517748977817),(1987,50583239565331),(1988,208915598680141),(1989,1711436584656314445),(1990,93546062451159088094922321490890741448934485527674884),(1991,986392784549593245),(1992,6899875013320668119180),(1993,12550840468),(1994,1031423832416870548),(1995,37783433323401100503883788),(1996,11363649245406598373396),(1997,8449599694786998206597),(1998,1878069770264682516),(1999,1477234008789426193),(2000,139102449279060),(2001,2072781),(2002,136903761911961),(2003,2398315446753187569689),(2004,139650930303163),(2005,1391681011582804004),(2006,6087718304690961907720),(2007,1067479020399337635),(2008,61146678544042320883858389470298701830),(2009,102816485187737),(2010,139650124816537),(2011,626464460889091373759391301778),(2013,436900845263855641),(2014,810740296265924657),(2015,1071983720075542694),(2016,100617461932185),(2017,176478864810032),(2018,138555109965933),(2019,136904634564776),(2021,1950085029682266120),(2022,208915598516253),(2023,1116976276176281621),(2024,69823804835322751310135459),(2025,208915598581837),(2026,3434420939639644749683349256953638294986473476),(2027,6899870508621260685452),(2028,20771398447066532342024390612902699014),(2029,12618104427804520800338),(2030,1008905833675956320),(2031,127007687401635),(2033,3579051192006268551197),(2034,1477237309136625732),(2035,3579082717203660120096),(2036,121510330343571),(2037,12544240880419607060505),(2038,7969754632302258978949),(2039,139103053717532),(2040,1117014211944939548),(2041,1031440871222575148),(2042,1657380194719637549),(2043,8264956585625143771232),(2044,123159933714528),(2046,99516809420947),(2047,37782068178774002191540244),(2048,16980287670),(2049,169328347611155),(2050,124259243802771),(2051,563017031013408848),(2052,1144013822027309205),(2053,136354274648188),(2054,990910679573217413),(2056,125358017388681),(2057,16980336797),(2058,118477608307068424572575750),(2059,139654957080733),(2060,130307430383661),(2061,1657385142521962537),(2062,61963942288379895728021637),(2063,125906229297285),(2064,9371977406678926770308),(2065,56220954281838906400981132),(2066,17047724189),(2067,136354878636151),(2069,119997251088368065553940484),(2070,563017031013466160),(2071,139099495530524),(2072,1139532212296941592),(2075,9335119974268373672000),(2076,1031445275444158612),(2077,126458199982199),(2078,1035945573583085612),(2079,824256599417970838),(2082,815243902067245096),(2086,1661854653530554376),(2087,229256563998821),(2088,1116992224464355368),(2089,208915598630997),(2090,1035945572509343772),(2092,1035945574925262912),(2093,1116992225336901785),(2094,1441292072853569568),(2095,1116990574390837292),(2097,7969754636150751002769),(2099,995397782834741403),(2100,102761830983068565259853837),(2102,1035945576267440212),(2106,76169853763090456987803772),(2107,66498963701488990584733843),(2108,7896062250293172306071),(2109,139652338999399),(2110,169330495365139),(2111,12544781312374891642900),(2112,6494015113553259995281),(2114,1031423832416788613),(2115,7859128216003466666008),(2116,4645216558143371616924891262107782),(2117,887299847174111366),(2118,99516809453652),(2119,815246651652546644),(2120,1612380482732597335),(2121,117110539198621),(2122,66498890031626627358892166),(2123,2398279414107877933064),(2124,8265100700813488201824),(2125,563017030409134097),(2126,1391679362986172466),(2127,8117526747124300087429),(2128,983017480915911195768740061190),(2129,119997251088368065889640454),(2131,13208400242012389695558),(2132,8265100711259184210016),(2133,16980287584),(2134,9150409312211687325828),(2136,89070643503128),(2137,1387155418031357981),(2138,1387155418031431685),(2139,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c2c51390911231 0x1b04196883f1e9a 0x210424d86b716e2 0x204c3df837106ea) (w 0x1e04751891317ba 0x24540f985e11202 0x127448b89111c42 0x94268832511be)) (q (w 0x18fc235891d02ae 0x247446f849d122e 0x1344012815708d6 0x2c845d1446b864a) (w 0x24bc4e5849b84ae 0x126c4f0449d9392 0x18c449f89df1266 0x12742c28e210d92))) (q (q (w 0x3c9a24ecc1b004a 0x1b2448a89130c62 0x388454d80d70b72 0x240448b89190b0a) (w 0x385460d849d1222 0x12766178841004a 0x148471c85e309d1 0x23d43ce86b88bc7)) (q (w 0x23bc19f84c10bc6 0x18c401288f11d2a 0x3f4421245e38d92 0x454093869b0d3e) (w 0xb2c29088eb1bba 0x1ae417388f911ea 0x28643c6833f1746 0xdfc3b98a090ece)))) (q (q (q (w 0x178c47b827d189e 0x16141b086c90c62 0x23c442c88df11c2 0x30bc3388841093a) (w 0x94268832508d6 0x271c28b89d284fb 0x191c18386b8864b 0x1a9c6188d08860f)) (q (w 0x20544e3446b8a2e 0x9470a8be31392 0x94235894a893b 0x112c2538e9c89a3) (w 0x253c4a8833f0b72 0x40ec481894d12a6 0x18f460d8e211c2a 0x1b4a268c95509a2))) (q (q (w 0x238a338c4a710ee 0x28ec51b44d189a2 0x1f5c338478195da 0x1ae635c879d8f1e) (w 0x281451687ff106d 0x101c7d3878b04aa 0x1eec49c833f0c8e 0x26844dc888b09a2)) (q (w 0x246c01289cd11f6 0x27dc13e88d903ca 0x943dd89cc84ab 0x9465d89cc8f77) (w 0x156c183425584aa 0x95424e88f08f7f 0x1b5a24ec0251222 0x37143c447ff9026))))) (q (q (q (q (w 0x112c36b83c707fa 0x38544e485b9067e 0x272c46781e51222 0x306c24e906d138a) (w 0x9413e825511e2 0x127612a8a9b07fb 0x1a82409c63f1e31 0x2d746a08f231446)) (q (w 0x20de70a83691406 0x205646a881511a5 0x24cc07d814b1601 0x205435c89e113be) (w 0x379c40646b9867e 0x201473485ff0b9e 0x129c07d86d30cc6 0x245448085b90896))) (q (q (w 0x244c81e8919122e 0x2f7441b86b9117a 0x55c60d8e151c42 0x9541fe84d104fa) (w 0x1efc30345cf893a 0x9f445d825507fa 0x2a3a303c5cf11be 0x350413f800d1982)) (q (w 0x1a8235cc36916ba 0x8ac11b8d4109c2 0x8de1b48017151e 0x17762ee8ca70d41) (w 0x9fc0068201151d 0x2d746a085dd0d72 0xda435486ab046e 0x23ba100c85902ae)))) (q (q (q (w 0x178c74a82378ade 0xcfc82e45dd91be 0x313c1c38a090f1a 0x80447080fb0bba) (w 0x237c0f2860711fa 0x9f424e85cf1176 0x80612a83fd09a2 0x9565db8f9d0fd1)) (q (w 0x3a5a13eceed0bdd 0xfd46ce43fd8f3a 0x3fc3a2449d8af2 0x88431680d30a6a) (w 0x28dc50b8aed0d82 0x281451683ad075e 0x10043c4878b0ef2 0x3682069c3610d6e))) (q (q (w 0x33e450485570a8e 0xb521d6ca370f02 0x14d412183b3044e 0x1b043af887b0972) (w 0x1de4422809b18fa 0x33e43b68a090692 0x1adc06b8a370f02 0x3e7419544d186c2)) (q (w 0x1342195c0fb0ab6 0x16ba268c3c90796 0x34c39f45cf8a2a 0x26844dc888b05c6) (w 0x2a144fb87bb1272 0x177610088fb12aa 0xebc1ff8fd90d81 0x28243bc878d108a)))))) (q (q (q (q (q (w 0x1adc51b87810eda 0x88c3a045e386c2 0xcdc43d8d8f0972 0x20fc50b83ff0d82) (w 0x1df43bc8a090f12 0x3fc1b086b701ae 0x21c79446078bc6 0x181c1d78183036e)) (q (w 0x1adc1b085e301da 0x12742e7884113b2 0x7cc46c89e30af2 0x76c0f281df03de) (w 0x1eec49c8a850bba 0x2234445820113ee 0x273447d89a11372 0x273465d8955004a))) (q (q (w 0x12e40c6449d804a 0x88c110872d0766 0xd243848d8f0e56 0x1e4c52e840706fe) (w 0x35c41f884b0ef2 0x153c6d045cf86c2 0x1e0467c8a090ac2 0x1e0a2a7ca370796)) (q (w 0x27222b0c3370692 0x38543ff85dd8c7e 0x252c6e188cf03ca 0xeb22f1c025125e) (w 0x30bc42080d30796 0x263c43c89ad05c6 0x271c0f982010bc6 0x9424e88f117c6)))) (q (q (q (w 0x134626880d28d73 0x26b41718c2f1082 0x8042f1898f10f2 0x1ae44e2849d11e2) (w 0x41e458e4741804a 0x8923a2c37107ce 0x1c2439586e1031a 0x2f642ff8f6d0626)) (q (w 0x12e43bc8a271432 0x90c3b687730976 0x210435b8361146e 0x7940ef81ef0e8a) (w 0x272422585b90e82 0x55c60d8e151396 0x35c4c78879135a 0x127447882010bc6))) (q (q (w 0x18f401286b9138a 0x20c2112c025139e 0x291c02c88c90912 0x178e045826b06aa) (w 0x202235cc2691a81 0x3e3c0a68a4b0bc6 0x3d4c3a283f51e36 0x31820a6c37107ce)) (q (w 0x2dc4425834914ba 0x38544e4863f179e 0x271c4c78879135a 0xf241e5802517c6) (w 0x2f8c4e381f301a6 0x21e44d6820105c6 0x127401288f1131e 0x3c422f1c3610d6e))))) (q (q (q (q (w 0x192c25c86070616 0x27242dc844b0d32 0x57c60d8e151396 0xb8c06981df02b2) (w 0x35c4c78879135a 0x178c4e283610d6e 0xf1c467814d1082 0xfbc1f68aa5015a)) (q (w 0x3b3407f80f10dae 0x127447886b9125e 0x9407681570402 0x944e782250c7a) (w 0x23044098950829b 0x2eda0acce15129e 0x423c0ac42258ab6 0x944ab8e211242))) (q (q (w 0x56624e814d0402 0x1d12185c6b71081 0x204c3f843ef82ae 0x20a400e87f50bc7) (w 0x423c273812b022e 0x2d02303ca030d72 0x129c70a89350c7e 0x18f635b8e211266)) (q (w 0x28b45e78e151269 0x18f41e384010f16 0x24ec49986b703e6 0x2f741f788410c0e) (w 0x55c0ac8e211536 0x12740a68201004a 0x3c142138f6282b3 0x295442643ef84da)))) (q (q (q (w 0x45451b83ef1412 0x181e35b862301da 0x250c4a383ad12ad 0x28243c688631a72) (w 0x153a1d6c1f30702 0x5322a7c0d301f6 0x207231ec49d08d6 0x10a325c127022a)) (q (w 0x127232dc08b0cb6 0x15c47bd46b98d56 0x1d061a48a4e8e57 0x2aa264c3790991) (w 0x16441a81bf0152 0x3f5c005843d0b06 0x1cac008826b0116 0x192c264881d0116))) (q (q (w 0x55c1fa86b90a42 0x53424e820107f2 0x29f42ca8560887b 0x156c31f832b01ce) (w 0x23044ab8951129a 0x2302073c863128e 0x1ac44a780e701f6 0x12740a68e2119c2)) (q (w 0x56421e83a90c7a 0x3ec2ad825481cf 0x33844608957129e 0x127421e80e70a42) (w 0x287a073c159029a 0x17fc25d8d390cd2 0x212c513872d0f26 0x16e412c8247107e))))))) (q (q (q (q (q (q (w 0x2ad484d8bcf0896 0x380c4a689530c7e 0x218c4a3895712a2 0x188c06580d71286) (w 0x53429086a71afa 0x39c420863d093a 0x18405e425582b2 0x1c1420380810f1e)) (q (w 0x1edc647887b1522 0x31f436085570a8e 0xf241e585cf15da 0x3ec040c0ff01e2) (w 0x25340f983ad01a6 0x251c4ab894f1c06 0x32c12a894310c6 0xb8c31e80e71082))) (q (q (w 0x63a05ec1590402 0xdc41f38f531786 0x153a073c0bd0197 0x234c4cb89b31102) (w 0x177c17c418f99c2 0x2ac2778355010e 0x2e2414b86a10ae2 0x2a341ba80eb0032)) (q (w 0x3c1435883ef00e2 0x3ae13686230be2 0x34e46c783c90db1 0x964123879314ba) (w 0x426c5e78ab51096 0x426407589df0c7e 0x265c4d98881031e 0x80417181571106)))) (q (q (q (w 0x388442086b706c2 0x181c075418f893a 0x188c782807100a6 0x34e4696407184da) (w 0x1fbc3c688451a7a 0x155c2a380471a5e 0x30243b687751412 0x35c67c8a370f02)) (q (w 0x9560f986b706c2 0x2754786909b0ddd 0x21f44d8899313ae 0x2f0c34e86168657) (w 0x10f631083ad8536 0x1843c687a508b9 0x35a464784070896 0x155c2a3887b13d2))) (q (q (w 0x2bb43608bcf18fa 0x13260f986b70b9e 0x266c697883f179d 0x222478888848ac3) (w 0x136024804d0096 0x34f44da904f0fd1 0xcac02684c88bbf 0xf1c1e483cb087a)) (q (w 0x35c1b08561089e 0x13635b81f30bbe 0x34c3c687291a89 0x15842ef804d135e) (w 0xd8406b81a300e2 0x3c407f81f30d6e 0x55c5ee818f04aa 0x8041718841093a))))) (q (q (q (q (w 0x10fc7b5860280e3 0x150c2ab84ef1692 0x1ac45768f15151a 0x173c2e6826d0c46) (w 0xf241e5804d1ba6 0x234446b80d31cfa 0x306c46388531196 0x3fc078807101f6)) (q (w 0x63c0f9825501da 0x80417180250d6e 0x55c5ee884101ae 0x4541f7404d893a) (w 0xe92038c62301d6 0x1db409a8a272122 0x3ae1b08a370e4e 0x3a0c1438f710f41))) (q (q (w 0x112c09a815b074a 0x3dbc216899e831f 0x39843d487ef0cca 0x956225876d0eea) (w 0x1bac12a80ff1a49 0x3ac078818f0e82 0xf241e5843d13e6 0x26f41b080d7078e)) (q (w 0x129c0f9888f134a 0x159c3468e62831f 0x1b9c37187db075e 0x3b745db824701e2) (w 0x1ca43f7837f146e 0x16543bc8a05158a 0x1e2c3c687910b26 0x63c4d78e710f12)))) (q (q (q (w 0x55c0d1807113da 0x22444d28361004a 0x38844f281f3111e 0xdd45b0847080e3) (w 0xd5457d418f8d3a 0x63c1d083c7187a 0x9b431185f1137e 0xf1c67b418f9122)) (q (w 0x63c4f68c0901d6 0x27cc07d8727026a 0x7cc0388c1b11b6 0x113c02689e513b6) (w 0x21041b0863d17ba 0x56405e8e2101ce 0x12740a6820102ae 0xdac2e38c0e809b))) (q (q (w 0x2d745318ee480e3 0x303c03880f3022e 0x238a038c36b04ee 0x39e61780bd809a) (w 0xfd484a85831899 0x2a7c69d40eb86e2 0x3ce0a6849d0a2e 0x23d47bb84ad1fa9)) (q (w 0x3c41238a890dca 0x28dc1bf80ed01fe 0x23b42f088e106c2 0x34e452e885711d2) (w 0x1adc5e7884b0f26 0x2f8c78c88f482b3 0x23dc0cc81591176 0x145c25f80bd01e6)))))) (q (q (q (q (q (w 0x39c420849d029a 0x304a079c04d11fa 0x23d4670855b156e 0x12742f08e211176) (w 0x23f40738841029a 0x34a05ec0bd009a 0x8041718a851bd2 0x23f442b88e911da)) (q (w 0x2f447080e71082 0x15e424e8521009a 0x204069414d829a 0x53447a81f309a2) (w 0x23b410082e30346 0x210435b885711d2 0x238407988f301ce 0x20602688fd017a))) (q (q (w 0x20445d81e50a9d 0x39c42080bd11c2 0x23b4474885711fa 0x13610082e3009a) (w 0x20636b83e71295 0x9a43558a990725 0x34e080849c817b 0x39e7d182370d99)) (q (w 0x9402680d311e2 0x3ce2cc84fe81a7 0x40620d841d0a01 0x20a0a6c369073d) (w 0x6820acc21305fa 0x34fa0c7c4c30982 0x10920ccc3691e36 0x38943a8420184ce)))) (q (q (q (w 0x80613d8200846f 0x239a12ac2990875 0xa664c18907049a 0x3b3a195c64d16e5) (w 0xcf41ce43ef8526 0x106e56f8b9e873b 0xb9a20ec1171d89 0x32ac0d482cd065e)) (q (w 0x1b1442587370ed2 0x6720d4c64d0d6e 0x13047ef419b8336 0x1ccc3fe899d130a) (w 0x6741e18183034e 0x23140f3864d0ab6 0x79c2ad81a8865f 0x260471089868353))) (q (q (w 0x25d44c481a90877 0x260c451886b12f2 0x10f648381a991ce 0x10f224ec5171cc9) (w 0x87413382630d9a 0x231401e81171022 0x3b4091841d0252 0xcbc21d443d847a)) (q (w 0x197a197c8e71146 0x1b440ce843b88de 0x10f44ad832f1312 0x260c094812301da) (w 0xe24133822d120e 0xf408b881104c6 0x21b40cd432f883a 0x241c0d4895a8337))))) (q (q (q (q (w 0x8b4197819b1662 0x231410e826704c6 0x45c094841d1022 0x3b411e81230712) (w 0x1384355419b807a 0x8bc4c381a98d42 0x66c01e82810462 0x38454189868503)) (q (w 0x210c4a040e181c6 0xcbe35b898b12b6 0x3b43608de71095 0x8b44838647065e) (w 0x2624070881104ca 0x66c492803d047a 0x179435740e18502 0x261c36686cb09ca))) (q (q (w 0x19ba070c0e10502 0x3eac1c342818d7a 0xa0614089890c86 0x35f414a8517089d) (w 0x28645d18985130e 0x256c1b083850ee6 0x204413089830502 0xf4076823d022a)) (q (w 0xa06070819b124a 0xd844ad88431315 0x2d5c4018a5d070a 0x210c33942959282) (w 0x262427186cc865f 0xcbc4ad882b1842 0x3b6c0a38fbf0652 0x250414a89851786)))) (q (q (q (w 0x4b44c1864301da 0x8ac1168231045e 0xf411e8283002e 0xa04070819b124a) (w 0x38544c3412d920e 0x2622096c0e1025a 0x14844c088130d9a 0x228c4c186ab09ca)) (q (w 0x44408a88c5130e 0x4b4136825d1022 0x1b32070c03d01c2 0x147c358412d9662) (w 0x274401288b88337 0x10bc7188c9884bb 0x306c53f89830532 0x29c6744281920e))) (q (q (w 0x29fc71a40a786d2 0x241c6a98cfa852b 0x10760328bca865f 0x250221ec62318a5) (w 0x7b420344c987ce 0x3a9416c894889a3 0x153e1b08a4289c7 0x2ca22b0c665214d)) (q (w 0x388c36a45678ade 0x17cc71a45c7877a 0x28445168c7e8b9f 0x1fa42af8bb68bbf) (w 0x3f42af85df03ce 0x256c7d988c48be3 0x1b0436386b70ab6 0x181e31f8b951302)))))))) (q (q (q (q (q (q (q (w 0x17fc05a831310d1 0x112c6b9863b0c9e 0x41642dc8867175a 0x25fc2598281130a) (w 0x21ac4ba86ab0a3e 0x286457e8907085e 0x1ef43e18a270f4e 0x2e544c08ba50aaa)) (q (w 0x43c08f88c51022 0x2d64c180ed0236 0x2ac41c982751021 0xa0471a463b95fa) (w 0x25fc259863b1df2 0xa064c586ab0a3e 0x13543e088450c0d 0x1aac28f897f0966))) (q (q (w 0x260414089890aa6 0x260c05a8b95085e 0xd1c19a8a90816b 0x181e61b87768503) (w 0x2d64c582950169 0x2d605a8a2b12f9 0x231231dc36d15fd 0x92420e45f18be2)) (q (w 0x18f66798b9e883b 0xab2325c36919b5 0x51c58e466f8492 0x18c1a382b08d73) (w 0x19a414686048563 0x2ddc34f850e8db3 0x1a543da450f8a3e 0x23fa371cab516ce)))) (q (q (q (w 0x27444ee89f908d6 0x1762377c02501a6 0x11e632782eb08f2 0x64210842509d1) (w 0x1c16439801b0022 0x1c9e0b580dd1bbd 0x3f345488d2d03d1 0x1b8a0f4cc7d169e)) (q (w 0x54a395c63f04a2 0x28a45ab415381ba 0x39fc650473397b2 0x1d0625d84b91bb2) (w 0x31423bbced71db1 0x1df620a840d0422 0x28323d3c55b1871 0x1ec211fc23f0496))) (q (q (w 0x92e74c865120a6 0x1b5a328c0f12005 0x13264ad898b0992 0xcaa1d3c3a71c6d) (w 0xcae5168ac5049a 0x423ddcfaf1ac5 0x6ea3dfc43f16ca 0x22c84f47db89c6)) (q (w 0xdd466a87128fff 0x420438948158286 0x27d2415c3730526 0x2a6c54748319c6a) (w 0x2fa41d048378456 0x21361b480170286 0x30fa42bc0171981 0x216e20a840f07b6))))) (q (q (q (q (w 0xc5e176831705b9 0x3262431c12b0725 0xdac52f441b8836 0x21de01980cc90e7) (w 0x266243dc33d1715 0x2584632487d8c8e 0x22461b083b29113 0x138c16c81ad05f5)) (q (w 0x3fa40dc42fb9d4a 0x3a5c5c18ee09193 0x3a5a46bc3451197 0x191c6fc48e9868a) (w 0x23e635a8d1091d7 0x1054207835718a1 0x24360d584e29213 0x2b6a487c34509a1))) (q (q (w 0x2bb20b8c2fd02e2 0x24661e583c91af2 0xe12112c1ed0449 0x24de21c802d005e) (w 0x2eda4a1ce49176d 0x28e45f949458fd2 0x21244008b80928f 0x217401f86889293)) (q (w 0x190c63a46898d3a 0x406a4a6ca4304ae 0x3d43d8495399c6 0x2974562894c92f3) (w 0x3f345028978930b 0x19aa4bccb4f18fa 0xd6462849939ab2 0x106a4ccc77d081e)))) (q (q (q (w 0x2fac44a499d84ae 0x27402980511696 0x225643280a50146 0x29742008905146d) (w 0x13e02780510f26 0x42c40128c6310d9 0x14c00a8051172a 0x24163eb895290db)) (q (w 0xf1c64d89538f1e 0x21940288053074a 0x1eac2178fe4933f 0x143c027880910fe) (w 0x4c06988511456 0xf1c44a80150016 0x20c40288053074a 0x385444380551836))) (q (q (w 0x267c446886510b2 0x21940cc88611022 0x13e00580150026 0x220c4368e211549) (w 0x294051809d009e 0x4c3f1888d10ca 0x3cca027c0150016 0x4c02787e307ba)) (q (w 0x2e43280150016 0x371a009c63f0cf1 0x152c599401581fe 0x1464bb84d4809f) (w 0x14e21785531672 0x18a202aca7f1061 0x17cc228409d8be6 0x2962f986248147)))))) (q (q (q (q (q (w 0x172a0ccc5c51061 0x17cc51144518be6 0x171630488308a1f 0x20c22e5c6131061) (w 0x17cc15146098c2e 0x184e31088308547 0x20c230bc61d1061 0xa6c418460d8c1a)) (q (w 0x17262e488308537 0x20c230ec66d1061 0xa74418460f8c1e 0x18463088830853b) (w 0x20c214fc29f1061 0x30844184621953e 0x18a666988308c4b 0x20c2336cb5f1061))) (q (q (w 0x306c41842a18542 0x17a62f488308f57 0x20c2428c5f31b31 0x3efc41848599d72) (w 0x187e30f883090c3 0x20c23dcc7b91061 0x17cc82a48659866 0x21fe7a6883090db)) (q (w 0x4162441c5f3204d 0x2f4441848878be6 0x7de0fb8830911b 0x20c244acedb1061) (w 0x2bcc41849779996 0x8ce2f98232933f 0x20c230cc6191061 0x3d8441842c38586)))) (q (q (q (w 0x272e6be8830936f 0x20c24ebcbc31061 0x36fc41849e19dbe 0xeb61d6883093d3) (w 0x13e2082c5f30209 0x17cc2e344f98be6 0x29e2f980a68b8f 0x20c2325c5f30c95)) (q (w 0x17cc426425584aa 0x21362f988569063 0x332242bc5f31f8d 0x2f4c02945f38be6) (w 0x14e2a9842f0c7e 0x34fa4f8cc011039 0x91c7c649f39afe 0x1b1c1bf80150d6a))) (q (q (w 0x19447078b350d86 0x300470540158c72 0x1e044f88e0a8c73 0x13b438280ed0a86) (w 0x109c236842108e2 0x2c0128809084a 0x27d60f9894493e3 0x1b1c3f88c9506fd)) (q (w 0x28145168015166a 0x11420b842113ea 0x148400e842708e6 0x207c012880913e2) (w 0xd8431c40158016 0x20b40768c09103a 0x7cc03280150a86 0x1344f88521003a))))) (q (q (q (q (w 0x11b4238881f0fc6 0x944048425084e 0x203a00ac00b0d7a 0x56005801513e6) (w 0x406a022c00b13e5 0x396c33187250fae 0x1b342bb8fef0da6 0x1f8c0698045101e)) (q (w 0x9440480151052 0x116024813e802b 0xb641dd82f10155 0x2f5c80e82ff0772) (w 0x12340458191035e 0x17b2024c00b0906 0x3d0a09fc1990c2e 0x196a1dcc1070abe))) (q (q (w 0x10401a865d17ae 0xd60058127087e 0x3142055c00b0155 0x2c58a43bb8016) (w 0x17b60058b04882f 0x2c3231cc00b16b1 0x2c589465b8016 0x1c960058b2a8cbb)) (q (w 0x2b5a4f8c00b1879 0x2c43749f38016 0x11b6005846c90df 0x109241dc00b1075) (w 0x2c23844258016 0x109e005842688e3 0x2f5a210c00b0841 0x2c42e49f58016)))) (q (q (q (w 0x280e0058d0490bb 0x19b2505c00b1a7d 0x2c657466d8016 0x288e0058dd6943f) (w 0x39da514c00b1d49 0x2c0ba4a318016 0x28ce0058acc82eb 0x73a51dc00b1875)) (q (w 0x2c79f41cf8016 0x290e0058c3e9483 0x187a523c00b16b9 0x2c3dc461f8016) (w 0xbf600582fc8f73 0x71a226c00b0899 0x2c0fb41c78016 0x20b6005882c83ef))) (q (q (w 0x27a203ac00b00e9 0x2c77549e98016 0x293e0059088949b 0x139a52ac00b2129) (w 0x2c07544e78016 0x1c6005807081d7 0x422a3bec00b0ef9 0x2c2884a578016)) (q (w 0x138e00584e28a23 0x562100c00b0401 0x2c3ed41598016 0xbee00582fa8fb7) (w 0x242252fc00b197d 0x2c48649098016 0x5c60058170921b 0x2662344c00b0d11))))))) (q (q (q (q (q (q (w 0x2c42d49998016 0xb6c1fa819c8017 0x7fc4fa419d802e 0x2aa0ffc9090efa) (w 0x103c18c81d1018e 0x1f245138d8083a3 0x1860308c068633 0x2eb242dca5d0a9d)) (q (w 0x112c3518c351e76 0x3624084841e9213 0x26042d189e6883f 0x3aa53bc0250b47) (w 0x3d462e40eb80ea 0x384215dca5d0576 0x42ac4f24a7b8dea 0x2a06428805494ff))) (q (q (w 0x72c2cc806310e9 0x13f428086d90566 0x1dcc3e48a270dea 0x112c44089b30eda) (w 0x1cfe50b873e90eb 0x2e6c4e984b310ea 0x35c4f38249129e 0x3fe42978025115e)) (q (w 0x229a541c33f0ca6 0x72c084828b00c6 0x1b64599896d0566 0x28e437a84fd0a02) (w 0x1dcc43a87c9144e 0x253c39f876d0eea 0x274c7c384b30896 0x150c19c82491736)))) (q (q (q (w 0x385447a8a830d92 0x35c4f38025115e 0x33fa145c9c700aa 0x1cfc4a7487584ae) (w 0x277c12b89e710ea 0x271c2d189e50516 0x3c945cf428b94fe 0x277c4e985b90896)) (q (w 0x1cfe70a8b9b0f56 0x18c4349907f0d91 0x286421785d90baa 0x42cc3ba87731472) (w 0x277a43ac10704a2 0x1cfc47a88751556 0x245418788d3020e 0x944f388af0516))) (q (q (w 0x271c4f280d70b46 0x514055428b94fe 0x19ba2d1cd47061f 0x319c209466f867a) (w 0x21d61dd83be8e7f 0x279a145c28b13c5 0x1ce2453c94f185e 0x22044cb89b31b1e)) (q (w 0xf2c0ee84008e73 0x17241b986a083bb 0x8441ec865a8803 0x73a4b6c69f05fa) (w 0xf44142840f06a2 0x47c7fb41cf9dce 0x4212541c28b1266 0x6643504a8986d2))))) (q (q (q (q (w 0x2a7e36689e49533 0x407a552ca831bfd 0x2ac4560801d1506 0x392a541c28b1266) (w 0x2bf45524ab385c6 0x37c4f24aa5922a 0x2ad6667894e81bf 0x1b3255bce2d1755)) (q (w 0x30aa06fc9e501be 0xf4512827f106e 0x197a41bc38b071a 0x3e8c00e85e504ea) (w 0xe4c1b6836f0d96 0xa2c49989e5071a 0x2b3627c80548cbf 0x13743e18a190291))) (q (q (w 0x38c56689df085e 0xf41c4812f01ba 0x271c07e8a9f0a86 0x1aa432f80df11a6) (w 0x279414589330a56 0x2ad44578a7f13c6 0x278a06fc28b1266 0x37c35541498d52)) (q (w 0x93464c40df93c6 0x1f0c50c8aa50713 0x271c21784b309aa 0x23d44ef89d31456) (w 0x3f745588a831736 0x24cc54f854301be 0x34a06fc9e30516 0xdbc00e428b8552)))) (q (q (q (w 0xa2c4f3452b86da 0x130c1008a8c8cbf 0x2a3c11590a893cb 0xda4536838d0716) (w 0x1aac28b8157129e 0x2a0e2af8dac94ff 0x1b5411682ed1905 0x2da41eb8873081a)) (q (w 0x2a3635b884110e7 0x29de53f8a77138d 0x37a325c1430c95 0x28ac4e34a7f8d82) (w 0xdb452b84ec951f 0x14941c683930d3e 0x29fa54fcab10246 0x1adc2178d97108a))) (q (q (w 0x24541b5864d0bf6 0x9ec13a838d13be 0x2a7c4e380df023e 0x136a53fca77115e) (w 0x1ff451c88451892 0x193421785d91002 0x3b44ef89150abe 0xe345608afd11a6)) (q (w 0x29fc295801d1f0a 0x271c55880df047a 0x7653b88af153e 0xe2c1c9811f0a55) (w 0x7653b88af003a 0x1dda1c2c6f30709 0x6443ed452b828a 0x1bce41d89f505de)))))) (q (q (q (q (q (w 0x1dde3108fa512ed 0x3ffa4bbc33d1959 0x25dc47a4a77820e 0x1bd450c86750f56) (w 0x37c32388af0ee6 0x191c371497784ae 0x321253fc25701be 0x25a45d08bf10c1e)) (q (w 0x153c192835f0d2e 0x279c5b6837f16ce 0x191c45780d70ff2 0x25dc4a6814b01be) (w 0x2c7428b80e4864b 0xb2c4b489c7078a 0x28141738b7b16da 0x32b44f387510ec6))) (q (q (w 0x277c31188f5067a 0x37c32388af064a 0x278c4a781490296 0x1aac4f140e5922a) (w 0x52e12b86e28293 0x2452072c0e50291 0xdc45d0414994fe 0xf162258f12864b)) (q (w 0xa7460082dd0165 0xa1c1e28199053e 0xdc458e8ba1026a 0x274c06f86b712d2) (w 0x13c23b8e7a8167 0xd8439685c10e36 0x4d40e58b1d12d2 0x112c6b785610a02)))) (q (q (q (w 0x1f2451387c100aa 0x2cc360883f108a 0x265c44089d30966 0x253c0ab80d71366) (w 0x37c48a864701ca 0x13344f3814913be 0x13e0728b9b151e 0x278a059c64d0295)) (q (w 0x844336404f809e 0x52600e89e281cb 0x13e027814b9266 0x370216ecbcf01bd) (w 0x2e2417c43c586ea 0x245603787128dc7 0x8843bf83b51d09 0x1d0c34c859f0e3a))) (q (q (w 0x3f4c5a486e9141a 0x35c35b8c7d20a6 0x12cc08480f906c2 0x17040e0871a876b) (w 0x1f243968793186a 0xed441f884b0ef2 0x147c4e9844b0966 0x220453c86ad138e)) (q (w 0x1adc45789b3132e 0x24cc1b080df01ae 0x15843a043b5803a 0x112c513872d0ffa) (w 0x20fc422802b048e 0xb7478685b913a6 0xed431189df1736 0x35c35b89b31102))))) (q (q (q (q (w 0x74499836101be 0x197c45787ab12d2 0x2ae44e343b593c6 0x10f44e985250852) (w 0x18c44ef8b9b0d62 0x28e442286c105ba 0x1adc51b87751412 0x37c00e893312d2)) (q (w 0x13c32f88af13c6 0x50c58e42dd876a 0x29dc3488dcc876b 0x274a2cfc4b3020e) (w 0x32c4a746999a12 0x197c457808305ba 0x52449980d707f2 0x32e1f385c68107))) (q (q (w 0x17b40dc42dd86e2 0x28cc4a7406b80d6 0x23222e3c0831302 0xd4c77345ed8326) (w 0x253c0418981009e 0x3b8c593876a8107 0x289c50c8bd90ac2 0x1db43b984b90976)) (q (w 0x16e42258a370486 0x28ac45787ab01f6 0x26cc44083b9138e 0x38544ef85c711a6) (w 0x24cc1b080d701be 0x20c4b489e3003a 0x13745288a368773 0x271c2af8107085e)))) (q (q (q (w 0x37c1dc89d31536 0x20c4b485c711a6 0x38544ef801d1266 0x1a4c3b5408393c6) (w 0x1daa1dcc42f09b6 0x171e3e1868d1432 0xbf414b816f15b5 0x197e037873e82df)) (q (w 0x1c6e1aa834d0155 0xe1239fcc670819 0x28c44a7438597fe 0x234c02780251302) (w 0x24cc1b086b70ee2 0x1d0e06f89c70292 0x234c4c08b3b082d 0x13c4c08b3b1b36))) (q (q (w 0x41f47c1441791a6 0x35bc6af477f942e 0x101c38885990162 0x1bd43c681c11a6e) (w 0x1dcc50487790f92 0x1d2c3ef877f0eda 0x1adc3d887b70f5e 0x18bc81640b186c2)) (q (w 0x2c463e8635107e 0x22045cd89d30966 0x23d406b89b3132e 0x1d0c45784170106) (w 0x24cc1b086b70ee2 0x2c606f89c70292 0x2e6c29b8d6f13a5 0x2464685c30766))))))))) (q (q (q (q (q (q (q (q (w 0x297469b8a170482 0x3e43bc87c90f26 0x209441f884b0212 0x152c82984b50f02) (w 0xb8c4cb888108d2 0x23d46dd80d7009e 0x1d0c45784170106 0x24cc1b086b70ee2)) (q (w 0x2606f89c70292 0x70469b8e1717c1 0x20fc42587790f26 0x19147e9855d14fa) (w 0x220420b80090162 0x20c47a89c70ee2 0x1adc0a4893306c2 0x39b43a188af01be))) (q (q (w 0x1d0c45789e3082e 0x1adc4e380830ee2 0x524499836101be 0xbb441d400993ce) (w 0x28a44fa8f908163 0x2afc4f3414983f6 0xbb600481c192d2 0xab42cf8f830e75)) (q (w 0x101c83e81c30562 0x1e4c52e87591936 0x39b447a89971102 0x37c00e89330106) (w 0xe7c14386b913a6 0xbb44c08025115e 0x25a41b883e7138e 0x105e4f389e30012)))) (q (q (q (w 0x3ce25981c301e5 0x1d4c83e8f830559 0x326c3c5878d140a 0x20c73688f51102) (w 0xdc41f3839f050e 0x1ec44f3800912d2 0x212c8298fd318fa 0x278c00e8933082e)) (q (w 0x271c176898101be 0x40aa234c9971366 0x14de6028f830212 0x101c3c58a0520fa) (w 0x1ba43f0846901e6 0x414c7e98c7d0f62 0x4d420b87d31096 0x253c35c8b1d13a6))) (q (q (w 0x23d44d989971102 0x39b44f3800912d2 0x271c01288af0106 0x278c00e893301ae) (w 0x26176898101be 0x7a200eca2d12f1 0x34dc0ee82bb1096 0x52c00ec01d0f16)) (q (w 0x26cc4cb888111a6 0x229c4b4808311ea 0x178400440f381be 0xd8435b8e5883bb) (w 0x14140688c8c83d3 0x14cc298844b1122 0x18a43d989d30a6a 0x18c432289e31d36))))) (q (q (q (q (w 0xac11e82410a86 0x31f436186c101da 0x28145168a37142e 0x1e243c587790f92) (w 0x24266804f05c6 0x36ec4ef80d70346 0x7a41e486b706c2 0x253c07981dd1266)) (q (w 0x26cc06f808311ea 0x229c4b48881132e 0xaee292818081a3 0x1c5421f809d00e6) (w 0x16dc3ae85ef0bd6 0x22bc448871705aa 0x2b46ba85350a66 0x18c432287390f66))) (q (q (w 0x3b4015823d0482 0x285c63e86c30d82 0x28143bd8a2d146e 0x68c266804f05c6) (w 0xd846dd89df01ae 0xf2c1e480090d6e 0x3cc0ee893303d2 0x265c4d988f5129e)) (q (w 0x34420381db1102 0x229c4b480831cda 0x331c282407381be 0x1ce44e9844b1aea) (w 0x8f41208e9b0c52 0x28dc50b80ed0056 0x20c47a89971102 0x27600480d7099a)))) (q (q (q (w 0x2e415885f50d01 0x1d743af87150136 0x1cb4448822705aa 0x14c404e876d0ef2) (w 0x19143d985350a66 0x1b0c36085430c62 0x133402782e318fa 0x277c06b81a30012)) (q (w 0xf2435b83611b76 0x265c4d981e90796 0x39b406884071102 0x278c40c87510f96) (w 0x3cc0ee893300e6 0x23d44a788a712d2 0x1cb204dc0df0106 0x35434086210bea))) (q (q (w 0x22bc08582b10a4a 0x90439c8d750172 0x297451b8a170056 0x278c04d883f1096) (w 0x101c03987511032 0x7a41e483cb01a2 0x35c1b08dbb13be 0x3cc0d181dd1266)) (q (w 0x253c45389690d6e 0x26cc4cb88811cda 0x133404188f501be 0x28c44f340738012) (w 0x1cc4c0804f129e 0x28ac4f1404f91a6 0x2402780fb115e 0x1124304404f946e)))))) (q (q (q (q (q (w 0xabc33b828708b2 0x10a44578065195a 0x185c11e85e914f2 0x18c400481990c52) (w 0x274a04dc08311ea 0x32b433b8e831536 0x23d4032809b0012 0x1a64004409d8106)) (q (w 0x19dc25583f08173 0x112c6ec8e830a02 0x27412782410172 0x26cc4cb888100ca) (w 0x23d406f864501ae 0x26e04d80a30106 0x278c04d8a2b115d 0x1bd44228c7d0d82))) (q (q (w 0x1dcc50487c90f52 0x277c027876d0eea 0x23d435b83611b76 0x70406f80090106) (w 0xef2004c0731302 0xbec01a82d9106a 0x1bcc3ff81fb1452 0x13e5628b7e806b)) (q (w 0x27ea004c0090295 0x92484b40738e56 0x12842ab85a88107 0xfd403a8a548137) (w 0x2761af86a080eb 0x23fc05cc72b13dd 0x23f2068c6130c2e 0x3564f689710ba6)))) (q (q (q (w 0x37e24a84990bfd 0x37a079c5cf1381 0x1f2451384fd0d26 0x124c032845d0f42) (w 0x39a206fc497092a 0x125424985b9085e 0x16e4402414b8932 0x188c4da81c18c7e)) (q (w 0x77624c84950926 0x242a984b31141 0x52c4da41e99362 0x147c29381e88297) (w 0x7a624b84950926 0xe7a113c4b312bd 0x4423942af8c1e 0xac62b7801b0032))) (q (q (w 0x22107c20f0011 0x146c00442ed8a42 0x11262938008882f 0x2222cc5230011) (w 0x83400444698afe 0x8261048008841b 0x22239c5790011 0x15f400444fd8af6)) (q (w 0x146e2ba80088a0b 0x22257c4af0011 0x1454004451d8a3a 0x85610a80088a2b) (w 0x22290c5ab0011 0x15ac00445238ad2 0x14ce2b680088a4f 0x22101c2030011))))) (q (q (q (q (w 0x85c00441fd83fa 0x84e1098008842f 0x222aec5b50011 0x16bc00445698b5a) (w 0x15b62d880088ad7 0x1632004c5b30011 0x16742c445758b3a 0x15ee2ce858a8af3)) (q (w 0x86a2bec59d0b1d 0x167410c421b8b3a 0x14a62ce85288433 0x5622bfc5770bf9) (w 0x190c0b141598142 0x16263518fda82c7 0x90a0eec1dd0c25 0x12c3a4424381ae))) (q (q (w 0x163635b8dba8b17 0x2fd22c7c63f1291 0x1a4c67a4599865a 0x10bc24a84931576) (w 0x167e02a8d688b3b 0x18c415889ad0b3a 0x3e8c36685430d96 0x118404c8097012a)) (q (w 0xac64dc846708ca 0x125c24a8493044d 0x3ce07982b0844f 0x1aaa158c4490d55) (w 0xca43054497882e 0x15ac06485688b3b 0x16ae17686aa8ad3 0x26f424c8493200d)))) (q (q (q (w 0x132a2d6c68501e6 0x25c04a86a31536 0x119c23284610132 0x16b46b480551372) (w 0x118404c8097012a 0x16b64dc846708ca 0x26e22d7ca9b1371 0x206c00945b19456)) (q (w 0x117430b87a5136a 0x774476806501be 0x26f424c84950926 0x26c42d689b901e6) (w 0x1aa42d888a90b5e 0x7a435540139372 0x3cc4de80df1152 0x52a06fc013135a))) (q (q (w 0x4c4d687ab1c2a 0x1a1c31f8cf48297 0x12542498227085e 0x3cc4de8013135a) (w 0x154c53a8d6a83bb 0x3cc4de8013135a 0x7742cf41e98d0a 0x1aac20b89b10d46)) (q (w 0x26404b809503d2 0x7a6233846508c2 0x2540ee84970995 0x11942308099012e) (w 0x105c26541dd88ce 0x25c04a86ab01be 0x119c23284610132 0x2540ee859f03d2))))))) (q (q (q (q (q (q (w 0x11942308099012e 0x7a40a588ed08ce 0x2e6c03288a8812b 0x1f243d283f308ba) (w 0x154c6b587e70fd6 0x124c0a588ed012a 0x26b407989bd092a 0x4e4dc81e90026)) (q (w 0x25633483310d01 0x25e44d8025120d 0x333c04cc025113d 0x46c012882704c6) (w 0x46c04b81250226 0x98c667894081bf 0x37c08981251022 0xeea06fc11b012e))) (q (q (w 0x1c2c6cf40f3810e 0x32b2089c33d0492 0x8ac15141258ea2 0x7767e789cc8297) (w 0x2d220f4c0130f05 0x4c37542278026 0xfce00987b08663 0x1c32230c0130e11)) (q (w 0x4c38844658026 0x124e00987b688cf 0x341a24ac0130f59 0x4c21a44998026) (w 0x132e00987b2886b 0x4da2cfc0131521 0x4c35d41378026 0x16be009872e8b5b)))) (q (q (q (w 0x37622cbc0130b2d 0x4c38345b18026 0x16d60098d8e8b67 0x33122e1c0131a59) (w 0x4c18145e18026 0x17ae0098f448607 0xd2a2fac0131eed 0x4c681434b8026)) (q (w 0x16f600985bc8bfb 0x4052314c0131d61 0x4c506462f8026 0xfc600983f08cef) (w 0xa0211fc013047d 0x4c69142818026 0x92e009824a8d0b 0x2222343c0130e81))) (q (q (w 0x4c48c46998026 0x107e009841e8d77 0x24aa00ec0130039 0x1b9419840138026) (w 0x140c02e84bb0b2a 0x1ea43e88e830a02 0x10a374c44b094e 0xac44e646eb80d2)) (q (w 0x1c263cc83f28e0f 0x1a82385ce910031 0xf1c7f1470d86d2 0xe3c0b68a69067e) (w 0x23741588a2b13a2 0xda4666891f1f82 0x9c432587e28e23 0x1aac3888a8904ce))))) (q (q (q (q (w 0x3ec089464b8eee 0x14ae04f852a8227 0xeba035c19700d5 0x2bc1e584990316) (w 0x11e401382cd0b7a 0x303417382eb1d52 0x1de437a87671432 0x174c1b0876d0ee6)) (q (w 0x1aba057c25116ce 0x1adc51e418b8892 0x1c4639286d68ba7 0x1c5610182170155) (w 0xd1464d863f1c3d 0x20604089d08e2f 0x23c2397c60b0da5 0x1c1c455828b14ce))) (q (q (w 0x8966e188cf044a 0x1fbc42587931296 0x259435b86c11092 0x25f2383c9d10102) (w 0x274438387399aae 0x34ac55888088e0f 0x1d06667894a8e77 0x1d0e36983ed0c15)) (q (w 0x273239dcafd0e75 0x27cc63d47498d52 0xbda3a5ca1f07be 0x283c170828b06ba) (w 0x1b4c3a5832912fa 0xe4c01b89d10dae 0x2bf40408275199e 0x1a8428785c48ebb)))) (q (q (q (w 0xdbc1c589d10da6 0x195457e875d1012 0x196441786cd0a76 0x273c39d87491156) (w 0x1fbc11247078e0e 0x1b0442588490f26 0x2044b289cf0d6e 0x8964a587070d96)) (q (w 0x10320bace6f02e9 0x1c1e1ee8c8913ea 0x2744112897d1296 0x27d432e840c844b) (w 0x1d0232ec203042e 0x1b2c4e785dd04ee 0x3802112c2250c62 0x27c436b473b8796))) (q (q (w 0x61c0c486768e83 0x319c10b800a830f 0x2624f80088313 0x273a3a4c31503d1) (w 0x206451686f71c96 0x244435584491fea 0x2044b289cd044a 0x115474b475d9392)) (q (w 0x37ac1574455867e 0x1b544a583690d52 0x1d74455828b078e 0x16ca157c9cd13a2) (w 0x2eec0f781e503be 0x17641668433055e 0x2b1417382eb08f2 0x21e470887510ec6)))))) (q (q (q (q (q (w 0x2044b2833f0c86 0x27241128911049a 0x22ac4e8828b11e2 0x2064e887390eba) (w 0x20ba157c3691165 0x29a22ecc52709fa 0x99c6a0816d0e86 0x385454488311012)) (q (w 0x20435486170d56 0x4140f28c968e73 0x2e1c64888ab119e 0x9ec15988090eae) (w 0x194667823d04ce 0x185c4e887391156 0x244470a88f1067a 0x273404086a9044a))) (q (q (w 0x350c56089ba844b 0x1ce61ee8dee84f7 0xa8c6a0884d19a1 0xf740a687390296) (w 0x1aa470a861713a2 0x356a0a5c08104f6 0x99c4e88d4102da 0x52c54488311012)) (q (w 0x1aac30b822512fa 0x2041b48e150d52 0x29bc43e4081939a 0x252a0a5c4a70f4e) (w 0x83405540818102 0x187c0a1899e844b 0xa8e20b850a84f7 0x142e08c810d0fc5)))) (q (q (q (w 0xe1a39cd07d216d 0x1ac2016c02f005a 0x4d41fd475d8892 0x1f0461a8e83188e) (w 0x20fc42287c90f4a 0x2a1c4fd43fb8896 0x3c0c43187e28ebf 0x3c623bbca6d1586)) (q (w 0x143c350477b8c8e 0x350c07180dd13c2 0x1ddc5e08ccf1856 0x28cc4ac83691f6a) (w 0x274206ec9591316 0x22e406e80250eee 0x251c5f740dd9f6a 0x40c128863f0b1e))) (q (q (w 0x292c3f140e38aa6 0x143e1fa82ff0116 0xfd40c980490fc5 0x2c417d84108093) (w 0x65c0248f688163 0x2c67d480b08093 0x27ba208ce2f0a09 0x3e3c299868901c6)) (q (w 0x142c45c84111ed2 0x23fc0da81bd127a 0x143c1e0835305de 0xfd40588d8b0776) (w 0x300c4e8901713f6 0x22e2058c04909c6 0xfd40de850b0c4e 0x300c4e8901713f6))))) (q (q (q (q (w 0x2c42468f690a66 0x113407981b485df 0x12347b4853b05de 0x12602484e30162) (w 0x27ec01a80e313a1 0x196449e89ef11fe 0x3da413a827904d6 0x65c1e981490fc6)) (q (w 0x28a40d688b90326 0x81c271820f05f6 0x12437983f51ef2 0x121406680aa806b) (w 0x407401882ff05b2 0x64c0c887e3007a 0xc61fa808f0376 0x21c045885d10e9))) (q (q (w 0xc47b481970fb6 0x1243798035121a 0xd5c04282fe8063 0x6f480f87e2806b) (w 0x4012024cac11922 0xd1470640b186de 0x12cc2258aba81c7 0x52619b8dd481e7)) (q (w 0xbf2177c4950df9 0xd6c46042fb90b2 0x218a1ddc92106b7 0xf4e53687f504ea) (w 0x6241018a430819 0x2bf41e941898016 0x18c1a18c0c87a7 0x104609587be8687)))) (q (q (q (w 0x23c21a8c35105f9 0x113647288bb2126 0xfa41f582051895 0x12160868a4b0e4a) (w 0x27c439283290471 0x15a42b586d30dae 0x28b439c824a8473 0x125626184248497)) (q (w 0x138e1098a710155 0x197a287c3750d41 0x27e22b4c2c102de 0x27322c7c7b90c26) (w 0x9542c7462788b2 0x21940a281470156 0x197e3368c670d3a 0xf74339468996d6))) (q (q (w 0x28414d88610d12 0x30b2339c69d0cbe 0x51c0bc803d1da2 0x197c108869f0ce6) (w 0x2364083841a8cbf 0x27ac4ec89cd1236 0xf742c746739272 0x19b22c7c65f13ae)) (q (w 0x163c03782bf10fe 0xa6c0fb856903ee 0x15a601f8a2283ef 0x27322c7c55f0bbd) (w 0x156c36345df984e 0x272446789cf0c7e 0x104c7598a428cbf 0x2c1a8816e8827)))))))) (q (q (q (q (q (q (w 0x44409087f682df 0x277443386ce8d13 0x1aa2367c0ed03ee 0x4ca379cb55057a) (w 0x4ce1d18ddb06ea 0x4cc14386cf13a1 0xbf43798ad30a16 0x5e40b7803d15b6)) (q (w 0xe92099cadb05fa 0x5bc15a806f18ce 0xad42928132856b 0x359c6ad89f88267) (w 0xad40bc803d0266 0x5fc0b78adb05fa 0x4ce56d82fd056a 0x1aac40f82610149))) (q (q (w 0xf4099814303ee 0x104c1cd82c702de 0x60409981451486 0x11b42be870484c3) (w 0x3a1c4e6439b88e2 0x1ab46b3865a8827 0xcc03782bf18ce 0x104c4f5450b82de)) (q (w 0x359c52b827309da 0x7dc4ec865b171e 0x25b40a1816f047a 0x844633813302d6) (w 0x5ae355850b04c2 0x5145218b5513b9 0x8460b581710266 0x112c61a8f3b1c4d)))) (q (q (q (w 0x8f410889ef13a2 0x41ec292813502de 0x5c40fb8a4316aa 0x846099814502d6) (w 0x2d5410882732041 0x514521814302de 0x5c6099816b02e2 0x190c78582870e65)) (q (w 0x7dc135891b014a 0x27640a28a43047a 0x50c0b7875513d6 0x2c42108c1710266) (w 0x1d54108881f014a 0x290c0b5817302e2 0x7dc0998143028a 0xf47af413382de))) (q (q (w 0xbf40bf81790a3e 0x51c56d82b515a6 0x5bc0fb80a30266 0x5ae3de8d768267) (w 0x5be10a84590301 0x2b920b8ca5313a1 0xf6c75f417386c2 0x244c083817283ef)) (q (w 0x24c44b388d113aa 0x27bc765893c8423 0xad60368f0684c3 0x97e149825f0589) (w 0x1c4a1edcc890155 0xd34764441386e6 0x13b608f826e869b 0x294285cbc518ed))))) (q (q (q (q (w 0x1bc20987f68d5b 0x1a247f6441380da 0x38544ec46cf8fee 0x1bf667888148de7) (w 0x277239cc6a913b1 0x2e9c15846fd8dfa 0xc7c3448f1c8eef 0x24c23bfc7f7138a)) (q (w 0x23443bf87771ffa 0x1fdc1e282b70dfa 0x27644ea813312fe 0x27143bb88d08eff) (w 0x47c3448cf11262 0x1dfc13580850086 0x2754099897f07de 0x1a26037809f13b2))) (q (q (w 0xac466c8a2b1389 0x244c3218ef512fe 0xc7c62c477793aa 0x19d45d68931138a) (w 0x206c7fa82b08ceb 0x244c32186750ffa 0x2754099897f0d12 0x1ce44ec86130de6)) (q (w 0x3fd45638ba28ceb 0x271418f86ce8d13 0x168c0a288d1174e 0x244c135834d0156) (w 0x24c420987f70d12 0xda41ba83730562 0x276430986750e26 0x27544ee813312fe)))) (q (q (q (w 0x1fda2d1c7390de6 0x1c4c0ec8c7907de 0x7664ee83c50826 0x198c2a78d191969) (w 0xdc4430893112ce 0x19d614d869d06d2 0x21843318bc71969 0x28ac22046cf878e)) (q (w 0x1dfe37985a313b2 0x16e431f86b717a9 0xbe415c87388f07 0xec3bf84891712) (w 0x277414d82dd0b46 0x27c475f403b9226 0xec1608c790e36 0x27742098a570842))) (q (q (w 0x1b8a01dc9130b46 0x1112044c4890112 0x2b8449842b9801a 0xae4044823d04d2) (w 0x259c14d83550b72 0xdd41da83c50e26 0x27544ee89130076 0xee2d184290de6)) (q (w 0x2a8a044c2b70e71 0x3ff410842698222 0x67c0448269138a 0x1bf457b82b908de) (w 0x27741ba8143076a 0xec17185a30de6 0x11240c040898536 0x24c446886890a22)))))) (q (q (q (q (q (w 0x25fc0528d410eee 0x4cc39c82e313aa 0xa6c14b803b0de6 0xfc52b89dd0826) (w 0x2262d180890842 0xac2108c25715c1 0x2946a089310d12 0x1bcc4ea813312fe)) (q (w 0x108401f82c50076 0xf1420985a314ae 0x24c201fc9dd0112 0x1b3c2db89e90422) (w 0x19d45d0839f12ce 0x295c160832d007e 0xec04483c50826 0x27544ee813312fe))) (q (q (w 0xee2d184290de6 0x25fc2e4833f0d9d 0x2e3c37989d50266 0xdcc14981d91226) (w 0x28ac223403f8076 0x24c4052825e8113 0x2240ec89130936 0x104c1b98ba112ce)) (q (w 0xec0078293002e 0x275401f89dd0b46 0x2fe466a403b8de6 0x147c4c3403f917e) (w 0x4cc35589868113 0x22601d81330112 0xe945c980a31ea9 0x76601d814710ca)))) (q (q (q (w 0x1f64109839515a9 0x14740ec81471dae 0x84c0bf42118076 0x28c634425f80de) (w 0xa94134cb770536 0x84601d851d0422 0x51c1ca87d90549 0xec13481d90076)) (q (w 0x3d94345893884d3 0x282c14b8f731a8e 0x1a7c25884c716ee 0x844044814715a6) (w 0xa9601d82690a3e 0xa961528c2d0075 0x27c44e18c791235 0x27344fc893913d6))) (q (q (w 0x7b42aa8fe68573 0x376c15c842285bb 0x28c14d861f176a 0x9a428f8519054a) (w 0x2b4c04481d90422 0x24ba01dc03b028e 0x240449c852505ba 0x24f44f88c79007e)) (q (w 0xfe3ec800f078e 0xfc1e28ad3101d 0xeac34883b0807f 0xa6c14b872e8113) (w 0x2a5a01fc03f127a 0x385422041479b1a 0x10a40a3893b15ea 0x24d20a3c939125e))))) (q (q (q (w 0x9cc02141d981e6 0x149449c4269887e 0xa96036812102fa 0x566037815902f1) (w 0xa9415ccae9101d 0xae2152c03f15b2 0xae656c817900da 0xfc2fb8c891279)) (q (w 0x31145ed893485bb 0x1a741ba856910ce 0xa1c07689390742 0xec01f8865074a) (w 0xe56152892f0346 0x10c253827303b1 0x248c1ba880f028e 0x56405f8b1d0742))) (w 0xb7403783950572 0xa9449784b30aaa 0xfc43286a315b2 0x1478076))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,118757994004561),(5,106115154387104),(8,14631403653),(9,119697676230352541602906178),(10,729663412841750553),(12,14631403667),(13,14631403683),(14,309504959495711181206230114310),(18,5704785945),(20,6085386449600359341903236829511696),(22,169329421623301),(24,1144020420774961309),(26,8707732492637753712773),(29,100616656592982),(31,3874393374759745071442977635180596),(34,25994340245071138465660932),(36,139653346140317),(38,1148556447806980121),(39,1878068671827189796),(40,37178453904783913989587012),(41,68726255525973),(42,16711983206),(44,59243748495756043683463301),(45,15385147566807594008612),(48,1477234008789295121),(51,9740061028098951421956),(53,8117553783566880710804),(56,1031441425207042221),(57,1144052850595635241),(58,8117540287062253871261),(64,14228562004),(65,2398315445104255696904),(68,1414164371814563866),(70,66498483964537087903080581),(72,66498447125092136012382340),(74,1657381293090267181),(75,864785696656367660),(76,100065759371329),(77,1585335794821341216),(78,15168323635),(81,1630311),(82,136355080077415),(83,529893651848868175432467521639),(84,102816283893919),(85,11678236816),(87,17946626629894065510107665866214940700),(88,124259243827347),(89,68726255165485),(90,1121501872479477824),(91,1585320401456996369),(92,1144039658066714665),(93,4612140932571649671200),(94,9335174014714384851113),(101,1148520721599053927),(104,9372067513853161553973),(105,140192094945305),(106,93096586296262576963551285),(107,974901),(109,130869245464505973024653331),(110,17047134377),(111,7084364962158684577836),(112,959372284820365376),(113,202864257736736),(114,7121267469051036377190),(115,139102516477992),(116,117661972979867),(117,65289853427952121523052701),(121,3800484193329906098256),(122,119997251088368065889673222),(128,1540295949585768470),(130,5172539390822867684757583414083687),(133,1703885825068828578298268649308164),(137,238715522013962265),(146,1873523836016951321),(150,139102516674624),(153,106115154387097),(155,1204362756497131427831292435307499367887478790),(158,1252017190694215698),(159,1121522214451314790),(160,64382199801014222205427859),(163,3712126666965159682479223206215709),(164,3800470679781774991407),(165,563003282755493917),(166,104465887043750),(167,9408663734191960432790),(168,963857191877664914),(169,963870386017198229),(170,117659959255191),(177,1603336998385786925),(181,15200554013734985965597),(183,7859182254250924245088),(184,116561186054228),(185,3800484175185682210836),(186,9408960980014106779817),(195,2150123604822501335320604474130436),(196,106115154387040),(197,136904768168032),(199,959382731590189211),(204,15369789542),(205,1121522215726424217),(206,981887535050760355),(212,1121520566324838549),(222,1144013822027341973),(224,37783285790011147801985094),(227,66497819985342022083092628),(228,9298154421375527026716),(231,106115422937257),(232,869299193566781591),(235,1531274456545533971),(238,1117009266021408789),(244,2324550987356571828230),(245,1585320401322614801),(248,10330613552982870114321),(251,869295344537821337),(254,88521357631584),(255,106115422855321),(256,1031440325292630162),(257,106113677910112),(260,88521223381088),(262,88521223315552),(263,106113677893728),(264,824251650809790550),(265,88520954880096),(266,106113677860960),(267,106113677795424),(268,5940563246247708852321),(269,7084274890716094791777),(274,783714856452989024),(275,31133492715769044853112836),(276,124825391170226766032961571),(281,855786745819889767),(282,70126147164367078200500387),(283,163285866332268),(284,1148538865755619424),(287,2150158270166174178968100162125830),(289,4612127416274806808596),(290,983017480915911197966488092676),(293,1032535084664186336395477229574),(297,1116993316391813148),(298,9408857408767146664038),(302,139652205051969),(303,7969754632302258954336),(304,13135225820142959427687),(308,69218862247102630803341445),(311,824258248953725061),(317,8449433037409784758374),(318,8707894651365021622436),(320,262470491963644311155090112518),(322,106115422937242),(325,140199074471961),(327,1324083581899038754),(328,74959784150756118626443400),(330,17114800357),(332,8412580083309285474341),(333,100616656707686),(334,100616522457190),(335,100617059360870),(336,70126036357782601903390822),(337,1121514518809722976),(339,4612172460518827106333),(343,1148518522441425049),(344,16711360608),(346,8560081978854747611269),(348,3854110965156093432545880600379444),(349,9187437903399185711240),(353,9187302804207531491430),(361,139104060350560),(363,6085460710890110692861538700902412),(367,559605119375428575655932231843),(374,136903762026592),(375,1193512181409873986),(376,34564086254850300066267488124841107589),(377,71636086715060426458071173),(381,1148524018657337446),(382,106114550341785),(384,2068993960362527685788170719436804),(385,28683330110116605952551014175987435084999932559364),(387,4612122918173140164633),(389,12483272827),(391,824254399589310608),(395,97318256025762),(396,124825944770730452815495190),(399,977398777151930452),(402,140200283398310),(405,1878069770868596777),(407,89467594975861187232997401),(408,1783450743219552262),(413,10920675176161690656776),(417,10920927390936103985169),(421,158471136067117589551607054342),(422,6752296556031584272520),(424,869292046204280985),(429,106115087376412),(450,37782916814591226429079572),(452,1603336998385721385),(461,623987069653133492836201693281),(462,1333121018059104294),(467,983017482207241834319828893702),(470,8560181067393338253414),(474,1148520721598849171),(476,107606942294677603977175060),(477,106115086319644),(482,100616455266451),(487,1585320400852877341),(489,959366238043340828),(490,1441240395807178800),(493,140200014889104),(503,6752287546632903573640),(504,402911438009569929644002749787042639577092),(505,1783483732595408962),(506,102815948365981),(507,1144019321196298385),(509,7727994246049624248994176839622736),(510,1148471235655893017),(512,115461003173990),(516,563017030140534825),(520,9335083942723381010565),(523,136903762042976),(525,3726634162789175033876),(526,1955557556338580201492),(527,56494238589368225162860045810008236038),(530,116009349562500),(531,124805442584708),(538,118790096313830843708096548),(539,13134644785965663854597),(540,11953940565911115702276),(541,130307430506668),(542,9187541524126652276905),(544,125358554316997),(545,3579060210200840937501),(546,125358017388676),(548,136903761535072),(550,6678478005603636936732),(551,1753287),(552,125359560605799),(554,3726679187790332502041),(556,119311307055200),(560,1765436344710070278),(562,1805968741356404742),(563,1841997538375368710),(564,139103053258848),(565,136903627808937),(566,112710814679172),(568,120407396073604),(569,121510330343520),(571,1531270608053706772),(572,107605466447052119063502884),(575,128452353245149422426816524),(578,9408681745840482754707),(581,15302434957),(585,1837526928123854914),(586,117112149655684),(587,16711868512),(588,3345258796717459895782673628447339088464445444),(589,463926290916220973),(590,1121517267924459716),(593,11068393247788337758237),(596,436887648439812113),(598,175928370536465),(599,114912723607648),(606,14647120165776485146642),(610,1116981778567078037),(612,12885426234),(613,262472305979671137239836409884),(616,1441205211434975261),(617,74959378268336154930716808),(625,95668317397088),(627,75264081839163763192045730),(630,824258248953766021),(634,125358956970084),(636,118211594076263),(637,1535780804951801885),(638,139103053652064),(642,121509793472608),(645,567032759611154368104209088675),(647,124258908299411),(648,95668317429913),(650,119311441764448),(653,121510330736736),(654,119311441272928),(656,121510598811744),(657,121510733455456),(659,139103053766752),(660,1117012018962530401),(661,7969817690944050552985),(662,968380035307593881),(665,121510732996704),(667,983017481616946023962196983814),(668,124834135071054884078067732),(671,103367511432038389123637279),(676,12986944727088997072925),(679,1387164214527172653),(686,990910679237263456),(688,1612353544966168646),(690,3579082728200118468628),(691,1139532216055037976),(693,120960775880800),(694,120960239009888),(698,1135028616360591457),(699,139103053717600),(700,9298154428528259072097),(701,8154442781860312612961),(702,9298154428527721807969),(703,1139532208202743836),(707,13577938670708035428397),(708,1540287703718486098),(709,19948973304261590514810884),(710,4612140914428902522921),(711,1878069769794723860),(712,202317388062768),(715,31240913386208943653937644807277480940447350177796),(716,12952412193),(717,1576312102422495262),(718,16040583271),(719,262470491963644309505084358662),(725,16711852128),(726,215421515808933400127878594564),(727,56494339996465087726845322879498846214),(728,32039744327097051387052036),(729,188180789725234124029280960516),(730,51176616607988650182734148460234194948),(734,2804112281281264459785),(737,7707625161601091249870353375412230),(738,131407277744230),(739,1535796200665292868),(740,15235047526),(741,1071984269831225446),(743,2089063),(745,4612172457768638652436),(747,13134568224770857787428),(748,1139532215987470420),(750,1026937271662518356),(751,1116981778298609748),(752,15053020599040051159106),(753,564549624796871611235564757017),(756,1062977070777794662),(757,119697676230361337964535874),(758,7859155236502054797459),(760,58034195288656483206037529),(761,16040468583),(762,980545228758551464768329465862),(763,7010586999660775391376),(764,1445711012233224237),(765,16711630906),(766,15089873537195483340806),(768,6161676446911785771028),(771,4612100396327719452740),(772,1044959371652808806),(773,16040444007),(774,131407277514854),(775,131407277252710),(776,131404995551334),(777,136904835407974),(778,12544348967910376710169),(779,136904835899494),(780,9371990933421532954726),(781,136904768659655),(782,140203772993638),(784,136904567357542),(786,115460667629670),(787,1117012014867939412),(788,29015916919841163728584713),(791,14462540113055049785350),(796,131403519107230),(797,99517413482644),(798,30528992898967735122558996),(805,76775977055502592080289857),(808,169328347652115),(813,7010587004609315938448),(814,1148524019462709344),(815,114857251049340194953896020),(816,138554371711148),(819,1135012122008674428),(821,1648378493627318318),(822,7121267469050499432550),(823,1333094629780037670),(824,202327253065776),(825,614087176153427975849205006372),(827,262470491963644302907209203716),(834,1783485382601162818),(835,59153181376103030124421992500829405188),(836,3800484196077208510509),(844,435577547887050109217807182445045920972806),(850,8707894651364685750405),(854,41210794131337541243283224338550251623),(856,136904567357609),(860,1148536115030319257),(861,63140865363456567636623088149843804166),(876,13208400238161615511593),(878,2028404381750012634529708617285636),(879,49183383155929166574764193563919220742),(880,14499438098204019703812),(882,14647012050793696116740),(883,14794586003383372529668),(884,4783670475477783401698028166898820249924272134),(885,59243416382305122873606277),(886,15089733908562725355524),(887,47283362398233),(888,13134644787066249257001),(890,3481897),(891,208915598368813),(892,3547417),(893,15237708729900702588978),(896,3219725),(898,990911779286196428),(899,140200686051501),(900,1463728159052103746),(901,1139536614437134483),(902,124258908299445),(903,128451984121095870547787811),(904,17114292368),(905,9408663734191557648528),(906,106114550341728),(907,4612181469916098445353),(908,1139547061073256666),(909,97318390276254),(913,154487894016032),(914,140200551866512),(915,100066363891861),(916,3449113),(917,68726255165481),(918,15237560108916392214578),(919,17114185831),(920,3350811),(921,3984960646214058295332),(922,102816619552941),(923,3547421),(925,1441205211435065375),(926,119860458881048),(927,106115154444432),(928,17114259600),(929,140200551833703),(930,1148535565274505368),(931,3252517),(932,4095460943027895402502),(933,631407757753834346862735540364),(934,3350823),(937,3449129),(938,1117018613012013202),(940,3547433),(941,3219755),(942,1121522212639285344),(943,139652272201852),(944,3350827),(945,3416365),(947,3481901),(948,3547437),(949,1603350193599430724),(951,2398315446753187594260),(952,4612235504314728464413),(956,3383611),(957,563003282755395609),(958,106115422879897),(960,563000534916046868),(961,563006585048694843),(962,3350847),(963,756693807639068712),(969,3547457),(970,3187055),(972,3252549),(974,176488729813040),(975,8412688192243149996169),(978,3449161),(979,1711436584387452957),(980,3514697),(981,16711491686),(986,4612235516962333802532),(989,8449590678241492107427),(991,9335083942723380740229),(992,3449173),(994,15385147560757058314260),(996,3383639),(998,188572754493472),(1000,3514711),(1002,3481959),(1003,3481969),(1009,139648849559684),(1014,13135468948546837192740),(1015,3514721),(1016,1026909785281298532),(1018,729668911339962396),(1021,1878069771338817572),(1022,3449189),(1023,8117526754271327133829),(1026,35667370448773167937355846),(1028,954852191243370580),(1032,864780198695960640),(1033,563005485268312089),(1034,77075773269958246540673171),(1038,100066430959748),(1039,136350314676356),(1042,37783433399989785114329138),(1043,729666712316706840),(1044,1134996176338190460),(1045,77075773301490041740353689),(1046,8117526748223207784580),(1049,16980574236),(1050,990909029164671124),(1051,5050884547282214839427490118860952),(1052,869297544702009501),(1054,62870636635070970534658181),(1056,1523770),(1057,140200283398314),(1064,17114341479),(1066,14647012061241271173124),(1067,136904499855463),(1069,1950114167948484653),(1070,120409074065540),(1072,1071980970490773606),(1073,117110136406149),(1075,3800484190580992426004),(1076,2150175607069896720337866078683142),(1078,963856090151051292),(1079,7121285486199130292377),(1080,6899906537418279641241),(1081,140200686084277),(1082,869297544366342288),(1083,62870636617056572025176197),(1085,1333090231464960005),(1086,1657393387718156329),(1089,136353804116071),(1091,963875881360351296),(1094,963870936511217766),(1096,11585104749883287748634),(1098,100616253915238),(1104,292183169190877664491053121606),(1121,14056950456756967358486),(1125,3578961110666462830612),(1126,119860458913820),(1131,436884900734509076),(1140,1441205211434917913),(1141,563000536325267497),(1143,119860459012136),(1148,68725584338964),(1154,1914170035875094569),(1156,3984960646214058680342),(1157,10920927381589718278152),(1159,1441205211434917917),(1162,9408663734191557648521),(1172,1585320401322909725),(1174,119860459110452),(1179,802278236434763903477767118898),(1183,486442090432405529),(1185,436899745752285216),(1186,228704928890912),(1193,1445795674628562985),(1198,12138489076939800231958),(1200,1441205211434917905),(1201,563017030409297956),(1207,11953940565911115702281),(1213,119860459208768),(1218,1950287893604245549),(1222,1657384043010334765),(1224,3023145),(1225,1328622920084013102),(1226,3984933595476148912153),(1228,869297543762411673),(1230,3726634162789711978516),(1233,16644784332),(1235,12752158772),(1237,1477234008789426201),(1239,1441205211435089945),(1243,1031433178601300070),(1247,138553096503420),(1249,3726679198786791055405),(1253,136903694557286),(1259,855784546461098086),(1266,8560320693827207323829),(1272,140200551833744),(1273,12819243169),(1274,106114751766686),(1278,175926223028269),(1279,8449581680390569140357),(1280,563009333559164957),(1281,106115154419872),(1282,3416373),(1283,208915598770235),(1284,3449141),(1287,864796144299327633),(1288,3416405),(1289,1535763211222384672),(1290,120410953269398),(1291,169328750534692),(1292,3481957),(1293,11400574281844173340708),(1294,4058747614812180889622),(1295,140200685969568),(1296,2398292924906760044552),(1298,1026915284316102803),(1299,3383655),(1301,16711852185),(1302,3416445),(1303,3121473),(1305,106115154387101),(1306,4612235516959917588512),(1307,169328750534676),(1308,3514709),(1309,17114341520),(1311,1387164214124494889),(1312,140200685994141),(1313,106114751733918),(1314,1387137825644060713),(1315,959366238378934421),(1316,959366238378950813),(1317,104466155282579),(1318,8117540287063797440674),(1319,567043036882735793081651765394),(1321,17114341559),(1323,108312969625746),(1324,3578907063622308175897),(1325,309517654618958853191831330836),(1326,3547445),(1327,106115154419869),(1328,2072685),(1329,124259512524978),(1330,139104060350621),(1331,1441187617638162457),(1332,104465887043734),(1333,1067465273215590563),(1334,14295670931),(1336,88521357598816),(1337,1878056576125411364),(1338,194072191909980),(1340,136904768659609),(1341,1914065578512121881),(1342,4612172457769041264672),(1344,140204444524737),(1345,4612235513112968929309),(1346,2089023),(1347,16980287645),(1348,1031424932129742981),(1349,125908175700131),(1350,1148524019999285371),(1353,14020088513049668526157),(1354,4612122914324446683161),(1355,1711436584387780667),(1356,125908175700070),(1357,16711868629),(1358,1067481220161093810),(1359,136903493329049),(1360,180333933281348),(1361,7859114700806403817619),(1363,139103590645933),(1364,1391648022005620768),(1365,16980418733),(1366,454916894382858265),(1367,14631403698),(1369,16980410413),(1371,32644723754730236403810329),(1373,3726656680789795274822),(1374,990912329042010260),(1375,17114341563),(1376,15369412771),(1378,3416421),(1380,1661887642906165284),(1381,454916894382989353),(1383,37783433354926297895436300),(1385,100616656674966),(1388,855784545857069206),(1390,228705666990128),(1395,12986944727638283100185),(1398,208915598639163),(1399,1711436583582261277),(1400,3984960646214058680358),(1403,1148518522240098454),(1404,16979435613),(1406,12148121763),(1409,1116992224263086229),(1412,1535756613347213332),(1413,454910295165706265),(1415,106115422937238),(1420,1711436584656273453),(1421,15385147566806989709348),(1422,140200283398294),(1425,90673421260580225223573545),(1426,106115624198313),(1430,1387141124380196884),(1434,208915598639155),(1435,104466155413667),(1436,4612235513113439019090),(1438,1117018063993380901),(1439,196266382737444),(1441,729669461565677652),(1443,12618104422856248696854),(1446,169882936098924),(1447,208915598630941),(1448,1657384043010195473),(1451,1603340847884836900),(1453,9372067505061565464729),(1457,124259244089522),(1458,1139531116543770772),(1460,12550840484),(1464,37783433354953237272592409),(1465,14021128846213328445476),(1468,180326417088520),(1469,1387141124380270633),(1478,1031441426414936227),(1479,104465886945443),(1483,1261030437799796756),(1484,10330613552983138574356),(1485,16711868569),(1486,1531279404817883156),(1487,1531279404482338836),(1488,1148520721599053990),(1489,1603338098971156525),(1491,3726679198786791055389),(1493,1603340847750488100),(1494,1603340847884836949),(1495,9297983254902872915992),(1496,32644723678169042738511897),(1497,2398261396960320888852),(1499,193520556802080),(1500,2695489),(1502,3726679198785180246041),(1511,208915598884965),(1516,1612345298226176038),(1519,563009333223882800),(1520,563017030879019056),(1522,4612068869479650795540),(1523,37783433354950489835978772),(1529,1531291499445788692),(1531,3800452665383399850052),(1532,729669461565677620),(1533,436886551612694553),(1534,3984951637365536497684),(1536,124258908332215),(1537,139652809531549),(1538,119997251088368065889599494),(1541,2398292919958219440136),(1544,1062975421309026341),(1545,1711436584387567645),(1547,563000536660877337),(1550,208915598680155),(1551,1441187619047579689),(1554,14351864145614343290884),(1555,1117009816449130645),(1556,12618104424505784590406),(1559,17114292407),(1562,12618104419007823659030),(1564,208915598639149),(1568,1026913077574344741),(1571,1531274456680013844),(1573,463042169349179571497212215443),(1575,1026915284315185189),(1578,9371761236095836373138),(1579,9334723597021917913124),(1581,2398315445104255696916),(1583,140203706032315),(1589,12751929368),(1590,4612100396326310027293),(1591,4612235508165166907412),(1592,995408229403304106),(1593,106115154411564),(1596,779215655408902277),(1598,25502392427),(1600,13208400242012121243686),(1608,12147990675),(1613,175926223028265),(1615,2398355981899552628777),(1617,3136185209702173712409),(1622,1333091880732491801),(1625,76171514163677233965932569),(1627,1117009816449163413),(1628,977398781111894113),(1629,16980574421),(1630,93096659790488945385873428),(1633,127246194837948621918511112),(1638,125906229543085),(1639,12282405028),(1644,3984933615818724737053),(1647,1139541012483850413),(1649,2089071),(1652,7896030720147173081237),(1653,9297974253752610160668),(1654,3300661392367683694741657975685453377106477062),(1658,3984951637365066612804),(1660,2398342471100536193044),(1662,4612140911130032021512),(1668,136903627808966),(1670,9297888682611179692156),(1671,842273747243344016),(1673,11806353092075116109849),(1675,195720251220004),(1677,16644579511),(1678,2031809),(1684,140200686051488),(1687,1860053724232704050),(1690,17047396505),(1691,1441187618846269481),(1692,1441187618846138393),(1696,100617461989524),(1697,12282405012),(1698,153933775577095),(1700,1333091880732508165),(1701,1441205211435089949),(1702,17047724245),(1703,1603340847750127651),(1705,105564659392553),(1706,815249400096039045),(1710,102816485318825),(1711,89471357796391453502808072),(1712,1333091880732483592),(1715,136351724232836),(1718,1711436586065559629),(1722,1441187617638129681),(1723,12544222867120810532893),(1725,15385039467768126275589),(1727,12148170884),(1730,1031423831544315944),(1736,124259512262803),(1737,37782658542144952981594137),(1743,1387137825308483604),(1746,139104865722525),(1747,532377692804023234221657227410),(1748,1026915278745280556),(1750,4612235513113439019053),(1753,169882935853115),(1754,4612122914324446879769),(1756,4612235516959112183844),(1758,563017031013466192),(1765,139104865722396),(1768,1441187617906696224),(1769,4612217496515839189062),(1777,1711436585126076507),(1781,128108406833255),(1782,3984951634066866995220),(1785,176480005865580),(1786,4612068869479650795545),(1789,4612235510914549817373),(1790,972861642083934217),(1794,76473007690320084378886292),(1795,990910679572963476),(1796,57733070796056225020788876),(1798,202864257794080),(1800,1333101226581327897),(1802,16711983273),(1803,237708969987889299084955287558),(1804,10367601642015057035286),(1805,1891572323883548720),(1807,176478999117872),(1814,1607811458002092057),(1815,563003285439946777),(1823,35666780080896418228256788),(1824,16980484301),(1825,106114214789265),(1827,1540295950055694343),(1829,16980410540),(1830,1657385142790258733),(1831,2398315447853034741785),(1832,202317522280496),(1833,35667370426252419813392432),(1834,13208400242012121219159),(1835,9335047913376606036052),(1837,10330613559581013680153),(1838,15237542090120171896902),(1840,15237506057473788264470),(1842,990910679707459780),(1843,139103859155109),(1845,12618104422856248696902),(1847,100617462063273),(1849,193520556818464),(1852,208915598696540),(1856,7969952794534355280005),(1857,1477237308465479688),(1860,176479871082532),(1861,563017030409257008),(1862,616565474636954715627227160728),(1863,980554900165229981190756499462),(1864,139103590523037),(1865,10920927384338698674214),(1867,1441205211434975257),(1868,208915598762029),(1872,1044928033289469991),(1873,136904768676053),(1875,104465886920851),(1876,13134568224770857803817),(1878,13135468944696331903012),(1879,13208400238163494576175),(1881,7969817686545936883848),(1883,175926222757905),(1885,977366891314708508),(1886,968391031162069145),(1888,1441256888481456169),(1889,15385147566806989971476),(1891,8338788606713825362083),(1896,109413689352324),(1898,1391681010508931092),(1902,1261037034869563397),(1904,10330613566178083414036),(1905,1603350193733672996),(1908,106115154280476),(1910,125908712857797),(1911,1026926279700283441),(1913,954868685662224433),(1915,76468284715779237496660009),(1916,2072669),(1917,139103053717686),(1919,6678523076787101335580),(1924,1044930232648343685),(1926,563017030543646756),(1927,1477256001236951120),(1929,4538362960727622598678),(1931,1148518522240229545),(1932,563009333559009305),(1934,8412688192238989238404),(1935,64382863798220936614838405),(1936,959366238043398301),(1941,5903665253400882323589),(1942,11363649242107862163476),(1948,99516809453721),(1950,37783433354947741056475161),(1952,8412530538214551486492),(1955,13023932792477858709526),(1956,8117409651884117090444),(1957,1585320401322909713),(1959,11068816619138860818468),(1960,12544240887016877957145),(1961,102816619552937),(1962,968382783818195111),(1964,106115422937254),(1965,108203214751035348977229859),(1966,12618104419006816624659),(1972,17047437516),(1977,815249400431583365),(1978,125906632220845),(1980,76774906955189633609343124),(1982,9297974255401676275756),(1985,119988322805682997972582406),(1986,99517748977817),(1987,50583239565331),(1988,208915598680141),(1989,1711436584656314445),(1991,986392784549593245),(1993,12550840468),(1994,1031423832416870548),(1995,37783433323401100503883788),(1996,11363649245406598373396),(1997,8449599694786998206597),(1998,1878069770264682516),(1999,1477234008789426193),(2000,139102449279060),(2001,2072781),(2002,136903761911961),(2006,6087718304690961907720),(2008,61146678544042320883858389470298701830),(2009,102816485187737),(2011,626464460889091373759391301778),(2013,436900845263855641),(2014,810740296265924657),(2016,100617461932185),(2017,176478864810032),(2018,138555109965933),(2021,1950085029682266120),(2022,208915598516253),(2025,208915598581837),(2033,3579051192006268551197),(2034,1477237309136625732),(2035,3579082717203660120096),(2036,121510330343571),(2037,12544240880419607060505),(2039,139103053717532),(2040,1117014211944939548),(2041,1031440871222575148),(2042,1657380194719637549),(2046,99516809420947),(2048,16980287670),(2052,1144013822027309205),(2053,136354274648188),(2054,990910679573217413),(2056,125358017388681),(2057,16980336797),(2060,130307430383661),(2061,1657385142521962537),(2065,56220954281838906400981132),(2066,17047724189),(2070,563017031013466160),(2071,139099495530524),(2072,1139532212296941592),(2075,9335119974268373672000),(2076,1031445275444158612),(2079,824256599417970838),(2082,815243902067245096),(2086,1661854653530554376),(2088,1116992224464355368),(2089,208915598630997),(2093,1116992225336901785),(2094,1441292072853569568),(2095,1116990574390837292),(2097,7969754636150751002769),(2099,995397782834741403),(2100,102761830983068565259853837),(2106,76169853763090456987803772),(2107,66498963701488990584733843),(2110,169330495365139),(2115,7859128216003466666008),(2118,99516809453652),(2121,117110539198621),(2126,1391679362986172466),(2128,983017480915911195768740061190),(2129,119997251088368065889640454),(2133,16980287584),(2134,9150409312211687325828),(2137,1387155418031357981),(2138,1387155418031431685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc2888bf90571 0x2b641d28297028e 0x524434403f807e 0x16e45fb86330c82) (w 0x12cc21787ab1212 0x24e20a3c4a70076 0x2b40a341599c2a 0x56449a89a713e2)) (q (w 0x249c4978939127a 0x28ac01f813510be 0x51e4f886da807f 0x196a01fc03f1271) (w 0x148c00841598d3e 0x1d3424941d98a36 0xac449c4273851e 0x294784403f807e))) (q (q (w 0xfbc355881f051f 0xa9612f8143013e 0x11b423886131345 0xa9414d8c79058e) (w 0x50c04f83ef06aa 0x153417742a584be 0x1174623847700ce 0xc6424f87a10f7a)) (q (w 0x23642258665019a 0x12cc50e801f010a 0x309c4e6881f098a 0xb2414386231342) (w 0xa94136827b0582 0x60409a814301da 0xec0ab82a904be 0xd54056803f01ae)))) (q (q (q (w 0x2a82033c09f07de 0x21402c80cd0852 0xd540a1816d103e 0x36a02cc09f07de) (w 0x10c42a68227030e 0x236426c8c4708ee 0x2c7426980ed1082 0x1a542e0805902f2)) (q (w 0x1e843de87d50c06 0xc643e987cf0cca 0x27c1f78c35143a 0x112c259888b1342) (w 0x9b416082870076 0x2a9c4fb40cd86aa 0x96a06dc5430abe 0x1c743a3813d0002))) (q (q (w 0x170433484650662 0x29743018605165a 0x72c3de87c7144e 0x236406d8e3f188e) (w 0x2c7426980ed1082 0xa1c066813502f2 0xaa42e6826d0582 0x2b417180d702ae)) (q (w 0x222c04f83ef06aa 0x112c4fc8459139a 0x219a000c4490076 0xf140bc828701da) (w 0xa3c4f5881f0286 0x27c1f7803b0002 0x62248459139a 0x414d83c50521))))) (q (q (q (q (w 0x601f80670892 0x1a741d28255061d 0xec279871313e2 0xac440f40678536) (w 0x2ac1f7834d04d6 0x27e2066c143028a 0x5fc22480db8e82 0x1f8a000c001019a)) (q (w 0x3342fb89f1078a 0xd34135829707de 0x41098a710156 0xe8c30088948003) (w 0xe3c3f180ed02da 0x3361b48ffd1aaa 0xda40b6903f2011 0x2e6c4ee80cd1a86))) (q (q (w 0x27bc51589d10d56 0x66438640cd8c96 0xa4c1488712844f 0x14a212ac01706e6) (w 0x3acc00081790242 0x1c4c0558369028a 0x9ac1a6803b09e6 0xc643d0425b80da)) (q (w 0x309c0bc813500b2 0x13cc441806d1d02 0x236202cc03b0896 0x4d4262831902d6) (w 0x2734294817f0302 0x1b401f800100b2 0x4cc4c389f904b6 0xec22584f31106)))) (q (q (q (w 0x164581826e80b3 0x96c14882870536 0x1b4099898713f2 0x245412a4059903e) (w 0x20b5c9f906e6 0x5fc08781110a52 0x50c389806f02f2 0xec279805906ea)) (q (w 0x5ac099898713f2 0x5f4076856480b3 0x273429484b30aaa 0x144446c806f03b6) (w 0x1c4c1098143029e 0x13cc4fc805906ea 0x2a7417c41118076 0x304a0bfc26d0592))) (q (q (w 0x2d9440389f7145a 0x5fc4f5844517b2 0x2a8c0cf846f05c2 0x23640888c270986) (w 0x1bc1aa8213017e 0x2104143829b0a22 0xf140a7871315ee 0x341ba8143076a)) (q (w 0x1640b589f90076 0x29414d411191f6 0x1b413582c1056a 0x112c2dc8e52829f) (w 0x51c03384a70cc6 0x35c0a7832d06aa 0x309c137803f0002 0x4cc4c389f90076)))))) (q (q (q (q (q (w 0x51e2e6806d02d6 0xabc5388ba7007d 0x4cc4c389f90e36 0x39bc49c414f80b2) (w 0xa1c14d8867020e 0xec4e6814f0582 0x1641a6851111b2 0x51e135806d028e)) (q (w 0x309c134808507b5 0x9ac1a6816b13f2 0x13ec6bb414f80da 0xfc000814f139a) (w 0xec0a389eb09da 0x23640ed8133130e 0x1b4135834d0a22 0x5ac088881f00b2))) (q (q (w 0x150c2b5400191f6 0x28439789f880b3 0x270c66c82528143 0x23ec0998987067e) (w 0x446000891b0c86 0x95c33985050119 0x133408884ed007e 0x27ac03682c1018e)) (q (w 0x113c008891b136e 0x68401d84f30002 0x27e4050829b064a 0x27c47d8133130e) (w 0x177c78f408d801a 0x3c008808d139a 0x28414d82c10182 0x3fd2046c8fb00da)))) (q (q (q (w 0x116421482571592 0x9bc7408043007e 0x4cc4c389cd0bbe 0x3e321806d001e) (w 0x10c01f80ed1339 0x3c266844109da 0x31c060808d08de 0xa6c4db82c113d6)) (q (w 0x246c09989870142 0x13cc000844f00da 0x2bc2007c8fb0076 0x27ac05286431d42) (w 0x3e00780da811b 0x27dc35085db0da1 0x1a24164855b13d6 0x11640ed80c71fce))) (q (q (w 0xfc1e3819f0a7a 0x2a8c0be817911b2 0x130c40a8d410742 0x207c2ef8143076a) (w 0x27c48d82930536 0x27e46b3871300de 0x2864e68133130e 0xb02052c5c905bd)) (q (w 0x1bc16280a50d5a 0x27e478b83250e26 0x359c05083c5103e 0xed48568ba08143) (w 0x207a060cd6713f2 0x173404640c79ffa 0x27e46b3871300de 0x23601d891b0142))))) (q (q (q (q (w 0x27e4149850b1055 0x2344f580c11ace 0x4462598be481b7 0x1b3436585270e31) (w 0x7b45098d76828f 0x41c08889f7028e 0xe8426983c711b2 0x207c0638143007e)) (q (w 0xec04689eb01b6 0x359c389806f067e 0x30442080a113f2 0x23648d8133130e) (w 0xa6c1e280a5103d 0x359c78b80c1011a 0x447d89f9001e 0x23665d8672801f))) (q (q (w 0x15b436484af14d5 0x28611e808d08d2 0x282052c6b72059 0x1dc0db40a18426) (w 0x1da431282eb031e 0x3fd44e68823023a 0x2841028da51386 0xcfc05289f7011a)) (q (w 0x27c4c38841047a 0x198c48d89eb0c86 0x1c4c01d84f310c2 0x8c41498755007e) (w 0x236099898713f2 0x190c48486890c4d 0x2841ea81808143 0x5cc40180ed0f26)))) (q (q (q (w 0xf1c09a808d16ae 0xcfc01d8b8f15a6 0x1c4c0378841047a 0x4cc4c3803f13f2) (w 0x246c3aa89eb0c86 0x2963448212811b 0x275c1e385f90805 0xcfc0ed8213014a)) (q (w 0x4cc4c389f90e26 0x78c16685b2814b 0x11e417382eb03da 0x1e4c3b48ac50806) (w 0xcfc7fa88231032 0x1c4c056888b0c86 0xf1c099898713f2 0x382433940c193ae))) (q (q (w 0x2844eb80c108b2 0x2940bc8181026a 0x207c00f8039007a 0x1d5401f89eb011a) (w 0x8f401d84f320a2 0x448d8841001e 0x261c4fc871300de 0x19da046c8fb0266)) (q (w 0x11e42a4866500f6 0x2b143f78c8105d6 0x1e4451382290ec6 0x84c20187890f16) (w 0xa0c581817903b6 0x222c4d085cd0c86 0x3448d823d067e 0x23641e28287019e))))))) (q (q (q (q (q (q (w 0x220c00b814309a6 0x419c702407b89e6 0x177c4fb84c31546 0x28b46bb87a7139a) (w 0x7b4201878b1422 0x29646c8017067e 0x3b4088814713ed 0x97c22c8179139a)) (q (w 0x9c401f80a50426 0xf1c46c807b13d6 0xf141d084d30536 0x1bc04680170286) (w 0x27e401d8713013e 0x4cc4c38841001e 0x1ee000891b11f6 0x20f43fe849f1c35))) (q (q (w 0x218415e81630cc6 0x116405083ad139a 0x113c09a8399072e 0x13cc10981790302) (w 0xfc34e833f0076 0x1b4099898706d2 0x190c6b3803d0072 0x2361ba875513d6)) (q (w 0x27e09989c3130d 0x150c2538bdf2015 0xcfc04f89cd106a 0x261c1b4803f0c86) (w 0xdcc52b808d0266 0x1d544f58d67007a 0x3d742c5403d86ea 0xb3416787330896)))) (q (q (q (w 0x200c3e4876905ce 0x19c5d181730ff2 0x35c4f58643007a 0x359c01f8755003e) (w 0x210403d836906ea 0xcfc4fc803b1342 0x246c47d8133130e 0x7e007823d0002)) (q (w 0xa6c4f586430e65 0xed45d08755050e 0x3c11e801f06e2 0x246c47d89f90076) (w 0x41c58440018002 0x34c4fc400f9aee 0x445a8d1b130e 0x7e239856a8003))) (q (q (w 0x33d201ec28b123d 0x247455d803f95f2 0x14c22584b3094e 0x2e6c35589130892) (w 0x16e451589111b52 0x246c3d58e15122e 0x5242fe894280cf 0x28ac48d407b894e)) (q (w 0x14c488408d9136 0x246a04fc91d011a 0x39e403d40a18d52 0x18d40ed849307f6) (w 0x181c5ef89430856 0x12cc22588a10b26 0xe7a03dc4a70aa6 0x173c48f40a5864e))))) (q (q (q (q (w 0x245c05086170183 0x226c158891b013e 0xac448d409f9236 0x3be404f40a19136) (w 0x24a45298906813f 0x3ab2063cfc1117a 0x1fac0638901189e 0x1f0c3e08a5d1432)) (q (w 0x247c04f84d50f8e 0x36a45cd89130966 0x2840608055122e 0x244444d891b00ce) (w 0xa8a033c903011a 0x16ac488408d897e 0x246c0338157012e 0x27e6398902812f))) (q (q (w 0xda441b4097812e 0x3067338cce8143 0x247c04b8d5307f9 0x241c033803d11be) (w 0x185c2f4403d813e 0x25e28a8e6480cf 0x16d204fc31103d1 0x31f41f940c79aea)) (q (w 0x33e7e68b4f01ea 0x285a06dc3731515 0x74420640f5a142 0x1acc35a83f28223) (w 0x12fc28a84ea8293 0x5ae2ad8ae6829f 0x14320bfc3511331 0x1a0a0c7c4bf0a2a)))) (q (q (q (w 0x44aa419f8956 0x1c2c00d84248343 0x16143df8b6509de 0x29241b6882c836f) (w 0x24477685e7032a 0x3a440948411036e 0x252a048ca650b0a 0x3a4472b417182e2)) (q (w 0x2a1c7d041b78d9a 0x84e1a08b5083a3 0x9f2114c85b1005 0x1a6c26184c10402) (w 0x8960fe822484a7 0x7d60f181f508c1 0x9562d485310b4d 0x140c25c813b0b3d))) (q (q (w 0x10e212dc44b0b12 0x32e212fc4190e12 0x6244fc86ab1a9a 0x2742134c13314a6) (w 0x28e44fc8a9b1ea2 0x24f407d83810eea 0x4cc45c818913de 0x28cc46e826906c2)) (q (w 0x294c4b980dd127a 0x38540004189839e 0x1b320c4c2a90312 0xf8452142699fde) (w 0x2302135c40f082a 0x16ac467426d9dd2 0x10bc01f80f284e3 0x237201fc44b0b72)))))) (q (q (q (q (q (w 0x2772079c7ab10a2 0x36f433286871a12 0x10bc4e880a3094e 0x16e42e88f0d005e) (w 0x18fc5e788450ffa 0x10bc4e885ab1126 0x35c1b082470e5a 0x1ff42e8883f127a)) (q (w 0x18fc2dc8bcf108a 0x2c92017c6b71e1a 0x9ae13582fd07be 0x127213dc5811069) (w 0x7b453e427d8852 0xa3e1f483bc8507 0x1c5a141c55b0505 0x1b4c36b8663078e))) (q (q (w 0x13f4293892c8523 0x36606c84bc8527 0x10bc26a85c71671 0x1b3449d42a38966) (w 0x19c2149c93b0526 0x23840f98fbd01c6 0x24bc012889c854b 0xfc2157c5170a3e)) (q (w 0x1b9409d83310666 0x338c73042b58272 0x23820b3c1670e3e 0xa2c49a82930522) (w 0x249414582a5124a 0xac25582b48523 0x1e940b48d611d06 0x101c3c687290ea6)))) (q (q (q (w 0x112c03281671442 0x79400f88be8057 0x249c42f802b03b6 0x24c41fe8025125e) (w 0x185c05183fd011a 0x9449786a70522 0x24941458fbd11c2 0xa1c826901a803f)) (q (w 0x185c2e586090cc6 0xa94176408d8332 0x94145892f003e 0x294c490401f924a) (w 0xa4631f859082cf 0x1584757886904b5 0x39ca149c6a30896 0x59c00f42a59e8e))) (q (q (w 0x59e50f803c803f 0x13543e18a190712 0xbec3d588e11df2 0x129c259893b007e) (w 0x147c4988053085e 0x24bc49a86ab0562 0x2a0400f889d1456 0x135448287c2856b)) (q (w 0x24ec3d588e11df2 0x15449a8053085e 0x1124498892f0966 0x173c35582af0a4a) (w 0x7c44e82b5124a 0xabe53a85a0803f 0x1afa00fc01f1279 0x3a3401e42b58aa6))))) (q (q (q (q (w 0xaf631886470573 0x35b2160ca030079 0x16447d842c58aae 0xb762ca853e858f) (w 0xb7e2ca81c30b4d 0xbbe4df84691199 0x72617784fd0391 0xbbe5018a1f12b1)) (q (w 0xbe623684710af1 0xbee09584e50735 0x2bf417d8c550725 0x80c0fd86d714da) (w 0x16aa17dc9f513e6 0x9d423684710afa 0xc9e5368afd0726 0xc9c199c4e50d55))) (q (q (w 0x42345208c54864f 0x133453682fb064e 0xbe217dc2ef15fa 0x32440d9839304ea) (w 0x1aaa0d9cafd041e 0xbec0d985750a42 0xd144a141b385de 0xbee05a88a285df)) (q (w 0xbba193c0d31131 0x944e242ef83e6 0x3a6435d4341915a 0x28243b3884505ae) (w 0x8c01083870ee6 0xe02380050006 0x1adc1b0909d0d75 0xb5a002c0d7142e)))) (q (q (q (w 0x1d6c00384630b66 0x140f4400788c2 0x101c0f180471d32 0x285c0f4400587fe) (w 0x11c12483ff0ee6 0x258419c840703c6 0x282442280048043 0x1c42a837f000b)) (q (w 0xcc43b3875b0006 0x1344124802108c2 0x101c0f1896107fe 0x3942001c0470672) (w 0xaec45240078fae 0x154c33b898f1342 0xd8c59a85470aae 0xdfc076802306ca))) (q (q (w 0x211c3b98e991b3e 0xffc1248315000e 0xce420381db1d2e 0x285a003c057008e) (w 0xce40038003000a 0x7a2001c9610492 0x92400182ab0096 0xffc3ac8a5d16f6)) (q (w 0x1e4c20381e312c2 0x172421340058672 0x8601288b0800f 0xf2023cdb3142d) (w 0x191c6dc404b84ca 0x1ffc2f6881e84cb 0x2102155c3f5196e 0x25bc22b42bb9f26)))))))) (q (q (q (q (q (q (q (w 0x7c49c42d788ba 0x1a0c1848678869b 0x88611082d48613 0x1fa42038e8f1a95) (w 0x3e7476a8c050f16 0x1f9c3e4858886a3 0x7b46fd85a50d1e 0x18fc15343738ab6)) (q (w 0x2a9c01e4395894e 0xe6657e803c872f 0x1cf213bc2770079 0xe6e366852709fa) (w 0x22e2114c22902c5 0x171436943a394a6 0xeb60848d7a8757 0xf21d8c33d1c99))) (q (q (w 0x1d0c63543b59556 0xf1645a88b90f56 0x1b5c1e3879d1935 0xf1444c839b068a) (w 0xf161d188a31172 0x243a057c643015d 0x3e8c2bd43d592a6 0x1b4c1fb43db8d9a)) (q (w 0x74c22885c50432 0x209c20684151b22 0x1b2c1cd827505ea 0x2bf435483c52026) (w 0x86681886cc83a7 0x74c50f80bf0e95 0xf6c72586d715fa 0x21cc1cd8a3b0432)))) (q (q (q (w 0x214430b40bf9172 0x2fe35488b9017e 0x33a0e9c36d1f29 0x40241c940cf945a) (w 0xbd63dd803c8433 0x1d21f7c081125d 0x149c81b43f188e6 0xf21fbc6cb0d9a)) (q (w 0x7fc01e43f187e2 0xbde17b803c83ff 0xf20bfc17f0ef9 0x357401e42d985b2) (w 0x8ce1e8823287f7 0xcea14fc29f0e29 0x444587405f80be 0xf219dc3d11eb2))) (q (q (w 0xd5401e435786ae 0x9e613c803c86ab 0xf213ac2750079 0x195401e426384c6) (w 0xbfe17f803c87fb 0xf2208c6590079 0x23c01e44138cae 0x9fe171827e811f)) (q (w 0xf21a9c3530079 0x22c01e42db85b6 0xd3e1a7803c8117 0xf2042c0850079) (w 0x343c01e4087810e 0x108639a803c8833 0xf2211c86f0079 0x21c401e442598e2))))) (q (q (q (q (w 0x10ae4fa803c884f 0x354a179c2f30079 0x333401e444185c6 0x111e1718eee888b) (w 0xf2228cb8d0079 0x2cdc01e42f185e2 0x11767bc803c88af 0xf2231cf210079)) (q (w 0x71c01e43f587ea 0x1196625803c838f 0xf2234cf750079 0x2f401e446d949e) (w 0x1c6038803c817b 0xf214cc2e30531 0xb8c197446f8c76 0x11de1718a24865f))) (q (q (w 0x198221ec43d0079 0x1ffc01e448985c6 0x28617180a0893f 0xf2255c2e31de5) (w 0x67401e40eb81d6 0x12be52f803c833b 0xf203ac0750079 0xd401e44b1a0ee)) (q (w 0x12f6352803c806b 0xf21e9c3d30079 0x121401e417582ea 0x131666f803c890b) (w 0xf2263c7070079 0x197401e40318062 0x986171826089a7 0x10ea048c2e30121)))) (q (q (q (w 0x6cc01e42e385c6 0xaae155803c8367 0x369a01ec3f70079 0x54c39385090a0e) (w 0x15ec14a82e282a7 0xa563668fa30d96 0x12c21fbc26314ad 0x112412e406b80d6)) (q (w 0x1f8a21dc5ab0d56 0xe341c9836f04ea 0xa7c67444b18732 0x25641b482c1014e) (w 0x125c22483990962 0x10ec06e898b0d56 0xa7e217863c814f 0x12c645b8cb319d5))) (q (q (w 0x134e05384d302cd 0x2f9a010c0211305 0xa7c2af868d0c7e 0xa7e45688970966) (w 0xc6e190831b05ed 0x1b5418e832305ed 0x17cc3d5431b8636 0x283c17082f706ba)) (q (w 0x333c1cc86d70da6 0x4bc01b831b06d6 0x134c04080df06de 0xe4c35584490b56) (w 0xf201bc0a70716 0x204269839b004a 0xf635584490b56 0x20044628a390c29)))))) (q (q (q (q (q (w 0x204431f8bab1922 0x29e012897f1312 0x32441c680ed053d 0x29c41388b706de) (w 0x9dc13a8021007a 0x105c2248037047a 0x16ac35583990102 0x9d424a403789a6)) (q (w 0x2f3c5178a66807b 0x29e44f88c112a2 0x1b342a182ef0acd 0x23f4097c03712ae) (w 0x4bc073429f9456 0xa7a05eca2b017a 0x28ac05e88b70516 0x291c13a8390817b))) (q (q (w 0xe4a073c69f092a 0x3bfa097c12b04ea 0xa4214fc0371b26 0x3d2446a80e3068a) (w 0xa7c42080710916 0x5408b836f09de 0x7cc02680e7025e 0x1c601b80bd0d7a)) (q (w 0x1c60388a9f113d 0x2302071c123071d 0x29a038c07108c6 0x1af402686b70346) (w 0x4fc5318eec814f 0x4be053889e81cf 0x98c2e480e301ce 0xa7e03880bd06da)))) (q (q (q (w 0x39e097819901cd 0x1c40738277025d 0x209a073ca2b017a 0xe54458412f802a) (w 0x4ac41a843f014e 0xdbc5268525025e 0xdc14f80e70d3e 0x227a053c071017a)) (q (w 0xfec54f832705de 0x1c42ad80a71082 0x2ea038c0bd006e 0x150c17740a7868a) (w 0x1c4515889f009a 0x13605e86bd006e 0x23542b8858309e9 0x4bc5b1888c80e3))) (q (q (w 0x35040958117000e 0x1aa2003c36901c6 0x98c24a870d0756 0x173c026800704ea) (w 0x64008812e800f 0x11bc01e8390809b 0x2ee2b78010807b 0xe6453682750029)) (q (w 0x1c54f88b9199e 0x35fa003c00712b2 0x178c84340bd8256 0xe641e984451efa) (w 0x4ac54f80370716 0x1b3405e8129022e 0x20d401e84ee817b 0x350c0038940807b))))) (q (q (q (q (w 0x29b41fb8392800f 0x6ca05ec0bd007a 0x2f46a180072002 0x2622003c0bd0666) (w 0xd147f140bd8be2 0x39e70f840481c7 0x23a45b8804f0f15 0x844e4404f868a)) (q (w 0x9d46bf838c8043 0x3344ac41b38726 0x154c2c78944819b 0x2040d980ed03da) (w 0x31ba13bc037000e 0x98c2598b690616 0x43c5cd87f511a2 0x6cc0768897023e))) (q (q (w 0x20401b8553004a 0x6cc06f8277000e 0x39a131c0070102 0x182c3d58899068a) (w 0x1b4c54286630652 0x1b2c0f686310dae 0x37c12e8897116e 0x1c04080250366)) (q (w 0x15ea073c263006e 0xe647d186cd08e2 0x43c08f8007006e 0xf1c07142778366) (w 0x255c56983a111fa 0x9dc414836d11b6 0x47c08786ab02da 0x37c01b826301ce)))) (q (q (q (w 0x38e00380810366 0x182c3d58bbd11cd 0x262c36b86d30652 0x37c1da8983118a) (w 0xbec00380810366 0xbec05e80e3006e 0x6cc01b80df01c6 0x237205ec0070102)) (q (w 0x2e5c0ed8167037a 0x6cc0768037177a 0x2f41cc80070102 0x2045ce87c70df2) (w 0x37e0d980ed000e 0x37c8228aad1175 0x37e01b80070102 0x38e369860d1429))) (q (q (w 0x39e05e817501b9 0x150c2a986cd0961 0x5b407380de82db 0x2041cc81570d52) (w 0x37e01b81b3000e 0x37ac222869f09f1 0x59c2638cb90e4e 0x1aac0d986a901ce)) (q (w 0xdc0ab8007017a 0x2a541ed89ec81cf 0x185c0718f410346 0x21043938cb901ce) (w 0xdc0b38873098e 0xe6400380810366 0x2f435486ab02ae 0x2a5442040e381be))))))) (q (q (q (q (q (q (w 0x23741da84690962 0x37c07181bd13de 0x2040d980370d52 0x37e0ab8399000e) (w 0x9d4458810f0fe1 0xe640d9838b088a 0x59c3f140e381be 0xdbc1cc811f02ee)) (q (w 0x2f407186ab0366 0x15427c8cb881cf 0x1aac07388b102a6 0x38c34f836f06d2) (w 0x2f400381b3006e 0x14c45b40e381be 0x1c0408037017e 0x1e07180bd01be))) (q (q (w 0x2f41cc81672011 0x1aaa01bc1b3000e 0x6cc003803702ee 0x12dc07b84d6800f) (w 0x13600d804c806f 0x2f645b8025139d 0x285a05fc0fb0f89 0x3e43c98a5d0d32)) (q (w 0x154c54b87811096 0xe00182b281bf 0x395439680d90765 0x124c31585bf0c5a) (w 0xcc423385570a8e 0x34dc4b08aed140e 0x289c3c688450e76 0x35c3b68a090ef2)))) (q (q (q (w 0x285c06cc6b706c2 0x1adc2a9882481c7 0x2c8a073c36101ae 0x3e2c0a440f7861a) (w 0x92452c410f8bd6 0x28642eb8f2c823f 0x19343e387c314ba 0x286c796416784ae)) (q (w 0x59c7f586970d26 0x1934217810304ae 0x5b629381c882cf 0x281451683a7021d) (w 0x25ca087ca050ca2 0xe1c51b82490062 0x3be077823e82eb 0x45449e8cbd0fc5))) (q (q (w 0x5de07681270252 0x16a025c04b05e9 0x3920d9c24d0c9a 0x1ed2072c42306e2) (w 0x1c8c0b441c98c7e 0xa2c1588896847f 0x98e07988c511ba 0x236c5cd803f11a1)) (q (w 0x225c46784a700a6 0x231413188dd0516 0xfe70a88d501e6 0x23741458a2b112d) (w 0x1eac07988c5007e 0x18fc126804e807f 0x22ec39588da809f 0x19451040f3807e))))) (q (q (q (q (w 0x98e12881f3068a 0x72c022c4f70089 0x302c6b08edd01e2 0x1947dd8ee116f2) (w 0x1ca40f98345118e 0x23a43c687a50ea6 0x231400f803f1176 0x3f2c40641cb912e)) (q (w 0x10e213ac6d9051a 0x3a0c22d8475005a 0x1d443ab8a050f52 0x12ec70c8164805b) (w 0x93c7c185ad01e2 0x1e640168e111ac2 0x940f781df0662 0xd1406b806504ea))) (q (q (w 0x59619484e2805b 0x72a0efca531181 0x9446785ab06f6 0x7be44b826d118a) (w 0x214c462834500f5 0x22ec02a80d7118e 0x2e6c46882b1007e 0x77c0f786ab1d76)) (q (w 0x77e67c85fa80f7 0x4d409e8b1d03c6 0x20fc16282d6827b 0x35c18c8f130f42) (w 0x7d40ef41ef894e 0x7bc143828d064a 0x1b843cb871d027a 0xd140858c250dce)))) (q (q (q (w 0x7a2085c24f0482 0x31f436c86bb05be 0x1f543f38c9b12c2 0x1f3c3e48793145a) (w 0x4f606b87d30f96 0xe0458e80d90bf5 0x12ec2808f5d026a 0x237206cc0d706ca)) (q (w 0x3cc46a407b80f6 0x3aea03dc6bd00f6 0x3ce35582b100a6 0x206c1c4829104e1) (w 0xcf43a88753158a 0x22ec03d801f000e 0x225c032890b007e 0x7c003833d01e6))) (q (q (w 0x3ce01f88bb00f6 0x17ec09a88c30ded 0x12cc2258c2f020a 0x233c46088d110da) (w 0xac435585ab082e 0x7c003803f11ba 0xad4467410580f6 0x23144688a8d1536)) (q (w 0x23740328d131d06 0x28b44118793094e 0x164440d87a51032 0x1c19e8647020a) (w 0xfc45d807b003e 0x281c07682ba83bf 0x225c75d85531d86 0x164440c8a2d03be)))))) (q (q (q (q (q (w 0x191c19e81050d56 0x22ec03d801f000e 0x3cc46a8055007e 0x236c559800680f7) (w 0x72a079c05500f6 0x28ac46085ab14a6 0x3bda082c8dd01e6 0x2e6c46881cb8966)) (q (w 0x7c2178b0b112e 0x22ec02a88d501e6 0x236c08288cf007e 0xfe46e85cf00f6) (w 0xbf41ec834f0819 0x1af40b6407b8582 0x31f429b83f281e7 0x41683e90531fa6))) (q (q (w 0x421a01fc03f11b1 0x48c08b812b002a 0x77e10f867682db 0x90469b8d39018d) (w 0x1f92063ca17049e 0x1147cf41ef88ce 0x11619881f1016e 0x3d642fd86b712c5)) (q (w 0x6f411e89ef0456 0xda46a1838b0092 0x3740a588fe816f 0x179410c41bd800e) (w 0x1b2c1ed82e31582 0x6f44fd86a9153e 0x5e20dec1a3000e 0xcc0da902303aa)))) (q (q (q (w 0x3e14117827f0072 0x81c08d8f390092 0x6f401f8c911f66 0xce00380dd0562) (w 0x4920dec6b70811 0x744366854314e6 0xcf415d81bd13f6 0x1244f78007049a)) (q (w 0x27e406e88ff007e 0x315c02989fa824b 0x190c092812913a2 0xfc02489ef049a) (w 0x27e400380dd11fe 0x315c27280808093 0x1aac40989fb0d9a 0x37447f824d0c86))) (q (q (w 0x49602489f9000e 0x14ec05881530a25 0x1b2c2bd8cb90bb6 0x1b340608fa309ca) (w 0x1aa402a80a30d56 0x28c3bd89fa8147 0x27bc0d18157000e 0x28e02489f9024a)) (q (w 0xe4a058c77b000d 0x2c44fd86a91cce 0x2c405089588163 0x37402481a30146) (w 0x1260ab89f9000e 0x28619e85f909a1 0x9542ac863701dd 0xbbc2c88b991c22))))) (q (q (q (q (w 0x1d4c3eb87ef094e 0x1e343c787910e52 0xcf44d4889309a2 0x37447f89f9000e) (w 0x28e024898b03e6 0x27ec3238fc31a25 0x37447f833d0122 0x13c3af4091800e)) (q (w 0x28c01f809113de 0x23fc024898b04ba 0x55c4fc800701ba 0x2462d5825c8093) (w 0x16ac4e88e2d0711 0x37447f833d049a 0x28e02489f9000e 0x27ec05b8df5007d))) (q (q (w 0x12cc19d80c10bf6 0x16ac4ee895913a2 0x2444c584970d52 0x55c02480a313de) (w 0x33405a404993f2 0x27e402488b90066 0x126107803e8067 0x2461c6839902d9)) (q (w 0x28e19e82490945 0x2e6c03d841b13b9 0x2c458588b88163 0x2c6019893d04a2) (w 0x97405acb5b0d55 0x27e401980b11316 0x35344e8810713a2 0x2c6019893d13de)))) (q (q (q (w 0x277205bc1ed18b5 0x4dc1d1800f1736 0xa142ed85fb013a 0x14f405b898b0d52) (w 0x3da429785270a76 0xed4318833d0492 0x41c3658fa30d9a 0x24f44d4889313a2)) (q (w 0x353405889f90066 0x27650280ce801f 0x28ac2d58e5b1171 0x2743b8872113a2) (w 0x8cc2fd83610d6e 0x24f44d4889300aa 0x10ea058c2a90066 0x262c04e878b121e))) (q (q (w 0x27e44d488930162 0xcc49e800f13f6 0x157c08383848163 0x27ec05880b88183) (w 0x2564019893d001e 0x154c25388ea801f 0x1aac515844913a2 0xcf432385908163)) (q (w 0x409405889fa8173 0x2c601f898b095e 0x194066c93708bd 0x904376879b094e) (w 0x3c452e87a5142e 0x1e04425884501fe 0x1cac4d4889315da 0xcc49e83611c5e))))))))) (q (q (q (q (q (q (q (q (w 0x29743d280cc819f 0x2772066c84b108a 0x1ea4741845f04fa 0x129c03280f50eea) (w 0x33c2a1854707e6 0x191431a80310bf6 0x27444d488930c8e 0xc6019893d1c5e)) (q (w 0x11406681e10135 0x16442538065066a 0x3fc12086ed0f36 0x19440ba8a1701ea) (w 0x1be43d287d70fde 0x2114423884914ba 0x224c1b08a071096 0x38bc02a80311352))) (q (q (w 0xcc49e872b13de 0x17ea018c00f007e 0xaa402a80310466 0x22e439589ef12b2) (w 0x328a018c033127a 0xbb425789d1067a 0x2c445c80310d56 0xcc49e902513f6)) (q (w 0x262c007803f12b2 0x2d44fc403193f2 0x116018803307f2 0x602039ca8700e5) (w 0x28b408240b196b6 0x3362c28396816b 0x33e0128c0313a1 0x428c63e8f890025)))) (q (q (q (w 0x3a5c3c58a05145a 0x11744b94013868a 0x1e4c52e80c702ee 0x1b1c53e884b03b6) (w 0x27ec1a289a91126 0x24f401289d1019a 0x117206ec0cf0066 0x31c203897303b6)) (q (w 0x524361884b0f26 0x26a444990a302ee 0x33c019893d068a 0x3344fd80dd0c8a) (w 0x1d206ec02513a2 0x2bb44b989f905da 0x33c06e8a09108a 0x274406689fb0026))) (q (q (w 0x26a4019893d004a 0x88470840759126 0x167c3ad85351122 0x281c69b86450c5e) (w 0xbb407589730d6e 0x31f41e381c313f2 0x21146ba8c9b080e 0x28243bc86f50f1a)) (q (w 0x4c1a2876d0ee6 0x944e880cd13f6 0x224c4d48033127a 0xbb481c407580ea) (w 0x4c067817713f2 0x944e880cd13f6 0x224c4d48033127a 0x33403a803e819b))))) (q (q (q (q (w 0x1cc4f74075807e 0xcc49e803f00ea 0x16aa039c02513a2 0x2744032808303e6) (w 0x27e4019893d004a 0x1adc13240759172 0x11f426540cd86c2 0x1d9c42282eb0d8e)) (q (w 0x1dcc50486b50d66 0x33e323837f04ca 0x11445c807500e5 0x3e4ac800f0062) (w 0x1aac16085210d99 0x18fc0818a5a8063 0x16ac4f789d10f56 0x23fc019893d1c2a))) (q (q (w 0x2d341c04045801e 0x27ea039c6970d1e 0x4840584045808a 0x138c0a087e300da) (w 0x25cc4e88f53084e 0x2cc2dc824317fa 0x1cc10881330c26 0x25643ae89ef0c7e)) (q (w 0xcc49e800f11fe 0x272a039c4490d5e 0x15842d840758892 0x20fc2168a270e5a) (w 0x18fc50386b70f06 0xc3a058c44b0b72 0x138c0c0817b00de 0x91c1be80b08167)))) (q (q (q (w 0x24f406b889304b2 0x25cc35b8f0d0066 0x1cc07680b31ea6 0x8443ae89ef00ea) (w 0x256402288b90892 0x1164fd800f11fe 0x27e2039c473007d 0xc44c54045808a)) (q (w 0xc602289590876 0x153c4c581cf12e5 0xcc49e80310876 0x27e400788ff12b2) (w 0x9843d5404593de 0x1dcc50c80010062 0x23fc4ac8033008a 0x38544fc4031801e))) (q (q (w 0xc6007803111fe 0x353412e81891315 0x256400788ff02ae 0x22e40998b5a808b) (w 0xcc00086ab008a 0x11600788ff12b2 0x1e9c4b98839007d 0x3c4ac88ff0dee)) (q (w 0x1d602289fb0062 0x2f3c31882b913dd 0x20e44b986b7140e 0x3c4ac88ff0266) (w 0x1d44fc804513f6 0x5ac05f87e880eb 0xb0c30d86188163 0x27444fc829b01a2)))))) (q (q (q (q (q (w 0x22e4019893d1c5e 0x3c4ac88ff0266 0x34602289fb0062 0xcb44ee8f0f0591) (w 0xaf431186831d46 0x8f4068802f13de 0x211c50b87a50fae 0x20e403a8973108a)) (q (w 0x38bc4e880b1007e 0x1144fd8033127a 0x4cc45c84a713f2 0xc4007895911fe) (w 0x1d40b5803e805f 0x1dd450487ef108a 0x4cc45c84a7005e 0xc400788ff12b2))) (q (q (w 0x170a017c04513f6 0x26c25386ef05be 0x224c0f989af1d2e 0x1dd43f7800f1352) (w 0x28244228c1d0f1a 0x1144fd802f1316 0x34d445c40758062 0x26c1f9407580ea)) (q (w 0x201c3f48dd30ac2 0x1944087844b074e 0x22e44f789dd03e6 0x28ac70a87ab08d6) (w 0x26a444980750002 0x3c47f895901ae 0xbc4c58033127a 0x1d602289fb0062)))) (q (q (q (w 0x2d6c358805313dd 0x1144fd80310066 0x1d44e880251172 0x3c47f802f1316) (w 0x22c021400f93f2 0xc61fa803e805f 0xfa019c11d007d 0x191c4c640458412)) (q (w 0x226203ac8fb000e 0x23ec01280b18562 0x376225831881a3 0x18c432386cb11f9) (w 0x3a2c25382ec81d7 0x1e1a077c8f70d56 0x29b45608d8510c6 0x3c435b80ee81e3))) (q (q (w 0x3bc55988fc81df 0x2512077c00701e2 0x4064365405b80b6 0x150c02d88fd04f6) (w 0xdb42d58a5709de 0xe4c1c6823d0d3e 0x3c447b8a6d01d6 0x239c196841503b6)) (q (w 0x1c42080ef067e 0xe2c11881a880b7 0x16c095878706da 0x3c642d5405b94da) (w 0x2a7c44c800701d6 0x133402d83a9089a 0x23f47db86cc81df 0x4ac3c3822d01de))))) (q (q (q (q (w 0x29b47c990930716 0x238a02dc05b06d6 0x3cf401f820f1a52 0x125c22488f31132) (w 0x16c47886b70d56 0x3ac00788731082 0x16642c840ef800e 0x1fbc0778553176e)) (q (w 0x281c42388490fae 0x1c02d88f101d6 0x3be00788731082 0x23ba078c52711dd) (w 0x3c407ac2952026 0x3bc47e8fa30d9a 0x3be02d8007001e 0x3440038fa301e9))) (q (q (w 0x23c407788e7001e 0x1f5c03a40f180b6 0x23f42a986c7108e 0x3bc47380d101e2) (w 0x16c478800701d6 0x1ae7f4806a80b7 0x23c203ac129007d 0x34647e88f700a6)) (q (w 0x3ae00782050e21 0x3a077caa91489 0x3d618e80f18daa 0x3caa07fc6d7001d) (w 0x3c36b8725076e 0x2622075c11901d6 0xdc440e41038172 0x3ae1bc837701d6)))) (q (q (q (w 0x1da400280f707fd 0x1b1c58d884b0f16 0x924323833f0aa6 0x101c3488df2800b) (w 0x281412540ef81de 0xa4252867e81ef 0x416198830d062a 0x43e473802511e1)) (q (w 0x4762bb84590e09 0x2552092c5770bb1 0xb4433b41298742 0x3ec4974137859e) (w 0x148c11c414181fa 0x54e05e89888293 0x3a0bac5c11eb5 0x18740074177950a))) (q (q (w 0xb4c329811c8313 0x68e2b8803e823b 0xfa0d4c4c10e19 0x2b0482d41bd8ae6) (w 0x6fe0df803e839f 0x7461bd836920bd 0x27da0eac3e7001d 0x10c40f41f195de)) (q (w 0x83e7c7803e8413 0xffa0e8c1d112a9 0x84619c832b0f16 0x3a057c345015d) (w 0x2afc007421998be 0x886135800e843f 0x8ae503847b0995 0x11cc1f882ed0555))))))) (q (q (q (q (q (q (w 0x1adc1b08d2e845f 0x5041c3423181ae 0x1e3482e414186f6 0xfc0f281411412) (w 0x94439589cf1f42 0x1c00f8327068a 0x3c0ab89cd0516 0x1b401741419392)) (q (w 0x8f421488091686 0x174432f848507ea 0x2b14516884116e6 0x36f440c868d0d6e) (w 0x273c2ee84a70cf2 0x1b4c00742339392 0x23c411982b08473 0x22ac4e486bd0e56))) (q (q (w 0x1c00f800f0282 0x8ce11c8663139a 0x16e4402844b063d 0x23c43d586ab1736) (w 0x272415884a707aa 0x3c33180d7139a 0x112c72e87e68487 0x2e6c2dc831f0b52)) (q (w 0xf5447887ab0d56 0x35c4e684a703da 0x1b242a18125001e 0x3e8401f82430c62) (w 0x8e43318233139e 0x7c0a088ab1392 0xa3a092c9cd000e 0x1fec40c414185b2)))) (q (q (q (w 0x62c119c6431fea 0x23c414586131156 0x273c1f782570e56 0x4944e489cd001e) (w 0x208c4c288188487 0xfbc09289c91fea 0x92e4e682b1048f 0x34c089857f0d99)) (q (w 0xfbc123824b1156 0x90e092800f0486 0x3c4558e1101a5 0x200c3ac82570562) (w 0x273412189c91746 0x90c0928689024a 0x3c4a092c3ef1392 0x2c742258287026a))) (q (q (w 0x21044a589b7064a 0x27145168a070d82 0x1ac43238fa50336 0x494007828b1156) (w 0xfe425584a715ba 0x206405c419b8c8e 0xa2121c19b11e2 0x7d42cf870105a2)) (q (w 0x101c0f189611a6e 0x24bc12480028053 0x21e401488411f66 0x1d8c1fc84ab131e) (w 0x191c36385471f12 0x90c51687a7007e 0x1e4c68988ab0eb2 0x66c47880b91046))))) (q (q (q (q (w 0x4940db803e8007 0x3c1ea8003139e 0xc70a88f08007 0x38540924003824a) (w 0x38c06588408337 0x112c09e80d90216 0xf5400740cb938a 0x32a0dbc19b11e2)) (q (w 0x263c43c894b1736 0x66c478800f0b9a 0x129c0ab8007125e 0x49400181b71fe6) (w 0x36408580e28197 0x112c075813d1082 0x252c5cd89c50196 0x1734007898f10f2))) (q (q (w 0x24bc0cd88f1024a 0x129c0ab8003000e 0x492065c1b7007e 0x32e06580031fe6) (w 0x3fca04ec09d0f15 0x4944c788790026 0x23c40018007125e 0x32c02a40038336)) (q (w 0xe09280031156 0xd1401540cb8562 0x173443c844b005a 0x3c1f780d3024a) (w 0x263c4e280cb1156 0x49402a8003092e 0x30bc0074003939a 0x178431b80288057)))) (q (q (q (w 0x119c26885450aa2 0x12b419f83ff0792 0x3d2c0f740298e76 0x12d425984cf0b36) (w 0xf9428884648197 0x16ca06cca4b07c6 0x38e17382e50c92 0x3a085c48909dd)) (q (w 0x51c4f5412594a6 0x286442281f102c6 0x210459687731412 0x4f608380010492) (w 0xda40a681110741 0x1ae1bc806a8223 0x120c17884870085 0x210c1f3806920ea))) (q (q (w 0x3ac0078419038e 0x343406c88290116 0x3a034c03f07ea 0x3ae05580d98282) (w 0x13420885810d91 0x51c2b786cc828f 0x58e209804c828f 0x26fa0cdc51b0099)) (q (w 0x55c0a341b78a46 0x17ba0a3c0250006 0x2bb20e3c69b09be 0x198c07841ef8456) (w 0x23a45dc8e8283e3 0xbb42538065011a 0x276c1a284f1089e 0x2360128003093a)))))) (q (q (q (q (q (w 0x10745d981631821 0x1a6c00780d302ae 0x58e01280030982 0x58c310844b0059) (w 0x13842e6800f01a6 0x12744ed89a5111e 0x23407680250006 0xb600780d313ee)) (q (w 0xb427488d705d9 0x3c069808d01da 0xb64fb80250006 0x34c177851b036d) (w 0x940018543001e 0x524776402d805a 0x10a45fd800f05da 0x3c06983f9005a))) (q (q (w 0xb64fb80250006 0xb44f682630b55 0x34c012800313ee 0x232c176402d801e) (w 0x3b401280030d56 0x23600780d3068a 0x3c069809d14cd 0x28dc3a28840813b)) (q (w 0x6de0ab800f12aa 0x7d643e82490dbd 0x12c420852f03dd 0x101c63e81f507ea) (w 0x1f5c3c688451936 0x6dc3b98a090dea 0xfc2398cb7012e 0x222c4f58013013a)))) (q (q (q (w 0x1cac1a2808d1342 0x3c06980250006 0x15c017404b81da 0xfd40358169002a) (w 0x8f405f8729007e 0x23a43b7878b0f1a 0x12c0128003068a 0x7cc00780d318b6)) (q (w 0x5240cd402f9082 0x3c1fc82ed09e2 0x76c124822e80d7 0x1940b186f50566) (w 0x53c27781b70ee6 0xd1401f89eb08e6 0x2684445809d0e56 0xc0ab802f00d6))) (q (q (w 0x12c00780d3004a 0x504112402f9082 0x1a4411b408d845e 0x191c12480cf1c22) (w 0x268441a8345011a 0xc0ab806b08e6 0x12c00780d3004a 0xbc07d803f1082)) (q (w 0xce432380ee80d7 0x2360f9800f01a6 0x28d204bc4910099 0xef41e389af1d12) (w 0x8f404b863105e6 0x86c06180c90086 0x1254045849f0152 0x7cc0ab83f90982))))) (q (q (q (q (w 0x20d407d803f07ea 0xc025808d1082 0x13bc017806b004a 0x10e02580250006) (w 0x15c40ab85830099 0xfc02180250006 0x34a017c02f01f6 0x4a021c00f11d2)) (q (w 0x1e3411887291a8a 0x7cc00780d30f12 0x4a2009c02f0086 0x13fc1d78135078e) (w 0x158c25c85310a6a 0x21145768a0708f6 0x28243ee87790f92 0x276406384670eda))) (q (q (w 0xbb428a89a11116 0xfc23984f1106a 0x12c012800301ae 0x35d400986b706c2) (w 0x3c0698d371a72 0x393c0694043805e 0x1ae0178361001e 0x2cf431881c709dd)) (q (w 0xbb450b8a07047a 0x1e2c2788a05145a 0x1ac01f804308e6 0x34c012800306f6) (w 0x4c017804b001e 0x11c406d89548027 0x3bb42608541032a 0x27ac01f843f08e6)))) (q (q (q (w 0x2684445872b013a 0x3c06980250006 0x9400185ab0026 0x2fec069402f805a) (w 0xbc0098429001e 0x44c0a34013805a 0x9a400780d30026 0x4e00980250006)) (q (w 0x1cea016ca050169 0x2a5c06f884b0f26 0xf2406580e6805f 0xc0c36e83ff0446) (w 0x1e0402380df0212 0x8c43bc86b706c2 0x16844258793107e 0x21143e081d7094e))) (q (q (w 0x21243f78bb703c6 0x2182021c553152e 0xc4be404b8332 0x236116831680d7) (w 0x3a04bc00703a1 0x4ac137409d8d72 0x2d61bb819c8153 0x163205fc4c308d9)) (q (w 0x4c19740c386c2 0x32635180dc818f 0x165a065c73b0be9 0x391c12d40cf8202) (w 0x36e1ee800e81a7 0x3a06ec3d7001d 0xf7c00740df87da 0x3be1f0800e81cf)))))))) (q (q (q (q (q (q (w 0x3a080c3eb001d 0x64c01f400f87d2 0x5060d6803e8253 0xfa0a3c191007d) (w 0x6bc01f41498362 0x58e0cb803e829f 0xfa0b4c583007d 0x46c01f408f811e)) (q (w 0x45608a803e8237 0xfa086c10d007d 0x81401f4191840e 0x656105803e8327) (w 0xfa0cbc1ab007d 0x46401f4127824e 0x22e045803e8233 0xfa043c087007d))) (q (q (w 0x7e401f419b83f6 0x6ae299803e833b 0xfa0d6c505007d 0x7f401f41af841a) (w 0x6de0dc803e8363 0xfa0dcc1bb007d 0x167407f403f836a 0x1544c141b58472)) (q (w 0xa642208ab68377 0x6d417d87ab11ce 0x15400389830c86 0x6d43d541c7836a) (w 0x71c585892483a3 0x24920ebc1d111ce 0x74447381c70e56 0x147c0e5897e83df)))) (q (q (q (w 0x7bc4c4842f0d56 0x71c49281d71146 0xefa0e3c1d111ce 0x71c0dd40e981d2) (w 0x3a607486a08377 0x1aa0ddc1b50375 0x1aa096c1bb025a 0x1f9c73941c784d2)) (q (w 0x21a42cf87c903c2 0x1dac6f1842d0526 0x72e2dc863f0522 0x21a42cf8547055d) (w 0x25720ebc6b71f12 0x19e20f7c2d710d2 0x7540f7864503e2 0x15840e581d712b6))) (q (q (w 0x202c42488211002 0x262429288a312ea 0x112c44384a7025a 0x1ac176851712fe) (w 0x119c3cd89410376 0xe0c49241cb90d6 0x57c42584e714ba 0x10b404d82c51306)) (q (w 0x21ac2b0817510d2 0xbb429288a312ea 0x112c443812d1312 0x6ec035851712fe) (w 0x19e20afc21d1282 0xb5c434863f0cca 0x289c5168817058a 0x1a5c347815f100e))))) (q (q (q (q (w 0x26ac280850311ce 0x1fbc3748fe51d06 0x1e6c0e587a90fa2 0x26244ba886b08ce) (w 0x12a444384a7025a 0x228c28b897f0896 0x6ec03582ed0a4a 0x7842ca82a482bf)) (q (w 0x18fc21e89828397 0xc2421488e70c62 0x205c7f289ab012a 0x57c3348e610f42) (w 0x262429288a30396 0x221c17684a7025a 0x1ac28b897f0896 0x18c421e415f8376))) (q (q (w 0x97a04ac0950612 0x1fbc61485610136 0x205c41087c9144e 0x9c0ae88e7012a) (w 0x3f9474189ab0852 0x4b44c485251146 0x112c44382ed094e 0x6ec035851712fe)) (q (w 0xc1434040279306 0x1e94513881b0c0a 0x9a04ac6690f42 0x262433480950382) (w 0x221c17684a7025a 0x1ac28b897f0896 0x1f3406940278376 0x184741886902ba)))) (q (q (q (w 0x3b8a04ac44b094e 0x2b14614860303be 0x1e843d187c9144e 0x10b42198665012a) (w 0x16e431f8cf5100a 0x25609c844b094e 0x3e22069c1d501e1 0xb520e0c7a3145a)) (q (w 0x2241d783670dee 0xf34069895b0d6e 0x1cc43b08785031a 0x25044ba81c10926) (w 0x1de401381390276 0x1f2461487a3145a 0x112c3d08a270ac2 0x5ac28b888712fe))) (q (q (w 0x4b44c487a50fd6 0xbb425385251146 0x9ca044c1bb00d6 0x1a042e086450502) (w 0x198c2ff86790c0a 0x206c61485610112 0x1e843d287c9144e 0x4b44c4897510d6)) (q (w 0x112c44382ed094e 0x228c28b897f0276 0x9c0dd806b0a4a 0xd8c0ba83828113) (w 0x1fcc4928a2714ba 0x87404d84e70fce 0x239c3cd86e505ae 0xcc402e815d02b6)))))) (q (q (w 0x18474189ab08ce 0x9c04a89830112 0x21ac0af813b0272 0x262429288a312ea) (w 0x221c17684a7025a 0x1ac28b897f0896 0x19a013c9410376 0x1c30b89e50216)) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644497448),(1,14227767361),(2,37782510914149167374114857),(3,16711589932),(4,118757994004561),(5,106115154387104),(7,12819325103),(8,14631403653),(9,4362510361),(10,729663412841750553),(12,14631403667),(13,14631403683),(14,309504959495711181206230114310),(15,16711581748),(16,1026937276159164516),(18,5704785945),(19,1121515617112612928),(20,435611277676267181671981431926452451090438),(21,1532087),(22,126035128763685774618337286),(23,2535541386516189096561751393378310),(24,102815276302364),(25,117108257234972),(26,8707732487688676220972),(27,1531274456545337363),(29,100616656592982),(30,8117526766917120065580),(31,720660612707876892),(33,2535548817783903243962089275228166),(34,88520954478620),(35,563000534916046884),(36,106113677393948),(37,1071982619758215270),(38,119860458881089),(39,37782658542144952042070041),(40,37178453904783913989587012),(41,68726255525973),(42,16711983206),(44,118757994004573),(45,136901345738792),(46,5111783783478795085451602202624102),(47,10920675176161690722321),(52,76169226542248058148978716),(53,14228652116),(56,1026942225370349596),(57,121510329843740),(58,117110136283164),(61,106115154255916),(64,14228562004),(65,2398315445104255696904),(66,79724056453164),(67,79724055724060),(69,77524495597596),(70,11879669925),(71,112709404557340),(72,959366238378139692),(75,12147957804),(76,100065759371329),(78,118210050842777),(79,2324550983508281131014),(80,3726679187790332502045),(81,11068393250537116868637),(82,1076464776828567727),(83,4612140932571649613856),(84,959367338091946117),(85,11678236816),(87,250083837610012928011340685340),(88,1121488672634765336),(89,65288746551240207293907040),(90,119859318120492),(91,29318849441099861742297108),(92,1657393388859007017),(93,1139532216055464069),(94,1135023664531472449),(95,69219120713224584116248620),(96,37782916814587378138382365),(97,563005482718371881),(99,10921337211904588062745),(100,1860043276791627798),(101,119695462494940364351602694),(102,562982392571469860),(103,3813588059839958942131059419214551631230189572),(104,9298185950424162115624),(105,15973441719),(106,93096586296262576963551285),(107,974901),(108,102816284008492),(109,12953575607),(110,12953575611),(111,12819292335),(112,959372284820365376),(113,408346816606203134717848882137094495977476),(114,7121285486197787639852),(115,12953575599),(116,8338892208197959377074),(117,842270997457535020),(119,12953575583),(120,1949886),(121,139103052759068),(122,12752134319),(123,126035128763685774618370054),(127,190),(128,12819325087),(129,111230473428303492751401001),(130,36176269269439748493924609624036497089239648960518),(134,84122639949852),(135,954868685393428505),(136,106115624263861),(137,238715522013962265),(138,117107988783132),(140,84122639835164),(141,99516071190556),(142,9335083945472763830368),(143,3578907065821666975769),(146,1581239),(147,117107988668444),(148,102814740275228),(150,139104932593728),(151,729666712316706881),(153,106115154387097),(155,1825605051164074658084740332044292),(158,614074481288101419881314230301),(159,1121522214451314790),(160,88521089064988),(163,102815008776220),(164,121506437898268),(165,563003282755493917),(166,104465887043750),(167,121506840666140),(168,963857191877664914),(169,1135023667216056444),(170,117659959255191),(172,7785381783651287769232),(177,120409073868828),(178,1076465325107781728),(179,4612140928722553643033),(180,121510330736668),(182,959366237305086017),(183,7859182254250924245088),(184,14228660308),(185,3800484175185682210836),(187,63),(191,106115422822553),(195,2150123604822501335320604474130436),(196,16040452198),(197,136904768168032),(199,118211795402848),(200,106113677860892),(201,88520954880028),(202,106113677795356),(203,88521089130524),(204,15369789542),(205,106113677910044),(206,88521357598748),(207,202317387661329),(208,2031656),(209,121510733455388),(212,1017933926604660917),(213,121510732496924),(214,121509792972828),(215,88520417607708),(216,88521357131804),(217,15385147562958698946601),(218,103),(219,990879889287708700),(220,990879889287643164),(221,136902083256384),(222,139103053766684),(223,990879888884989980),(227,139101106503708),(228,563017030409404452),(231,1117018613817426073),(232,2039977),(233,125906229420180),(234,12819325111),(236,121510330146912),(238,1117009266021408789),(244,2324550987356571828230),(245,1585320401322614801),(251,869295344537821337),(255,106115422691372),(256,1031440325292630162),(257,106113677910112),(260,614077502901971453869552664712),(263,986392784549593116),(264,4612140917728041345065),(265,1657384043010170897),(266,106113677860960),(267,106113677795424),(268,15973490875),(271,1581243),(272,12953395353),(275,1031439775671165030),(276,454910295568457773),(280,1860055370077528117),(281,4612140935320428716068),(282,70126147164367078200500387),(284,238),(287,3579082699059235029000),(290,983017480915911197966488092676),(297,1062975420436734133),(316,125905155432492),(321,4612172460517820334109),(322,106115422937242),(334,100616522457190),(336,70126036357782601903390822),(337,563005484933242965),(339,4612172460518827106333),(344,16711360608),(352,106115154313260),(355,7464194143701107442617580316196870),(364,102816082649132),(365,102815814148140),(366,103367511445549188005748767),(374,136903762026592),(376,34564086254850300066258477625709207596),(379,792727003912568876),(380,76170481051454408871673953),(382,106114550341785),(383,1062946280089681964),(384,2068993960362527685788170719436804),(387,4612122918173140164633),(388,202317387923503),(405,1878069770868596777),(416,963886878691082305),(417,10920927390936103985169),(421,158471136067117589551607054342),(422,1474612),(424,1393928619754375390240381297546493832613494790),(425,106114751733804),(426,97318121644076),(427,106114751537196),(429,106115087376412),(441,37782732329137192617648157),(452,1603336998385721385),(461,139098422247448),(462,1333121018059104294),(470,15385039467768931753989),(472,1657385142790234153),(474,16980418604),(476,107606942294677603977175060),(477,106115086319644),(482,139100503080984),(487,1585320400852877341),(510,139104127590444),(512,115461003173990),(521,130307497500716),(525,3726634162789175033876),(527,56494238589368225162860045810008236038),(528,102816619552812),(530,995408229403279404),(533,106114751643692),(538,118790096313830843708096548),(539,13134644785965663854597),(544,105556404969513),(545,3579060210200840937501),(547,1026926274868027437),(548,136903761535072),(551,1753287),(552,1031441426414854188),(554,3726679187790332502041),(555,104466155331628),(556,119311307055200),(560,1765436344710070278),(565,136903627808937),(568,120407396073604),(571,1026913085091373101),(572,107605466447052119063502884),(575,128452353245149422426816524),(586,117112149655684),(587,16711868512),(588,3345258796717459895782673628447339088464445444),(589,463926290916220973),(598,175928370536465),(606,8707894651364685422636),(610,1139541012483850284),(612,12885426234),(616,1441205211434975261),(625,95668317397088),(634,125358956970084),(647,124258908299411),(654,119311441272928),(660,1117012018962530401),(661,7969817690944050552985),(662,968380035307593881),(668,124834135071054884078067732),(679,1387164214527172653),(686,990910679237263456),(693,120960775880800),(700,9298154428528259072097),(707,13577938670708035428397),(712,202317388062768),(725,16711852128),(727,56494339996465087726845322879498846214),(734,2804112281281264459785),(745,4612172457768638652436),(763,7010586999660775391376),(765,16711630906),(772,1044959371652808806),(775,131407277252710),(776,131404995551334),(777,136904835407974),(779,136904835899494),(788,29015916919841163728584713),(796,131403519107230),(813,7010587004609315938448),(819,1135012122008674428),(821,1648378493627318318),(822,7121267469050499432550),(823,1333094629780037670),(827,262470491963644302907209203716),(834,1783485382601162818),(882,14647012050793696116740),(885,59243416382305122873606277),(888,13134644787066249257001),(890,3481897),(891,208915598368813),(893,15237708729900702588978),(902,124258908299445),(903,128451984121095870547787811),(908,1139547061073256666),(916,3449113),(917,68726255165481),(918,15237560108916392214578),(923,3547421),(925,1441205211435065375),(927,106115154444432),(932,4095460943027895402502),(937,3449129),(945,3416365),(947,3481901),(948,3547437),(951,2398315446753187594260),(956,3383611),(960,563000534916046868),(961,563006585048694843),(970,3187055),(975,8412688192243149996169),(979,1711436584387452957),(981,16711491686),(992,3449173),(996,3383639),(1003,3481969),(1014,13135468948546837192740),(1015,3514721),(1016,1026909785281298532),(1022,3449189),(1032,864780198695960640),(1033,563005485268312089),(1039,136350314676356),(1044,1134996176338190460),(1049,16980574236),(1050,990909029164671124),(1056,1523770),(1066,14647012061241271173124),(1067,136904499855463),(1070,120409074065540),(1076,2150175607069896720337866078683142),(1082,869297544366342288),(1083,62870636617056572025176197),(1085,1333090231464960005),(1086,1657393387718156329),(1141,563000536325267497),(1148,68725584338964),(1159,1441205211434917917),(1183,486442090432405529),(1185,436899745752285216),(1200,1441205211434917905),(1213,119860459208768),(1224,3023145),(1225,1328622920084013102),(1226,3984933595476148912153),(1233,16644784332),(1278,175926223028269),(1279,8449581680390569140357),(1280,563009333559164957),(1282,3416373),(1283,208915598770235),(1284,3449141),(1292,3481957),(1296,2398292924906760044552),(1301,16711852185),(1302,3416445),(1307,169328750534676),(1308,3514709),(1311,1387164214124494889),(1313,106114751733918),(1324,3578907063622308175897),(1326,3547445),(1328,2072685),(1331,1441187617638162457),(1332,104465887043734),(1340,136904768659609),(1341,1914065578512121881),(1345,4612235513112968929309),(1348,1031424932129742981),(1353,14020088513049668526157),(1356,125908175700070),(1357,16711868629),(1359,136903493329049),(1367,14631403698),(1369,16980410413),(1374,990912329042010260),(1378,3416421),(1381,454916894382989353),(1383,37783433354926297895436300),(1404,16979435613),(1413,454910295165706265),(1420,1711436584656273453),(1430,1387141124380196884),(1439,196266382737444),(1443,12618104422856248696854),(1457,124259244089522),(1469,1387141124380270633),(1479,104465886945443),(1485,16711868569),(1487,1531279404482338836),(1489,1603338098971156525),(1491,3726679198786791055389),(1493,1603340847750488100),(1494,1603340847884836949),(1495,9297983254902872915992),(1496,32644723678169042738511897),(1519,563009333223882800),(1520,563017030879019056),(1529,1531291499445788692),(1536,124258908332215),(1547,563000536660877337),(1551,1441187619047579689),(1564,208915598639149),(1568,1026913077574344741),(1590,4612100396326310027293),(1613,175926223028265),(1615,2398355981899552628777),(1622,1333091880732491801),(1625,76171514163677233965932569),(1633,127246194837948621918511112),(1654,3300661392367683694741657975685453377106477062),(1662,4612140911130032021512),(1675,195720251220004),(1678,2031809),(1691,1441187618846269481),(1696,100617461989524),(1697,12282405012),(1700,1333091880732508165),(1703,1603340847750127651),(1711,89471357796391453502808072),(1715,136351724232836),(1750,4612235513113439019053),(1754,4612122914324446879769),(1765,139104865722396),(1768,1441187617906696224),(1782,3984951634066866995220),(1790,972861642083934217),(1795,990910679572963476),(1798,202864257794080),(1803,237708969987889299084955287558),(1815,563003285439946777),(1824,16980484301),(1825,106114214789265),(1832,202317522280496),(1845,12618104422856248696902),(1861,563017030409257008),(1865,10920927384338698674214),(1875,104465886920851),(1876,13134568224770857803817),(1878,13135468944696331903012),(1883,175926222757905),(1886,968391031162069145),(1888,1441256888481456169),(1891,8338788606713825362083),(1896,109413689352324),(1910,125908712857797),(1917,139103053717686),(1934,8412688192238989238404),(1959,11068816619138860818468),(1962,968382783818195111),(1977,815249400431583365),(1987,50583239565331),(1995,37783433323401100503883788),(1996,11363649245406598373396),(1997,8449599694786998206597),(2001,2072781),(2006,6087718304690961907720),(2018,138555109965933),(2040,1117014211944939548),(2054,990910679573217413),(2056,125358017388681),(2061,1657385142521962537),(2071,139099495530524),(2097,7969754636150751002769),(2100,102761830983068565259853837),(2133,16980287584),(2137,1387155418031357981),(2138,1387155418031431685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c261850f0541 0x1ac28b844f0332 0x5e01386170376 0x24940818991018d) (w 0x10fc09f805d04f2 0x149445182ed025a 0x17601381bb00d6 0x185c0cc82350c11)) (q (w 0x1ac28b844f004e 0x38409f40618376 0x6ec035843f00ba 0x5c408405d804e) (w 0x34a00bc06100ba 0x5c4c1405d8cc6 0x239c4c484c90186 0x5e09680270f56))) (q (q (w 0x40c2208cc31035 0x19400b834d000e 0x9c4a087ab11ce 0x1ac29282ed1146) (w 0x5e355812d0376 0xb6c05a81630785 0xcc03984f0804f 0x19e0d18abc80c3)) (q (w 0x2261288b3f1d51 0x13aa00bc017130d 0x25622c803300e6 0x105204dc0870371) (w 0x10b423f40b58322 0x1f6327855900fa 0x2aa026c04d12f5 0x1fb2063c0ef01ce)))) (q (q (q (w 0x211452e80d38ffa 0x282406940e19096 0x360068f1c81a7 0xd613c84130069) (w 0x1234241887705fd 0x4d40c74085810a 0x2ee2c080ba81cf 0xbb2081c0130699)) (q (w 0x1b344ab8647127e 0x4bc1b4869f201a 0x94035815706de 0x2554081836d07f2) (w 0x2552085c10306d2 0x40c085800706d2 0x9405d806a8217 0xdb41b7812f07f2))) (q (q (w 0x2ee081810b02ae 0x150c1b4830712ad 0x76405d81030216 0x4bc1fc802500d6) (w 0x42c0ab836d06de 0x1c4aa40bb8206 0x40c1b480bb0217 0x1f6250807c8177)) (q (w 0x3c2081c593168d 0x51c1df412d81b6 0x3e8c0de84f4825f 0x1d401041398d9a) (w 0x404097411b8236 0x4fe00389ea8277 0xe320adc36912a1 0x46e0ad83f90236))))) (q (q (q (q (w 0x13d20adc4a717c1 0x7541d0415d82d2 0x3dcc5c787f082bf 0x50e534814306d2) (w 0x1aa407888570c1d 0xf1c0a18369073e 0x46c15881ed0806 0x50e4f5813f067e)) (q (w 0x1fbc51583cf0005 0xac40a181ed0f22 0x250a0a1c9eb0236 0x1e9c4f6859115f2) (w 0x46c0f2813f067e 0x1e3c51687d70b56 0x840f284070f16 0x46c1fc81431162))) (q (q (w 0x25444f5813f067e 0x4fe1ac80c68237 0x31a0a1c2171c85 0x10ac39f416b86ae) (w 0x5d6160819b032a 0x2542088c0db0221 0x4944c1418d824a 0x2aa08dc9510236)) (q (w 0x1fc20c7c875028e 0x23c0df41b98116 0x87c420416982d2 0x70606380fe8377) (w 0x4b20e5c42b0829 0x22c2096c67d0cc6 0x46c49a80130562 0x27ac0c681d79306)))) (q (q (q (w 0x2e6c22189d483b3 0x46c49a80131162 0x27220efc18d1306 0x27ac0ec81df1456) (w 0x46c49a80131162 0x4e609c818d1306 0x77e02482c112a1 0x78617680730ad5)) (q (w 0x7be64d802d0f15 0x75e4f581df03ad 0x6dc0df81290371 0x45409387f08373) (w 0x418c32d41158372 0x10540b5840e824f 0x22c20efc19102d7 0x46c49a81df1c5e))) (q (q (w 0x4e44f681d71392 0xb6c17c41f19306 0x4a42bc8425010a 0x21c0df803f02c6) (w 0x7c40388114810b 0x20d402082f680e3 0x53c0a081970fe2 0xb6406c83c106f2)) (q (w 0x6540cd842b0156 0x260c06e845700e2 0x68c27a404183e2 0x1c60f88169037e) (w 0x150c3b686fb0135 0x1c40768781146e 0xd841e380c7010e 0x24d4020896b0d6e)))))) (q (q (q (q (q (w 0x260c09c89ed0236 0x6540e0404181fe 0x212020c9830082 0x7bc05588f706aa) (w 0x22141e38101001e 0x75c09c89ed1336 0x104001811b126a 0x5e428f815480e3)) (q (w 0x21401f80c50302 0xb64212409b810e 0x58c0a385790156 0x22c42e857881b3) (w 0xfe01f83bf091e 0x26c06c80f50155 0x1baa045c03f028e 0x10841de80ab05e2))) (q (q (w 0x121c241808b06e2 0x51c0a485790fe2 0x6e401f81630252 0x4c458813900e2) (w 0x75c020811b126a 0x4343f8403f8062 0x22c4018803f0232 0x46c49a80410026)) (q (w 0xfc021896a807f 0x4e44f688850006 0x46c49a804103ae 0x19c0b484f48007) (w 0x22c400185250066 0x46c49a80410026 0x2ac21089508007 0x22c40018193033a)))) (q (q (q (w 0x46c49a80410026 0x75c4428042807f 0x25ac08d89350082 0xfe09c89ed007e) (w 0x254406f80a501e1 0x1494033815d1c0e 0x2ac01f89c90066 0x22c40018193033a)) (q (w 0x46c49a80410026 0x3b1c3f8400393d6 0x2ac34d869f02b2 0x1e7c037806d057e) (w 0x340bd8181028a 0xfe06e83bc801b 0x124020c0dd081d 0x206402e85868087))) (q (q (w 0x2214066802d12d6 0x254409c89ed1336 0x24d40018c4111ee 0x28ac4f540678236) (w 0x4c45880671392 0x19e08d89351306 0x1b602484490ad5 0x150c0368cad1161)) (q (w 0x282437a88450d8a 0x25ac35b8b7b0ee6 0x27b43238043067a 0x24d462088f70272) (w 0x27ac03380030236 0x19a40e682c680cf 0x161c73589fd080e 0x112c3c587cb1032))))) (q (q (q (q (w 0x191c19f87ab01ee 0xc06b899b110a 0x24d4009813913da 0x2544033803b0236) (w 0x27244c1802113d6 0x2cc06f81268043 0x11401984591c0e 0x8400980731162)) (q (w 0x24d403381251306 0x103a010c9510236 0x75400280170322 0x38bc02388b112d6) (w 0x254409c89ed0aa6 0x24d462088f70042 0x2652002c0030236 0x28ac32388b1067a))) (q (q (w 0x23dc010813913da 0xc08d89351882 0x164f580051392 0x42d412287030209) (w 0x212c16e8a5d0ed2 0x1b1c4fe84ad1f0e 0x260c2598647088e 0x206445881330076)) (q (w 0x3dc717878b0f96 0x35c4cd88850aa6 0x24d409c89ed0006 0x1401089510236) (w 0x16440ed8e0c808f 0x29e43238447001a 0x4e44f680030a4a 0xcc4a880050042)))) (q (q (q (w 0x24d44c180131162 0x27ac02389c90236 0x4d414380c88007 0xdc40ea815f073e) (w 0x2e0058950801b 0x2ac0a882971d4d 0x2c0ca819b0bee 0x254409980db1536)) (q (w 0x11c4e4800313d6 0x5dc0f74003800a 0x266c4428a2b1392 0x4c458813913da) (w 0x260c4f5811b126a 0x157c60b400591ee 0x254409280048017 0xcdc4348372800b))) (q (q (w 0x1eac32286350692 0x254401d82a71286 0x27b42ad899b110a 0x22c400181ed0272) (w 0x46c49a89830026 0x27ac0ec8005094e 0x6b40084003831a 0x1cac47d40058356)) (q (w 0x18a2010c0030562 0xacc33d81c30626 0x1d4440c8407073a 0x193419582110f16) (w 0x23ec023c339049a 0xd3404b82b1130e 0x860ab80030042 0x27dc033c0f30d99))))))) (q (q (q (q (q (q (w 0xd32010c0210562 0x22d4003806d8e56 0x5c266802502a6 0x10a41a28bb080df) (w 0xf445a8fc5047a 0x5c03a80070726 0xc037806b00e6 0x4c39588b6807b)) (q (w 0x5c001803d069a 0x22da01ec02100ce 0x9402340718736 0x11c001408b8006) (w 0x210476083bc808f 0x1d8c35b822d0f16 0xe41758acf002a 0x6fc1c8807708ee))) (q (q (w 0xc3268339049a 0x29ec42340158176 0xe6326824d140e 0x3c3b18f4f0779) (w 0x6bc20380ab0f16 0x210400a81db0362 0x193419c824d0072 0x2ec03a80730006)) (q (w 0xf4045806b008e 0xc00b872b069a 0x2f42d589f6801f 0x8400b8067001e) (w 0x1d405d838c801f 0x226400988e1021e 0x3e00788e70042 0x8e42b5816501fd)))) (q (q (q (w 0x10bc0288dac802b 0xac44ec40218c9a 0x28e40838b9f0073 0xc12890b30eea) (w 0x42ca01ec00f069a 0xf4035404784a2 0x1460368002807b 0x1a4c26d85430029)) (q (w 0x41c28e842f0baa 0x286412887751472 0xc1a680470ee6 0x56035803d001e) (w 0x30e442287fd0711 0x41a420d403d8abe 0x22023c42f0966 0x198c194867d09c6))) (q (q (w 0x276428e823901fe 0x28e440d82eb008e 0x200c40087fd0ed2 0xce4321824d0712) (w 0x1ac00b800f012e 0x2600a82b10006 0x1c41cd803d00dd 0xc0358009004a)) (q (w 0xaca004c017001e 0x1d4400ac4071bfa 0x25c126832b0f16 0xd14395834d0246) (w 0x2400b800308b2 0x42ac51589f6807b 0x210201ec009007a 0x1f5c503867b00ba))))) (q (q (q (q (w 0x299c3c5878f145a 0x16ac1a288b512aa 0x24001803d0c7e 0x27da007c00f002e) (w 0x3c00485ab2156 0x7c00980b08013 0x3e00488e700b6 0x23ea01eca2b00d5)) (q (w 0x82004c009001e 0x3e2af8a830d1e 0x255422480590545 0x864ab80450072) (w 0x1b1c42287fd1759 0x844ab855f0c7e 0x864aa818b0c26 0x201cc13b01d5))) (q (q (w 0x8415480458562 0x264035402180d6 0x1fe40068840808f 0x1eac2178bad0f06) (w 0x1c415480010c7e 0x841a08047004a 0xac44aa400d80d6 0x34279803b0043)) (q (w 0xee0018009002e 0x1ac01284971169 0x5c0018009001a 0x114010400d8076) (w 0x1ac012839b0552 0x36004800d002e 0x2415485ab0341 0x25c45a4009801a)))) (q (q (q (w 0x2c2c471400d800e 0xee0ba89568043 0x116004804902d5 0x224420835f007d) (w 0xb9c165842f0452 0x193412b80d30eca 0x24c20f403f867a 0x133c2a584990e5a)) (q (w 0x3e6454986c50212 0x29743b48a39108a 0x200c40087fd0462 0x35c21783890ff2) (w 0xd8419e864d04ae 0xac403840478d6e 0x17615888aa80b3 0x16402e803f0161))) (q (q (w 0xd3402280090006 0xfc5858002807f 0x19467e4059869a 0x1644e7805d867a) (w 0xfc1a680450006 0x23f40b388f080b3 0x114001803f00b2 0x11c001403f869a)) (q (w 0x23ec00480431082 0xd3401f89f7139a 0x4441dd403f808a 0xfe004803f06f6) (w 0x10e004804903c2 0x15740b784812021 0x12422c803300c2 0x17445a404780e6)))))) (q (q (q (q (q (w 0x10c47d89f7008e 0x1140048003069a 0x16ac4aa4043807e 0x2401f80430222) (w 0x94431f80c0807f 0x1161a681710087 0x114023c12511c5 0x255a022c0090006)) (q (w 0x240228049824a 0x32cc0384045807e 0x20415886a9001e 0xfc0018045000e) (w 0xc021834c801f 0x1ff45d5404391f6 0x210435b86c5108a 0x93432682150082))) (q (q (w 0x24001800d116a 0x1ff41dc40418abe 0x157c36288450f82 0x3f1435b89cd01fa) (w 0x24001821f1082 0x27dc4e680430082 0x16ac01f800f11f6 0x3c68e8008801f)) (q (w 0x3fc0a180c6801f 0x18e2007c00f0012 0xfe207840d0406 0x1061a6813d1399) (w 0x10e47d81130699 0x10541ab8ab3001d 0x3e00480c7042e 0x24007803f01e1)))) (q (q (q (w 0x238c39589568013 0x3e4aa801f0006 0x1da418885bd05d5 0x78c252839d0566) (w 0xa0c47587511096 0xcac1088b19014e 0xfe12686430aa6 0x1ac02d8acb000d)) (q (w 0xd1401f800c800f 0x2504003806b13ee 0xc004800f11c6 0x21542c98684800f) (w 0xeb45a3837f0fda 0x1d443e48a05158a 0x4d41438e930e9e 0x2740af839f13b6))) (q (q (w 0x94406b866706e2 0x2eba007c9a5111e 0xe9421a81350206 0x1cec14383c708c2) (w 0xab464d84ad1a6e 0x1f2437a8a190f1a 0x3543b687731412 0x27dc1a2800f0bf6)) (q (w 0x1cac0a9888f134a 0x2400180d704a2 0x1e003801700d6 0x1c1a68acb0019) (w 0x1e03580090006 0x1e00380d10011 0xe2007c6630761 0x934119403f8326))))) (q (q (q (q (w 0x5c0048003001a 0x1e3400a404580a2 0x3543b98a090dea 0x1494128803300d2) (w 0x564fb83450006 0xd0c7288313019d 0x4d45d7836308a6 0x3ab468b8e930c82)) (q (w 0x34c3eb817d147e 0x1f245028ac50ea6 0x1e3c076802300ae 0x28843c4878b0f1a) (w 0x223c0f684d10ede 0xd1412880d7116e 0xec40f187488047 0x206c4b08c9b080e))) (q (q (w 0x190c05780d30f1a 0x14941a28023002a 0x22dc4d2888f13ee 0x244ab893b04a2) (w 0x2a7c4fb40158006 0x22dc0038017002a 0x28ac47d4015808a 0x1e00a8899000e)) (q (w 0xd3400ac0bb0121 0x8e012806b0026 0x5c0048003009e 0x540a94033800e) (w 0x2624009893b02ae 0x2624004800308aa 0x23ea00ac033000e 0x4c470803380b6)))) (q (q (q (w 0x1c00a804591ce 0x34c40d8590800f 0xd3412886cb0c62 0x561a280030012) (w 0x1a027c1d5041d 0x360068017002a 0x3200ac107016d 0x5a006c0071566)) (q (w 0x71a011c00d0046 0x8c0508017004a 0x5c00480070006 0x2e9c00f400d801a) (w 0xc01e902f00b6 0x239c00480071132 0x34022800d11f6 0x464086881e800f))) (q (q (w 0xaa40e881a0801b 0x4fc05a4007800e 0x252a00fc191081e 0x215c47d40239456) (w 0x7e003801f007b 0x255c51580531295 0x682022c1330342 0x21040b981070046)) (q (w 0x7c001813302fe 0x7e01e8007069a 0x1ff44aa881b0259 0x190c5d1833d094e) (w 0xd34003800910ae 0x7e001801f0552 0x240038ab30089 0x7e00f80330006)))))))) (q (q (q (q (q (q (q (w 0x1bc43fe881b0171 0x8e154885713ee 0xc0048ab3003e 0x87c24d8840803f) (w 0xf60018007069a 0x103420a8195018d 0x31c0cd840e808b 0xcc02283591486)) (q (w 0x21a423588ac80a3 0xc242d080810cca 0x14c03e82130cf2 0x21243eb87ef094e) (w 0x22dc3d3855b108e 0x190c45a88a5109e 0xadc08b8d4080af 0x2a45c7814d1052))) (q (q (w 0x255c65989cf01b6 0x15c0d086a91026 0x2acc01180510066 0x24003801f007a) (w 0x1eac023401f8006 0x7c00380238342 0x27dc00180c30067 0x1c0dd834d1566)) (q (w 0x11e11489ce807b 0xcf402386b702b5 0x28ac10f88410c86 0xd340038009007a) (w 0x11e55980330006 0x21ec02f82cd0601 0xbac1738479073a 0x1d9437a8a191a9e)))) (q (q (q (w 0x22dc2a780d30ee6 0x30c19e864304ae 0xd340198ab3008e 0x1c0dd8003003e) (w 0x1460a589ce808f 0x1442aa81071bd9 0x95c0048a2b0c86 0x47c45b40518006)) (q (w 0x190c12b80e10f4e 0x11c01e8ab300a2 0x24001834d0066 0x53430780f0807b) (w 0x27dc354895701b6 0xf400f80071566 0x19ac3ca86fe808f 0xb9c21b82cd00fe))) (q (q (w 0x21142dd87690ffa 0x1bdc0e48f971096 0x129410c88410d6e 0x21f410983b1001e) (w 0x2042a981b31032 0x93401e801f000e 0xc019833d0c86 0xd6a007c009008e)) (q (w 0x1c00780751a86 0x240238a01007a 0xcc19e80030c86 0x6f40ba84c4801f) (w 0x3c00386cb0d9a 0x7e00780070076 0x62407782fd0395 0x23ec42b823901fe))))) (q (q (q (q (w 0xce00780070442 0x41c2aa8a611bd9 0xd34019894b04a2 0x1ec00f80090006) (w 0x8a00fc007001e 0x8444f4023836a 0x1c09280030552 0x1c1a6802302e2)) (q (w 0x7e0038049003e 0x1c36681251df5 0x255c06d840c8043 0xea011c8fd06a6) (w 0x7c0108007001e 0x22dc011825114b2 0x1c00489f71456 0x7c010893b001e))) (q (q (w 0x444085401f8006 0x7c003800f0043 0x1141a98898803f 0x8e007800703be) (w 0x7c00480530005 0xee0ff88408067 0xebc05681850695 0x3c41fc83c7018e)) (q (w 0x3a2c18486790cc6 0x6845158879094e 0x211c3eb883f0ef2 0x156c001863f0d8e) (w 0x1adc003800f0012 0x1c01d8361003e 0xd2a019c033001e 0xc245ef85a9038a)))) (q (q (q (w 0x1f5c3f781eb0b42 0x1b1c4238849094e 0xd34019884f0c7e 0xc007800707f2) (w 0x7c00480230ab6 0x1c06181ba8047 0xd340118003003e 0x3bc21580448047)) (q (w 0x66c215840c8067 0x3c0038033081e 0xd7c06e83be8067 0x60c2e983811082) (w 0x212c52e8737034e 0x79c2ad863f0d8e 0x24001803301f6 0xd34011801f000e))) (q (q (w 0xe003800f0042 0x67a003c16d1021 0x58c4d14009868e 0x340df81b7011e) (w 0x1304600400f8062 0x862f78002803f 0xa011c4130005 0x1c64001403384ce)) (q (w 0xf622880028077 0xa022ceed0005 0x2fc001404793fe 0x14610080028093) (w 0xa029c6170005 0x15400140578332 0x166544800280ab 0xa02dc2530005)))))) (q (q (q (q (q (w 0x12f4001405d9532 0x1861da800280bf 0xa034c3fd0005 0x12c001406b83a6) (w 0x1b67cd80028097 0xa037c11d0005 0x89c0014071839e 0xe01a800280ef)) (q (w 0x1a01ac49500ed 0x130c0284007822e 0x15c03a870d0726 0x134011802080a3) (w 0x4ac0034021808a 0x35040f28fac800f 0x22d41a2806500a2 0x1e00389870342))) (q (q (w 0x1aa022c0570351 0x39c025404d80ea 0x19ec0d2866302c2 0x1ca43eb82e90d8e) (w 0x1e343c78763145a 0x1340f28a670f16 0xd143238065127e 0x844c381a1116a)) (q (w 0xcc14e823b0596 0x1141b48057000e 0x35040198034800f 0x27dc003812300b2) (w 0x1544aa834d1a3a 0x2540398048800f 0x4c4c3402188b2 0x16c03b4033916a)))) (q (q (q (w 0x125401e801a806b 0x359c350801b8982 0x494019403d80be 0x2aba022c00712aa) (w 0xec01a40499c82 0x11402b834d0352 0x49400b404b92aa 0x1141e2804b0026)) (q (w 0x42009c05512aa 0x1a8400d805f0046 0x4602b8371003e 0x129c5f086310079) (w 0x442083450d6e 0x4400b805713ee 0x4a00fc9551a3a 0x7442040218042))) (q (q (w 0x222c4d089f70002 0x4400b801f0042 0x4668e8955000e 0x33200bc02b12a9) (w 0x27dc00088410492 0x25540088007002e 0x359c00d805c800f 0x15c034805f12aa)) (q (w 0x4840364011800e 0x6e02486d0802f 0x1741ba801708e1 0x4c260856f0802) (w 0x2d8c0238ed0802f 0x15c75e8519097e 0x12401a401d8026 0x7e003801706d2))))) (q (q (q (q (w 0x406c2d3863719d9 0x1fbc2ac80630b22 0x250c04187530fae 0x7b43c6878f0f22) (w 0x129c19e8249121e 0x5c01d86c88043 0x847f88955000e 0x222c35e8125130e)) (q (w 0xd3400089d91342 0x44003801d099a 0x5c0378955003e 0x1e009800712aa) (w 0x4c003805314f1 0x460d68018800f 0x4e1b883d1041d 0x14a407886111ea9))) (q (q (w 0x10ac33681f70a56 0x4cc003840b06ae 0x5e4aa80db0322 0xdc429683d101d1) (w 0x273200cc00700ae 0x7645a80071b6a 0x3c40f804f0021 0xc0984011804e)) (q (w 0x63c094842b010a 0xdc42108285025e 0x76c00989a307a2 0x194420823f0016) (w 0x22d401981dd003a 0x154c1a689550002 0xe4fb8007139a 0x3944208c6d002d)))) (q (q (q (w 0x27dc2a9834d12aa 0x2e0018007139a 0x4a404680c50411 0x13c2bc8487010a) (w 0x21c00683bd077e 0xe4018803f001e 0x7b41a8400d86e2 0x32009c553020e)) (q (w 0xbc420801303aa 0x222c001800b130e 0x255400089cd1342 0xe4fb8007069a) (w 0xdc400780050021 0x1a0431a8992800b 0x18a470b82c71abe 0x222c00288411a6e))) (q (q (w 0x76c00389cd004a 0x25540008345080e 0x23e47c38676800b 0xab431a86450482) (w 0xc54188867b1a92 0x157c75b878103d2 0x326c0e18005020e 0x1e2c3a88819080e)) (q (w 0x261c0198345005a 0x268444580031a3a 0x25540008007139a 0x27a001c9f7069a) (w 0x307c33780090386 0x1e2c3a888191ba2 0x261c32380cd01ee 0x27dc00182491a3a))))))) (q (q (q (q (w 0x1c4e689a11116 0xe1a689550002 0x20cc001400580c2 0xaa445a80430013) (w 0x2e00289550002 0x61c2d782890e1d 0xecc31b8079030a 0x10c409b82e705ca)) (q (w 0x135c26e80a30d26 0x1d9c29c8bf3006e 0x1dd43b987791472 0x41c2aa8b2d0eda) (w 0x6442083610012 0x2684445833d0016 0x141248007139a 0x261a689550002))) (q (q (w 0x42437282cf01c5 0x372c00d400b81f2 0x25540018371009e 0x18dc00585ae801b) (w 0x164425680290196 0x28e43b387d70f1a 0x1dcc50483c90796 0xd845bd8c9f0eea)) (q (w 0x2684445800d1082 0xd341248007139a 0x400489870672 0x261c00a800512aa) (w 0x400389cd0012 0x6002834d12aa 0x4033802b0081 0x25540038003000a)))) (q (w 0x9403888b48003 0x1c4e68d1d130e 0x1544aa800106d2 0x36a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h30 h36 h44 h52 h56 h58 h60 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2616 u52 52)⟩,⟨⟨(R Z272 u5 5),Z3925,(R Z272 u5 5),(R Z272 u5 5)⟩,Z914,(R u101 Z1932 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,Z1129,(R Z2194 u44 44),Z3373⟩,⟨⟨(R Z598 u92 92),Z4072,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2372,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),Z2682⟩,⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,Z964,(R u36 Z2022 36),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z481,(R Z4017 u27 27),Z481,Z481⟩,(R u71 Z1169 71),Z2261,Z3433⟩,⟨⟨(R Z651 u69 69),(R Z4097 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,Z866,(R Z1759 u100 100),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z363 71),(R Z3963 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1017 u92 92),(R u121 Z2096 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,(R Z4035 u27 27),Z520,Z520⟩,(R u56 Z1198 56),(R (R Z2325 u111 111) u125 125),Z3477⟩,⟨⟨(R u7 Z707 7),(R Z4130 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z2503 57),Z3710⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3904,(R u36 Z159 36),(R u36 Z159 36)⟩,Z894,(R u37 Z1873 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z421 65),Z3981,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1075 u69 69) u117 117),Z2147,Z3319⟩,⟨⟨(R Z567 u28 28),Z4054,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1242 57),Z2349,Z3525⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,Z1589,Z2577,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z797,Z1640,Z2621⟩,⟨⟨Z289,Z3929,Z289,Z289⟩,Z918,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,(R u7 Z1139 7),Z2205,Z3384⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,Z1322,Z2376,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,Z833,Z1712,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u71 Z331 71),Z3949,(R u71 Z331 71),(R u71 Z331 71)⟩,Z970,(R u36 Z2029 36),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z485,Z4021,Z485,Z485⟩,(R u71 Z1175 71),(R Z2270 u100 100),Z3439⟩,⟨⟨(R Z678 u30 30),(R Z4101 u63 63),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1447,(R (R Z2461 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z875,Z1765,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1022 u92 92),(R u121 Z2109 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z531,(R Z4040 u27 27),Z531,Z531⟩,(R u56 Z1202 56),Z2333,Z3500⟩,⟨⟨(R u7 Z722 7),Z4134,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,(R u121 Z2529 121),Z3716⟩⟩,⟨⟨⟨Z178,Z3908,Z178,Z178⟩,Z901,(R u37 Z1885 37),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z431 65),Z3985,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1100 u30 30),(R Z2164 u122 122),Z3324⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4058,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z1265 121),Z2356,Z3534⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,Z1594,(R Z2588 u122 122),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z801,(R (R Z1656 u94 94) u128 128),Z2639⟩,⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z943 u27 27),Z1957,(R u57 Z2925 57)⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u7 Z1146 7),(R (R Z2221 u111 111) u123 123),Z3390⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,(R (R Z1339 u94 94) u122 122),Z2381,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3853,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z847 65),(R u36 Z1727 36),Z2753⟩,⟨⟨(R u7 Z339 7),Z3954,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z995 u28 28) u52 52),Z2064,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z490,Z4026,Z490,Z490⟩,(R u56 Z1186 56),(R u37 Z2278 37),Z3449⟩,⟨⟨Z687,Z4116,Z687,Z687⟩,(R Z1471 u30 30),(R (R Z2485 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z879,(R Z1814 u100 100),Z2773⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1032,Z2126,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z541,(R Z4044 u27 27),Z541,Z541⟩,Z1213,Z2340,Z3509⟩,⟨⟨(R u71 Z736 71),(R Z4139 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1580,(R (R Z2562 u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3913,(R Z189 u100 100),(R Z189 u100 100)⟩,Z905,(R u101 Z1898 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z443,Z3990,Z443,Z443⟩,Z1109,(R Z2169 u122 122),Z3331⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,(R u121 Z1274 121),Z2362,Z3566⟩,⟨⟨Z776,(R Z4159 u60 60),Z776,Z776⟩,Z1600,(R Z2593 u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z316 7),Z3940,(R u7 Z316 7),(R u7 Z316 7)⟩,Z950,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R u71 Z1161 71),Z2253,Z3412⟩,⟨⟨Z637,Z4090,Z637,Z637⟩,Z1381,(R Z2406 u63 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),Z1737,Z2758⟩,⟨⟨(R u7 Z343 7),(R Z3959 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1003,(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨⟨Z497,(R Z4031 u60 60),Z497,Z497⟩,Z1193,Z2299,Z3469⟩,⟨⟨(R Z701 u94 94),(R Z4126 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1487,(R u57 Z2490 57),Z3675⟩⟩,⟨⟨⟨Z152,Z3900,Z152,Z152⟩,Z884,(R (R u36 Z1841 36) u52 52),Z2799⟩,⟨⟨(R u1 Z405 1),(R Z3977 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1051,(R (R Z2141 u44 44) u58 58),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z547,(R (R Z4049 u27 27) u63 63),Z547,Z547⟩,Z1225,Z2344,Z3515⟩,⟨⟨(R u71 Z748 71),(R Z4144 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1584,(R (R Z2567 u52 52) u58 58),Z3745⟩⟩,⟨⟨⟨Z261,Z3921,Z261,Z261⟩,Z909,(R u37 Z1912 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z450,Z3994,Z450,Z450⟩,Z1125,Z2189,Z3339⟩,⟨⟨(R Z593 u92 92),Z4068,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1280 121),Z2368,Z3589⟩,⟨⟨Z785,(R (R Z4166 u60 60) u63 63),Z785,Z785⟩,Z1606,Z2612,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,(R (R Z1630 u30 30) u64 64),(R Z2618 u52 52)⟩,⟨⟨Z284,Z3926,Z284,Z284⟩,Z915,(R u101 Z1933 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z456,(R Z4000 u27 27),Z456,Z456⟩,(R u7 Z1132 7),(R Z2195 u44 44),Z3375⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,(R (R Z1312 u28 28) u58 58),Z2373,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z821 1),(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨(R u71 Z327 71),Z3945,(R u71 Z327 71),(R u71 Z327 71)⟩,Z966,(R u56 (R u36 Z2023 36) 56),(R u57 Z3013 57)⟩,⟨⟨Z482,Z4018,Z482,Z482⟩,(R u71 Z1171 71),Z2262,Z3434⟩,⟨⟨Z652,(R Z4098 u60 60),Z652,Z652⟩,(R (R Z1391 u92 92) u123 123),(R Z2457 u44 44),Z3653⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z868,(R Z1760 u100 100),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1018 u92 92),(R u121 Z2100 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,(R Z4036 u27 27),Z522,Z522⟩,Z1199,Z2329,Z3483⟩,⟨⟨(R u7 Z713 7),(R Z4131 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1498 u94 94) u125 125),Z2511,Z3712⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3905 u27 27),(R u36 Z160 36),(R u36 Z160 36)⟩,Z895,(R u37 Z1874 37),Z2806⟩,⟨⟨(R u65 Z422 65),(R Z3982 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1076,Z2150,Z3321⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4055,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1244 57),Z2351,Z3528⟩,⟨⟨Z768,(R Z4150 u60 60),Z768,Z768⟩,Z1590,Z2579,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,Z798,(R (R Z1653 u92 92) u94 94),Z2624⟩,⟨⟨Z290,(R Z3933 u60 60),Z290,Z290⟩,Z921,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,(R u7 Z1141 7),(R (R Z2217 u111 111) u123 123),Z3385⟩,⟨⟨Z615,(R Z4078 u63 63),Z615,Z615⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2377,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),(R u36 Z1723 36),(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z991 u28 28),(R u56 (R u36 Z2030 36) 56),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,Z1177,(R Z2271 u100 100),Z3443⟩,⟨⟨Z679,(R Z4102 u63 63),Z679,Z679⟩,(R Z1468 u30 30),Z2474,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z876,(R u36 Z1773 36),Z2770⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,Z2112,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z535,(R Z4041 u27 27),Z535,Z535⟩,Z1203,Z2335,Z3501⟩,⟨⟨(R u7 Z723 7),Z4135,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,(R Z2537 u117 117),Z3718⟩⟩,⟨⟨⟨Z179,Z3909,Z179,Z179⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R Z2832 u63 63)⟩,⟨⟨Z436,Z3986,Z436,Z436⟩,(R Z1102 u30 30),(R Z2166 u122 122),Z3325⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,(R u121 Z1268 121),Z2358,Z3545⟩,⟨⟨Z773,(R Z4155 u60 60),Z773,Z773⟩,Z1595,(R Z2589 u122 122),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,Z802,(R (R Z1657 u92 92) u128 128),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z303 7),(R Z3937 u63 63),(R u7 Z303 7),(R u7 Z303 7)⟩,Z945,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z472,Z4009,Z472,Z472⟩,(R u7 Z1148 7),(R (R Z2222 u111 111) u123 123),Z3395⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2383,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z849 65),(R u36 Z1728 36),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z340 7),Z3955,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z996 u28 28) u52 52),(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨Z491,Z4027,Z491,Z491⟩,Z1187,(R u37 Z2281 37),Z3454⟩,⟨⟨Z691,Z4118,Z691,Z691⟩,(R Z1472 u30 30),(R (R Z2486 u111 111) u128 128),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z880,(R u36 Z1822 36),Z2796⟩,⟨⟨(R u1 Z392 1),Z3973,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1038,Z2135,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z543,(R Z4045 u27 27),Z543,Z543⟩,Z1219,Z2341,Z3510⟩,⟨⟨(R u71 Z739 71),Z4140,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1581,(R (R Z2563 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3914,(R Z190 u100 100),(R Z190 u100 100)⟩,Z906,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z444,Z3991,Z444,Z444⟩,Z1112,Z2170,Z3333⟩,⟨⟨Z581,(R Z4064 u63 63),Z581,Z581⟩,(R u121 Z1276 121),Z2365,Z3568⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1603,Z2594,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,Z809,(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z952,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z478,(R Z4014 u60 60),Z478,Z478⟩,(R u71 Z1163 71),Z2255,Z3424⟩,⟨⟨Z644,Z4091,Z644,Z644⟩,Z1384,(R Z2408 u63 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z859,Z1755,Z2760⟩,⟨⟨(R u7 Z344 7),Z3960,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1006,(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨⟨Z500,Z4032,Z500,Z500⟩,Z1194,(R u101 Z2307 101),Z3471⟩,⟨⟨(R Z702 u94 94),(R Z4127 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1490,(R u57 Z2493 57),Z3701⟩⟩,⟨⟨⟨Z155,Z3901,Z155,Z155⟩,Z887,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z410,Z3978,Z410,Z410⟩,Z1054,(R Z2142 u58 58),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,(R Z1231 u120 120),Z2345,Z3519⟩,⟨⟨Z758,Z4145,Z758,Z758⟩,Z1585,Z2568,Z3746⟩⟩,⟨⟨⟨Z264,Z3922,Z264,Z264⟩,Z910,(R u37 Z1913 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z452,(R Z3996 u60 60),Z452,Z452⟩,(R Z1126 u94 94),Z2190,Z3341⟩,⟨⟨(R Z595 u92 92),Z4069,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1288,Z2369,Z3591⟩,⟨⟨Z787,(R Z4167 u63 63),Z787,Z787⟩,Z1614,Z2613,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,Z795,(R (R Z1631 u28 28) u64 64),(R Z2619 u52 52)⟩,⟨⟨Z285,Z3927,Z285,Z285⟩,Z916,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z457,Z4001,Z457,Z457⟩,(R u7 Z1135 7),Z2196,Z3380⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,(R (R Z1313 u30 30) u58 58),Z2374,Z3612⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u71 Z328 71),Z3946,(R u71 Z328 71),(R u71 Z328 71)⟩,Z968,(R u56 Z2025 56),(R (R (R Z3024 u27 27) u60 60) u63 63)⟩,⟨⟨Z483,Z4019,Z483,Z483⟩,(R u71 Z1172 71),Z2265,Z3436⟩,⟨⟨Z670,Z4099,Z670,Z670⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z869,(R Z1761 u100 100),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1020 u92 92),(R u121 Z2102 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z525,(R Z4037 u27 27),Z525,Z525⟩,(R u56 Z1200 56),Z2330,Z3488⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1499 u125 125),(R u121 Z2516 121),Z3713⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3906 u27 27),(R u36 Z161 36),(R u36 Z161 36)⟩,Z897,(R u37 Z1879 37),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z424 65),Z3983,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1097 u30 30),Z2156,Z3322⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4056,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1245 57),Z2353,Z3530⟩,⟨⟨Z770,Z4151,Z770,Z770⟩,Z1591,Z2580,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2626⟩,⟨⟨Z291,(R Z3934 u60 60),Z291,Z291⟩,Z924,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z467,Z4006,Z467,Z467⟩,(R u7 Z1143 7),(R (R Z2219 u111 111) u123 123),Z3386⟩,⟨⟨(R Z621 u5 5),Z4083,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2378,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z843 65),(R u36 Z1724 36),(R u37 Z2710 37)⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R (R Z992 u28 28) u52 52),(R u56 Z2031 56),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z487,Z4024,Z487,Z487⟩,Z1182,(R Z2274 u100 100),Z3445⟩,⟨⟨Z680,Z4114,Z680,Z680⟩,(R Z1469 u30 30),(R (R Z2482 u111 111) u128 128),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z877,Z1791,Z2771⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1025,Z2117,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z538,(R Z4042 u27 27),Z538,Z538⟩,Z1209,Z2336,Z3506⟩,⟨⟨(R u7 Z725 7),(R Z4137 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1578 u27 27) u63 63),Z2541,Z3719⟩⟩,⟨⟨⟨Z181,Z3910,Z181,Z181⟩,Z903,(R u101 Z1890 101),Z2850⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,Z1103,(R Z2167 u122 122),Z3327⟩,⟨⟨Z576,Z4060,Z576,Z576⟩,(R u121 Z1270 121),Z2359,Z3563⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1597,(R Z2591 u122 122),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z803,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z306 7),(R Z3938 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z947,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R u7 Z1149 7),Z2250,Z3408⟩,⟨⟨Z632,Z4088,Z632,Z632⟩,Z1378,Z2389,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z851 65),Z1729,(R u56 Z2755 56)⟩,⟨⟨(R u7 Z341 7),(R Z3957 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z999,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,(R u56 Z1189 56),(R u37 Z2285 37),Z3456⟩,⟨⟨(R Z699 u94 94),Z4120,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1473,(R Z2487 u128 128),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z881,(R u36 Z1831 36),Z2797⟩,⟨⟨(R u1 Z396 1),Z3974,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1046 u5 5),(R (R Z2138 u44 44) u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z545,(R (R Z4047 u27 27) u60 60),Z545,Z545⟩,Z1220,Z2342,Z3512⟩,⟨⟨(R u71 Z742 71),Z4141,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1582,(R (R Z2565 u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3919,(R Z191 u100 100),(R Z191 u100 100)⟩,Z907,(R u37 Z1906 37),(R u56 Z2862 56)⟩,⟨⟨Z446,Z3992,Z446,Z446⟩,Z1115,Z2187,Z3335⟩,⟨⟨Z583,Z4065,Z583,Z583⟩,(R u121 Z1277 121),Z2366,Z3569⟩,⟨⟨Z778,(R Z4161 u63 63),Z778,Z778⟩,Z1604,Z2607,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z811,(R u37 (R u1 Z1677 1) 37),Z2675⟩,⟨⟨(R u71 Z319 71),Z3942,(R u71 Z319 71),(R u71 Z319 71)⟩,Z958,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,(R u71 Z1165 71),Z2256,Z3427⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1388 u92 92),Z2435,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1756,Z2762⟩,⟨⟨Z360,Z3961,Z360,Z360⟩,Z1009,Z2086,Z3158⟩,⟨⟨(R Z514 u27 27),(R Z4033 u63 63),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u56 Z1195 56),(R u101 Z2311 101),Z3472⟩,⟨⟨(R Z703 u94 94),Z4128,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2497 57),Z3707⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3902,(R u36 Z156 36),(R u36 Z156 36)⟩,Z891,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z3979 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1072 u69 69) u117 117),(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,(R Z1233 u120 120),Z2346,Z3521⟩,⟨⟨Z761,(R Z4146 u63 63),Z761,Z761⟩,Z1586,Z2571,Z3749⟩⟩,⟨⟨⟨Z267,Z3923,Z267,Z267⟩,Z912,(R u37 Z1914 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z453,Z3997,Z453,Z453⟩,(R Z1127 u94 94),(R Z2191 u44 44),Z3351⟩,⟨⟨(R Z596 u92 92),Z4070,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1296,Z2370,Z3593⟩,⟨Z788,(R (R Z1627 u28 28) u30 30),Z2614,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2620⟩,⟨⟨Z287,Z3928,Z287,Z287⟩,Z917,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R u7 Z1137 7),Z2200,Z3382⟩,⟨⟨Z605,(R Z4076 u60 60),Z605,Z605⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2375,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z830 1),(R u101 (R u65 Z1704 65) 101),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,Z969,(R u56 (R u36 Z2028 36) 56),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,(R u71 Z1174 71),Z2268,Z3437⟩,⟨⟨(R Z675 u30 30),Z4100,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1393 u123 123),(R (R Z2460 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z873,(R Z1762 u100 100),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1021 u92 92),(R u121 Z2106 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z529,(R Z4039 u27 27),Z529,Z529⟩,(R u56 Z1201 56),Z2332,Z3491⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,(R u121 Z2523 121),Z3715⟩⟩,⟨⟨⟨Z162,Z3907,Z162,Z162⟩,Z899,(R u37 Z1880 37),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z428 65),Z3984,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1098 u30 30),Z2158,Z3323⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4057,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1253 57),Z2354,Z3531⟩,⟨⟨Z771,(R Z4152 u63 63),Z771,Z771⟩,Z1592,Z2586,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2627⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,(R Z938 u27 27),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,(R u7 Z1145 7),(R Z2220 u123 123),Z3388⟩,⟨⟨Z626,Z4085,Z626,Z626⟩,(R (R Z1338 u92 92) u122 122),Z2379,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z845 65),(R u36 Z1726 36),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z335 7),Z3953,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z994 u28 28) u52 52),Z2052,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,Z1183,Z2276,Z3446⟩,⟨⟨Z682,Z4115,Z682,Z682⟩,(R Z1470 u30 30),(R (R Z2484 u111 111) u128 128),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z878,(R Z1813 u100 100),Z2772⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,Z1028,Z2124,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z540,(R Z4043 u27 27),Z540,Z540⟩,Z1210,Z2339,Z3508⟩,⟨⟨(R u71 Z733 71),Z4138,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1579 u27 27) u63 63),Z2560,Z3721⟩⟩,⟨⟨⟨Z184,Z3912,Z184,Z184⟩,Z904,(R u101 Z1891 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z441,Z3989,Z441,Z441⟩,Z1105,(R Z2168 u122 122),Z3328⟩,⟨⟨Z577,(R Z4062 u60 60),Z577,Z577⟩,(R u121 Z1271 121),Z2361,Z3564⟩,⟨⟨Z775,(R Z4157 u63 63),Z775,Z775⟩,Z1598,(R Z2592 u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1659,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,Z948,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u71 Z1158 71),Z2252,Z3410⟩,⟨⟨Z635,Z4089,Z635,Z635⟩,Z1379,Z2395,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z853 65),Z1732,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z342 7),Z3958,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1000,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z494,Z4029,Z494,Z494⟩,(R u56 Z1191 56),(R u37 Z2291 37),Z3458⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,Z1485,Z2488,Z3670⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,Z882,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2798⟩,⟨⟨(R u1 Z398 1),Z3975,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1049 u5 5),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z546,(R Z4048 u27 27),Z546,Z546⟩,Z1222,Z2343,Z3514⟩,⟨⟨(R u71 Z745 71),Z4142,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1583,(R Z2566 u58 58),Z3739⟩⟩,⟨⟨⟨Z247,Z3920,Z247,Z247⟩,Z908,(R u37 Z1910 37),(R u56 Z2875 56)⟩,⟨⟨Z447,Z3993,Z447,Z447⟩,(R Z1123 u94 94),Z2188,Z3337⟩,⟨⟨Z585,Z4066,Z585,Z585⟩,(R u121 Z1279 121),Z2367,Z3570⟩,⟨⟨Z780,(R Z4165 u60 60),Z780,Z780⟩,Z1605,Z2611,Z3773⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2677⟩,⟨⟨(R u71 Z320 71),(R Z3943 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,Z2011,(R u121 Z2944 121)⟩,⟨⟨Z480,(R Z4016 u63 63),Z480,Z480⟩,(R u71 Z1167 71),Z2259,Z3432⟩,⟨⟨(R Z649 u69 69),Z4093,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1389 u92 92) u123 123),Z2439,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,Z1758,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z362 71),Z3962,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1012,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z519 u27 27),(R Z4034 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u56 Z1197 56),(R u101 Z2320 101),Z3475⟩,⟨⟨(R Z704 u94 94),Z4129,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z2499 57),Z3708⟩⟩,⟨⟨⟨Z158,Z3903,Z158,Z158⟩,Z892,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u65 Z418 65),Z3980,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1073 u69 69) u117 117),Z2145,Z3318⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1235,Z2348,Z3524⟩,⟨⟨Z764,Z4147,Z764,Z764⟩,Z1588,Z2573,Z3752⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3924,(R Z269 u5 5),(R Z269 u5 5)⟩,Z913,Z1931,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z454,(R Z3998 u63 63),Z454,Z454⟩,(R Z1128 u94 94),(R Z2193 u44 44),Z3372⟩,⟨⟨(R Z597 u92 92),Z4071,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3596⟩,⟨Z790,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2615 u52 52),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
