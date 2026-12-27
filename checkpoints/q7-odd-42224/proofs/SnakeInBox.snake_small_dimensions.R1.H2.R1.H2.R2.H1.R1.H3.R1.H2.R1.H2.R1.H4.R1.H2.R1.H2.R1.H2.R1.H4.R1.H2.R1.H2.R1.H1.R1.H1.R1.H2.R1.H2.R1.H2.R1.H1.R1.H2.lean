import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2459928 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 10920940892388331913224) (lf 138553766936676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 132505178579145) (lf 1941613)) (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 136904298930377) (lf 132507192074449)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (lf 1441187618913386528) (lf 140202833862875) (lf 1720444884832075870)) (node (node (lf 1008911880453079196) (lf 139650862661696) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 128107668906121) (lf 61029808136231) (lf 3490067))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 129205167055019) (lf 679955) (lf 132507057823917)) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (lf 12550824083) (lf 1810525) (lf 811091)) (node (node (lf 85837127663781805736230924) (lf 123156577386536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 811075) (lf 123710025212113) (lf 141304359002361)) (node (node (lf 15235080355) (lf 2031683) (lf 15235080355) (lf 15235080355)) (lf 1925325) (lf 9076870067985174806694) (lf 3457315))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 119311307530437) (lf 62129856897071)) (node (node (lf 1220629) (lf 1597575) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 105181121531399715726917660) (lf 17114783975)) (node (node (lf 10805829787) (lf 15302230116) (lf 10805829787) (lf 10805829787)) (lf 125907840344261) (lf 6913040483) (lf 141303956250849)) (node (node (lf 125905692598437) (lf 14227767375) (lf 125905692598437) (lf 125905692598437)) (lf 14027432133) (lf 136905372803303) (lf 3211569))) (node (node (node (lf 900812293645844612) (lf 3539303) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416622121) (lf 188022797303878) (lf 9372022478413690945710)) (node (node (lf 2214764553) (lf 2031623) (lf 2214764553) (lf 2214764553)) (lf 1423205656064114716) (lf 139103053652125) (lf 68727731888189)) (node (node (lf 6509830173) (lf 131953878499386) (lf 6509830173) (lf 6509830173)) (lf 1035941177349128326) (lf 59930162274341) (lf 3449251)) (node (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (lf 1712335) (lf 8855486620552901755048) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 132504104607889) (lf 1794139) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 16644276252) (lf 837756402579759250) (lf 837756402579759250)) (lf 175926222913568) (lf 1008928926708908190) (lf 141304358953151)) (node (node (lf 2617548835) (lf 1597519) (lf 2617548835) (lf 2617548835)) (lf 8560262138234951729288) (lf 13208364209916567142438) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (lf 95119232770189) (lf 14698569875) (lf 139104127590605)) (node (node (lf 11879587985) (lf 10469212167) (lf 11879587985) (lf 11879587985)) (lf 1351829) (lf 68725718605909) (lf 2023651)) (node (node (lf 88521223348365) (lf 16644374568) (lf 88521223348365) (lf 88521223348365)) (lf 1859779) (lf 141302345490593) (lf 141304358969585)) (node (node (lf 55528088969251) (lf 17046683715) (lf 55528088969251) (lf 55528088969251)) (lf 1925315) (lf 57731273498665) (lf 3227943))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 5704491029) (lf 1105999) (lf 5704491029) (lf 5704491029)) (lf 94905178115550791936065562) (lf 139103053766869) (lf 17249018089)) (node (node (lf 12819095707) (lf 16912842876) (lf 12819095707) (lf 12819095707)) (lf 125908377247941) (lf 15504023779) (lf 9482770506746634698944)) (node (node (lf 11611185285) (lf 15301640271) (lf 11611185285) (lf 11611185285)) (lf 14832738501) (lf 136904835915945) (lf 3408183))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 5973385289) (lf 62129856946225)) (node (node (lf 153937533632520) (lf 17046683655) (lf 153937533632520) (lf 153937533632520)) (lf 140200686117051) (lf 9298154428528259072156) (lf 14020088513050675216444)) (node (node (lf 6510092321) (lf 12885450816) (lf 6510092321) (lf 6510092321)) (lf 99135754527527676485877828) (lf 107598678058756990325784612) (lf 3547567)) (node (node (lf 1035923583082487942) (lf 16644735060) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1712209) (lf 7449976939) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370923) (lf 139654083887216) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (lf 417827) (lf 6376087579) (lf 9445818463007429755056)) (node (node (lf 18143888236565) (lf 102265856147496) (lf 18143888236565) (lf 18143888236565)) (lf 17248559295) (lf 53332689952801) (lf 140204310388927)) (node (node (lf 2886000675) (lf 15033172035) (lf 2886000675) (lf 2886000675)) (lf 630851) (lf 135805324288167) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 51132995510293) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 1409031) (lf 1204243) (lf 1204243)) (lf 2539570) (lf 68725987057749) (lf 1859763)) (node (node (lf 990879889489084556) (lf 12886310976) (lf 990879889489084556) (lf 990879889489084556)) (lf 55531042054213) (lf 141302345375905) (lf 141304358904001)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 5436448837) (lf 62129454227529) (lf 3424553))) (node (node (node (lf 2751602697) (lf 3457381) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 990910679573217476) (lf 140203907735787)) (node (node (lf 14295408787) (lf 15033171975) (lf 14295408787) (lf 14295408787)) (lf 104466155454618) (lf 139103322218709) (lf 8523849851)) (node (node (lf 8191210140627843104918) (lf 13087752250) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7822338331541218279556) (lf 15504007331) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 16107044943) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832738445) (lf 132506789388457) (lf 3522871))) (node (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524526761) (lf 729161) (lf 13577312605488510992464)) (node (node (lf 32437673631771) (lf 102265050841116) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866527) (lf 8523620447) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 13893107776) (lf 123705863954589) (lf 123705863954589)) (lf 114912455614661) (lf 128108474179749) (lf 3244301)) (node (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (lf 62127843418129) (lf 7181459499) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 696403) (lf 130307900350637)) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (lf 1532083) (lf 14967070931) (lf 958515)) (node (node (lf 85837127537679366701088780) (lf 109962437656616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1597507) (lf 12986944728738600517664) (lf 1153061708850118846)) (node (node (lf 11476967587) (lf 15435874371) (lf 11476967587) (lf 11476967587)) (lf 12175328519692063703106) (lf 9076870068535266394278) (lf 3522845))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 1062946280693907596) (lf 102762974726248130400632852) (lf 1957999)) (node (node (lf 12013707411) (lf 12885426183) (lf 12013707411) (lf 12013707411)) (lf 2040001) (lf 68725718556749) (lf 8389566549)) (node (node (lf 2214846491) (lf 1409103) (lf 2214846491) (lf 2214846491)) (lf 55531042021381) (lf 9445746397716005126304) (lf 141304224751809)) (node (node (lf 125905692565667) (lf 131954818023496) (lf 125905692565667) (lf 125905692565667)) (lf 6241755205) (lf 132506789404901) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 14295408773) (lf 15435874311) (lf 14295408773) (lf 14295408773)) (lf 68723839311931) (lf 139103322218653) (lf 8523833451)) (node (node (lf 6509830175) (lf 116560715481146) (lf 6509830175) (lf 6509830175)) (lf 6912811079) (lf 59930430972003) (lf 3285391)) (node (node (lf 6912548903) (lf 16912449615) (lf 6912548903) (lf 6912548903)) (lf 663631) (lf 136905372803273) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 3539313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 6510288969) (lf 13577312604388730732592)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 1144019871287591070) (lf 6376087583) (lf 16980476124)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 119311039013061) (lf 1062975421309026468) (lf 3260687)) (node (node (lf 10920688686960707141640) (lf 139653010145376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 62128917192721) (lf 16040943843) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 139653278580836) (lf 11879653543) (lf 11879653543)) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 132503030833297) (lf 123159866671304) (lf 132507192074417)) (node (node (lf 102815008776339) (lf 125354795368476) (lf 102815008776339) (lf 102815008776339)) (lf 175926223011888) (lf 123710025195679) (lf 210015244730478)) (node (node (lf 1008911880453079184) (lf 13422362691) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8560262142083443769540) (lf 13208364209916567371846) (lf 3375385))) (node (node (node (lf 78582687194285503361908741) (lf 3490133) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1053937981860438178) (lf 6107586579) (lf 139104396091597)) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (lf 1466533) (lf 53332555817045) (lf 811059)) (node (node (lf 88521223397525) (lf 125355600674856) (lf 88521223397525) (lf 88521223397525)) (lf 1614019) (lf 141302345490653) (lf 141304359002353)) (node (node (lf 15235113123) (lf 2031811) (lf 15235113123) (lf 15235113123)) (lf 1794255) (lf 1908841) (lf 3178789))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 121510330785989) (lf 69826572574767)) (node (node (lf 1946329107) (lf 13422362631) (lf 1946329107) (lf 1946329107)) (lf 11585104750433446281258) (lf 123709890978005) (lf 17249018103)) (node (node (lf 10805829783) (lf 15436447846) (lf 10805829783) (lf 10805829783)) (lf 125908377215173) (lf 7181475939) (lf 141303956250817)) (node (node (lf 11342749829) (lf 14228774996) (lf 11342749829) (lf 11342749829)) (lf 14832771277) (lf 132506789404873) (lf 3244337))) (node (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 188022797254726) (lf 1974385)) (node (node (lf 5972959241) (lf 2031751) (lf 5972959241) (lf 5972959241)) (lf 1423205656265465884) (lf 9298167940976811344076) (lf 68726792364093)) (node (node (lf 53330676293661) (lf 16644522042) (lf 53330676293661) (lf 53330676293661)) (lf 1646665) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (lf 1695943) (lf 9150634525732254580904) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 123709085524113) (lf 62129722662989)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 8855301943827497287824) (lf 6376104027) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 138548935098396) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441187618913386528) (lf 1144036915530023070) (lf 141304358887647)) (node (node (lf 2885984291) (lf 1695939) (lf 2885984291) (lf 2885984291)) (lf 8560262142083443769480) (lf 13208364209366475784230) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (lf 130303739125925) (lf 981901281160872082) (lf 139104127590573)) (node (node (lf 14027071633) (lf 10470088732) (lf 14027071633) (lf 14027071633)) (lf 11946721428) (lf 51133398294557) (lf 2023635)) (node (node (lf 121506572181645) (lf 138549740404776) (lf 121506572181645) (lf 121506572181645)) (lf 1613893) (lf 123709890961617) (lf 141304358969569)) (node (node (lf 55528088969221) (lf 17047249022) (lf 55528088969221) (lf 55528088969221)) (lf 1925339) (lf 62129454243913) (lf 3309863))) (node (node (node (lf 22541129293829) (lf 3375461) (lf 22541129293829) (lf 22541129293829)) (lf 11879702699) (lf 121510599237781) (lf 110620845065368920025317422)) (node (node (lf 5704425477) (lf 1695879) (lf 5704425477) (lf 5704425477)) (lf 11585104749883086422042) (lf 121510733455517) (lf 17249018073)) (node (node (lf 14966579355) (lf 17047060606) (lf 14966579355) (lf 14966579355)) (lf 117111747289221) (lf 15772459235) (lf 9482770504547611443392)) (node (node (lf 15369347237) (lf 15302516836) (lf 15369347237) (lf 15369347237)) (lf 15906480325) (lf 128108608430249) (lf 3424567))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 729173) (lf 62129856913457)) (node (node (lf 153937533730824) (lf 17046757502) (lf 153937533730824) (lf 153937533730824)) (lf 140200686117039) (lf 1826911) (lf 14020088513050138345532)) (node (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 99135754527523827993837576) (lf 107598678076771388835266596) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 138552693194836) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53331750395977) (lf 7315742763) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 16913465468) (lf 96218878664867) (lf 96218878664867)) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (lf 417811) (lf 14967087323) (lf 1007733)) (node (node (lf 18143888187405) (lf 105564391079976) (lf 18143888187405) (lf 18143888187405)) (lf 17248559281) (lf 53332555735073) (lf 140204310257855)) (node (node (lf 6644129827) (lf 15033983072) (lf 6644129827) (lf 6644129827)) (lf 745549) (lf 131407143526567) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 792728653582860428) (lf 64327672045589) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 1409159) (lf 1812111379) (lf 1812111379)) (lf 20804157478) (lf 53332555767837) (lf 1728691)) (node (node (lf 990878240020267148) (lf 1409091) (lf 990878240020267148) (lf 990878240020267148)) (lf 46734143692805) (lf 9445746397716005191888) (lf 141304358772929)) (node (node (lf 11342749859) (lf 123158724870216) (lf 11342749859) (lf 11342749859)) (lf 6241787981) (lf 62129454227497) (lf 3457321))) (node (node (node (lf 4899086345) (lf 3506533) (lf 4899086345) (lf 4899086345)) (lf 11745452199) (lf 990910679573217428) (lf 140203907735783)) (node (node (lf 10537312389) (lf 15033491552) (lf 10537312389) (lf 10537312389)) (lf 104466155389082) (lf 123709890928797) (lf 8389615723)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 8412634141899923931268) (lf 15772442787) (lf 3195139)) (node (node (lf 1368103) (lf 16107823216) (lf 1368103) (lf 1368103)) (lf 15906480269) (lf 136904835899593) (lf 3359035))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 53332287332425) (lf 13577312605488510992432)) (node (node (lf 32437539397651) (lf 105563585773596) (lf 32437539397651) (lf 32437539397651)) (lf 864796144299262110) (lf 6510338079) (lf 140754468831452)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (lf 119310502125765) (lf 1062977070778040516) (lf 3162383)) (node (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (lf 62128917192777) (lf 109412288176133265261609002) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 6107603027) (lf 139104127639725)) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (lf 1466531) (lf 14967070875) (lf 1007715)) (node (node (lf 85837127663781805736280084) (lf 11274936360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 565315) (lf 12986944728738600452128) (lf 1153061708849987774)) (node (node (lf 15235063971) (lf 15436636262) (lf 15235063971) (lf 15235063971)) (lf 1695949) (lf 8781695141208057757862) (lf 3490079))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 1062944631225090188) (lf 102762974708232082422267924) (lf 62129856929895)) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (lf 2039977) (lf 68725718556701) (lf 7852564565)) (node (node (lf 6375612447) (lf 1695916) (lf 6375612447) (lf 6375612447)) (lf 97926090784102505085681668) (lf 9445746397715736690848) (lf 141304224686305)) (node (node (lf 15369281699) (lf 16644636744) (lf 15369281699) (lf 15369281699)) (lf 7315497029) (lf 136904835916005) (lf 3244331))) (node (node (node (lf 110510650499205) (lf 3424615) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 1540282755513466950) (lf 140203773452463)) (node (node (lf 954848892909928580) (lf 15436144742) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570860061) (lf 139103053717709) (lf 8523833435)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3293443)) (node (node (lf 6912532515) (lf 16913129596) (lf 6912532515) (lf 6912532515)) (lf 647239) (lf 136905372803241) (lf 3195197))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (lf 97318390276241) (lf 123709622493385) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 10469629980) (lf 120407194837147) (lf 120407194837147)) (lf 1144019321196232862) (lf 69825364451359) (lf 140754468831452)) (node (node (lf 123708011454609) (lf 131954281152576) (lf 123708011454609) (lf 123708011454609)) (lf 128107132035269) (lf 1062977070777794724) (lf 3293455)) (node (node (lf 10920940892388331929636) (lf 126459138850916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 101553310987325458780586000) (lf 16040943787) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879653513) (lf 131956831289446) (lf 11879653513) (lf 11879653513)) (lf 123709085556881) (lf 68727060930667)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 136354006204616) (lf 141303419347153)) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (lf 175926223011872) (lf 140202833862815) (lf 210015244730462)) (node (node (lf 1008911880453062800) (lf 13423370312) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 7969930299079227113608) (lf 13208364209916567371814) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 1053944579064422562) (lf 14698586323) (lf 139104396091565)) (node (node (lf 11879456905) (lf 3506559) (lf 11879456905) (lf 11879456905)) (lf 1466517) (lf 68725987057755) (lf 679987)) (node (node (lf 121506572230805) (lf 126455112319016) (lf 121506572230805) (lf 121506572230805)) (lf 1630403) (lf 123710025212065) (lf 141304359002337)) (node (node (lf 8338730055520019054755) (lf 16912449603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1925327) (lf 62129454243941) (lf 3309861))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 121510330785941) (lf 69826438324327)) (node (node (lf 5704425491) (lf 13422878792) (lf 5704425491) (lf 5704425491)) (lf 11585104750433446281242) (lf 139103322218715) (lf 16712130793)) (node (node (lf 12819112095) (lf 16107536496) (lf 12819112095) (lf 12819112095)) (lf 117111478853765) (lf 6778806307) (lf 141303956119745)) (node (node (lf 15369314469) (lf 15033172047) (lf 15369314469) (lf 15369314469)) (lf 15906513101) (lf 132506789404841) (lf 3309873))) (node (node (node (lf 1207006482650996740) (lf 3211631) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 62126769446959) (lf 1777753) (lf 62129856946281)) (node (node (lf 153933775536136) (lf 16912449543) (lf 153933775536136) (lf 153933775536136)) (lf 106115691405487) (lf 8265136760400524181660) (lf 14020088513050675347548)) (node (node (lf 4362346513) (lf 138550948364346) (lf 4362346513) (lf 4362346513)) (lf 48933703852101) (lf 107598678076773038304280612) (lf 3514795)) (node (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 1827023) (lf 9150666052578913616040) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 1342104577880973346) (lf 16644964464) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 132505178546321) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 6241869851) (lf 9445818464107209818288)) (node (node (lf 981886983952621714) (lf 139648446742556) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575601) (lf 1843297) (lf 141304358887615)) (node (node (lf 3422855203) (lf 14227767363) (lf 3422855203) (lf 3422855203)) (lf 8560262142083443753096) (lf 131407277777123) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (lf 130303739125901) (lf 1744981) (lf 130307497500845)) (node (node (lf 14027202705) (lf 11274616839) (lf 14027202705) (lf 14027202705)) (lf 20804157478) (lf 68725718605853) (lf 2023603)) (node (node (lf 720662262378037388) (lf 139649252048936) (lf 720662262378037388) (lf 720662262378037388)) (lf 46734412161093) (lf 123709890961569) (lf 141304358969537)) (node (node (lf 1315073083908046852) (lf 13422420040) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1053962173398220994) (lf 62129454243881) (lf 3375401))) (node (node (node (lf 2751537157) (lf 3391845) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 119311307415701) (lf 110621361578709332567638062)) (node (node (lf 10537312403) (lf 14227767303) (lf 10537312403) (lf 10537312403)) (lf 105015911211163) (lf 139103053766813) (lf 16712016089)) (node (node (lf 12819095703) (lf 105565599039546) (lf 12819095703) (lf 12819095703)) (lf 125908377182341) (lf 15369789603) (lf 9482761497348356702400)) (node (node (lf 125905692565637) (lf 15435874383) (lf 125905692565637) (lf 125905692565637)) (lf 13758931085) (lf 136905372803301) (lf 3473719))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 6510288969) (lf 62129856716849)) (node (node (lf 1261056276323008520) (lf 92369446043676) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 140200686117023) (lf 6510338139) (lf 114852565098911132447113276)) (node (node (lf 87046201075363972919820304) (lf 109964048269376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 99135754527527676485877768) (lf 107598678076773038304034852) (lf 3178761)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 62127843418185) (lf 7449960547) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 17047683198) (lf 102816082665643) (lf 102816082665643)) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (lf 3959840803) (lf 14832853203) (lf 958563)) (node (node (lf 33537319477269) (lf 11274838056) (lf 33537319477269) (lf 33537319477269)) (lf 17248559265) (lf 12986944728738600517712) (lf 140203773386943)) (node (node (lf 87650737709102135901454371) (lf 15301640259) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 745551) (lf 135805726941351) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (lf 1062946280693907620) (lf 102762974726248130400632900) (lf 9298240007368015970476)) (node (node (lf 10109185075051814354963) (lf 12482723847) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 2539558) (lf 53332555702301) (lf 135255098540210)) (node (node (lf 990879889489035404) (lf 1597612) (lf 990879889489035404) (lf 990879889489035404)) (lf 55530236715013) (lf 8302034753247350751392) (lf 141304224751857)) (node (node (lf 125905424130211) (lf 125357748158536) (lf 125905424130211) (lf 125905424130211)) (lf 7315529805) (lf 57731139051561) (lf 3506473))) (node (node (node (lf 4899282953) (lf 3539301) (lf 4899282953) (lf 4899282953)) (lf 12819226795) (lf 972894631594852500) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 15301640199) (lf 117108525670533) (lf 117108525670533)) (lf 102816283967642) (lf 139103322218701) (lf 8389615707)) (node (node (lf 2214846493) (lf 12482895930) (lf 2214846493) (lf 2214846493)) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3227907)) (node (node (lf 2751782947) (lf 2031695) (lf 2751782947) (lf 2751782947)) (lf 8707854109071898083468) (lf 136904835899561) (lf 3391803))) (node (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 6510288981) (lf 13577312605488510795824)) (node (node (lf 50031738724379) (lf 10469531676) (lf 50031738724379) (lf 50031738724379)) (lf 1144019871287689390) (lf 69825498701855) (lf 17181941996)) (node (node (lf 106113677893777) (lf 123158187999296) (lf 106113677893777) (lf 106113677893777)) (lf 110514274869385) (lf 1062977070778040484) (lf 3211535)) (node (node (lf 26940786663433) (lf 16644833376) (lf 26940786663433) (lf 26940786663433)) (lf 53331750363153) (lf 16040960235) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 5704933395) (lf 139104396091621)) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (lf 1466515) (lf 14698569883) (lf 1007699)) (node (node (lf 85837127663781805736280076) (lf 13892911144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 581699) (lf 12986944728738332016672) (lf 1153061708313116862)) (node (node (lf 11476983971) (lf 16107044931) (lf 11476983971) (lf 11476983971)) (lf 1679555) (lf 9076843046387410583718) (lf 3522847))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 102762974726246480931749908) (lf 69826572574827)) (node (node (lf 14161240211) (lf 1597447) (lf 14161240211) (lf 14161240211)) (lf 16711688361) (lf 68725718491165) (lf 17114800375)) (node (node (lf 6375596059) (lf 14228488276) (lf 6375596059) (lf 6375596059)) (lf 97926681079912863791333380) (lf 9445746396616225063072) (lf 141304224686273)) (node (node (lf 11611218085) (lf 138551887888456) (lf 11611218085) (lf 11611218085)) (lf 7315628109) (lf 128108608659657) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3457383) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 188022797303890) (lf 8855513644349823500462)) (node (node (lf 10134634630) (lf 16107044871) (lf 10134634630) (lf 10134634630)) (lf 68723839311901) (lf 121510330736797) (lf 8523833403)) (node (node (lf 2214830097) (lf 125356808634426) (lf 2214830097) (lf 2214830097)) (lf 927851487757353094) (lf 55531981545509) (lf 3326211)) (node (node (lf 6912598055) (lf 17046683727) (lf 6912598055) (lf 6912598055)) (lf 778319) (lf 132506789159081) (lf 3277117))) (node (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 136904298930389) (lf 141303419363565)) (node (node (lf 102814874558611) (lf 13892812828) (lf 102814874558611) (lf 102814874558611)) (lf 1581121) (lf 8523603999) (lf 2089087)) (node (node (lf 864779649745649808) (lf 16644571200) (lf 864779649745649808) (lf 864779649745649808)) (lf 128107668906181) (lf 1892455) (lf 3326223)) (node (node (lf 10920940888539839889416) (lf 131956697071716) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 101553901283135817486237712) (lf 15772442795) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 16644882534) (lf 15637815465) (lf 15637815465)) (lf 132505178579089) (lf 68726792478821)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 136354476007624) (lf 9445818464107210014928)) (node (node (lf 120409073868947) (lf 131951865233436) (lf 120409073868947) (lf 120409073868947)) (lf 1441187618913386528) (lf 140202699612319) (lf 210015244632158)) (node (node (lf 1335331) (lf 1695811) (lf 1335331) (lf 1335331)) (lf 8560226109437932765320) (lf 13208337187768711561254) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 14295916691) (lf 132507057627309)) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (lf 12013838485) (lf 53332555816989) (lf 13651140117477859147826)) (node (node (lf 121506572230797) (lf 131952670539816) (lf 121506572230797) (lf 121506572230797)) (lf 1728707) (lf 123710025113761) (lf 141304359002305)) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 1794243) (lf 57731273498697) (lf 3326245))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 117112149942421) (lf 69826438324271)) (node (node (lf 1946329093) (lf 1695751) (lf 1946329093) (lf 1946329093)) (lf 11585104750433446215706) (lf 123709890977949) (lf 16712130777)) (node (node (lf 14966595743) (lf 2031788) (lf 14966595743) (lf 14966595743)) (lf 125907571875973) (lf 6913024035) (lf 141303419248833)) (node (node (lf 125905424130181) (lf 15034081376) (lf 125905424130181) (lf 125905424130181)) (lf 14027432077) (lf 136904835915977) (lf 3359031))) (node (node (node (lf 95117487743109) (lf 3244399) (lf 95117487743109) (lf 95117487743109)) (lf 35737416572945) (lf 6510288981) (lf 62129856946257)) (node (node (lf 153937533730836) (lf 16912539772) (lf 153937533730836) (lf 153937533730836)) (lf 106115691405471) (lf 9298167940976811278492) (lf 14020088513050675347516)) (node (node (lf 6509830161) (lf 139650460008506) (lf 6509830161) (lf 6509830161)) (lf 44535120437257) (lf 107598382910851810972958756) (lf 3522821)) (node (node (lf 783718705347707014) (lf 131955623329876) (lf 783718705347707014) (lf 783718705347707014)) (lf 1958095) (lf 1925227) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 1342130966160039970) (lf 138554572243056) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 132506252353681) (lf 68726792429645)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 483379) (lf 6376087635) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 11544100904) (lf 1286173) (lf 1286173)) (lf 12953575585) (lf 53332690051153) (lf 141304358756543)) (node (node (lf 6644080675) (lf 14228676692) (lf 6644080675) (lf 6644080675)) (lf 647245) (lf 128108608643239) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 130304007577765) (lf 46734814781461) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 11275395112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20804157478) (lf 53332555767885) (lf 1859795)) (node (node (lf 990879889489084564) (lf 12483657786) (lf 990879889489084564) (lf 990879889489084564)) (lf 55530505183301) (lf 141302345441441) (lf 141304358904033)) (node (node (lf 1315106069256880132) (lf 13893173320) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1679437) (lf 57731273269289) (lf 3408169))) (node (node (node (lf 4899020805) (lf 3424613) (lf 4899020805) (lf 4899020805)) (lf 12819243183) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (lf 104466155454634) (lf 123709890928845) (lf 1153058410315186392)) (node (node (lf 14966841503) (lf 12482797626) (lf 14966841503) (lf 14966841503)) (lf 8412670172896167502018) (lf 15772475619) (lf 3162371)) (node (node (lf 15369281669) (lf 15436734566) (lf 15369281669) (lf 15369281669)) (lf 15906611405) (lf 132506789388489) (lf 3506487))) (node (node (node (lf 918820095555379332) (lf 3375473) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124826914795094032) (lf 794713) (lf 62129722499121)) (node (node (lf 1269787) (lf 11544002588) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 69825498701915) (lf 14020088509751603462204)) (node (node (lf 106113677910173) (lf 12885549120) (lf 106113677910173) (lf 106113677910173)) (lf 99135754527527676485861384) (lf 130307766132963) (lf 3326217)) (node (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (lf 62128917192781) (lf 7449960491) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 139654889193596) (lf 129204361732267) (lf 129204361732267)) (lf 1728595) (lf 139104127639781)) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (lf 3959840787) (lf 14832853147) (lf 958547)) (node (node (lf 51129505521685) (lf 13087604776) (lf 51129505521685) (lf 51129505521685)) (lf 1153027620231053472) (lf 106389051217826615441096736) (lf 1153061708850118878)) (node (node (lf 11208532131) (lf 15302418532) (lf 11208532131) (lf 11208532131)) (lf 876623) (lf 9076870068535266394310) (lf 3391773))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707655931444491223180) (lf 102762089264516544363790356) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 1581225) (lf 68725987057693) (lf 8389566565)) (node (node (lf 1302559) (lf 13423181896) (lf 1302559) (lf 1302559)) (lf 55531042086981) (lf 9445746397716005191840) (lf 141304224751841)) (node (node (lf 11611185315) (lf 126457259802696) (lf 11611185315) (lf 11611185315)) (lf 5436448781) (lf 62129453998121) (lf 3522857))) (node (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 990909030104334484) (lf 140203907735727)) (node (node (lf 14295474325) (lf 15301927012) (lf 14295474325) (lf 14295474325)) (lf 35738222026781) (lf 123709890863261) (lf 8389615675)) (node (node (lf 4362346527) (lf 13893058618) (lf 4362346527) (lf 4362346527)) (lf 1630279) (lf 1876069) (lf 3252619)) (node (node (lf 3154452519) (lf 2031823) (lf 3154452519) (lf 3154452519)) (lf 1695823) (lf 128108474212521) (lf 3473723))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 5973385289) (lf 13577312605488242360368)) (node (node (lf 10404368998033204142098) (lf 13087506460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1144019871287689374) (lf 8523604059) (lf 17181941980)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 119311039013063) (lf 1044961022799544484) (lf 3244303)) (node (node (lf 57727649128457) (lf 138553498501216) (lf 57727649128457) (lf 57727649128457)) (lf 62127843385361) (lf 15906726059) (lf 3227975)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 745555) (lf 132507057823949)) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (lf 12550824099) (lf 999920078253867162) (lf 1007667)) (node (node (lf 85837127663780156267462668) (lf 116559507521576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 680003) (lf 12986944727638820388896) (lf 1148553160883421374)) (node (node (lf 12013854883) (lf 16107724912) (lf 12013854883) (lf 12013854883)) (lf 1794253) (lf 9076870068535266164902) (lf 3178785))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 3288719403) (lf 102762974726248130400518164) (lf 69826572574823)) (node (node (lf 7748434236364146507923) (lf 1105987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16644571304) (lf 105180088500219139439820828) (lf 16712130791)) (node (node (lf 1288081172622204954) (lf 15033794656) (lf 1288081172622204954) (lf 1288081172622204954)) (lf 117111747322053) (lf 1859683) (lf 141304224555201)) (node (node (lf 95119098552453) (lf 139651399532616) (lf 95119098552453) (lf 95119098552453)) (lf 7315496973) (lf 128108608659625) (lf 3178801))) (node (node (node (lf 756683911430455428) (lf 3506535) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 188022394601542) (lf 9372026984762365821102)) (node (node (lf 10604437638) (lf 16107233392) (lf 10604437638) (lf 10604437638)) (lf 1423172670715281436) (lf 139103053717661) (lf 2072701)) (node (node (lf 4362346525) (lf 126456320278586) (lf 4362346525) (lf 4362346525)) (lf 8486430125394151096454) (lf 59930430971973) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 17047347326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 909391) (lf 136904835670185) (lf 3326269))) (node (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 136903762026697) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (lf 35738221944865) (lf 105785658228184424664121374) (lf 69827243663455)) (node (node (lf 1008894837821505680) (lf 138551351017536) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 128107668971721) (lf 57731273252903) (lf 3391763)) (node (node (lf 10920940892388331929608) (lf 16644866148) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 123709085556937) (lf 1071986469458690218) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2459928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9402f4bc9955603aa5e3c6d7096e1ba2408c81107312c8634c8b20978b0ac4521830497870a641554bc18a8216a45a58b730ac91f1e44e87c705652efe269847b08b12ef62fd868a977711545dcc6b305552ede420851e95bb1064234833108762b742b14bb58d7212c421c4bb3851e2a041804bb18d3a10e25a7c2d9169d2b061988ac0975f01541f9836e975b1a9421c4bab8d721bb45d4cb2508712a4e5498678974f0d642c34ba584fe09cc04647bf8f7e01e25d1c1610a3d2bae372885195d621425d0c47916f52d8623c8b608f1b1adc30486e68f0f221c3c347698ed21e323bac77500f12e7e1ac85410b052e760a5810c97371f9c3e58b509733171c36747b380da08ea3b1c7630f652e5e03c881311121dca5cac2bb14292e4e51e82008f63221c3d84b9183960aaa5c7c3cd0af12e362dc8574971703245b04b89952e147a5c3c28f03b22d4455a81fe970b2dfc50a4b838e6e27e25c0c309147b28f43d84b7f857624b25bec3f302d20dbc1848a3d0ffd2dee1f9851e96f30b5c5bb480b90160e625bbc15f06092dd63d988770f1129a6534881c96e721343d74ac18a82158a43dc541083210ec560881b113a21ea5b8c3310b6215b25b7c47502d2039a5b6c5690d4210ea5b4c47316d12dae1988aca96d30cc421b4b6182c22d825b3c48116cb174c3674b6388ee2d8602a80ec96bf1cdc50a480d90661d661cc875910192d76036823c96b7075c157478b908e1e2a5acc3470aed2d5e51e878696ab1bb434d856496a716dc1f9836c96a307641574b4f8dae1b9c5268302969b159434d86e6969716a40ec81fa94db1a7c5364b4983b216bc0fe4b4782d22a6c3734b4589a211f422c4827913a209a5a1c0b7092e042a0c6c18d035d2d06054808c967f15241a185bd0aed071e0e3834d0aed2cf6327854f0b2d2cee2808716967310942284b379482223213bc27701192cd614482790119201e054825101191d463a8880707312cce168849b0e3d2cc636886e6965f17d432f825d04ae0b3a0c2c63f0b5a288a0c0c18100fa0612049c09501260c22596c41908b92cae36e82c296531a7c3824b278dae2a6c3744b259126207e443881e96471cec5694b218d3e1ba258fc4090a752c761a18572963715342ba4b1990120e6258bc7210ded2c5617782f101192c4e4bb861d12f52c460e981a4961f086416a4b0d85f20b4256fc2e515bd2c2e278870495fb0b4416a814515f92c26138808c960f17643674b058d5e114a581ca8d11192ab6258851e90af2ab442b4b018d7a1c843674aff843208d257ec25501192bee0db82aa95f3072c57bc62b0ae92b0e56181208f2f22443cb4af58c3a15d2579c5330a7a051c0be4af187960f24379441595b20e241c583410829291e523858695df1afc1b04ae795ce2b3a576c6a90ae92bae43b889495d30d0c2bb4ae787160e2419f841495cb0064571c323064a0e22570c233046a0f4c0374adf85ce023256ec85110ee208256dc24f028a023256cc3e107c60e2a3ccc7690f312b5e33c881d112221c256ac871109b22444264ad38c4a1bd2568c42508a52b3e1c5838907820d523b0c76110812b36227853c9597106421d4ac981a22aea528ca5110992b1e31586f48f73222c3dc4ac58a06127a561ca510f2d263e4c780189583106435d86a6957f0d0c2b986af08a12af646789c301192aee21380be909f221c427495192a222dc00c4285850a1a3a536ca6d06052ae635f85bb0d9d2ade546883c956b29043d64ab38a9a15da558c5530d692abe0a5810a955b22744374aab8f8e22743c14aa980f20e643ba888b10112a9e1d584e688831abc2208576954b1f8c1824aa389a6114a550c5cd0d9d2a7623e8a9c953f137c37b4a9d89a2114a54dca4d06152a6628c8a978fd621164238844911f223c448883e8ed71f8c3b587c7152b1a641584a93949621c2548ca8d10dd29b6381889b94da226a42dc88710b51f463b487d0951f12cc0b18518951b227444d4a7f8d321a4c53f4a8b90b6221c4504a8995020c22543c76b104e1172542c4f10a312a0e0af830a95031f8c514c76b145129fe3828a7d856229ee45087cb910e1f2a53cc8a114ef221c4154a75884a1ad2539c69514e307642c24a6f82d20c22536c89d0fc529ae3108283047a02843484a6991221e12533c4bb0dd11db603c80570ee622243b64a6581ae0aaa531c28f05651df605382088ebf01e43af877c94c312dc28c4a5b8b9a296a52fc62114bb072c2ba4a5b8c4215d2411c16906091d963b2882294b30aec48c4a57847a08e40cc822494ab05a45274a53949a0c12528c8910fc9293e18286e9149b1f94525c891111d29262078538947328e437a4a479096291644e885694871f8c520c89d0f8d28fe0cd8554947b221c3f34771800a01e43a9888b0ee90196090811b00ca03cc3b88757800a1d563ab8754947721dc4284a398c4a24da3f6c7690fd928de448881c946b03041554a33800a0e643aa8885101528c626886f2945f1b5c3734a2d881e0a1c3474a2b82020b52514c7c705611efe3b988890f7d289e0bb8171011928964a9895d12b20cc421a43a987520062511c1d90b0a288635182ae887f11bc22f4437886e1a5c21f464183ba19042c24a1f89e6287622e8a1b8d4a0ac225ac3ef096a147a253c4a709da146250cc34308a1) (ReplayFast.packedGroup 6 0x10da631c9e118aa279a630c3ef1551317e2f78c5d800a1ef41074c5b8d7e2e6262bc16918ad316600a80171071315e23a80550b6e0fcc5b1836f0862147a62ac16904d20c22629c0550b6e09a45b88b73040131460d38a3497971ce43908981187e12cc2328bca976f05842598475176e2e2a5e2c28f1789313e3f18c4d951a2c2a625c017002a2542624c017002a21d2623c28f15012d4e02a847916a5224600b8890988b13ac28c4bcb883213c45e54c4385722532620c017002a220261fc7390e6e25d261ec2b9126130ee40d883d086e147c19583e907192aae0748aab15dd30e6199843698470a3c35f8a0916a20d6420c8bf38f9e200c22f4b6181921ce439b873512da25d44bd84b302c22d845dbc3f316331e1c5db4ae7857225ea4d1c9a311dd2b8e1478ac595022de255dc5bb0a9226ae2bb8575134f0f2c1a849a385ae24ba4cfc3050fce1e1c0768055126d266e35f8735132f170436749938d8219642cb498f923624543b8498b932227144688770931309943028aa88e1f14f43878534930b0a84611801492d70a8407e82d0926b152c35a491785420a7c1d348f7879e0f2c22b48cf884a04142618ac4917f09cc13f88be91930a8455d48c19246182449348bf95be023407c82d2917b1bbc37384ad097a1b4c405489d892e2274459c29f05a922ae3598456913b0e9c08382a105a9166e2cd86a90b3d041e08383a69123005443e488b8646115a444c6210c2a005c4314887842a086441a808c882b1054571401991be0062442c8d31109220e47388829103238c440487f917621fa43ec8cf131d21de46d887c90eb22ac43b486391ae21d242ec8eb10c5211e457885c907322cc423482f918a20e21d6c8cb07591f86464882e807300e43f04325808e0c9218cc8bf0631104e1f1841286c30f8c1b0435d87c60d721afc3e306bd20d6465883486b70f6c18e835a875b23041d64017802e0eb2006c00d0759005600a83ac8033267c00c488593260062441c9a7003122064d1801890ff25ac00c487d9336006243bc8f7003121d64cb801890c726ac00c485d922e0062423c935003120e64c28018906b262c00c482f931200623f0c8bd00310e9e1d38018864b0c9400c431986320062193c32700310e761ce801886470c8c00c4329865200623aec7e10eb91f7e3f087de8f4f1f843d347938fc21e4a3b7c7e10edd0e6641c839880f320e403c4005907200123d4c8850f511fde44287f6901f222c58c475391161d4a3edc88b0fb51d9e44487668fdf222441a413f8fde04fa011c7ef00451ede3f787b68eff221c3bf47ff910e1ffa3bdc8910ef51dce44887728fab22443ea4777908e1dda05ac8470169200e423882e9003211c401419590ee06523d0c87710e91e7643b885c8f3721dc40045f3913a17ca353c8810d4d1e0644186a68eff21fc353477b90fa1a9a2f9c8630be50e664078398832b1e840ca413f8f3a04fa3bbc79b027d02d63c080b48ee71dfc05a40798ef601e23b3c77300f11d6e3bb807880471d9c01140058eb600123aec75d00092b8e5718ae697df2fbc5f9487b8d7621ea5b6c6bb16d92c9e16c8b2690130f7c4044b8b88e62e2a56ec6bb15b92cbe1f38b2e959f2b8c567476d80761db261bc46b16592dc635d8b7095f70a6c57d4aef851e0ac20efc03d03bd19361ef864c87fb0f641fe433d86360cf2325c3df0c9513fe1ee84fe86770c6c19d40578076015a1adc03f06b50fee1ec83fa900f0f9c4034413864a2bba1a8c32306a1017e020805e88230f8420940df87c21042021c04301bd07a602281e88cbb0f9c32e41e7808a079a0f5c04503d510ae193842a869f0c8c1a7435386460d4a32fc3e70cbd28fe1948a3e8aab0ca42aa450b87ca142a284c3e50a110d86192836086bb0c941ae466187ce19821afc32506bd037602180dc80c301040304bdf84ae2f7a012c04100492d0e0928b42986b18fc619c5410b091de63bc80788ea71d4c0024c31843608d23ecc7ef0fb11f4e44e87d295b702a456d4c2f8a9a0692616c28304ea0232615c219059d1e3e21480be8eab086c0d242f781ee00143aa878e85eb0bdc04382f490130e64325880911162192001c0f70006083a614c4930e35309e1e783d104712ea65d486e8984b1abc2ff4c23843a0b3a610c3c3079e1a3260fc6210af530760cf86b4983713f427b8aa8885f10bc21a4c1980f21dcc444879e982f196438c4c158c7219da609c3e507c214ea434c6d10dd11de643487789823194c38c4c0f8c021b92606c357070d302e24b82d09813256c2788966980f01a40964bf98c4e1a325f9cbf317f10d561918354980b170c329868e98071f3431c887710ba1612274c10f09d1300632886150d192ffe12f868c885f1a84217856897fb18042bd4bfb883210e25fcc68f0d220f3c2fa83ac97ef18e43814bf586560e0a5f9c323064a0e0a5f8c40b0a752fbe1f383e10d1d2fb6374869d08692fae20c845e97d30eac2714be787e619e25f2c5490b2d2f8e2e7857297c315245e94bdf8bf6088a5eec1b1043208ca5edc21903492f6620f84ed08b52f5e36887048e9f22243a780048fe722143f94bd58b2e25e240ec8910656207421a4bd38d82194c2cb4bd18d82154435a4bcf8b560d645e6c36908b6209c3fd4bcb82c21174415c5190ec31d8441540258146)) (q (ReplayFast.packedGroup 6 0x3366312862f19af274c00b800d002a006265ec625197933564a2861d1281334e134893099a306a42b24ccf819a034c4a84ccd80a205940764ccb83a6069c0fd47ef8cf21fbc1fc877499930b5c0b1830496bb06dc5ae8016996732cc21c84c18772130200ec1fb003a07fa663c93f039627ba662c4a30a31330e01d80ea99830f641ef8676997f0ecc1d88436997b18ac4fe4cbb864e0ca435a483387b20f7428e4759901e0ee621c83b9087513063ac8833098132e618f831b087532de0ab8304996b099c0b283089967106c2458438983304ec382416d983205b2658c3df07ba1c023f7c6790ce60fbc3f74caf8dba190c3814cad88760ce43a94cab993215b419b880e81230004488891f125624a404886f69953052c2854c9f923a327a048c915115a246c39c87370e421cd44898921125a249c04888ed121e32a40608c82995304d457d806b108e0a7415582310df1329e31c8598896b18ac37c40918dba05a423a828f05ae03242598b790fc61f943f58a410fa62a343cb8845055e2cac3828703024212d428f82490bde02443fc4c8389e2320a652ca4115dd328e2328aca9943072c4874c9f801a005c00a8846993b00143d281ae993718fc3804c998c06150c2b24c978836128c21c45118cee14443834c958c7a180c3394be386822f8a649c56503f614fc0e985989923021c03e828a991f2a443394891801a22423c8c9710f2131a623b8c68989300346244c8d86ae322e31c85968ea30ff43a88812971703242598b8b0f0a28dc5b44c8986620dba643c16902be240262bc26902d2315c1844c85908a1462641c41908ea2dbc640c45d18ff209c3c14c7d946e10da56acad50ce531ee23a80c9096610e263cc5490b7615d263bc0130016036a63ac6dd0005315e3f588450fce1ffc3c38c568cbf165c2ce825b0cbd31ce3808a7908b531c63d086390ce5319e36e83031136000a3f7c63d101d000e31f8702800300040018c668f3f106423587c90f9e28dc3c58803087203a40738c370916014409d816d09fe1fbc3cf4c6f8eb61fdc1ad4c6d8ffe21ca635c5410b0d31a62da833116d9319e5098c65857225fa001c0010006310c4b14c4b801a312a171c5c70b31000e00082e300061bda62cc149029e127a62ac6250df531060068c408007000c4f447f989de13d4554454780aa16dc10040038df225f439f89f5051e000c5148161019211d407fc78301cd000e4a3897d0e7a283439f89f50e4e28544ea88e1051e242407f80c11452000a07fc62f0c36275c57d8135025e01ac62080ff1101000e3c1828f0dba151c23a80e702b2059c3fc800285c700041714c3b809a07f2611c93b128a188c5e5c00d18b12df620e843896c31ce439089808f23005c00a800d10fd0cf639c893085c71bdc39c89730e7230fc390873508ea26044bd86dd05c62f2c5b0828f0dba151c4b7896911720ac436e8475051e1f243e787cb16fa1f543c588a10f220b14382813d09220cf25e5c28f0dba151c4b788b902c205640b380038ef201e43c887bd05621b743e487cb0faa22841628b2b0e0a1c0c24885ef00050b8e14787390e42260439a897b0dba151c61f847512de22e43fc8c2305c62d865b080c9179612cc555804915de29043e58c3b1142171c381863f12f1308e14786dd0a8e11d44b7896911721f741588b7d8f9e1f2c42288a10e0a1c0c27a84ef0c7a1de43ac83f9095e147a3fcc16102b2059c17187db0ee9151e0eb8643055e29ec381400180020e4e17e82be8317034c06688808003062c4b28949051e31541c989eb00020a3c63385470561179e02a82690b6e2df22a3c465051e276447289eb0f921f3c3e587d50f16200c450854713ee12044de8419186e0154611845f01d213ac0758359018214e40ab8165141204bc09a80ef00d201b420886630bce285c32987168bcf1b7438182cb048e17bc03c886b0c95151e52087e30f9e200c3c587cd0f3a11944ed89d9134a23944f5850d02d20c24133826104d2319420c8c37087e120c5b780eb09e60d8c06080c5019607d40fb80790ebe1d6c09781350eae21ac3fc806d030e0d6c44185470b0a03fc00a85e70c99319e000828f05621f343e78a410f3a200c3f18c67142e1af43678c6913ee14dc2758c3698d3168c0b4830904d2283c2e085d90b9a28244de8a0103b215045d34c678f96228436e8c650e0a27dc275853698ab2b1448540018d960a3c00082b0865b1e6c3c4400194821f8c0008a170e561ca44fb8c55141d00063e588a114821f8c3e788030f9a1e6c3b187c9146e1f544ec89a511ca1b74381870509d631944fb87410a6a283c1f482690c8618fc31e830902ae05943b380790ebe1fc43de87f900022044235841908be0d6c02a85b7065a0dba632c7cb1142318e36e8b0a8317062c37b87370e421cd44ad896712c205a413483090fc6290454682b118122ca20c5c18b0ded0e4e03580d30269062e39a87210e6e0a3c15887c90f9a1f3c52087cb0faa28dc3b1879b10061f8c4508c63031627e462a8a1083171b74381870509e2062a19ec0f70166039a0c5c3df0dba23444c889f304d2190c31f863d0612055c0b2876700f21d7c3f887bd0ff20004408846b0832117c1ad80550b6e0cb41f6836e80030a3c1c9848b09220b2c107800103aa062c0fc81fb00aa038c07085b3067a) (ReplayFast.packedGroup 6 0x357a1b4c96306d2367615d891086d3258c1b4845508fe254c02a8d8d12ba1adc4b28457153a256c26f88f102c211946ccc6991b310da64b18d8d12ba1adc4b28a9d12ae0da423f833f08a6132426f8c4b11e20aec4888c4312b6058c6cdcd9b14fe25826cdc7351ac12f3e2fa86f494ff09a43b5c76b06110da619589631b1a257435b8965153a256c4a9836914fe114c4cd84a112c216c45e78739129a0aec48885e788f2179a5e7c3f30d7e1b3c2e482b91222253402a816908f20dbc28f88438f36210a53fc9631b1a257435b8965153a2f3c4b18d8d12ba1adc4b2872112ce302453f4d9384d2151a5e7c4491b1a257435b86f712c90da64b18d8d12ba1adc4b28a9d12be2f3c4a98d8d12ba0cac4ad86b712ca258c4ab846d06d2258439a8af11896358630986f4979f254c6c6895d0656258c35b8965153a1324229846506d2258439a86f686d30d644ad86970d2a0fcc2d58bcf06d213ac60487fb0d7a1c845228d610e2d36464ab86170c52312a6c6c9631b1a364423e8d929a931a6434b81d906b235226c8cd8d12b636446c9cd93055536660758d9794521e0a6cacb370565364e359829d053611541a689509b23258c621896308fe22dc1ae895302d2119434c82bb0d8e1b34488805501d61e0c52082b303a607644af8d8f8a9216726c6c1cb125d2e4e5c9830a9b171acc2294d8989b6312a6c3c6971812117257ac5d115e936160ad8304860f0c1c33c8d658f421fa212dc25904b61c626a3c78701d932264b5888318570a7c61542878562351c61b4277850e09da1afc7410d9e17042ec835e895712ac5ffc2bb12552b5656a85628c07076418485850f3a1fa2255c4ab1402174c4de8d870f6a12ac50085d3137a01542dd8a0917fe283c2d182b912fe09a46b244ab97fe283c2d189d9134a23946c28a090b8e26f46c38853095620943b48c8889570cc423b86bb019210dc21d8c6909561a840d586029b0f1e2c6444d8598ca03240af8d7d1b0707646c0c7831aff290415a4d7d88d6039a301c5630352180a5ffcd7d0b461d042e085db0bb21734504892b137a280423b8055066207645ff8c899a9a31925ffc5410d761e0c3c28789148a21343b1879b0b0a158c0ff8c890c7218045ff4d7d93ee35f450085cd0ba6175450789bd176e24aa6bec0c913ee35ee0b084b308ea1aec6b18bfa9af31e743e64d7788a2114c6bac03306a535ce26185010a6d35c602680c701d913e634f87028843117c23084210eae202c27c875a9adf0a44149875297f30a0c2038bf89adb0d0c2bb8d6b8d5e11526b4c6e50da61b54408482b88ea20ac61b4a9b95361bba6b3c03312a128964b08c4312b228944ad82690b461b2436685370a7a0fa469b87ad10de19e4304895d0ba616ec4a9895f00aa35960ec81fe9a6f13ac684c827186d28964ac8475096205a44978a2512ba174c0e589531a120fcc58c8b6295af1e1c4204a2592b224bc258847504d2168c35c85570c1234dc34e8d6512be171c4a98a2507e62b5a6b2c60902d211d413486b91782069c6848d351ac720943b480e69a6f34dc6b189530b8e257a6b1c609125e05a4258847504d21ae4372889917821da40d38d0901cd358631c85829abf13c43804d2f8d6e18246974d5d904e2a3422d8c8d0e0134a635c80c9097634a468d4d5b8d7e16742cb8d5984b6079a6abc43b1aab29a40744d538396307a6a8c3310b6a158c35084349a9f153452f47938e821024240853c81ef0b0c16285eb01ee1e4c4084d4d8192057c5b14d278d72106c2548d270dd1352e2dd89a69a932fcc1594d4790061f3a4d3c6bf0a9216742cb865b03ce002c0cb8c79134e15da692c90501a63492565c46b1595351635e872b16cd350e06682aa9a831ae423a84b11a521b9269fc3d907b63304636836c9a7b1e6c4104a8384d22a0a69dc29d053622025fdc46b17f52ab623a83f902ce2ab269bc4750c1216cc02a83311a6d34e620c84f108b929f61478a7d18c534de35c84b107e61b941b787ff112534d623a8bb494ab1ae42588a549a670a3c5a88a7b18e934c629c837f0a6d34be36b82d904d22d1a696c4291a570a7435a4d299126207c21b4d279126207c21a4cfb938a33ea692c905019a21da691c54914bd34860b484b10a3e10d41d883fc827304e41824d1f81a6033443e4295852a15143bd4297852e10743bd4d1d8492090c0fd4d1b8dae0b6c533413982720b1268cc2431011345e2a185629a2b0a3c5ad4d138ca21c5a688c0cd01a61f82687c80b0a8a1d5a686c8a911ea2aa2684c0c101920aac478829d05363422685c2610605342666789511a0f01ac09a4d05909a28dc19c81ab16d90b2e14782ca9a070a3c5a84d01883610d2323c6470e0533fe47489a9155133f646e899d155133ee4688991155133e61338165061533de0ac80ea901b18f438144bf901a12fa67ac901019a034c4424cf389721834372431f863e0c6c21a4cd18a8a3342678c5490b7a15d2677c939116224cc5544ced82ca1d6a675c54d065133a62a6857899130fa420489bd00aa3222673c04d035608020c4c201031207fa672c5ef041d332e665859899573264655860b101d180e30586030ac220443ae841d018a10ea671c6730cf20924670cb9707f5337e4ed8017001a005444148919386224266ec7910c4625ea66dc4030a71))) (q (q (ReplayFast.packedGroup 6 0x29822e4c5c90b3d34f669e836e887310e441f4ddb8656376625084509baf21144294dd58dca223c28a4c358b4a30d2645c0030e06322c4af4b9f8c7e2e7a6e9c69f0dc937466e88bd697b301542d7835908da000445a894f12aa05a407587830f0a1e244138a4514961e6c5ec845f08c20db434e86a109e6143c1f583f512c6160c554876b0bd21b944b24dd194f21182566c5d915992ace2e68ab29b9f294c5984dcd8656158a6e5c1a70555371e195833112b211f406b84d308b1255e6d484608fdf0fcc28e476b8ed60ae44a689570e6a1c844b083bd0fdd36be5468bf6877b256c4b38c0908da0aec48885b704d222d44a78955077a1f2c53b8db68fdf36743f789570e6a25842d685b312be25742a489570d9236ba6e2c66d18c21b6438147ef92ae1cd44b082b9129a371c4a9876b12ae1c8460487ef1b8a0d5c4ab872112ce1cd44b082b9129a1dac4ad88b5129e25541de8a7708b61a746cd87049b931fb45374dc58ed611bc4ad47ef92ae1c843b58c090d961b2439a82b91b8a25321dec7e7108221cc45083090e0e2c2c0ad816b0c8618f436d8aa90fde31841de85149b8b25846e28dc784d236726d2c7cf0f96200c4508da49b8b256c0b4830908de1f9c3f58787108a14741f4838b009203aa6cccd990ae536fe36c8dbe9b87106422d4dc184ca0c226dfc6db15511f6e3ba87db05c136f62a786b49b7713242294db98db61c02630c3f918c136de2378a1c9b671a4434382510cc136ae23788230fc6209c5468da588ba1a745854d9b913629ba6ccc03506a1364638b84eb0a3a2c7e54b830892af255c58f895897331afc23f8b9892af0ae44a6876b12b6255c4788001189710640648c7b173729a45b749578dea2e6c49789570dee18bc6254439946e10e26c6c6390e2d217e2c1885f10b6200c450845b0d3a357a6c4ca371051312e2668c4a9acb1d943e74d49832e0aaa3b5cd9b0ed6255c26a84c518962e6e30d892e94ff21543db85468ed71cdc37a4603828e142a1b4c15f1ac610e2153c269060500961348b9b060500064b18d6512b21ae435d896512ba36944b182b9054e256c53f86031aca256435d895d0d720da40128ccf11e236244b089631b6624440c08001176e13944a983c90ba615ca153cd6512b21ae44b289630ed60a9c6a44a7f9aca256435d895d0d7225941b48025199e258c6d98d910ed61cdc39c86f11b551dae4b18c431aca256435c89650d7625746c682a79b66244417e8d6512b21ae430186bb12ba0da40128ccf11e2258c6c4896114fe256c0c08001176e12544a986b50ba60a9c3b546039aca256435d895d0d722594301862b125d180e6b289590d7625742a4895f0d7225941b48025199e23c46c4896112c636cc48886951b321cdc39c872112b625344b381610c0536666b289590d721bd44b24d8992c635944ac86b90d7625946d6895c9b0f0d34018857a9acb00941b4899f81a203644a8402592c600944cf89650d6e25742e685d312c2254c6d989110d7225641b4805501ae23c406082b9129a0b740af8a830fce1e1c23880ec933f0094364899e9a8f3594339499f804a36cc488899f12c22c7c4ac86bb12ba174c4a98d8d12b60ae462b894c963f24bc37a86f70c3636224cfc0250b9a257435d89590dea184c6c486f6804b258c0128db312220da4060899f12c22c7c4b286b90d6e25644ae82a901ae153415c88f10aee253416e815f06862a0c4a987e700aa351a6a4c739129931fe22e8c7f01cd2c7e4cf896114fe00946d9891106d2030458f87210d9e2a543e7878b01d201544a9847f090225644ad8b6f18852c7e4cf896114fe009434c8b1f0f9e0ac258fcdb312220da4060878b100603a46c380550e6e254c566c4810d9d29fe6d989110d321a5435e86bf12ce257c2d681d90c7e0acc6bc8584933f267c53f89650e6a2b344ac86bb1b4e2572566c99f004a36cc488847d08fe254c02a83690572035c4a68c871b3129fe1b486b90d6e25644ae844d0a9a06ec2bb499f804a36cc4888369018229fc36787350e821d0c4b2895b129a1ae435b816912b225746db80d71a9e268c4cf4a7f9b6624441b480c10d321a5c35e86bf12be07641598d490f9e254c3c5880301ce11746c3815309d61d0458f40259b660da445b846508e2254c4b1846b12b229fc4b08db7082611bc4ad874108120e2c1c18025159936de4b183690d9e1cd44b286b7055225742a68ae894ff11ac4ac836901ae29fc4784db583762ba253fc2b9129a057c6d98a7f122136ce15d89629b13255c2648d889b631af435a4daf95f224ba6b3c16101cd1dae1b486b101720a6c6b3857686d3258c6ce836912b21ae44b289630d7625743b589611b5b1cd46d3c61d0de91dae4b182b9129a09a46d3895b02d21daa521cb5114860c22301c5ad04d218fc3014dab830202426d4c80310bd369e1b4895912c61aec4ae86b912ca369639b8d8d8dee1bd42628d9086d3258c6c6895d0d6e25941b4895b1b4713446cdc7370ded0da66c6895d06d21acc15581a712c60aec48882b9129a1abc45b850d02d211bc6cd895306ba16d46a4805516ea257c07582690f06258441385c117a6361a6cdc9631b1a257415d89110d6e25941b482b9129a10944ab847f1b36312c26d833f08b1366e0b48d9a9b4316d402a8b7584022dd40754d9f991e) (ReplayFast.packedGroup 6 0x16cc6f545238a4622dc2cf8413077a254c23f8a250d9e1dac4b286fd0da2322c1b08c090e8225841348d21056a074c70587e30fca2a345258703157e18e416e859911e21abc4cf4e0b8ed6259451283bd12a6167c23f88b70826148c37e8c8b18121b3c3a0896104d2348415a81d7056213f445a894f12aa32d4181877505ba24bc6b788f11772006c06b81b712a2109c5514d218f92290452587e3157e0c2416e815311e2134c06b853506e21162645c76b12ca1b442cf83570e0a229c45287d110060ac435284628a4722dc2cf8413144a0ef44a9847f0d9e0d5c3b5896509d6148c20b8c8b08c6259c53b86d111421c12291c4eb116e167c20983bd12a611fc51286cf0ed6259464589670da22f6438287410a46229c4b084530fda09a406b830305ba23c2645c59f06ae0ef44a98a251c0e1ca44ad896108de09a42308b9794de1fb4418459f877a254c512876b12ca000445a89551916259c35e859f0f921f3c5208a37100621143f18cb51c0e256c2378a6f04d209844b087291bde256420c8c371a4213cc5cb4e078d7a1204701459f9916259c35e8a250ed6259445a894f12aa0ac415a81d303b2075c4af859d0b3e152431c865312ba258430485b304d219cc43c87ed0f6e32d41848ce702ae371e6b7877499170ef44a98a2503da1dac4b286d117b21e4c4b0826918d6257c35f8c8b056a074c2ce859f0a9218e44ae86090b66323a645c1ed0ed625943688a25077a254c5ec879312c231ac4af86bf04d2120400088b5129e25543e48a410f96292c3f188a1196a0c0c3818bd719160b7431e86430d5e15444788c1b199e2a8c679895898d7076470380028f2712043a0840907060e2c014805f014602943c9853b09262fba5ecc76b12ca1b4437e895b1812164e58588a7114a1f444018db6877b28943b58965116e0d8c02a83bd04d209844b0892f06ba11c470b89670da228744ad87410b261aa435f895f03b216bc1ac82b50f9a297c3ce8c6b12b928760b48b0b01d61da445345938ed6259451283bd04c209a44b08363116e0d7470b89670da21b3c5ec895f0b26165c2ce863903a638222c9ca2506c60ef4134896104c222dc1ae86cf17b2257c705895d0b6a1dac4b28e1712ce1b442388055000214fc2c9859f0c721c0c453889f114a1da43e8884d100603ac15a8a1d02be07bc60488f11b8e15a22c9c25f03a6164c15a86890f921f3c3008a4b0f162cc417f80ea9c2f07b435e87290d9e2f644af8e158ca630445e9859f0aa2384e12c81e697b311c40ec8bd9056a256c3e7847d1006269c4ac4e118d4a117a707c705156e1462706c607035228ca1dec363144a0ef42db85af0b6a25844af895d1c17152435f876b12ca22dc1ae8be10b3a165c4b381d30c721b44704c7031c0f29ec15a49a786b22faa1dec3bd12c201541b18a250ed6259445b835d08e238140e981d912be1afc2cf859d0c72194c35889670da21c0c45387690f6e03a46288200877b11c41de499f81ae2a8a1deca2500aa0ef435e83630ed6259445b835d1c0a381c0e981d910f2257c2ce859f0a9218e44ae86090ce50ef64d38959133e11f41de499f944a01544d3895912ce38140ec895f0d7e074c3b589650da2381c40288a70e0618e42cf859906ae15441b5899f065635aa703c0550ed21f443db80e90562364c060828d1b95269e51289a71c0e259a647cc8f0e05381e3b589650da201541b18001116e0d7470281d303b2257c35f859d0b3e14fc2a4863912ba1c0c304833115ab227c4268562934f10b402a836303da1dac4b28001116e1af41ae8e0503a607644af89a70b3a167c4ae853f0c720cc43048ad49c0b07fc55a82b49c071cac3674d51818a032c3a94d37818a03a2636c4a915512e9e33c8c6d06dd28965d3895f0b822584134876b12ca16ec4ae86090b8e254c02a85a3000222d44a789551a6e364c0c48ce7034e380c3f287e70fd228dc4268a4b0f0e1e8433c83f312b628944ac847d177223c40af82dd117a03940618756944b1dac4b289610c120154000842d08ee354407584a102a62892701cba712be171c4a980550b4617044b082691a6e364c0d381ff03ae16ec4ae8ce703121dac4b28001116a253c4aa8cb506060c2453782dd02ae256c36688f10eea371c3a98bb912b211dc062841d1aad2ee606b8bb9154534de5d3895f0b822584134876b12ca16ec4ae86090b461eb43d887e710e60c0c1848a6f0cf20b740a9895b07d21b2436688f10a7a14ec2698d3712b12e9e0ec8ba71c031f4415a4ba78b4638044b085d912a617344ae854103b221845d34e0183b2168c1348e0112a601540ff87ad1482288413485a303b238044a9805503fe1eb45228ba69c03076470087cd056938062e9895d0a821dac4b2860904d207642d180010ec628ec3ce87a103fe158c2c3867900920cac1ab83e90d9a0e126ffc0030c7e323a6fec6bd0e521b3a6fdca4b0f5d37e636a86e8932f1afc4cb4df784ce05ac1854df5804a18fc1348a6c9be713cc2768aa89be31a6c2b14def88fe2c1a6f6c6090cf12c6658c80ec95272a4c3774deb8ac637a634d86e4957f1b4400086e9166212843008609157e25726f3c6051bcd262613289891552379e36986e69bcb190c31e8aa89bc72a345eb4de1860a377e5ab80ea9bbb06fc035823d046617dc1124a6182c2)) (q (ReplayFast.packedGroup 6 0x26aa196c32d01d5253e4a786bd0d7e282c35580d905761b1c4968455068a375a4a7ce790d7a1afc50582bb125a253c47586ab0d5a39f47408a031cda06dc714885d0942137c26584dd0572285c33789810d6e31cc00080fd1d07087416a4e81839639f273fc0a700bd39f635e894a9cf72d8437b4e79929e1ab45324e778c361bd26b3c46f1acd31ce36b8c729cdb11fc6ebce6b137d36d65ab80e6929f1af44868e6d1b6a27e473b8a17129612dc35e88eb08261afc50586ab0d5a1b1415c82bb0d8e2604496816303b211bc73589bf1cf2280c2a086b70b52253c07380eb0182012422a82ab07160cac0d383e90ad2375c28f494f8f061e145208a4b129d39e635481cb15d139de36186bd0dee1bd41e784c90cde186c4a54e7183a20aaa736c6bd13be1aac736885d01a20ae436386c308aa114c4c083c905ba285c4a586f50992186c00a4e6d8d7a1ab415c86c313020b7416b8a170002252c37b821905aa0b3c57d8149168536d635e890d1cda36d435e82b90d86260416e8e709b6b11f435e88eb08261afc50586c505720aec3618981125a39ac4df8793142216b46da8a030a8239c4134815f0d561adc3048a8315361f94250884d1b9a11426dac6a91b6939ae0ec8e6a9ceb18043754e738986133c00b4e6d8d7a243473682bb1ce61af4501885d08fa1afc50588eb0d5624b471480d10942134422a8e47142e0cac73a86bd125a23ac20981a70d8a0ae45e189810f26259c0af8a1104d22eca73ac6b703b216a42a085691096213c5208893129d39ce35e847d11d61aac71484d10572285c16e89809cdb0aec7364e71942e39be26886f69cdb1af442e847d0d7a24b435f8a0b03b21aac0688455068626fc735c5af116919be4ef8017002a21722f9c66f0be535966b282b09cd30f042084e678a82169c2b24e6589e20a1a731c62b047939861a685790df2152c26484db001937561f984790da218242788dd486bb011c1ae4d3d9a7a10d2236c5ab0c7e11b272fc32b0aed397607e81329cb71d842304e59865e0cd45194e4f8a82169c19886bb134e393c2b44e5780660d42380c6d10e01198634886610d1d395648180d31c711a9e22f88030d4d2eae20c84bb01922eaa729c8410a2d2f3e38d871704ba2f3c32e4e5188561ad2727c80310a50c1e0b483f3060d255e1ac89570b05393623c83f3111d2b0635d8ac09c971c6438b8e49829e14225f6ca3714962fb2377c1c7069a1bbc2a584dd09960032428c45508a60cac250856310a21baa723c45508a60f241a94e4585b623ca447c161096e147c44786ea9c8736a422f4e418bf21ad2377c1c701aa1abc22b46eb8dde1a4c3754e3f90ae19ca6cfc5a50c7e367a324c6490e0510e60b184b308712546368860912a138f65ef871e9c77032425d8ba89c73218c06689029c6f128437b4e3593ee1cd44f94ba98d722ea2719ca0f0e422842718c3cb06a938be4a4872112951ce671787430e72283a717c97b0e6a25fa70fce1f13021ca44bd4e2d8e821d144bd4e2b90fe1d0c00c4e2988a6114406883229c4f17dc1114e258cae1c62711c6b70c1238862a085a50ac910e621c85189abf1b442788e211abe19b43348dd49c43227c4528a4b108a1b9433785149c1718243688e0a9c3f1cb43a18a109c3b25d43a189f29a371ae468d4e0b9c161b9270dc29d10b938660cf829d10fd385e1f383e50e2d19862fa86609c1718fc4468a451c0715042d2858498c311ac23789e080530e6c1f083e300520e0a2f9cc610cda17ca639c28f05b22d4459b86e8805300a41aa4c4989762fea47ec29905a1217e47e8c4888db0d6423684f110be1a6c3508c72968305045a0462393ae188c3098c409bff015423c80ec84b3095412c81a4971f0f4c5c74df98c2a30c26f8c345177507c614981f1056536765d886e49a471b4c30386e69a4310ec35085629a1f150c6874cb5895a37e23f8c74f0fe20cea3e0c7530f81322e2dc8d229903138431186f8988708f4119861504492f862dc8be097b337c43734bad8ca61b045cbc717029e1c624b1c00112c52c0e34f82b0957f290451b8bad0561289625086ec92b72c0c3814001800236724aac1690615254e35e8e0292a316946ff494f96420aca45bc15909e63204075477183ae07543b841f183e203a2199c333087500060008c42916b11c41ac88b508be1a9435082b31af2161a45ac831105a1f443ce82b30d46161a3b5c6bd0b8238522cfc29b053a2542291c2dd15350ef6424876901d500061de8953144a22dc2cf841300022584291896717b212043a086ce8a4700044b0852312b222dc2cf841306ae0ef44a98a251c0e1ca44ad86cf08ea0d841bb8c0504be2e5c5f54001877a254c512800112ce381c55f895a8003148c4ac859f06ae1dac4b28001116a253c4aa8c8b08d61b445f582b5106220a453b81d70fda292c4508cb519e61c0c5eb863d1835322e3b589650da2148c4ac8001116a253c4aa87c914821f2c52587e3114233cc65a870317ae18f43218c1a957f09a42cf835714de1f8c5208827143610fa4aeca3717f5148e45b859f08260d5c1de8953144a1dac4b2847f0d9e148c4b38e070e52256c4b0816904d20c243f187e51482209c4268a4b157e257406b88f1096e0b74604cb2105612afe20b843e92bb0004229845509420cac1a1895d0c12) (q (ReplayFast.packedGroup 6 0x2c2a75cc6631d5216c44914eb18c323ac275bc2190022002c48b829f00da01a400b8adf162a154c459814905f2096412e82310bfd3ad6317861b002d374649089191256249427883591ba13ace0db8a649d6318b400b4e999242246474c89249d57093c7554eaf9d5e3ac44fd85ad13f93ac62d485b314093abe49189270b4a2492756c219053e004412c82331d5722fc17c412588a2049422a4ea99d5216cc2db89b49d5327f42da89b89d4f18242b64ea58e423a8e37a83cf0ded3a864a3872b12953a7e4c0872b12e93a7650a89f50e5e283274dca030e5227f274cc92708da24b274bc12f026602740384be9800e00444174b0f87422fa2553c3a1154d245e0808917161d3a5623f8a189a0b032c6824b7d818a2df2749c2e9059d3a4626c86f69d1f0f0422c4e8d869a22aa745c25504653a2608081309d0f06ec1554e8580d608f20b3c16710d7014407542e580f221aa110c2e504420b3a6ceca3714963672740c6110ae939f608082d09cf317dc1674de39046378c3f14ddf8da2335459886e90c1e12945544a43937a290c4fb8a0f0b6e09a402a8477085a276447289a50bbe285c6a5815702ca057c6ef8e7903ae1dd474081d9137a01545048e7d0a8e1ed43c580e89d0335bc6cb80e89cfb069c00d81ab1576280273cc1ff0f5a1ebc5208a8d146e0abc34c869f0d4a2ca4659c7030c7a32ca6efc0c5019639f26a5c26900aa11dc632cddf0611290e62b8a0e8bbf3194521872b0d7a12042ef86ce948710b4521896306ba26f423584190dfa27644d282bb125639e402a8e6b141e282413485b71a96280435d83311aae030406280cb1786069c5ba815702ca39f63b88e0494870a3c5ff89eb06ba26f437e89d9134a07b473c8e6b141e0ac450482690b6e1f345208d4b0ec62804673833108ee01543c187ad0ff607fc1b783f701d203ac06281570ee1177e2d184810bb235142e385df141e2804504892b03b2290c6bf87ad0fc6206c66681a712923a0473e89649d03120439588e713b60a645e18e81121612ac4f580d901a2220c10c82d5059e05245a18b150216102c28085329d032f0c14c88e713b6310406988831912086417882ef162a0b54513840b168614f273ec1d90a8209a4286828f16a21f343e7879d1006161431d8e7d12162ee44f586bb186e10642358cb29cfb057c16b83009487176450785c7141207646bf87ad199a03042e38a090bb2283c13485a3034e2f0c1558965051a2e1c0708a429cf306bc50b8acd125626f41ae8e6b0ed62822736c54103b216a42c3886110b61f444508b2916a1396614f855103622f6a6c0cd8101d531460ec8e0088771aec4128855087631442b44ca783a6329a727c6270c2a337a70ec1010265385610e86150c9e17fa705c101093d37f60d786ce9b8b35ac2b94ce387b2371265cc03d19c532ce65c8cb286d303241b4435f88260d7a6f9c045008e166a6f2c3e307ce166a626c4b10d721b443748c4d1119262613689888be70f642f94ce39982338a428c6b710a132ce1ee8cb286d31ae41b44dab89e236aa69cc4671a7132ae35d8caa8f4700ec3d14ddd863639624abc47112ad348635d8d209b3b1ae46ce4dc787be37925ecc6b717b1360e1ee8df28ee300f43b84c1b87ba306a3fcc3dd0ff1105656c84149a8711c47274bed8d722fb2693c6b71c151fc618d87f09a471b0470a4d1f8016377267ec9d119f9343647d8d0c99ff07b404848898c4e22224c7c8ad131d2f1e16d8bc6973f16945cf49a788d2269a608c6c118211dae394876a8f2717643c9435f808e0d7a679c6d51a4d336635c8cf28cdf18643374cd58d6e348a560c5a7158100a60148ad8971b15245c64acd8e822b322e4c6bf0b9132f62e08dfc98830a746a14be38c3e2f8a611cbcb184530c67168e1c97eb035c68f4bcb8c3633625bfccbd19a9264e2a78992929f24ec5e5474f93ae31022cfc2990b3d104e023841286c3011c1b0466f837230c20f8c9df001a19ba0d7c6bd03e206bc35e894f13da1afc505874f03b239ac4df8bf50d321aec1598a030f9a174c3b18ccd16fe28425fac6bd0d7e282c3a78e6b137e07640d782b50f9a1d8c6668a110bb22fd2666c5ad04d207ea5fac74f0d7a1afc50588eb0826253c4f6846b035e076473589bf13ba0ad45fa80510f9e200c61b87cd0f3a1d8c3e4884d03da1e4c4fc84f309da2dfc50185410b522d2c2b485650b0a098419b85e919fd2dfe35e86a916fd2fd63e7878b0f9a1d8c0f680eb03fa05a42d185ad1b052dfe52f894a8f4701443d14a3581d233343d1c04d1b8d1d3e35e8b7e8d8b0ac41a0c7d10f0106be35e8b7f0d8a1af43548bf5140606bc50b8af9129506be35e81af121a28d44a789ed08d6106435c836903e30ae44c041af946a1af435f8a0b1cd626fc5fa8a030d52069c3628577068e0d041958575129e27b4235841911d226a435682ab019a1b0c42e8e6d030e285c35c8d570876013440d8825035e29043b487a303e21d3a736c6170dee13343374a35834e1ab451a4d8394221e4c4fc4bf5834e1ab451a86c70d7a1afc505894f13da39ac4df81ed0d8a069c235841911d6104c15c898117ea39b4486815f1b06039a736c6ad01a60aaa5fac6bb0aae2b3c024805f1aae029c5fa436989760da2639c73515a5215e10a82ce8b13215c2c449ab8d52) (ReplayFast.packedGroup 6 0x57c609848108fa26bc6a589c287af0f5c4e38029057225c413483e707cb13c41f0ca6f0fc629044138db687af0ae41f3897103da0f5c24086cd135e0f8c73589ce87af00a4134898707ae0f841f2853b0a66054c269830913861f8c3f3846b1482209c3c382b5056230dc07581d709fa1e8a584c6b90662182421a8ad9964a1b920cec19d03cd274e0a98090922f16ec58443e797ca277a014c02913a60f841f389d715b21b24345825f0e52277c39a89db0da21d044e3891712e2313c5374ad993ae00a44e983e107ce1a1c2ed85c10bb2247456c89ce997306f411a4bd183962f0a2b8c23501a6221a1bec45708a615c401a837d06a5291e0df8e848053275c4e980291396188449d4029805224ea1f1c3e301160f9c523402997a207b44e983e30746022c1f38bcb1c9e00a44e785c1148f1afc2cb8de50aa2079a014c6010b5232e40ec8029148e2b6673589ae948f07b42ec8ad88053155c30089c3148e00a44d74a478a820d645238ac0805317643638028997332e40f682b912e235a44d785d9159a271c0b48ad9138612c4278882a95b30f8c04083e108fe0e0c56c834500bd35a665c82b91ad2270c1ac8e17138e13c47364e17811202041f083e50e8211f42998c1309a605f26b4c5a915820cc4429880100aa11dc1ac836a9973277c3948be5835e385a5e8c91d0576275a584c3e307ce1afc5f24a4382be2eca4a8c303149a2cc248bc2b913ad22fe3ea87c89167138426680168be719cc2f9867090e31cdc748481788fa37f23d3c48106b918ee06b86cb08b1108e45980211d92189c40b43fb8d721adc4f1425982a604d2091c1530611008600882191d6e22fc459801104323adc615842315b600840d88b09047603e45214021802230ac75b800b122e086475e822f1166048c2118adb1d86247c01086271d89008649189250a82244c456891b0846093c12f83af0432061c7578927118225441458259011e02b40cd823b079e04d406082bf00421f9442c88710612190433c816902ae1d7c40c8add07f500862a086b7122a246c4268a4b1c42158c5608021123206b476587a7124212c46b4442384322f74119819b04b1048e21181231855108e10c8eb71c61048e0088123116608bc76182191d6e3b1456d825f03da18041e78627078a04d44f3897b140a32440608eab141a18ec4f98ecb055b39ac4dc412383da22cc1d783a1045e3b0c008800b122e086475b8ebd053e061c0878663036e08cc11d825f192218041e783c51da206943548bc3059e0b540608123049e3aac58a80ef057e1974047853f055a25cc4bc81d917a225d425884751b3a108a5e8cecb0e1f39ac4b642ad83da198c757870f0d6e0ab42b28855109e1fb43db8873061207ec5378d9302ae32e2387c9e313f618ec4f78ecb0dc339ac4da463b89622f42156c6b7055a279431d884d0ac60cc44db8ecb13e212c423a8d9c8c771f944148a6f13e21cac387871708ca13ac59642ad8356076415685139afe1f8a156c1d9055a108e3e482b4855b07646bf85410d6e21342b1831b14960c0c18481d90f5a21bc0ff8cc10ce619e401d83670c763b343e787d11da63b5c76c8513055a1b8425f84230f013b66372869d01693b5e18d86b70fe21d741568d689da70c6c35b869f05261b9415687f09da309340f44ead8962349a459c0110016245c00b8eb7043222cc07c8b091856154c761829f04b206dc75686c10026394212cc1b704320a7c0d2825903d12f4653784751b3a1f9240bc0111da20a7c00589171d862f42156c4b10972182413485b3102e212c42a884f14821edc43981ff003a19e415683fa902f12c425c860904d216cc70088171c0938062d986b703560ce475348178076380443c867907f6205c40a82ad0eae35bc3e7841d01690ab601d88151ade0ab2768ced11cb2154475b8219053e3b4c0db8ed584660694126828a9da73b4403f807d05f230aa444ced11cb2154476180110016245c10c8eb7002606dc119823b111232447698ead1855306636886b90f9229043e58a4b0fc6228437283090e0612a460c8dc69da70a7c008800b122e2f46009842b17a10e3624085c707193b4675b8219002222fe45f8e3085c71afc1714ecf984e138a765c4810e1d3b1e4278564845f3adc10c80110016245c1178ec71d8908be10c8eb7045e38c60db82328bbf11ac5f5422f8016004448b82191d6e3af47618ec91c623ad45098601053e22fc11785df12562c2407c82d494870f3c09845df940227ac10c8bc3018225fc521829f03da3b2c504854103b2177a765c97f0aa2171c0d2824d051602940568ecf071a20c4240876916de27da2efc29f0d7625fc5218ecb141e16cc12f81ff009207b415a87c90f9a1f3c426879d0f16200c2b1832b1d9e2824701863f16de285c2ef89f69d9f15442e381a5049a0a2c0568387071a0d5c2328bea9d971eb45208ecb14123b360ec82b49d971ebc42687ad104e290450785b303da15442e381a503a6093414580a5015a286c510856306560e341c3846506ae117a764c2191d6e3b12288c7e710e614441844ec79d6a393a762c1b704753b0e14f8eb29d6f3adc6154e5983c23962584c01117ba09ec5844ec193fe28343048a1292a3248c493892d12a2249275fc38d070a171c1b04ebd83723ac411d4ebb924209a44f94b0b8da2))))) (q (q (q (ReplayFast.packedGroup 6 0x1be4761854b158e2bd43a5470787be0f743834f5b8d6e09a430489509e7721342b445858b0a3cea7acc12d025e01b4114889d09c53d5e5908b508acf159c34a856c9bbf1adc6ef410b859e042c16a4f558ba62c727a9c16305ba0c127a8c4dd09963ce2795c163096e3caa7a7c94905b224ba7a6c2930ee13d2e03f82f89e9316ec2a486bf1e42197c30b8c789e8f075c6374f45834e38826dfcdc71b7e1c0a7a1c47316f5042e0a4810a8b0b16147a1869f16a13d0e31f85ad000616145458a228b0b1f2c45087cd0f3a07642d6858500053d064a18c7314093cfe4fe8c7312813cf61ae8aba9e7718fc38388a711461f443ce81849e730a8407e8e830029051612a81449e6f07646194ce389f20aba3e2c09b00f2338c3e2826e95ff06dc57f4a8f89e22a3a79ac1e70b313cce567803507113c5e0d58f169d6b132475a4f31834e2d2a58fc269163e1fba797c5bd0a922be2796c6b91e570b7452988689e5300f415a4f27805e0d4a792c6e308692aee35f85bb15753c8e3688cd91b8d05160a282f88b5f16bc4dd4f218b3a165c0cb8d589e3f0a6435a4f1d8c360054006882e957715246ad859d0016065c55d4f1b83920aaa78cc63903a6166a78bc3390ad13c564a08331126d3c4e0eb88089e073c0c4f44f11839e06ec4404f0f80d634ea786ce47006a11525b5c6bb16d51186596846106b226c2785c5dd1e152a3e2338a8e9e1710341c54c6784d2319a6a5c4c91a953c2610581a49e0f12742154f058686173c1c14cc588b623fa445c4ef19891fe6193888a8dff1c0c32486450ff1161634d86ff0b093c0e35d89fe9e032dcc11e4ed38c263b4a30ec6f90dee18743a54eff8c3a173c2ba4efd89e2370a637c3db18dd3bee01f8bea9df306a43ab4d1d8dee1be4312874a885f0cc44268a37085e2da20adc15b0a3128f64048d0b147a347244dccc91136318a77bc1b30386220277ac6f70d0a1be2779c0d101b232ea778c0330aed3bbe30c8578839b0d340e685789ddb251c31386150e9d3bae76189089dd3053c1794af783822bda773c62d0c321d3a772c26506053b8e2e68dfc9dc3185c4a74edf8e521cac4f94edd801a005400b88629db7132c1a44e0391da380c4874ed9927e186c74f4d8f8b76363a056c687015a1a2276bc4cf0e9d2ce62bc862d0c321d3c2618b38952f24d41a4430b952e0c2a769c4cd03e12d0e37b8ea30dea24345a1894a9d9719642a785a09d93186c3a74ec5801e001c43b4ec3899a13843a74ebd8c0215d40e089469d6f1c8c37b4eb589b63a7a758c4dd09960052757c12f0266050c04e81829d57136c26481f09d1f3a3c29e4e9f802a003400b888486930d341a483ad1d0b005400b83229ce7005400b800d10ed39b62a686b49cc30d24316857a9ca71bdc75184c90e9d393e32985c30d0d38c61a2845899bb25ec3098cdc9c2f10943a749af896226ba70ac6f70c3613344484e03899a186c64f4da59b4a3a7a6f2c549038215da6d2c7450e5a27e25c1cda51706285a6d2c7210e5627da6bac9ed0e4227aa6b4c19703cd352e26d8790989f0fcc23c8b530ffe05847294c3588e226da588cb1103fd2ebe1958479175d30be61789190b4e2492617c5b50b5226da459c6af088615e200ec01d1165108e00e8422804300740104889803a2222616c01d1d69304e00e8eb097cb0074739422f803a08ba5a0c01d16812f6600e8e608ddf00743774277803a09da5aec01d16b9003600e800c802b007400a4985803a26125d2c01d1749005e00e801695b7007456d4b15803a2c525b9c01d18592cd600e8b3495fb007457e4adf803a2b7a046c01d0119289e00e8a2696871334592c61b03e12bc60968135092e04324efc62d0479276e1a5845893af183c25f49cf922e251a4e5c4510066114a4e3c4c909b61d3a4e1c45108a62bc46ba49af95b234d24c3c47508ee26ca4b8c54f1c2924ee0178b8f06a124762d98564922f1bdc26a84c51cee1d3a465c6391a8d231e5b98d92910f11dc4dd48358e6a241a3d2c34308b118ee4f4890909be284a2b8c1f501d514464f5890b09ba132c66f445b89be132426d885e8873281c2ed8a0487e313c46d243e3803e1db20d6c03506a5001600287a5035900764eb82bb003a24721ebc47f1ad90e961ac845a87471834375401d803a275a1cdc0d300d604ca0c6c3f10cf1022e16e8a828113076461a40818376073c2138326803b007449d4029883213c421c401d87ae00744ed872113be1cdc4e38029057225c4134808b01120be404089cf0b5a0764699863f12c623f40c689cb1c06216c4508510831b12d45a18bd081030f5c0f686c907c5007601482b912e209a40f68987118e022c2b88557122e273c0f485ad03b2020418187e30fce29043d88b5103f600741488293031a00143d240818396232c1d1808901020e941cd82dd05b2217c4b18c4105322f440698835110e30ba2b8c2b912e20f5c36f802904d202040f6866301160a2c46583a301120e941cd89cb0c6216cc30486b7169e258c31d82dd10be1b241f189cf1782069c5e18c410ae118ee35b80290c120e8c1d2839b12a2277c3958303138e1f944268a4b0dd62f6425084b709620cac42f863b13850f9e11582aa87af0ae44b883e7005209a41eb83e5138d0f5e15c897100520e6c1d183a507ae217c044808102fa) (ReplayFast.packedGroup 6 0x186c11e401d8256133400e8c2d043608ea53ccab70fdd025604a890a945700bc1a848a585321304155488b83162422260c9470982242241ac9031282108c71c42438482090c704481989e2399461b881394f22ca23edc6bb1f111f165c886b114bd151e2118bd114be034c06683288a3b032c7be44e1913a3b3a260c42303150256069888281270b644b1401f803e024c04a82bb127e03240af83eb87d610ce6398eba87d731841db409581260aec00f809501250f8e3d687af148234140fb43b79b6a0c2204acc61124224fc63989f30b0a27c475d8991138a02540a9816502ae07e41f583b706061f8c3f38a410f620f8a1dbc6bf120224fc63989f3124223444c889c50dbe0edc38186390c861de43ee82e10582024426684e11d3e186c2a786f50bfe1b2410d82171e690fae4c889c5114e1f443db83e38a8e26cc79789ef0b660eee0fd82010562075c3d143b78d261a7c34e86dd1f160b841dc87dd10361de45208b5a83f3032c06280e10ee20ad455a81f8812b16144f888d11322271418487e30fca1f9c5208a8d109a1e1c3d8854713663cbc4f786bb0b6634140fd82011932075c0ea805101ce354415880c50eea1a8c594875709f624742b483bb1015024e00f89f4805313045d8401f8052007c04a8a7d01250d9e06683668127128400086f705321cd437c809302d211d413683f906121fac42284f10a39025604a8c82872323d406680d30631024e41a89450126108c1558c4106cf034c00c415b91da243c21180cd01a6211a04ac029003e05a423a80c10866025418487e30fca1f9c5208a8d109a1e1c6618c63094612bc25080010dee0a6439a86f90556180404982b10d3e1a8c6e3893317a20faa04ac0c114fa0aec25984a100021bdc14c87350df20aac049826911da243c2118231039239744234093906a25141158a2b1795015e13683f917120c2200fc01f08ea05a400086dd09e2383a00fc16908ea2a3c1b380570126007c04d80951631024e45882bb18e622b413488dc80af13d40ad8e0f107e008e51b8bb0803f2a3c1b382c1057605a423a8023107a212441f8a41151a1da451b80ed086e2ec418d801e804705a423a88331116147c02b88230046243c48a8c73124e09947a187c5114e227c3b48a3701da0f8c21b402382d211d436f826104d20e443bc87750fba0b84011875f103211d404983fd01da2e2c3c48f3f16fe1d8c63c8b491e81007e00f87030486204a1c8c4750dbe0984134875f0ef21dd440c87dd05c21f6c79f8b8b07fa008e1c88cbf07620edc40d8825004629040fb47db9b5a1bfe0e5894480af11d428f888b0fc61f943f38a8d146e1e1c02b436782d211d415d87db114a0d9c133826d0dfd229601d803d1b011f6e0b484f502b6383c41e869f14510d9e14c82bb01920b040b484750dbe229441e8849151a1fb438387db06ce1bfa452c16911490d9e06080cb01921b7c13087790eea1f7417083050fc61f945208a3706ce07da547c16906121fac42288a588ea2a12409c7070ecf07dc3ba405788ea330c38380ed086e2ec465f831b00ad1bfe4878c73124d191e0eb82b486cf24cc18f8b910d7626520fbcd6f0561070614c82ce81271d7c40c87bf00aa0ff202bc3671b8e191a014c0570e96251c0e08909019211d45638f030051015e0e089090966032447089d502d211d43318093114e227c45287ed0ed228dc422830901da10dc0ad851f15ea007c65f836707fa015c40982610ecd024e33181c1121212cc06488e1134227540b4847501261f943f387eb146e1e1c422843701da222c0ad851f012e32fc5de40938cc6251c0e089090966032447089d502d211d41848a8f109220fc3b48a37109a03b421b809306562ec4707870309ea090c3df805503ee1bfc4dd833713fe173c6a946ff89de1c0c33188e113421bfc5038d19191617a42f68f030aca27fa5d8c69317612a3e5478908977b0d9c32341c183821d2c5b4c9470c4b1bdc73b8ec2838307042508d1d128d0fae18d856b132907060b482bf07d6229c44f87ed146e0c2412f81c10c490fae0b482bf07d62ef442487ed0612097c312c9bb128e17740de862516d208f40358d3b055604ac77a4bbd82d211d428f83e9137617744a38b69837a09f43128235177a3b0c37c43eb857e0fac5b4883e87d705a447082bf03da11d444583eb0fca2da651b81c1928e07040de827d0c4a27fc11e8b6900d6030469d82aa87d705a44d0851f07d61c1c08786df1046056c7ae87031f171b7436c86db05c21f7c4084f898b6a10ba323c3fd102a204c40787670db2191a6e0c54b1d851f6e0b488231b821f6a5dec61317793e1e2788b1e9f0b0aac358829b1ab5008e02680228edf18bc3c8405788ea10dc28f80ed012e32fc1b383fd00ae1dbc40c4f8389c213343c84dc78e06371c3824f819202321c796c4bb1e593dfe02482089efb01340764f7b8fe60cea7bcc61b043a08d241ac4a1096620d437b47bf8f7e09ba7bbc337086d371e27a8dc69eeb152c2ba4f7389c23dc631786f89edf1b6c277870499d7174c2bd8575068e33aa7b5c3431ed62cfa7b6c34317763dae04084549ed3069c5e14f6783b233327b2cbeb1ec71fd41ad4f619e321c0a6ddc4251b753d7e1ac85bf140d056e27a815a9ebb0c2428f82430f892bd60b583090136147a0e0c1c10c56)) (q (ReplayFast.packedGroup 6 0x9b40ab80790f5607cc289800114c60a3c161819103bd144e0ad8bc283e7069c0e185650ada02c42a28339131d00f6368802104d200f41ec83df19622a4445185a30b661e844e486750a9224e43008a5c807b1b4458d826900421bf417e88d505b2000401e85bb0a920a640f986010ae631e410881cb006a0aa441c88ef01fa32fc1848153025a04bc1e8807100fe01f458641f3885a1bf400f85490b761b4413486b90d7e144c65f830902a607cc0e58bd118f215dc060862d0c320cac01983510cbe12041b88c190dca128429a84eb17ae227c51b8aca98331ae4449881f159507ce0b281570b6e09a43688933116211ac6778783111a336460c82b5056207cc0eb81f9146933be23588b10afa290441382b51e8e2faa65fc5490b761b4435f87e314822a3438186390b32074c15a45138a92155c3688b1b04d21ae400f850d191e18e431e86430b2e16640e985130612055c0b28cbf19b21b942548cef1a1a22240e58bd11882034c1924cbf9132224c44a87b7103e1e840ff8cbf0cf100f63688b1b003e3384304803c99c30a644818941084639545e181c91716218a01ec6d1163609a435c85b3191e18f43218cff1b8e336437284a109523384184815302ae05946868e091e4600ec01e8e049c13108c1c88bc3025e072407e831899c316cc35c87e30fca29044268d1d1e5209a42d986b90da2323c3218dc70dca12a466c863d19c2202a6e3c5b304d2007c2868899112622543f687b7103e213c3d083090cf2055c65f81ff007a36d63b38d1d86360c842b14cff8b6609a435c893311621d9c66c86e50952202c4088ce10612055c0b2875e99c316cc35c87e30fca29044268e0119a21d5c14982b08ecf223444c8a410fda1edc1848ce702ae05943b348d58da22c6c13486b906061f8c3f287e714822a3452587b10e0633646f38b310dd218e433286010c1212a466189951282202c5ad8903132a23542118e551786069c0e481fb0402218c0ea804d01621d5a65fc03b01c6038465f8bbc999703f45bf812e99871afc2dd8549199631e2010c02118db24ac5078585141100860108925124e246c48a88ad0da21ae40018b41114e227c3f6884d1496243c5a482d900020a640ad8b91178623047a2892296931b4466c86b906063b9418286e91bce09b40ab8c6c80432d24502899d13a2237400f8b41120e329c16c894500020a640108cc186ce2f0c0e480191717003c5c54ca78da21ae46418d0b060a33e40ab8ca718fa223459886e909722aa42f4870318a2229a653c6b909521ba463e888c99071f8c63eca411d992ef6028805519c12a466588a9119812d26368801f0b0a2c6c4828b4905b2250c0008299176300847628d251786072443b8b8b81fa2dfc72e812f171301a457e4b7f898e135c79c4b4984d23d6c18189fb0fc629044a18b4916b72bbc0004b49920a00846928bd082731b44598813901ed2d060af8f2c96370b74541898b949a262a322c75d0c8a13dc4084abf8dee131431186f4951f12e460d4a89928e299e0e481b71101290e3078c1a93171ae416e8a6690cf3c94560486589521ba20e1c865037a06cc0e1883890cb243c0e481b7108d15c60e98a62803f20644fa8819003e10ce15d892087d705943ba401f9032007c4fa419594822a345318ca70e05007e40c819513ee24fc17e842d003e069c0f683eb15f62f0c1558001051a0a742198c731ee6221475d806b10ca27dc0f68cff15e213346488a8f1d3d0fae40c819513ee24fc21681ed0182219c2b88c8707d5219e40c819513ee24fc216801f034e07b4000828f0866043c6398cf51d76007467f886582a62a22219c1ed120210cc323c2d7148515c6087822f19e9065640c893f003e069c46986b90da23e040878c41032a33d44428bc300d6000416c848f10d21b9c2508601073604d411d823d04962d020cac8191f021b4435c893f003e069c211800105b215c200fc8190dfa0bf4216801f13ee065400082d91f02043c36886b9127e191c67a848f10d21b9c25c84a9188e0b640f6899111a227141818cb71a1633e475d8aa90c0e27bc2e687c48c8f206449f86fd05fa10b400f89f7032a000416c86d10d7206dc2b8c48f10d21b9c25c84a9188e180416c81ed132223444e28303196e342c67c825f1d762aa411a86070346296c4f7448f994a2232108c1bb1635065637e82fd085a206414c801f13ee3e0408786b911a624fc2118cf50556072444280fd1eb2054c24784e10942065410844e181fa3abc72e80bf00da10a479c448f885a3182108c3b701ce15c455f8782832b10b440c88d30dfa0bf400f89f71f0224fc087842319ea0a6415581c9110a03f47ac815318c20bf437e8819019610b400f89f71f0224fc2118299021e33d415581c9110a02c45e889ef0da21ae44c888d11316065418487e30fca1f9c5208a8d14961ec45eb87030dca191c5a586070c12183c325880910ce219424787571ade15143bf4195927e108c44280fd01620b044fb82fd11a6097c13082670ae2292c3728607032a04dc17c807f04aa060c270812e832b23444e28775032a1ee4108498b85fa1bf440c842d003e27dc7c084230532043c67a82ab039225ac44245718f921e142b882b4832b264446889c50eea1dc44c581f71ade15140ca87cc96330bf457ac1ed057d2ade63e8784951f) (ReplayFast.packedGroup 6 0xad414881de858f1b4435c89a7106220a453b87ed149622841818305166221a45eb87030c9202642f48a8e816b1b4448c8b410d7217042e68925016a248a117ca7b15dd04e6476890f0a26056c11781c2816b150420c8d430d8a069c1478513000101460108051016903de3ab82f70f760b1c1238ce480a3170435f857d0da21ae400f87410cc610b456686cf06ba3cf4232805105b20b740008ce1027203dc4c188c3126e10642118d5b0a7e1b1414882ff17d60d6c3fa8d6f1aa2013419c8d5685ff20c453b87d111423d8415a40f785b2000414c86bf0d7203da0f9c60f0c0e346207bc3310b6a015420c8d57018203dc155413985320d7447c841900aa16d41988d5701822f0c07bc1a71e4214fc21d87690f6e03ac17f820080a310b479e857d0da21ae409c80f70b6a26b44c188c30ad6106430786070ab2157c679880b10221fdc1ad845f0d4e20c414882930fda1da43ae8051019603a209ccb410d72007c4e48995136a01546708001051e2bbc2478aab050e1f245208869018a13dc3ea87e3097204e207bc57d085a3cf4230835d01ee26b44c188c3126e15ac20c860f0c0e07cc679848d101600043fb8aef06b62fca0f9c56b0c0e183c20c86d10d720ce42ad856103e61f8c4138a8d186e1c0c27b8a3c83e733e41828d0b02ae31bc3ba8d6f0d4d014602883051a16055c63787a30d4d03de5a0857d0da21ae402a833119e610f420c8d57018a1234000828f03e62bbc143860f0f920f7427e87d50ef60c8407b448d8da21ae414c84231ab614fc21d87ed0fa20c0c15a81ef03a615a42cd8daf109510f61988cf300aa1b4435c8939116224cc2b584190c1e181c21e446196821b4435c88f9115223ec47a8903083215ac02a83310c1e181c679843d9aae204406280cb0eba343c0ea829104930d0415a40e38492202205ac01f00421d0405a85d909021e4c20986ce816b008405a801f0b9a038c16c82dd000206a473588f9077724dc0e5854718822fa2071c5cd0da210642358e3b01c6250c52f8d4f0d6234945c840e39cd6038a170c601166102d6010866301690a5e0e48bc2845f2dfc0fdce5d00da3ce205ac0b503f31b844fd40b596821b4435c801f085a30bc05a82d900020a640d4854103f226b44c188c303b2106423582b50f921f343e787d11a0a1dec3ce880308760a441498f3708c20cdc32241f988ee015403841a9853224145d88942816b02d44db80e3935a260c4618ca6816b11ac20c86d10d7201541988cf31cd623644e689990ad6355c3078607018a032c4058d0f0eae075414881a903fa1edc3c0407186621ae420c835906d61ff451b884d10cd00f60ab8cec804300f401086bf003e10b405a8a010b7601c43f18a41104e07e40fd80e316b507ee2a48f2106ae177a0fcc42d003e008401e892b016a01c43f18a41141e032432540718dfa2804507892b04d20c240a9815f121601c40488949098e135c0e58cdf0c3231e2038c90b14020bf407181cb0552073c0dd888301fa04b409783d100e201fc03e82f912d5038e14c890b140215242dd86bf18f215dc15583cb019a025444486b50c6a0eac21540b5807a00844958a0f04d202d427d8308816b00f4507892b0b661aec2b6826913b22694472842d02a6057c0ab816505c21f243e687cf0f9628dc42687631142339c05a81a9045e000404886dd195e12843ba8d510ea6107414b855d087902d62d9826919ce1e2c0b281570d7607e410081fb01c6075c3b88a350eea10745be80b5091a32aa170cb5b0b6627644d288e5058208bc1dd87ad0f5e2a3442686ff0c163e2c17087030fba190c3bc46ff8d7619ac48e422f8532242c0d382ab129208bc04a456d807a00844958a0f04d21afc2b68a010b76152418187e3104e290423582b117d63234536456d84d20c0c27dc7e314822d6c2b6890b0fd21e8413485b3192a1f9c3d88ce70fc62a3452089d9134a239414c86ff0c16252411780950556069c0e481fb0402220c0ea805101620ac43b88757165213ec40540959216033404a486d84d20c0c3f385b30ffe1f8c520847700aa0cc41b7866714da0ac237fc90b0fce1ec413485b30d761fa43d087e5109a1afc3398639129208bc33a89bd0b8e324c0d38bc31882025233ac5b30d761f9442687e314820cc42b1866b8d460ac22b6c15f019215b2325cb030fce1e1c3f18a8d148227644d288e50e061c14321846b056213f451a456d8fce1e1c6be403d804200f4493801f0ada0b6416e8945000217b62b889068adb1ae42be801f168215b42f686010dfe31e22f6c9070da21b9c4a2848f0ae200022b6cb41120e26744e888dd0da21ae400f89fd0ad6183c30389450ae20004247856d0dd21f8c2548d0b19f232dc67e45718532108c660456b8da21ae43738dcf12a22234449815702ca09845208a8d109e1d7c3ba81f70e0621b419c81ab0c9617b42b5456d851e1b4452087d3151a3454162870317ae124440441f38da21b9c5a7888d112629044278a6303de15b201ec021007a007c5a088ed03e60b6448780010532056c2898b8b038507ce5a086b90afa07cc2b88601194231e22b8c5490b761b4435f86e7111a2904546890f0e06072c31c85130b3215c400041f39682246c45686d10d72230449186e7111a22644498a410fa62a343f6884f0e060c0c18286430cd6))) (q (q (ReplayFast.packedGroup 6 0x3c842fa8c788ccb1b442a485bb0d7e0c0c3f187e714822a343d887030c7216640e982af0d32254430086651985219e3a089968f771d0455043418a820d045a841978bea065c17145fd985a1be22e5c1d305c5157e7a884e089b32c2c1f6c8a7113e1fb45258df71b0a342c6ef43e38d6e0f8a17bc797024108be6658a6683c3183c2b141b38bfa068c2aa418b90ce251a01fc1bd178500a66cb8888800b008400f850d0f7624a44ea89a111c2228c216846b045e15f417b890909b200a44b1828f15de0a1c3e487cd0f9e29043e584f709fa28dc426879b10061f8c4508beb10f6251c657816b0e0e00fc78189ff0c160fb42d880048053242436f86630dfa0a6437c8601165e00a415581bd1dee06cc07e896b05aa095471340299212106423589d5134203040c581e10abe172c2cd835708be20c44148a770fa228dc45082b100521c1434c8cb28abf26ec1ae859b0b4616fc4ff8add0abe0f9a17bc41908d6057c0648243111231fc13682650f0613f417b422f8042281c58d822f12c52c6e4518021003e11ac503863f09f21e0c444890909b2212c3dd8929085a0a6437c860116360aac0d381c51e0638844ff4b1b804211ac503863f09f21e0c44484c089f3290454684f905612c366a883ea8f7707b43dd4af78426069256ac0bd1e0d2b160068017197519263048477161212e432448a38cc6228a55fca67178522965468a410c86075c6714693951a290409e8b29056111ce10c810a82d716fc45240298d2600a2038c46900e100ee1ec803a80af05ac02b442f88e610ba45bc46f116d119e2338efc8c931aec32447078e0e36fa55bc6b71ba900a63688028943b11bc50e40718b4e01c201dc03b177910be35d842e951f1adc5a64a8b8642343a53dc73b157d29b635d8f1694c716a479b4a5d879e380a51ec4cf1d1d28e635b8ea6807f00fc637405d80ba3c2a51ac5bf1bc9274e26684b4932b134475a49618d82305a4adc6c11d9523561b18eb88f4f0a6c759435f8f4e0d7a129c3cd1e4d0676129819c914b152457b48a3804221b4509488982be0324073486d804221b4506487b82ca09b4184486d8042268447089d510da258c16c8ca50fc622345a4486d8042251c5a087bb10cf06f445246db8006150456a40298db21b6c34e8028901315c44a247dd85ba1e0448347bb80420e4a3d4c1a912bd1e8e16c879385ba1bfa3c0c2d9128a15c44b047798396144a37fc94712c613045e846fb85b2319a117c22f18e91b8623b815f0192358c5b546a78902316a121c15f01920eda071c6d1016a1f8c3f28a41151a292c5f682b50e06335425c80e2816b1b441818305048602d2324c477066216c46908563018a032c68743eb82ae0faa002c47706622dc41b785631a42013c2a280c50009157e40d86a314510f9e2348b6a87c718fc30486d112b62cc2010c2bb07ce0f8c010801f0e6e2b1c48743e787c6248c00f80210e6e10b41f3846103a22464000847706621b7443888ed0192157c4cd8925051e21ea2afc3e3003e00841f3887111da118448c8923066211dc35d815f0192358c65143e787c6007c010873707ce00042af82d710e223b22afc01f00421cdc1f183e7000210b41478ac50dbe23b45e284d913a515660018a8b173d0f9e74883e70dea1bdc75184c50c650f9e37a85df0c361bdc2628c9e87c7007c01087370ab20f9c5b385d30d522be41f143e78042007c39b855908c210b41f380010abe1b7400f87370902316c32486bb0cea28142a0828f16a21f2420c877a8ceb09a4325cc47060519264fd8c6713f90f9e39b8e910dee1bd475184c5053218cc30d8015001a042c06d83e68c8b072400c46338c6617dc14c82d50216002400980b71ce1156600f80210ab218a639b8ac707c5156e314894e8ab3007c010855b0ab21cdc51c4559803e008439b842d03a200042ac855f85ae21c431a4559885a1cdc0e880010ab2157c4388b2311dd074614c8e9116461bdc37a8ea3098a184c00a800d002e074406d82aa8ab7007c01087370ab615b637b86f51d4613142aec937185a3c722adc01f00421cdc2ad86f70dea3a8c2628edd0c3625022adc01f00421cdc198855b0aba007c01087370dbe10b4134856d00020b5c31a84d90122054c62383088c6b268c2ef85038dee140c37a45df89aa18bc37d456d88ee015419882990dee1bd4250860118a6069c15580c10ad7355421b455b8662007c39b855b0ab9157e0af80c91a9a1e0c3c28787148228dc42687e714c631a40f783008abb11dc74886f7120e12840648ab71a99156e134830310da19d22acc6f50dee3a8c30984c51db9140e30d84c510bd0f8e37a86f71d46185c262894e80a339ac5044021803e0084028841913b22694472892b085a11844de847700aa0d747358a090d7e170479e8a010d7616d41988d57018a032c01e8d8101d6074c3b4859d0a7e1ac421d403d82ae05943b88e0504c20f8c77c803c87c71dc43ba83e303f913ee12f8688816b05943df40518042007c0288461016a0b6416e8001091b23b414c843d0a26056c09c84990a06070c0808043017d1186240835f0f2502d600f86d1122a22b435c8919168202d41ae8419058e249435f82ff186e13ac21e8001051e2bbc36287cb0a7e22845fb8596887b23b428981390386131c2148e0a85ef1d6c52087a90562) (ReplayFast.packedGroup 6 0x1eec50989ff0d6e0a644a381bd162227a426c818b05560b7406c80d11b9e22043008aff04fa3b02588ca131682062a3ddc1f3072513664a3815302be2424260822f14c907ce15d84d9125613643dd8b1103e52ec653e8962962327dc1ae89bd00aa11e40b4889f14121afc2dd85490b3a074c6c0489f9cd626f23ddc2bb09b200844f581f30dfa24ac4de835d1cd6282435f85bb0a92219c44f44d98576136237dc0d901a2221226cc4d903e61eec37e82fd06ba1bec35f85bb0a922ae42cb8f210e9219f463c46fb8df62c2e238846f13651eee26c8b0b03e60d743dd896305b2255c58886bf0b7615242ce8f211ab615dc0cf844d05552c4616c848b0ce91eee1ae877908ca1bee37d8dd08ef31afc2dd85491e42356c220829f0d691bee36886750b2713c42c94675936639ac4f844d985762c2c0f984d912c611f436886750f76249c3bc89250d7e16ec2a481950fc61bea3ddc28f08fa1eec35582b1133e290447687e316f11de600188a70fda1bee4878b7903962ee4476467585b211f436886750d7e16ec2a48867177a06543f18b79128a241c0e58bb88ceb0b643bc86fb0cea281252fc26915020c0a37dc6fb05591de623e85cd0f761aa452f8be889b32c2c0f98b1105ba11f426c8bb1035239ac3bc4bb188fa1afc2dd8549176223bc5dc835d1e412c4623e8b1110ce17343dd86a90d56297c4cf8be912322494476847106b2057c5f6c3050fc62326520882711912fa64a18bcd9cd624da588cb110d7e16ec2a48bb1121e1afc2dd8549176225145dec2690cc92ec614c81cb17a215dc22386b496231b445888927124a18fc38188a70fda0c140af87798ef2243a588cb1113722e2e7358a04954b057c5524b11853209a42c289b7128601542db81cb17a20c0c06c80d10fce21dc3d882190a9a2c42585c1f305762c2c5b8c021123d2c2e79e8021161626c25b3c02113ce2d9c16e893d11fe2dae2118bf517a12d9e1348df50cca279220fc41f08a5035606a8134969b109c72343ed8c4e1a420f9c1f317fe07cc4de847107da01545a689f716b728741f88b02969b26f47358a0900aa11c423e8867141e09a4632815302be242c06b84d316e12d26129845884b301542da8e0503ae0c0c6f087e30fce0fac52087b119ce07da0f9c1f307da096415d8922919338441584259936a1b4402a825905b20b744b18ce1119109664da80550da20964464ca1d13dd09664da805508e211f412c8b67120509660af8de083e70fb40f982d912c6096416e82bb11da056c28981c301fa2324021814d12d509660f982d912c609641f64b2f939638a212cc2dd0da209643c08b1b09e211bc591ca1d07e20f840fa82b496370a6453280d705fa24fc2118a598392157c442478191f2240402a8a1c84b30d7416e847d09b201542da8e6b08e206a435f886714b2035c5dc84d30f0211640d3826904a609645ba4a598d6e1b4445488f511f6241c3048269191e381431c864303a61d9c2d086e50d5e154425084531396034443a44d98532231449b88f908462994591899e883f11444e580cf064507ce0f983ed083e136415d89578916248226cc2bb08bb11f435b892510ce23046e7815f11da267c5dc8421884e070a20fc42114b20aec4908169083d108652c83e30b4e10840a9815f057611f449388ed08e20d643a080d709a6267c22c853d0a6e105c19583e909d62f32210c2bb083f15042d389570d6e22b448a847106b2373c45a8de1060a183c30381db03ba013c02987e3104e10820f9c3ed165e07cc4db89ad1306230c7ad89b910ce13644d941f3965e07cc1f642ff933e241a0f9c05503da1b441ae8b5b169a11c417f81f3034e3d6c20f8a1d13e6240449f85c101ae0aac3d386b11ab5107e58d89f085ff28744c841f380aa16d45a48b6b03e6170423886b70da228745338de105fe23443f1888d02ae059468586e719aa183c67d8c1b083e11720f9c9f3133a274446e81f296d723644e6899903e627c25a6cb5b00aa11f45b588671eb601544838b4d01ae134c0a98b7188b2094c09a4b6b986a24145b3c0d709a611646f0825304b12d6e02a815f169b11c46f04b498d6e18246c98dfb1661219e23e8866965f1adc3688e6b1306230c76687c914821f2c52587e311421b9c66a8a4399f2342c5218bd69647109c0e4832692af0f7c1ee8956891713c46f143ed8576122c01089b107da247a58dc1691bc10fb64f0805513d61b4450e41f382d21adc36883ed1bc6373c5c9870309de07ca56ece6b1361122e15d8add034e122c3a080211362247c58d891f00aa0d7c2328e6b13ca1704533878301d203047c24add89161d0401089c1131a26c44f589e3123e0d7c02a86b70b6a24f458d846515ba07240db8e6b10fa279405886bf0b823c84533853f0f061eb442580eb03fa15a40ab8165066a1dc258dc997161739ac4f24add80aa0d7c2328e6b13ca1afc2e08a670f061eb407481fd0182074c2ce86b10555299e52084f91e320ad2245c48b0042069c4f589e3123e279c35b860904d224f47ad8b4f05ba256447f8bc3097f108c5fa448b8a1a00844e0898d136227ac4f1891f13ce235436886b70c12364c3d687af151a21345258c9914722cc4372832f05ba12fc2458bd692a3152c74048a389863b5a11bc25306a60f2c11b4035806a0c8a44fc65f0b2e)) (q (ReplayFast.packedGroup 6 0x1f2452087cb14961f8c4508cd514862cc201dc0e3012611fc14a86bf0b8e00ec59f854905523c84171c0471ed500ee071809308fe0bfc01d892b05b20b741aa896280770bfc07182950b8e1afc37e81d1012611fc01d88e713b226944728a0f140209a40c6830902a6057c4858bb909a6035c4cf812f071a2efc2128f2106e232a429a418d8b66063201dc0e303a2143436882d905ba1f744b18ce104d21adc2d986091522323c31c864300761b9444688931482213c7948db48077171c6f9826908fe12841c682e303a60ad470287cd14821e843f1867906120ecc0ab803a871b1abc2a88b2e85ff0a542be809305fe24ac22e892285ff038c0e882ff13b226944728a0f140209a42d98303031b1f8c3f387e914822a3427c88a50f621e84158863d19ce0a4459482930eae13dc27e875b1016182c0c642ff8afa038c0e8847f071a26744fe894507c60bfc483842717721e9c32243e38d6e057c1828dcf0fc61f943078607148213e452582b5196a3c4a1c6c269071a192c4b1438d84d2038c35f847f05323d6c18188d70fc61f9452084f914960ac415a86391642074c25082e30aa23bcc582429581c60744049847f085a0d841c68295014f174c1a18389070601040538f6d01b2017a1c6cc6d0da20b6416e89630f521f746358355915e243c476813909a61e9c212841e852b31b414a8923124a0f8c49342958a1a0e341aa8963133a274414a89fc871b0d5450281d9128a0ad42b88a41154a241a1aacdf51eb627ea049c5f70da2008448f809318c22c7c2788b228127008448f80e303a22654134858513ca0d543328b6701250d5607184810042247c2c289e518b609a44c688cd13821b441fd89e30c123d6c2d9893d169e323c16e89630c8623fc3b384230dca2fd42508bc3039221f46658e5d0a6205dc036805f06aa0e320f9c02103e518a61a18f0507121034342805f1b0e371230ec29512c517de01089ea80bb102402e8af28ab3169436d42e18576247a0e8c2bb08c1038e2fb896305c21bf40e880e30dbe0bf42ac89f51032226c31d861c8bef0b840e889bb08e21bf407182fd0ab227d440c816909e227a430e84a1138e146442487ed0612097c4a381cb1ef115660e880e305c229ec506800513d2134425a894685c307444dd847105c227d4297c4f107e20ac44098db685c3038c2ac84d105c2258c2fb81d1051e0ac452087e316f2251c48481bd122e035c5dc8a650a5e34ec455802f0269156607181d113d2001453d8a0c85c3038c2fb81d113fe26ec2388a7b141a00144f484d10df20b8450389470532238c0de8e590c3618bc155874f01b203441d342e18ab21a7417045f783a20e4a170c3591c862e7a0e8c2bb03a109662fb82d483e727942c289e683a3038c0e886fd03e6008448f835d1b5a368c7a48e9883e736b431482e11b5a18a41ae86fd1e9207cc5c541d181c607444b187ef04b2246431a89b90ec229f44d947618e6a134462a89368c6b09a431a89b31b36318a31ac8710c8e23e212cc7ef0dba096458586350e6a1d84490816909e2383c2508c55121d1d863b08735153d1d8602a8b0b0dba321c3b087808c6b09645858635124e24842788c6302d229e231ac25916161fbc02a8ea90c6a28c40d38acb040232943d64acb94fa3aea518c0d709be0aac35986f70f471b2c229463580aa321c63282691d76226c48342598fde21c40e887a300aa0964433870502be2de431a87e3186a290468147059cd6241231ac7370dba1c141828b790c691c16268847d0e6e1f8c3f38a8d0f0e1c1407684eb018214cc5a28dbb08060d4c518861300191e8e57188ec84b311c402a86dd04b21e8c48342599d52015439b82691a7e2b2c0af8903115223d431a82589597134423e873706121f8c3f38a8d0f0e1c1407684eb018214dc2998b45078202ac20847ef95961fbc5884b1f80422782588c02114fa2782565c0211361265601089e68fdf008448f805508e221c447f87a382be1d8616b8de0858f09a432341d183a20b1c1f2c6630e6a1bd437b86130992308a163c1d11b460b1c48c82e1937226cc13483e4858f07446d18b0b05c22a7c75186f50dee1324319861b17960b1c4ca42e183a2368c58582e112423aec02a8c6502a6321c26f80d7026a1b2c5a442e1858e249c02a8b5a858f05a427883f11b6e1d843f741f396161bf474c867502d23e1a0e8c021123e26c4735847100aa27940e8848313c2266c0b484f1163e279a0e8c91f0e6e21c40e888ff13ce057c1348c6481c707cc50980e30f4626ec1ae8dab13ea0e4c0e282c713d2251c17087e3060a054c0af890909a6275e06b8a651a0e34ea170c47111923d7c170486d85322992170c4711192299c1ac8a06858f284c4d087a3038a238435c886d058e17445038a67171a223417047bb81b20344440475d88ee2d8c28e80c50eb91c0e254841b1751038e0f98a1313fe1adc07189f502d21eec795818b09b303dc4b140e383e627fc50989d51342143426c89630f76038c14ac28f05620b6435b86d10f9229043e587d514961f8c45082c519aa2cc44348b7917ae12444eb40e383da07cc50989bb13aa23844d080e281ef0b645e240e388ee0b641988cf31a52001416380f7196e038a07bc4190d6e1b443f187e50fa62a3451b829517ae1c0c56584fd018a032c07b44d983e6) (q (ReplayFast.packedGroup 6 0x3b343e78803186e13ac38b871b0cae2c5451382408c3b39ac0d4443d81961dc2199c93f11a6151a196c32d06d50c864b1813d8dae04f209cc13903260aec47641398272064a09ec46b08320a3c15882870d8a1f243e783dd06421f5451b880305860b1477d813c827304e43af843282730ccc09c8963057622b448a891b124e0a3c51487ee82730aec09c8501087915c60d38d4286671ae415d875f12420aec1af81d10ed6246449289a7106220a43f687690fa228dc42682b1056a0a34149828f05220774000848b0576074448c88af123622b42b8872908d6106400281af05de2c54513808f081e090438a861d02ae0fac4c78d510665187618080e704be0304347868d0556173430081a71cce248a2f8cd51195913fe30f85cf0d0d124652986e684831d9c2638a48845f1d3c30a8946832708bc509413d892204f42f8819309fe20dc6a88758845f1ae420c89d51342238411786d7051e0ac436287c914821f5452587e3058611743748305060632dc11f85f109720594554422f8ebe27d447089a113aa1ae40028963045e187461b8e9d0e5e1bfc120869f05621f245208a4b0fc61d6a120c6b904821b9a37fc6ff1d8109063af889904821fb443d475f82d2295418287038d3e2a0230ec2991212238c1178c3709d618741778760848311ac002888d113229043f682b1056a0c14181829102ae09041f5875f1aa220ec38184fe8c3b0b441678e7d01f21872117c8310fda0c140a9822e8c3b238c38d871d0d8217ec12b874f0cba187404647ef8d721f8c446875b860632dc3ad478188ea27d23b3c7170ca20fb426b8cda8ec3289c117c9090532251c260822f05551d6e1d1845d13111d2e16b8b428db727d439289ce8c471c8c37b86f5099a188a345c7210d09190e17f82aa88570a64167896b05a239f4321842b01f21ad428481a31c79190e14c86428d0b1c6437b8c290ccb3a8c37a85f507d9192e2fd82570cb90fb61d683ec8c8b18e43298c331411190e2e58c88880f1c9474843ed802a2b12141c40705060fb2307c3dd0c1d18f62e08bd28c6b29a45fd46299dce251a30eca2709ae2922307c3db1b85068600981a11ca117de38288f88bdb126c55745cb81a63c6a2c9ce6b105d161614c88ef127e251c75081af1cfa25ac38c82cf08562f7c0d186b48ae3268415d89148a63251c27cc2bb121d122e24584f88a5f33844f744fd8bda27ca27cc8ed12d6070e0e1851289170aec0c5445d8d7211721d1c4b90745117636a886487e32a2c2b443e586ae23221f1c0b5151615a4706856287c30a6400780cd1cba2e2466543cd800e01ac0e48f0086e33d3c6a787c5012a0b6466788f086ab0f3451542f99b3215d20c6c8af11da24442a3890e816b12a468040058042024c002842d0dbe1bf417e80b5138e134431d89470c361bd43a5818d05ae258c10e82bf04fa32e20c6c0210126001405a84d113ea1bf417e89c7128e186c37a874b10461f8c3e9861b057e09f40de82351ef2082c4b1828f165502d601080b50126001407180210df211ec37e82fd06aa0dc448482d7128e258c30d862f05321d3c0c682bf119e002c0db821918560be403f827115c10dc65dc899f057e109c77b435581260014071802114f6283437c847b11c60bf44a3861b0c5e1d3c212899f165e24240af82bf060a1f8c52084f915de18fc4b18e59140d007e2378a84800b00844f48021000a283400f8a7b01250bfe0de82be8127008404980b585c627d2049c0930042038c23d80b5068607d44a381cb167107ce0fa847b0812173c7828b1d03e6184445141f588f61abc2a588a3143107ce50c8361084e3c4459f41978686175c0e285771ada1aa401d40b58042284c4ff86b701c6024c23d86d1128e02d449481bd177224240af82dd1b9e0c143008ec10fc610242ee827d151a2fdc345418d91c62cbc35584271de62afa049c021012627a205ac0211631024e0108a1300422d0400289d511c2024c0f6818b12c60b641478aef050e290427e87e30169024e1c980218576008201dc54d1de500860f982ff03ea038c010847f03e60bfc049803b1336234c4f98ebb031a0c240a98c8709be035c518838d08a604d46dd8459084e00b419f86f9110a065c74f418d938a264446887e3031a290427c89ef056a18e42a485ca85ff2484171c46f0a5d024e010803b07ca024a14ac6131845024e071802106c2029c23f81f300761b7c17184df01ae28c42298459084e0d1454f829505fe024a171c0e300420d8405381f3190e0b8c17f837114090bfe134858514de27344cc88d9031a27ea171c8d1132227144f98ebb13de063418440a788fe029a14ace350b0a27c2010c03b16e207cc58f802109e20f84134899518e624f20f9c03b01c61204230873718b6368c0f98b70812700640db89448077038c37e82fd012611fc01d82950b8e2e643a4866305c60bfc1aa89f7125607d623784f107e20ad415881f50d3e287217fc2ff07c6255a171cb3f0c520aa417143e38afa36ac21682fd132227144f783e3120224fc30e87a701ae0a6452c886c852b038c049847f00760d8422e8355014e0a5222ec9f7125628241b8c46f03b20fc415a43558da20b6416e89630b260d520fac1f507c10d5658d8900852b0a5417fcdab13ed0a564ab8295091627ba14ac6b71b5623444c889f11d9a) (ReplayFast.packedGroup 6 0x172c67a8cbb055603f44b582d51eb22c54115822701561a420b2c299115e23b448781c30a26122c07e82f1162a0b545b9840d04561a42038c46b00460e4c3948005035e0b644b182dd085a120c36789970b46059433a84b102d201c44db854103b220ac2758ecd18061c5a038c4b102d21aec011805507460cc406280cb083220ac0388d3d116e0f746c0899907ea1dc20b2c513123215c44924157804600f40ab802305fa0b7416c89630726074414c816503c606a40fc84230b9609042c981c283f324dc735890e831b11ac011818d03f2284c4fb8a010b9a0ccc06484b300510dc60b483b68667239c011890b06e2151c4a441f98046063401e8663000a10b416e82d912c60a6419989ff12463a6c46b89031282172c2118863106a310407e896b05aa3d6458a822b044e02ac34686910ca617640fc433380460b644b1829905ba1ae400287930b9a06bc394833302d212c441584eb0e2e0eec06082ab0f8a06ec5ef82d5039e23bc07e883887772e6c5fd4333866624021d1c16916c61e0c3c28a41146e286c69a418d807a06340abc1571425063628682fd05ba0b644b1852f0f2635142e681e3031a05940d48e6b077500f615d8a1305ba0b640c5896280470014011803d13f21b84496816908ea0c140c4c7e70f0e14743f18827148226a44ee860e807b008c002846b0a1a285401e8a1717063a44381890c807b008c002803d14221b8449689a913ba1ae415387e30fca1f9c52587870f6211741d18de7101e20443fa8a4108d623240c48ecd06b51b8601180051729062613480051352277447485b700aa062437081fe8bbf1bdc2ef861b098a07c2370c1d707d61d7201ec005004628540028023007a27e43af8a1718e6252a01ec005004606bc4d489dd11d210b42868acd0e820d7c4df82bb08ee24b402a84191cd6282c2e08f3d14061aec19885b50dc2355c48680c501963a4401e8a171b0203ac09e896303a61da414c859d0a7e10ea2f8c46b083230dc1438c7f106220a414982910fa228dc2f882b503ba0faa1dfc08d162a38921b4c7e30fca290452582b10d3e1e3209cc6091535008e09c815f01920da42358023077e204c40cc15f1ace2d5c182481388d600144fb8b830e05202654c83048c6b18d46b340299ace00a43c2869912b90da623583688fdf1e143b3ca370eb3032435c8c4886d30da41df872b02721c0e06487ee86d30efc09c80c902be0da415d87030eb212ac5078e0704d21d9c4de47598272057c06480228e07008c495436985760da40ab402389760c143ac80230fc90efe40481390192057c18287e70f0e1c0c3928d6713e9048609083bf0dd9202609c8703019211ac3f7c02911121a643c28a371c6e2fea381c15f14260c1438187588ecf0c045ab8d4c8ec3076435286a116a21d6e6bc858a86d310641b4475993160c1230ec6511a26392438c45c9895e3dda14ac4eb050d04e62e48139190e242418287e30fce29044138787120211d464388fb11ea0aec30e88ec827304e42e482fd052a1c8415f85c9052a04e439089f502d20c143f18a41031617de57789628bb71be46e08574852b04e400282950dee1bd475184a1099a18045b481af0bb60aec2fb8a5d04d216cc76c816912aa1fa43f587a1108a19cc31c871708ea31122fbcbcb1289176e00281af0dee13342508ea30dea176c4f78edd02d211d42fa83050e2e1fac2758c848bb71bdc2668ea30dea2b1c77042958cc61c8c75b86f5099a0a522e4c1390e4a3a4421e89088a071c94748843d8e4a23bc752850287c323b46a28f3d0bed059615d816511d9078e395835f0ed6176c3298df31822172451681e3162a064e5d682f2827304e448589a513b2064c1f089f702d211d421e83050dff1f8c3f38a41104e1e1c30ec51d0c1f0ac450f82b502ce3d32028c9bd00a2120c4cb443d82722ffc0c943e1934a2764472872b057624ac0ab8a0f04d20c744b2828f08d62ecc14382b102a613ac3e487cd0f9e28dc3b1878b064226f470384811a8a316c69885a31402282425086bb170e03845fd432184d201542db8e05031203a40eb8b0c863b0a644a484230b96220c120c0fd16fe0f820fbc46b083224ac13489a513b2239421689bd1cd601542db8a091e7a280435d83311aae030406280cb055600f40d38da082af24ac1af81d10ed601444de413982721ae40c9846b02ae23d445488fb0ebe24040b28907054e1f8c3f287e71482292c3c382b1056a379c1d1845d05260a440eb880b101e1d5c1f5851c82cb07b41af81d10ed617da0abc1390326055c0b28005035e0bf43af813d11a627cc00082a7053224fc3f187e50846172c5208a4b19ea32ec15884e109422c820b2c72903da00140d7842d0ebe04f4469800102ca265c2e086530ed62eb424183770e2e1c643478509162a2b6c04f84931d1105963948005035e19d44f885d91d9a1f343e7879d100630dc27587170c72298c19989ee82af04e40c982410e561434002813d00021874353857d000a143409e800108d605944dc898311860a9c0ab87e3009a290446481f71ec5059602a815788d637840ab816506421f8c3f38a41104e23243c382b1056a183c18e80e9052610f209ec6b9027918760d48ecd14821f8c190c2a71011090639581ed000a06bc1af81d10ed6143435c800506420a6430e88c5136e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347a04ac06b1a3e095c119408789ae131c1d640398266027409740378d0214ca014c095010e001401c8023006e1c8437a86010dee3a940d7802912c6268c16b8c73158e186c21e88ed120e240c42f8c8704d216cc249830911961c5a04ac087000a00e401b87210dea1bdc75281af00521b7c21682990d160bbc04a815709ca11ac1d58495092e3c7c16a81a3044631cc1158bc3018205943818087005223b4483826906e10596409890082af0a6439086f50dee3a940e88d45098a18cc30d83ec812b001401c8037035e021c39086f50dee3a94014842d012a13942418493092a2c0438b8f1f0ade19ec2c685e0812b00e401b87210ada140c23b8702810f00e401b80050e421bdc2668871021e1bd430084a11d4a06bc0148a5d1db205a423a80510cc6315c134855d06121fa43f587a1108a146427587170c7219942fa8673179e0a6c14e894f001a16cc797886280a32f2c6118613128900de1c98029857600e401b89090db603242598475005100de01c803706c627540f6810f080e188c4fa8781141a05a40c58963051e0ac414387cf148213cc3c587e316de03ac184887b0196025201bc9bb0072008c21682fd02ae258c16b8947121218947b981bd080e3104147816513fe0d3c01b82ab018235941f34037837a34ec152806b00a200dc102823d1a3e1bc40438183026905967b988e30c56274c2ed874f040e19bc52383a882af00e44dd815712121b6c0af80c90966251c0b28a0d1e8606fe42487691acd05963918ad282af043c0c540719af2298a02bc729160d00f66f485648073001401c8a13035e00f450788e5134a276402b8963051e0aec495826908d60ac414387cd0f9e290427587630f3a1e2c3f18071137a055c53789f682af1cac6a286a7140228246c68a6280e3015419080ea80af283c4d289d900ae27dc0b48475057624ac13486ff14dd015e14c8a0f063a242c25582bb1c0e07da01cc02300b20b644b1803d0072055c235802305ba1ae40388901120e23d447d805680e311ac35c816502d212c4038826914de1f8c3f287e70fd629044138a370f0e211418f851d1066183a0c6c6e502b71a6c48e407182ca12c40b4829902b6172c21180710d7210b417e899d13a2237c1b38019083220ac5e180b101fa25ac27083bb09e63d641788b15019602ac0518043011e02fc3b88429056a3ce43e783c910063afc21f86cd1819059614c802302b6172c211846b00e20aec16e86b9085a234c27e8ebb19ea22145e180fd12d6069c6638f5905e218240a9804317820c2405f89f10fc61abc2e383e51ab5056e23586b9127e2514499893900af05a4258826900ae20ac1dd8a6f09e603140df4157807211ac01e802305b2258c02c807106c60a6415d82dd0d7210b417e88af11da243c48d81c30a26056c2458433124e172c07e84e105e22c540b484b100ae3d64021882b077602ac05180bf09e6032c2148f3907923afc366838706ae23243c187e301d60c2404ac2650ed900e601e802305b2258c02c807105320aec00281af05ba1ae43958e070fba12346a286a70b4609a467081a90c122f040d382ab018200e447a88a911f617c42758ecd0e2e31c43e6403980460b644b182990d720b7402c8d4519c20aec246872b0d4e06a45e081a70556030424080cd01a6025421183911a2200e423585f11d9a0edc27587c902a614dc2508d9c812b143401182d912c60b7435c8005085a22c44998585127220e42f882ef05e200442758a2717e20232038c18d00460aec16e815700e20594480407180e2261c14c84230b9602544d989b9130626b44178169096209a441580b1076e015c53784f3037f032c3f187711afd025603882990b96108c4c38055037e05a4258809518ae2f0c5e889fd034e1f6c3c280ea837f0a6401185cb08460b7421688d31d7633d44428bc301fa31940a98f58831b008c15d82d905ba1ae421687dd091a09a40df88f5115223ec47c83e1083211ac2db805519c23814632833103ae07540c641bf891a06fc1348299085a108c2e5824100720c643f0882f083211ac73585b700aa38143d48c6503ae075479e83eb19c235441988d56837f09a421688b1126624dc49c81f9083211ac2db80550f5238146328f3d03ae075478a818d87d635446ab4165920e315c47c415780460aec16e890f0a2610cc4938919034e072c0b484b11e862354491842f107d025606080cd074620ba038c93f128a315c49b405985b2258c16e818b0725014602c81bf006d00f60ab807113ee11d40b48a130e5200140d78023007a24ac4d289d9031a01444b1828f08320ac414387cd0f9e13ac279879d0f16200c28e80e702ce10fc062877106ae1dac50485a90c8a1c5a028c9f70e5200140d7892b0d7610b402885d918960a64473842d121610ac1788b15008610344a484230b962dcc1418095110630041f680fd0f1d01c6011803d07261ca400281af05b2258c16e8157031a155c21680710bb237f40b28333044e194c6f9876b175a1c5c1bb85090d1e393c1cf83ab16e618da113c4b100460b644b182dd02d21aec2ab852f044e1174482422782d20a6421682fd10560eec27580c10e36344c15582f1147e1ad456a82d50456089c1148691025a10340c1452f928611764158ecd09d61f3438b879d07eb18e45314333853224fc46989010846) (ReplayFast.packedGroup 6 0x73c0dd832683ef3d3c49841f595620fb20f5cb3f0376073c19241c38bfe30942a98b2e81671c7c395850881470f7c172864c80bb008c298805d009e028c48f87211d4a1bd437b861b0992327a02bcf731c2a1bd2027c0a31256013c4b182d90166017414782b114821f8c41189210386015c47641c3809e2b8c4b1405781ae11f45dc84211545013e051892b115e017405986fd035e14c417e803b12461adc0e188ed02be0b740fa8921009e11fc02b81f6809f028c237892b05ba248c48c835d03d624640af88ad122a0174331876b124a30bc02741f5814624ac17e8531016601740e188ed05ba057c37e81af115e00ec49186b703ea07440fb41f580ba02cc051892b05fa14c40e188ed05ba057c37e81af115e00ec49186b7123207d40fbc8c1028907d6238805d016611f44a985a30e56028c49582dd02be22b448a8663132e2494027c359009d070e08780d7038612340ed403b8532072c5e8803b10da03447798a7508e507ae49388c11c9900ee14c803b17a1077e3f387ff06d9076e150855e838f132c70e419388aa3b6c22941918c323dd20c5c6d712c502ce011891f01470aec02e40798c12278a02ec05d01461c944fa80230dbe24a429882fd00f203040fb864312c60a3469d80b315023322059c9e9121218ec059839b0282060c03f827b1a3d01e6298802313d2028c02e872513ea05a43918a0d1342275447082fd08de039c1db87830f12097c132826d1482209c46487a11b6e0ac415a8a1f09da0a3434f86a3051e0a443ba80790c86258c3dc87ab01b2034410681df110215fc2c08aff0c0217ca0c4c62f1d91028e49485310146008c4f4815302be05a448489f509a602ce0de89d681470174494853114260bf40de8059060a1f8c3f287e714821f4c5258787014627d43a6827d016611bc07340b3804627a44d088e101822f0c4b186d7051e0b1416180b30416062448484b7018e1bac15785eb0322091462e418994ca3c3c11940a3804627a402c83050fce1e1c3f18a41037a1bf42868e9d05620da414789ff12c62f440fa80c10409017601189e90a62017404ace771ca50176494853100ba284c506802313d226844ea88e1037a016404a86a90d5a2994484815f060a1f943f3836914961e1c3e589ff0562062434c8293052218343028ebd196a175c51989bb018e11c40734095804627a45098059037a283404a815f01460c143f18369148227fc0c483430bae2ff2051c023012a057c4dd835d014502564f48a1303160254103896304be27fc76086b7169d028e01189e9142601640518a07032627fc76086b70289064e2df85490b2e196451a81c7069234ec53a40a388e20d645f6405d925214c413e86631426008c4f482fd037a016405189ff0d6e064c35686c114ca281c1b0890902be076c4dd805d13ea11bc12089631786030406c80d101ce22043c18aff148218040c4405d84fa102423d805d1802228a0edc15f1342238423883590b4e013e45a81dd03b6013c238815f11921e0c3f180e701d60c0406180530f8209ba027c335009e0cb20c9ca130a6224a405189ff0d6e008c4f48059037a09f4471809502be064c4fa846f096e09044b182991786030477980e717ba1e1403182f6832714c4494802313d209f404a810f05fa064c204847b18023014451836100b9064e2988929004627a413e809502be06f447182fd13760d740f58243140e194c5168192848711c41ac85a7119222d43c181d31efe03aa0f5c4710a6224a401189e904fa02540af81bd0cc6268447085a30b8a10e445a835903ba076c464878301ce03ac06080c70186014c5e1875712c61f0c13786468147008c4f48059037a09f431085d103d62bb4051815f012907d62eb81f515d1081e0de89e9121202545328d3b040e1bba120cbc7149a3d4a0f5c27d037a322c31085d10af61a2473082110d220d0c32b81eb0efa037a04ac1bd1212062c53280951a7508a63048e4c844f1c8437e81af0532368c37b868b09920bc428486650e2d088e1f98479182a3642102c0e708e226ea0f9c4f301e21dda0c9c6530d8230442cd8b1504b6064a0c4ca950289028e01189e903e626ec0e285d112a2228c4718205140e062435486ab15da15dc1a4847106b2140424f80ef0146258c14786d704130b1445f82b08147140446780a3145a2c5438e40a384ee18e432b867f011a14e4051820903a607e422f86a50d421d6c15941f9906220b43e8879d05661a8c2c54189804627a40f98205140e07142e88951031207e2102c35d17c107e64dd857d08e20d6446487830fc603ac180804904be082412d81ea83130a6c108854d0c3e385c35a4145860a1f8c3f28a4114962c0c3734023800a00a450a80050052008c0a2896705b2285c16b890d057624b43a58b8308ea05a40fc81891c6505160148005142a00a40028145121a08144fc84750046252c16e8a1718e60aec508892d04d2090a102c0050052008c0a2890d05ba285c4a58b5f0bbe1bd20a2c005005228540a282bb10e207e4002802913f205a423a892d142206261348189061107e639a8c810dee3b4c37a41458052001414c88eb085a0bf44a584230b9621740668c4101fa09047ac80fd12d6051416a41f785fe2f0a0ebc2dd05b223c20abc4af094610c41f8409582ae025438c4165982615e20abc06b1d16)) (q (ReplayFast.packedGroup 6 0x31cc4bf803115f615f40528977040a00cc1d086270aaa017c4a682db11e601b414183c30d221a1c6d9825f04ea0204112886104761edc798428380622bec4bd831d10fe04cc14e80bd03a31b1c35a405f92f6189c1028283074200c457d803311760a645e181c90d8e21fc02f86b5084e36cc201840109050296018897b0f8a24c2040c6390ca6298c4bc405f962a0efc38d814b05a100ce102897b006625b44cb83e0806725ec0e8820512f625d401982bb132e1b3c6fe891312f20d8435584f107120e2c1f4805f12e630dc628883080bf0cac23784f1040a25ec4cb8979122600c4040845312ee12842a085a900be25fc35b8a7d0a2a253441f8f691e75017e6dd8cdd0de900ce102803112f60aec4cb86cf0d5a1af4052805f004e0aaa018c20512f600c4019896d0bb20d240e882bb132e1b3c6fe897506c21af41b9805f014b029403f840d0cc10dce27880c112f60e241b980d7089e23cc37b83e582c2359c4bf8787096e210400f437388de25cc1f58ace869300cc4b6847f12e61064240897508ca25ec060820511760f944bb837312f20fac27889810576244c15481d91b5a0d244bf86b9176a0a4c40d881f11e6290444980cd056633ac34f8c0e87d710645968829146e2ed46d3897e86e70f944bb803312da11fc4b98419090225d4232897b0bb2030435f8549055215dc77f837312fe18f45da8981103613c43688d5c87cb00cc4b6897b040a11fc4b98419090225d423280c10d76025c40d8a41104e30dc21f84f113020aec4898ecd06ae0e463b58978812f10645da8bfb1c6e25fa019c205072225dc019809715720f864bc8e6b0725025e4bb809712f500ce4bd8033072225dc2e683630062081415489ab09061b3a1ddc84114c10e46019897506c603041ae83b312e6035c4798d670f062a341c9803101a221fc0198975040a25ec0f68e6b12f21afc2e089971a46154422589810b2e1bdc27886390e0225fa1a4c4a109623adc4bf4033869225cc01983bb12ed0d261a4897a806725ec0198973069311f415d83e080670aec216897b06be0d8c4898abb04b500c64bd803100660d244bb839112610d261a4897501b225cc4bd81d112da0eee06083b388ee0cc435d84191aae01541c9c2bb12250d26019803101820d244bf839301b2034c4b98d7b11e50e4e4bd8977162617342bd4349869203644b943918b9a307a1a4c0d305ef23cc149c7ef0631084605b82d0840b387c1718c3083d30a643d385cb019e21fa0c9ca750691025e13280d901a21134559887e81030aec48981e901021b0c364897f0e72081422986f11a9608442a582f70ae9020615d89130d86020470f809712ea0814229845509420cac1a6834312da01541f985b708f20dbc3ff8841174205844798193072224d2102c09712ea22ec3578425084e081423786c91ada15dc2ba896d06560d24300861900aa0fcc2db8cd3174d020636f809711761bf43a486630b9a0aec4898293072611546b580810aed0e4e1a68343069225b412d854914ea0a7414d8e2a852717342a5895103760bda04bc8bb0576244c04b82930d861b241c986af084a109c1028d6d0aee15d44b6835d069217d47358bd48727114c22a84c3069a2a5c1c8c29d053621fa149c09703d30aec48982e515720eca04bc0971b4625fa04bc2bb07260f8457386b3122625dc149850d012e0cac22c84a103d236941dd8b9912f2372c30486b71c46212c4278a411126374c5a841e992ee182435b86d10dca22344498a41109e2bbc4a68f690cd6159204bc2bb07260f8421386b3122625dc14983910942116404b81e887c3244c3a08461132e0ece4b6825b9cd625e204bc9770576244c45d88b912d22b9c304825b14822a34577894d1ed2159c42a884f0f6e21cc1558035036e334c64a82010cf222945eb80970766306a12dc84b1b9628e20f4c393084e109435586b30d5e0aec28688bb130236941dd8b99067e0d143c883271262086c0db81a504b607a21c8c3930d560aec4898977052614341f28acd15ce0f846d28b9907210f864bb86090d6e0f821f2c9770d6e0aec489829312da39ac4bc886715ce18241f083bb87260aec489896d1cd625e4238805506ba109c21284170d66143445d89811b4a0eec19383e51a92256a1f2c79117ca28f422c8153078203ac299878309d62a1a1ddc00b07461e4426789da87272a744bf89770576114c25084550656130c26787910726219c57386090d6e244c149850d07762e646d283e18da21b9444688931482213c5778a391ed225321ddc9770c12153c35b845309420aec7868e4706ba002c6ad86c90746260436886e5111a29045778bc312990e8e4ad8e1312c10e4e4bb891312f20e444bd84610e1d0e464bc85410d6e0a4c3048563070f31f4425436784d6098c554434f839221fa19ec6d30c0e1b92199cc8b12610cb637e81af0e562cea111c16904450c86206868e855f0a3c3ec87d1055e0b0c0e98f08863f2b7c73c431d879a01ac1cd814102690c660648d6685ff001401189ec85ef073c43f84271a550b9623f80a708262d92149c5b50b5216cc4b689791c5a2e6213bc6f70dea3a8c26486170f2109be0d786bf030a25e2132c03101a221fc0db8930848b30fc37a4185948a29040c240cf819e076a121c0d117850836002833d128d081e3608f20840b) (ReplayFast.packedGroup 6 0x44003800f10fe0eec4628def078f008c43e43bb808e238c1c8876b006e39ac45743918576238a1c5c2bd11c50dce4718047008217641c5435f88fa21f4011834f857222ea1a4c4c509aa0eb2196c6110d0d0c2e08b80ea85830f1c20842ad8a7e247211bc1cb0a963bba113cbf510e9076e1568926838f02dc12d41c387f209ac33c418d912e214c0c641a986162dea0cdc26912a900de01b8a06824b0e7c0e38101005a3a5a01bc3cd12f20d7c1e68979000a282c0e18227006e250c213842503860f344bc83490532236c1a7886d1786042c10c8ef2806f28240e183cd12f20d2446d81250776070c14c83cd12f20d240028a0b0d6a236c0d981a90336241425b89f10e5611f440b8453165e03442a9810b059e0cb428082ef006e19720cdc1c305320f344bc83490d6a236c1b9886d08ae0b540cd80fd006906a60e1829905820f344bc894303520b7448287a906e6076c1c841a99286070c1e6897907c2208c11b89f102be06a21f0c7e30fca29045258c08846f070c1e68979000a282c14c83490d6a06cc15d892510460a9c18089f1140a3b7c12f847d03d2114c4e58451055208da092c1c305320f344bc8349000a282c35a853f1412236c1f089fb0d6e04944f8872b08fa205c4cf84cf098601742d189051ce60b742a98ef308aa0cac5e181a71e1a15a46f78855140a1fb4541412594120f840e18299079a25e41a4800514161ad446d850d024a066c436890505ba0ff4060881887fb2f0c0e1412585321ad40d9855507562a9c2fc886d1c960b5436580fd006a04921f0c1c3079a25e41a488db077700ec4a141c392be0eec50486d7079a25e416c83e1000a282c503828f11b601744a183fd13e21cac23e82b10f921f3c52087d50f161f8c16182a7041628140f489b7186a015407580e902a6057c0608d73147a241473984d30ca218540e143fd879a25e44af83bb14120fc616c83eb851e2a0441143bb92860f344bc80051416281c39083e10dee1bd475284c907750f864f283cd004625e21ebc29d15910f3615c8a06877f1b5425286e4804f009c05741ff84c607fa0aec15d10d50eee30d8e72876703c41624165884a111c0b2439b909e0a0a1c8c34f05550dce06b835f804627921a7c1c9036e21da06ac06b01a90d265038005035d0cce2e983d6863b304c67441658d5e109c0b2832685071adc30485b10ac509de4268a4b16a909d6018897c84b7126c5ce424983b216b42c342059c821c620f4c6bd1bdd078e51c85690a8228120eac345067e3a12052c1831261026673787370e4a285204bc3ad002e003400a8323064e114202fc05f0e6e09da02fc05f0e4209da02fc0970baa174c02f40979602025c15d8da300bd025e04b86af0a96352c74a409786862c74574861704ca352c22c405f80be00c4331835d1e91017e4b6898112ea00c42368978806718b430c8790806308144bd82bb122600cc4b68055006225cc0ea84711cd626044bc886712ea13c453e894d1262219c4ba81e911e605840758c730f0e0eec4bf40318576244c04b82bb122600cc4b6825b12f60d7c15d8913006625b402f897706621aec23b85b500aa00c445c896f12d21afc2e081e3167a260420c83b30192032c06280a512fe09244a68f6905320aac790853f0ad210ec42587690f6e209c07581fd04022cb409d80990ee1092636884190d760a3c57786c5050e1f242a1854509ee28dc51984b90869017e15d891312f6173402f833312f107564b6891306ba39ac1c841838c361dba019c97b0bb200cc23f89730902025e4ba8931085a143404b836312f6120c73580330b8225e204bc97b12da176402f8979012e322c4bb409792f625b42ec8249146e106435d8c7b11e6017c4bc81ed08ea14342168031040a22ec45c896f12d2060c4188827012e1da43e8883d15f6059c13a82ab0b9621fc577894d12e203f427080a51eb212840a98435066e0ad406280cb08ea07543b88d5109e620541fe851684eb0a34158424980be25e40f6803308ca08144bd882903072fac61b835709e2348c4c0405f80be1c3a052c18311e502060658c3880bf029402f820503b200cc232897b08fe12044b9897508320744479818312fe1ae462684b1130206bc15a87c90f9e1f4451b8803086a30dc19584eb0e2e218404089771aa624c20e8c41906321e0c3c28a41146e0acc34c8c7a83073e0c37b40a5840a25ec6b0805f006625fc36383ab040a25ec735896d08fe12044b98975189a18744c0405f83b200c44bd80a512ee15044988afb18e625fc35b805f03060a0c15581c910fe074405e84171d06253414786d704910746018893112f631cc02f818305060aac0d380330d8e1854052897712fe1adc2a085a9040a11940e885f9015a1a1c34483e904be2f045a586e30f5a1ebc3da8827109a21142b4832b04ea115c4b9833112da12044ba85151a7213ac6898980850725ec30a897f00622bec019820505320a744a6887f05460b6c479831d079a01ac03e823b0bf61a1c13ac52b01be11fc587418380be15f40528977126225ec639897f0d6e00c457d854103b200cc2aa879104ea07441468299053a253443f82a305b61b5c4798183099625cc20c8248830701ac0188afb12f622ec1cd813501f62dcc621807f1cd6060c240896c84eb2bec3598429069e0aaa02fc93112f6))) (q (q (ReplayFast.packedGroup 6 0x24fc2c3860912ea1adc1348b4f12c6167c37d8bc30392221421380cf0752240464384a10a45167e2c387a71202321c2cec2dd09c30da4182444193e63b7c2c743a788820e9c15b89748883138449f819313de11fc4d989210b6a1b34220835d0b0e1adc15c86cb12ea00144fc854913e618245a789630b361bec2818bc30a7e069c46385648b3711342418a7507991386366847f06ba0ae43658975000a3aec2a489f8888311fc1ae86b105361b3415d85028327064c270844d08fe0d741f0846d05761614281844105361ad2270c19308fe0aec2cb8920874f00142c989f88327064c1b0c9f9000a081e15c897483270ae44ba859306c2064c1ae81eb83d603441d3419387c211b435e820709c210842818577033e064a1b0c2b912ea164c4908361014e165a2c9c1ed00b9161e4fa858712ea00145c189f713f22c5c75286f51db2132401189e08b0f0ae44fa457d88261c5a179c7190e2e1a24056814f011a093c179455f808e0b4222dc1d916a22ad4666441f835e27e44f98edf1bdd10465d0884316a50af60f682bd12f6001402e8a10879b004c10c84230215059626d84c919ad001e0038164863f001c18f41d5800e075201ac007006900ee003803a832f001c0cb43ad800e107a1c6c00707190ea60038b2e874f001c2c3439d800e33aa1c8c0071ed90e2e00387f8870b001c7794373800e32ea083c007020d0dc60038ba48647001c1914329800e0ca21afc007074d0d3e0038ae48693001c1d44327800e0c9a113c00711390516003839c8133001c56d408d800e2c52043c00716e50216003880680f7001c59a4079800e2bf2023c00715bd0106003808c806f1b34281402987c211b42bb401980f2279a008c47f08a9003e003839d074e0ea43a78007000a217402e8329064e00444418db1004621f41d4859f001e116c3238269107231cc00c4011800e0014011887d064e0c8c0148465002100a60038325004621f444080050dbe217402781ed065200dc23e847f110a20bc0b48055005239ac07580190a0611b43c482690b6e0fcc43187a11bd900de0038327004621f400283230023004422a4029800e0ca41928e6b0b25004600382a5073a0e9c1d4874f000e06bc562400f800e0e741d383a9162e1d3a003c391000e00440078029000a00da014c8e30022001c007807b001e00440038041105e0e2c471885d008e07a400c8029110a211c13480838a62320c5374047800e004400788e3008220bc014885d0e5a1ca443f86c906e101060078011000e238c020800500f501060078011000e010400c884711c6011c42e8e6b0a3901060038011001e238c020807b857221fa020c2fd0022001c0078029069e221201bc3cd10fd00a64718011000e003c1af839111c60ae40038011001e211c4718047008221fc002885d035e1cac01b882f16ca01ec00c8029087614c4567407b88120dca014c0070022003c471887f000a217439581af108e00dc4178b6510c60214041807b0052220c04c8023157900a61348011001e001c002885d0c121adc5e08b4f034e258c5e1802917ea21d4022c15f05ba051201bc0451cd600da022c011001e001c43f8385003209a41b1822700f61044002885d11c61cac0428083008e0114735855f075a1404299853b0942130c043834902a62af443a88830d760b7409c43858022003c003887f000a21744718e6b0a2900de46b8385006d06ce2be81b28b3315f432543a3874600da103c207006d078e2be81e283d707ac01b45978afa19d22cac57d0e09164e31e80368b231de401b4195832a00da1c6c38d006d163e4cb80368b1b299c01b458b98b600da0b5c16b006d161e7b580368b0b3c8401b457f9e7a00da2b8cf2f006d15be55d80368adb36f401b455f92b600da2aec57d1da115564b880368aa3396401b454f991600da2a4cd23006d151e32f80368a632e6401b452f975a00da28ec76b006d145665e80368a27357401b45039ab600da27eccf1006d13ce63c803689e3324c01b44e1932600da257cb3f006d12ae55c803683cb079401b44a58caa00da251c65b006d123632c80368917193c01b44838aa200da239c57d0bc111b62dd803688c3164401b445d8d8200da226c6bf006d10fe2e28036887b15f42f1443b8b8e00da21cc5bd006d10c62e18036885f15f432e442b8b4200da214c599006d10862ce8036882b165c01b44138ca600da203c595006d0ffe2c7803687fb15f451f43f98a9e00da1f0c549006d0d862be8360878f16e401b43bb8b8200da1c5c011001e001c43e802307750d3e0088007001e21fc1a7826900aa0f821c2c8e3008e011435f8d8e869f0044003800f069d0dc6471807b008e01040088007001e105423f83c6844f089c4578011000e003c1c5887f069f001402e885c844f0d3c1e682270022003c003887f11be09a44718011000e003c042808300f6011c0208023157a0cfc23f838507860ffc22c888508de03041b842278022003c00383cd10fe0d3c46f8269118a0154113807b010a020c0118abd11c60044003800f08fa0f84442422791c601ec04280830022003c00383cd10fe008c55e88c500aa0d3c46f800510ba09a423883e111a61cac632815302be089c51e43e188e205a463243bb879a22ea1a7c8e3077623ac002834e87770eec1e6c2b911c50eee47187290d7a) (ReplayFast.packedGroup 6 0xc5a1cbc45d0af9008615f802112250cee19d87f301b9086e10d861b04690e26002826900ba252a1c1c2b912e501ce039844086cf01cc1b3436d80e61d420abc07302ad0bd603983e284eb01cc519426f80e61922126c0730f7d087e0398a8a834b01cc6ee417780e61dc20b6c07302d905c60398398825701cc407410980e62042071c0730ee90376039880a81231e6c3eb4085800a1e4200ec0930046042406680d310fe108c4a681b7018210b410f8085003a25fc04880cd01a621fc0db84231226021421680dd04ea25ec4be829b01c60f640b8836d0256086c12682348257108c00b8b5d00da04aa0b8c42302e2005c1e983c50262096c29c86cb0a6905c610d8553034206920a8c28f068104ae648810d0261038e216812b09ae1e4410d8553046606942ae844d0341021606e821f019a034c43f81b7010a09d4211894d0182038c0c1897f01231b5c20c8396810b04a448980cd01a621fc211894d053606dc0b881770082084c1198087013202141c486a90906024438f85290e3102464bd8d3313010076211801d0dbe024206ec39f043e244c06680d310fe108c4a6829b036e043c060841904de15344e9838312fe188435c86d712f60e5c263838907b20e3c1ca813100d208b40d281d301ba0bd41478151056601043cf8d3303c90f664a6897d035e34cc226438982520e221cbc6b9135d0e260b881770082084c76a426f92fa0334069887f084625344bb838912fe1b5c35d841907560e7c489829b036e043c060803101ba198c1478631068209bc226848301c60e3c098806905ea0e540a8804103ca2bda1cac4990d690bd64a6828f08320bd415886fd0f921e7c51b8d34871f127435a40e3825208f4071823a87130334069887f084625340db801d0dee25f42cb8a7d1cf5087e216821e870721fc216838319d109be06084cd0256131c24a897f047634d40d1897d10361ad4137803084eb198c13a421f843e09d21b6c54d090606cc2a987b3002d087e30080cd01a621fc0db8663043e25fc304897719d20db41e4838386a20e744be436d836e33a41b6839f06a20e7415f436d8a9a108c14d81b707063244126810d06d90e0e3378b5c86db005c5c787b301c604c2126c7550436093411d80690515087e06680d310fe06dc00e86f881c7324405480e28213008c15d897c81c7084c02040ab88320d02049c023126101ce03989d480eb102c0bd80ce80e701d4039846f13aa0f741ed82b912de05a472d883280e702ac03989d50b42161c04940ab80e627641ef83d9015627244ea847d01c604242d189d10c1219c44378873148a1ffc15d891b14c614c44d6805506d904262c782bb1236176473589ac81c7275403983831bf902ae05580e313a1024e4b7809313b902ae4ea847d0711004e21284c30a6e0ea422980ab093e004c14d80d7028204240be8041043e3a4a1c4c07313aa3b8c1c1c0930b8507e620184cf0a65038e07189d4838b10e40e240e381c60f7c1ed847d057612ac0fc891a81c7038c4e485b10b4a275429889ac81c70e0c2d680e28707168c0e289ad0b6e038e071891a838b11ec0f58343095e0e241c181c5039e39fa055c537015614ca0fcc3d9057225bc13481d90b1219da071c2bb13a901ce03985c513b901ce03983dd07be0f6c4ea82b912de01740ec81f90ec2118a03bc4090d2101ce4ea80e313ba13c44d68ea5162e1c8415d86f5123601cc03ac9c10572008c4b7407389420e5c1ca838f00ee01d403983dd07b6134426484df0a323434627861313a117164ea80050b870ae44b740e381c6170c4b740e381c613c62e1896f13aa001421d89dd160211fc27845c3857227522e0c4d10ded13fe020807b094a1a3a1f1c6b707c50636304818c824b132c09242778d6e09da0f1c6b703c50cf635b833c8803100427f450d8a1a1d220bfc50d02fd139e28684e689cb143427244e38a1a138a243c50d090d14ee286874c81bf143406f41818a1a0602284c50d0a11033e29d80ce8a6b14d406745398a72033a29bc537019d14ce29980ce8a7b14f4067417b82f6033a0b8c171019d05ce0b980ce898f131c06744c5898a033a261c4c3019d14b629680ce8a5714ac0674405880a033a207c40f019d149e29380ce8817102c06744098812033a292c525019d148629080ce8a5314a406745058a0a033a280c501019d100e20180ce899f133c06744d789ae033a26ac4d5019d16fe39780ce89a7134c067417782ee033a2dec747019d16ee3a080ce89a3134406745b98e76033a2d3c725019d16863a280ce8b3f1ccc067447d88fa033a0bcc179019d165e39b80ce8b0f1cac06745238e7e033a23dc47b019d146600b8015001a1f821b6c3db07b211c41b644818902033a278c023138110ce4a38945127a24dc0f4c72903d1107e298835c8137147c28c809b1b05056e426815a852f036414b427b909e13c2138c27b04e201021d3c8210d3628ec1414039807201e409740cf819e27d21b0c54d0651081e22e84130e31033e06789e10046081a0c9c6b909762b643ac40cf8866033c1d3847f0b2d033e1b083a70dfa0ae44ba85931242033c20f8596819f064c4f782b912ea164c067892088830b7413486090d6e2a0c54d87e50fce12f44268a4b0f62158c45e8ce71ef50e9e0c989ef074e0aec49082b912ea00144fc8441019f)) (q (ReplayFast.packedGroup 6 0x11f42bf4045928e0ae44a389310126001428c893d1296243c23e85871bfa01144a2843305cb39ac1dd40458a3625241728609126214644878cd30d6e251c002894b0b0e024c49e847d1bfa168c5a78963008a23bc43684d301ae069c22c8bc1065614c451c8a7f126d146e4a38931000a024c49e894b0b0e1702172c947126200144a58587012624f423e8519121e25041728bcd09550e5e0ec86090b661b440448d27148a216c250886f11420e5a106c9471292083471744fb89f6251a28cc0050b26252a27ec4810b1513ee39487431296001449844f1856e24a21a4c35d0855025e1a4835f028a139c04b44cd8b7a283225fc427064d0f6e2138345064d0b4e23d84090a7908461ed8538820b041416940b981720842231ca17097e2e0a1e2c47d142e13441b185570b2e118c4e186f3078a252c2128b24897f2e1439a8a1116c2252c1d6826907e616c402a8479093a19e425f880506de15846d044bf84d2372224ec2690933372443c446388fa13444e1853d0a661094301444181d2030c075815502ed0a860608bc2823f0a842af81030081047619e8cd10dca1a6c2b18a6d066e09d2070c11f023a031c070815502ee07f2211cb61081739dc75586f687eb06ac61d43ad82a605a417f815f121a134c23e87a701aa0eb4213885c84d7072c3158bd90df23aac11b844f17222bec70d420199ee08040fe826b1a6e05da1efc5d91bf90f762eb8ae8809709ac0258200872f18fc64d8671070713ac1f4853286ef0f8c240856e86d3011c1674305881e1a3a181c501072d0a9e19a817680f301e449e422b81e603d413a407980f227a2103c1cb09f9077e3ce83f50d19039e1f084fd127615e203cc0e70c0201e44ac822b057225cc00289ed0dea0aec4f5891f05b20a3c103854f0776163c209851d13c61194343835707c60ddc1f489b1104616d402a81de840f0aec48f82b912e62d4452087e3000a06bc4118441040e1b3a012c2d9051e0092115c0e70c021bd44f5807912b2006415c897305b2072c27989e7051e0aec012891e840f176456e83ba81cf27a407389ed000a0e0a073c9e90706015c4f486f513d6081c03c8959051e015c4f486f513d60b6436b86bd0576247c07386e707f6153c5508b51148211043f1882281cf223444c8a410fda2d4418183bb082613ea02bc0e713d618bc30d889100ae23fc37b84c500f225644f48ca50fc60ae4664897281cf27a40738621040f279c170807912b20a3c15c897305b2297a073c46307f601e44ac82d90dae039c4f386e711321fb44f482a705c10606217871682470e7c1d5863081cf108c03c895901ce247c14783fb13c627a415c8973000a27b40d781230a020e5c38b807196a218e4038412393d20ae44b982d90dae05a424840e7857627a203cc46300f2081a05ec2dd16ed026626286f680f31bf403c829913d20aec35e82b9123e1c5c38d89730c72023407382ab097e23fc0af809913c62b1c4f582dd060a1f8c5208a45017a048c2d18a2308d9048e15d891f13ce09a414c82ab097e23fc0af80c11bfa11941db40bd8b9a29aa04cc9e90d7a0aec48f80790e2e18e404c80bd13cd02664f4829901ce0aac25f88ff0d7a0ae44b982bb123e01e438b86390b66048c16e8098824727a415d891f0d7a0ae44b9826900f21c5c31c86fd13d612642058b170c0213146a38a6e81cf27a435e82b912e60aec48f80790e36023438b86390dfa07240e581b710fa039c09189eb0932102c58b822b044d048e4f189e70b6609a400c80990ce60b7443c88ff0fda03f409184f081cf072c4f1807913d21af438b86390576247c05ec39714c602de6288860813309a415386090b66351a03cc299016e3a0c1ee89730a36060403c849d017a140447e8891079a02345fc84f113ce23fc16e89e90576247c15387e5109a292c04c81a70396278c00c85b3151d026616e82a70fce1e1c3f18a41055603040af80e706d23b3423284ab13c501e61ee8973040e146c1ee8973030214941ef88ff05ba054c14c80b71d0602f428088fd00f2224404c809d17f2279c182836913c6072c4ef418187ba146c28c84cd07be0602266c0b7099a124c284451b93d6126424986f68a3302dc1ee84cd12e613ac14c82cd017a0b5447e8219011a1c4c27888ff1ea60b740b184b70fca1fac4048a4b108a1194375851b0c020fa427f89e700320fcc4d88b6513d113fe043868c89e32fd460344cd8532053c168417382e605ec02040b7816e1276103846392e60f7615c89e8859b25cc103c00513d902f638a870b05320b4405bc9e908c6126c24c83fb13c60a641e6814b05761af448f82070572023438a82cd12e60f7447f85ed05ba02dc05e82ab0d6a069c29f849d13ce00641538a511239127621180870d1a028411c449993d61bd4751861b11210f7614c80fd07b9081e15c89730576247c14c871b059e0b4410e8463040e172c4b5887c840f1a144f583fb13c61c6c47f85ed016e02f415586b5034e14fc1fe820713ce006448e8a510115118e5b58bd1016e17b213dc7b104f511062408adc8847189c30a889080ef177403b440b93d635d437a43e389020d721efc42305322fd401c81fb07bb172c43e4039820200e2042c4c509aa02121edc5bd02f605cc27f43d9884a130c50c43d381e6030c08d432d89160cb21ccc17b0512) (q (ReplayFast.packedGroup 6 0x8c611880448ba3186c02245cd8c320112035c06b0089086610c80448b97295c022423b8476011211cc239008901b60368044846b08d4022423d847a01122e3c615008917163138044836306c402241b7836e011213ec27d008906f60de804484ff09fc02245c3941a279c15c802312f516c650d8c7a8b1f059c0bb82b4885f2bfc022425d84ba10ba262c5530ea90af615e8a0c842b08540224233846601121c5c6d91019035606a80d70f4e31041c541838dea1bdc2628182863b0c7402242f385e60d9a2c4c29b1d0d15fe14c8f1f03660b520a5c2d1059e1664599814b0e3d15f673b80448ae32fe4022456f8c02072c2bc41cf839e10e45ac4237846e01122b0c62100890f7e16e84b707be3d4a082c2e7020915766a88f648ab735443fa428185020c5a2a4ca6908d603a21bbc3770955151e5088005006114d6501800512ed14be20c82b108d62fca1cec881073a2f6a245c48b0e9d135626284d50e9d02662918098896b12d40224529958e0112292c62b008914662b88044840f081c02241b983720112192c017001a005419241cb83960112287c62d00890f460f68531041a3aa2000c00100890eee25f83a8873b120c19441c9839201121c8c02300f10dd62d9839084e709cc02243338c120eea124cd530089089e23c81690a1d05365e182970486112c04b8219044e139c1e783d1047500061248005035e0534199800106ea0e7222dc2d919920f7c3f284f3149639d21cec3f10727242c16b83ea86eb0dd40a68249000a06bc19980010e52035c53287a718821acc3658bbb06560c8c0f5834d000a12840b483931d3638cc16c86d70d6e293a1c9c3931a5e179c4de43938bce26d21bac04f0493053415c80310cc6143435e8333000209241c9433385322f0c14b83850432089c1e64249857200c44bf814d094209244bb837508b6132c47982db02c20e743008e4d12da11fc0f583330ba60344574854d06bd0e7601884f3073a25b41ac841088b70ae401984f30e1e0e7619980d107390dd62128033116509260a682490d660d3e22282aa84930ae44bf80310c121b5c25086b70dca224c3ff88990ed216cc331850d0d7a053429288f305b608a44b6851908fe07ac22d8851002214fc2a08a750876092414d829d06ea0d3a292c03101ae1e9c620887f0d9607ac22a8baf12d914664bf80310c121b5c25086b70dca22643b488f309ce0b6c11483c912da004422dc0c11acd053615c84a1034e06f40e481b703960aa415186c30d96051426584bf08aa0cac1918f5100020534018897f122625dc2d98a390c121b5c35b8aea829b391c22a81d5000a0fac16c892b142e0a3c0f4856d08b6283a0a2c42d028a109c22a83c909ce0eac24b86b507ae14fc021814d1816000428c83eb05b20b5c288451991e600c44bf891312ee0b6c2d9860910a1143e13481a8828b05141af84e68a1305141af84e289f71134236841e89f312c435c86e487370cc4368860916121b94350839b11250f9e2da8477066228dc4268d0507cd029e02a85b508ee0cc469e836f0ffa28dc4268d05014d0f9e0538434850705841de81f6816b0cc420c8a37109a0f9c21a80b50506032c06284b9043d13d61f4853889df18245f3449985020112111c49d044510ce02a85b103560cd451c885510a61edc4008ce70cda11c41b741ef8b620ac464782b50d4607bc2b243a788d210641988435074e2c221efc7e30fca29045258f5687b71ca41ef41ad9dca06b43f143d990ae01121c8ce3f14c50e263e48ecc823b12c451b884d14962df41df811c860f0764756839685e713bc6dc42af886a107420d827484f714bc22e84130d1201ec17942498d6a386421041b58dba0aba028c1b500a105662878670827f056409f41f7896e2e8a0f5c34501b211520f0c49b0297052c28441dd88f60f620d6ca45148219040ee8a20827f1a4c27a813e829f115c47b81ad055504960a7850881671b4c36a80dc814f1a8420e809383c20bd2041c3db08b101462a683dc808b251c02280511292020c27d894508661af43968931012614640b48389127a243c05388ef01ae07ac4a086b70c1234bc2d98963053221b409286c9034e2f0405981998e1a0c2413d87e681671af416882cf01f206645ef80b283d7020c4a384330e5a024c49e80a711de035c4988519121e13ec4a28389008a05a4028894903d624dc23c85b700aa0924436892f03ee00942798601060d09260d38b7483d711fc1c840a78106251c219872d126214644878093127a13ec4a2804502d201444a482dd096e022c3f187e50fd6291452588450dd62e843008609126e2504053847f1eaa0d5c0f5853f049110ce4a3808309f6014402282b90a19107e1f084150a8e16142fa84f28107020c29280928107251c27c893d128e020c4a281ed0a4a24c4002894b086639ac1064083928e020c61e43bb8da2357c6cf4083808a251c0028519129606bc487826901060eec2db826904450eee24c8044810714644878269128e008c49e8045010624da106c3bb083e1522028c6df041a14944988005012624f454f8519121e251c0d7894b008a05a458b8ea50dea128426486010a52253c02889410c2617d466985b30c661c5c49789a309d6066c40483070fc6119449b8a411a06162a294c6170ab5149615c89468a3707b41b18e6b0956) (ReplayFast.packedGroup 6 0x34443f808508a2130c26781f4810b1adc20b8425079a258c36b815080e70aec15c80030b0e1af4011803112fe244c35c8073083239ac4b6848116ca00cc042808b0eb223cc00e82ab034e0e1c711408b98fa206a042c28d0532062c1a040738572008c01886630576244c45c8969085a000c2c384fd06ee25b475480330662015423b86b90046106405a8d5710521e143d787fd019203140658c3701d60dbc09d83f702da05dc0ff403980721c641288257046500e612a824f046500ce01189768007000c15d82b9006600141d682ff125a11f420f8dfd121a168c01c89bf05ca151c04284ab0a6a01cc1e24085800a375c49640738d6e0b7402a82690c12022c5a78b930fce258c0d387870542039201cc033000a000c17f847d1bfa168c20f890d085a0aec49681af13520eb415c836316ca13f46f785350a8e150403985c1142d00ce15c82bb000626040188913010a25fc368803318d61132019c2b900062604042897f0576244c45c8031006625cc35c803901761194240896d0a3601542db8535016a0cc441487850ffa30dc075836f09d6054c27a40bb8572000c4c0808512fe0aec489803101762d9427e83970a6902ee00182b9130202144bf80330d9e168c01c89730d720aec48988b9006225b423b80550a3614d405a833110521ff461b838306dd00e615c803312e6000c4c0808512fe0aec48984a101da1b3c05d85a3007214d2076c6b9006212044b683a70a3614d206ecd3312c502ee35c8031060e162c4b684770735021637b80850ba20912019c2b9000600cc2e0897e80670ae44c080310576244c20f88f3000611f405d85350066224c42788990ed2223452083970a6225b402a86b700621824368896903de11c40ae843308820ad205dc6cf0b460ae415d8913007312ac5b281d9116a25b2019c6d108fa000c30486b7072e1e3437282db0942258c1c68299052e1ad42cd84be8007165c2dd85a10a8e00cc4b1829901da26044bf86d1000625cc23e86c3084e00ec35a85350a7e182435b80390dca1284228838d0656156201cc2bb122616cc14c888d1126291442780890aca166c1c28f688007165c2d080ed12fe2604368803312c60aec48988b912d20a642dd85470d721b2436180030c2e2f0c7b485d90a6a072430485b310fe02c401c86e5111a224c522884f011238042b28c99147233443ab853f0d420cdc06e846b09ee144a01cc4a1097623cc01c81fa800710b44c086d10576244c14c801d055223cc63b81b50a6a02ec35a853f07c216b431f8a7110b6228400140bb8d5e02ec7788326836b1b44304819281db03b421682fe81db16ec2d085470066258c15d8005125a09a40d78597142e26a41d6829913da11f420f890d05ba2a0c213803b0fca1f9c3f486b50a6a21343c387a10a7e182435b85b300e621442b1867900aa03041b280ec806716ec2d085470b2e00cc0da8005142e2e540d7892d0dae0b6415689ed083e034406c890d10ba022c213829b0fca1ad4525854d0f1a14d2156c5bb0b42151c0da8597000a285c5ca892d04d20eb401986b9003a243425d8b26836b165c2d0897f13021b4401985bb0a8e123c15682cd083e034406c82650c5621fc3c6829b0a6a15340da88a718ea11341e542ad9a36007447941f194522232019c2bb0b4207c414789810b2e25fc36888b912d216ec2a389131a66113401981a7039607240db853510fe182435b85b301621b24156878d0dca18ac20f897319b212a4514884b193233447008274855b34cc4468893032a213c15640338b4207c44c085bb0a8e244c699828f0b2e25fc36480330c560aac2ec841f0d62140c4b983570a5d00ce36586c90b2e16840f8897f13021b442dd8547006614d4247878c806711344c086d107c213cc0ca86010066223437386eb0d72128456882cc83e316ec2d085470b2e00141d68a17172a24b436b82d904d2009418087e514961e3429a81cb09f611b427983e30322180428786eb03e20bfc2508ad0884f1acc21385758bb212fc223c1c90555109e21384250d66107c2d08385088e06dc18e85350c4e258c2ba862b85b239122bac6b70c1215d2313c219021515d60db85a10dae1b9c44c8575000a0eb45e245758d661abc0da898088b3183c2ba441f88fa107c26980d70c061acc2138459006a0aaa20fc4d301ae11f422943cb85760714236835d083d03561e583cf08a1011606a80448307060c0224281850201121cec39d008905360a680448c4b398c022403f807e0112211c423008913fe27f8044875b0eb402246239ee2011210dc21b008907360e6804480af015c022440b881601120fdc1fb00891886569804484d709ac0224297852e01122cdc59b00890f361e6804484e309c40224007800e01122a8c551008915562aa80448a9f153c0224033806601122fec5fd0089131626280448c3f190c0224095812a01120c4c189008918767a8804483230644022403b8076011230dce83008905ae0b580448c33296c022461797a2011230acb910089184e61680448c1f304c02246038f4e01122f9cc2b008917c66fc80448bd7310c02245e395f201122f0c98500890dc61b880448bbf309c02245db97ba0112043c0870089176657d80448bab2b84022406980d20112033c0670089085e10b8044845b08b402242138426011210ec21d0089))))) (q (q (q (ReplayFast.packedGroup 6 0xd140a2411385321362043c025000a021c4b182970226090c1e6885c82270a5c01d8025000a2e540018039035e0bf40e581b7001e0ea4068861d0289021e00280250072285c1d680f6807700940028039142e0eb4359842501c2136201cc025000a0bf436f826b081614d423189bf08fe00bc01c80d110ba00ec02ec425088a17f201dc025000a0bf413585350dbe102c23189bf08fe00bc01c80d110ba0a6c5ca892d0e6a151c13483ad035e1ad42418c83061100e6002802505fa09ac29a86df0816118c4df847f005e2e5449687350a8e09a41d681af0bb212fc0078073053a3aac155856d034e2e047b3402f81b207246f8402580760a6c14e800f004a1c8437a8b171d4a13242e8800c804b00ec14d829d000a06bc359800f0392036414c802502260174367845503d60aec1a6802f08e600e42f58683172e021a02ec03b0532258c012800308fe05a402e80f7113d044e01d829b053a003c06c800300021b2c6c540bd81ae042c3d1404f839206dc25f403b800a06bc01d8a75013e000c05e80e1009e042e06b857481c30a5c1e684be817b00140d7803b0d6902ee00a800d001d027e39086f5162e3a9426485d107d9023625b845a8077023400281af00761abc01280030c2a0aac1fe83ab040a17e40928716811b00ec00281af070a027c02e81a30aa6035c0688025000602ec0f4808d07be227a05dc04f02960b5417785ed0301027e37a8b170992184a046c59511f102160b184b715863d4a01dc005035e00940018721000200ec1c281a30a9a06dc06b80d10e52013c0a5810b011a048c217809f0475013e4b1839312c6075c1f5403b8d5e1e8a012c003004a1b7c01d8001009e072c01484490955013e01286df000600ec000804f02d20aec29884a1010a02f405d8903136a180c26584dd08223b741ab83a28177009436f80030076000400281af009e02f4134808507a214c4697896305320a5c05d83730c3a088c47c40bd810a000c01d80250dbe000415d820d0a62241c30184cb09ba335c1ae83a2810b009436f80030076000400281af009e0f440b482bb041a14c4250810f05ba044c35b808511ba26744dc824108f201544b180bd05320a5c05d814d097e1ad40d3853f172603b42b28261065e181c1de809a810b1adc13481388077009400281af0006021416e84b701c2258c14c8297007602ec25f8373070a1ad403983a90486115c0a7853f00ba1b2c36681a7065609ec75480bd01da044e4da822713f903b635b8568817b21543f680bc81c30214012800305ba0faa042c003004a02140b480c589b202ee14d859a810b00140d780730006009436f804f0b2602141ae851d0176003c0688457018a258c01d8ea904a6397447c8903120e127413484ee818b0fc400140bb800a06bc03983a906ba03640e482ab0d6200da042c005035e1acc041c4bf070a111a039c47f07521acc25f83851c6100960018085004a0b5c05d890b051e05a402e80d70c0601cc23782b10f9e1e2c0758055137a11fc041845280e7021401282d70176242c301859300ba000c0b4842d094200042888531041a01cc1d189bd06ae104205dc42d0e421bd454f8b170ba23312042c005035e258c14c82970b3612fc2b68085162e3a9426483ec810b258c14b82990b3600140d78385097e000c04286cb0002114a042c003000a06bc4b1803b05760174298820d00e60f444de8269044501ce50786f70dea17440b2402587d6000a009ca4b109a1adc2a086091b9a04ea001c2b90006161c00985c10722060a009c085004a000c2c3807300f2107c485815f00ba11f4009896305ae02ec28a82c7141d02ee6818a410fc60c041348a0f03d2227a009c0250006161c039807908fa004c042805d0dfa1af414c829701760f3401d8385097e0aac72381a707b6038450740258006161c039807908fa004c042805d0dfa37f42d186bd004a258c14c8297007602ec1e68385097e11541558e470656069c1ed80c501c33d9c63e87ac818b27f41c381e28027140400940bb80061af401d829908fa161c298859b01760e145e140258006021402e858700e601e420f847d05b200942988515051e297c4dc890700aa11c4158815f1791009604280030576161c039807908fa107c01240bb855207240db84bf1e19009616c86d700ba1bf435e828f004a340c3e487cd0faa1e7416182c501763b8c5b281da81771bf406283db11ba241c05d89fc818b39ac46188f9136a02ee078864714c6099c13085ef01450216001858700e601e415c897f05720aec48980030b0e0214298896d00aa11f4255841f11e625a437e8dfd0b4611c405d87830f2a1eb444680eb02ba03a408b81150222044c06080c3018a038205dc0030b0e021429882b912da11c423e84ab0576244c02a841f11e61bf46fe85a3148202ec07682a501b2034443f859b0bed04ee14786d705b61dec37684171bb103b644c885512ee00c42ec80c514720cac5dd8455039212fa062c03112ee182435b81a71ed20aac4b18d8b0dae0b6c51240bb8576244c4b487690f321edc075815d01d2045c08a81110226030406180e11ed217da042c2b90576244c23e80030b0e1af4042897716ca146c4b6408585720aec48983870a820ae401886090d6e0aec48980030dfa161c23e8dfd0b461af47118563034e0cac5dd82a501b2) (ReplayFast.packedGroup 6 0x1164268a371a0a34dc17a4037818603a2019c1b9063900c6242853c805303640e686b10c29008614e80d10c29007e029824c803b362461b4019848e028a008c0170175000e0e585250af1000615c8001003201e40088003003a007c4798021052625fa010c01f0032000c00080790a5200a44bb401f80020e4400cc01900021ca42e182b900220aec0608003003e25cc48f816904d211bc1db401f80321c8415c80110006008c00e82f712fd006600082b90022030400182ff13020b3400e88f30966007a008c2b90032000401081cb0021008601989e28023008400082ff00221c8429440119786258c01880210002000c01b8c410bb2185400786b1002218642e1802300f226c43648e5f0bcd00de01189eb011a23fa018c0210046000417040198042000401882e1000a00044f680790e52155c6ba801907f6170c0d7800304d216cc0b48d2f12c62f0c2ec81a703921b245e0800f006e0b7447f819912d500de134819b168e056c3f24031804600860008003006225a445c89730bb20aec4898021034e072c0e4803310fe1aec2d9803712fe011440d88251042290454687690f6e28ec64c804b130204fc02f80730ace339c305866905e5012e00089730096000a022c00112e6072c0198003008a012e3908028808b02c401885b312e61aec0d38475117225a44c08045109621545208a8d114a04fc3b487b700e6032c0258c970b921c1a039c0b108ea25a42c7405f816211d44b483390b1d011601885b312e61aec0d38475117225a464c805f008a22840398337010e0a447328972810f3dbc13a40738d7632642b38b6d0ad2182c0ab8545055d017e19c80cb16d90116018885b011229dc3d887870b66069c4b9847512d20804024805512da10ec01486cb1e660d5c2334037800600c400089730bb200840e4887f039600cc0d382bb12261aec258818d10061d9430480b10b6611d445c841917f630dc21a80cb09da00dc19b8893043e3b1a01bc8b90d7616cc23a89690c1204743e484b116061b92010c003006200044b982bb122611d445c89691786258c147802100661aec2d9803712fe182408e803b8f920ac201bc02914fa2d82014c6bb0dee1bd425085d11f0623cc0648634804b07640e84021800600044b985d905560a7443f86b10576244c010897f0a521b242f14021802225b402a80310b6e0fcc23a84b10d72008419584191a7900864b68e6b005100462e98b588003008435e86fd004a000c01d84a10022030406b844b057200c4132805f11e60534000897f057605844b18dfd1226168c01c896d0a622d944bb80130711004615c80450576176401d84a1004a000c018891300be25fc03980370c2a0aac2ba8977034e072422a80110d6e063443f846512da21141f981f71d6223ca01bc0250576244c02285d90d621acc22a801112da0d74735803680e70084001805f000200941d083ab09ce01cc359810a80e7244c008896d06ba39ac1d1405f8042009403940458576176401d84a100420094001832b08920ae401889130cc60114155829d10fe00bc1a6896d12ee3aa423c83f300aa0dbc3fe884d1496017c4bf80738e421bd42e88d4a80bf1adc3048dea808b00940108449057200c4221832b0d7a000c0d381cb006a3c344bb829d0b66027c000897f0a620e1c51c403b857200ec027832b00421af42ec807305762c5c0128003006225fc489896d08de0fcc2db8055050623cc1b788050ed203ac0a98045026a072c129404f915615d422b403b80422c5c01280030182036406880d7054a00ec15c8097006225fc13288f30576058425b8913007225b402789770d6e18246b384b70f061e145208a4b178e1b944b1869f16a2166a027c007143100e601c8ba08077035c06080250006119423f82b9006225fc479896d07e60aec0b081f7122600e656b8dfe804300ec01c86f70d9600841528d8a804300ec01c86f70d861b2c01080830751008601282b9007600e437b80bd096a14d4361842305760084018800b036e17f42128a750df2120c0d186010c7e34cc1ba896304be15fc16785d502923d2a01cc2b9007600942648d4b014a1bd436180390bb20a6c2a984450d6900e601c82b90076009426480a50dea1b2c02f85350d86352c21182bb004200c425f887f053a15b405b80888073009415c803b0992029437a86c30d961b2400184df11e6058425084230576008401880d903920a5c01782ab12c625b435886dd1a66065401c403b857200ec02781b70392072c0128003130200c44bf82650a6a21fc331850d010e128425b845308ae23cc23f82531cba2ec2043c46f0d6e00c41998531156e25b201dc025000600ec4368bc3057223cc06083e51301007e0b081bf003d00ee15c8963004a000c53e8980807320f45d04025800600140128039142e2e5449689a9075a06bc17e803b08ca11fc1ae89bf01ee0154735896301d60a5c2c887830f0a1e2429a8a41104e21343b185b5143e021c00780b104861b340d385851b4207f429f8267054e03b2043c005004a00e450b803b172a24b423f89bf1cd60eb4062403b804a00145ca892d000600e450b83ad05fa044c01d81b70c06243425b808712c6090422d86b70a69021e1ef859a8077000c00281af004a0eb401c8a170076044c0438b9505fa0ea426586b5070a35ac15586151e1a)) (q (ReplayFast.packedGroup 6 0x1adc248860104fa08f2117c6f70002284c14c896305b20a7414d80230336017c455800f1d1a0d141298bc5045b054c0af81348307093c153406786ba1052013c067079e0f0c013823c829b093c12482a6827b0ec4101410b821600fa08bc0cb017605e2085c5f300bd030e1298134811700245a64049889e395a021c023033500560f780010086035c00a807c8087124c09c808b05420abc00084c313d2124c126822f045a00560858001142616f40458043022e005403c81830d7224a40f786010942124c24b82cd054223f4368814c802b0c34187804904d2098411082670216000450980490b7a045c03c83cf0216171c00a82cd002f258c16d813c802b13a400b801500d217ac08682a9013d012608b804880fb16f403e811700f101f62b0807f00861804250800113fe26ec560833110a61d9421b80c900f9010e2e383cf00021d3c02182cc80ff000444340438216030c2de811700f2010c03f40c384b20b9c21f85bd01160f3c11182f704f2030c0068325002e0054194842a85ef088c12c82e7087e09e417042598b7a022c204843104b10b9e08b808b079e0b9c30883e1009202fa173c2b70b7a045c03c808b0942042c00084990d1e0fa450980a78002029a15fc223054d096624c868e822f171c1e784c3022d022e1e780010bea022c261874e811717d41e780010e9e09640458049049d05364b182db0299022e166867d00f2096415b800112520afc0458758857f042c142c001142509662fa867d079e00442618079045f0004084422d8b7a00041508267044205cc2078485019d088613482670081060e2ee84090b7a0a1205fc1990186088c17f401180221e42024c5bd00f202fc14c80430756088473c831f02e60b9c20782bb0092033a05fc10b00fa01fe30080011426258c16d82f680fb0f3c00082cd045d016e03f807d057e060a024c001090a14ac29683cf0b7a042c14c8043075617d473c831f04b213a418681270d1e0e040574043879e16f414c810b00021d3c2498497092a130c1668c0b05aa157c03c830d061e0b9c20780cf00861214024830100b608b40574049800202fc11680c1015e012450985490eb10c0610c835e85f716f43568461080e06741b4828906090bde50986d10341029e4d088e113fe26ec053892884f3055c1118249049e0bdc17d8c210d1e0a9c1578267092614846b481e704f2138a17fc32508290bee1278249044601ec13482a685ef093c12482f70932308217bc3ff049e0924111819d054e0abc133849303ce005c2e385fe84f30a6c1a782f4824b09e409242f589063072179c43106410bc6034813085df01a409a42ed843207fc08082d485d711c407442e981fa186a172c6b515aa0b42170c3f905020d2212ec2af04ba0ab20bfc5c709fd043e087817e82fb043c273412d821e05f206dc10f01b501be087806e813f04b404f41318262027a099c133013d04be097809e85bf135c04f42cd898e027a0b7c16f013d01a6034809e80d701ac04f40d381a6027a094c129013d05d60ba809e858f137c04f40cd819a027a036c06d013d0b0626e809e8203040404f4127824e027a07dc0fb013d03e607c809e81fb03f404f42bf8dfa0bea15dc6fd0a15029638f80a4855f1c5c05242ad8e360292153c71901490a8638e80a4851b1414052428b8b3e0292141c58701490a0624680a484f7141c052427585de0292135c2f1014909a617680a484cf0bac052426589460292130c2e90149095e38480a484ab195c05242518ca20292127c4130149093638880a484971c2c05242498e620292123c7230149091639380a4844f1c84052422388ba0292009c5a50025087e011879e8437000415f40a78d76029a108c6b707cd02d623480b4841f1adc6f5420d8002187a0d8c5bd042101de0d88076810b0b7404242058d760e6a0c6c6b7031906862358baa833f067c0d041b985ae0eca046c1b90119080e18d833a840306e422c41ff853e0f320e7c3e1039d07ee1e3832c80af180402b408188ee02020fac001098105162a5814483df000477640878532021a0f5c001151107a605082c083c7091c62f4121897a04820edc023033606d40e641d7899e00420e8c501014906fe2618010836b143c2e68010835f136c31141498b4e029209fc1af141a04fc2d68148835f168c2a78249068616ba0cdc00113d106662df80a4832b0e841d584e2830716f41cc41818d6615d20bcc4531b1615d20b8c0a5141a3a741818eec82db283403e80a51d3a103c27f8691087a104a054c23d1922092c145822501520e841d58af109c905962f98962826b04d404f415b851e1dfa0abc73d0c4105461ad85450ab505363768b371a05052e1a182488293072c25741458b9a073209fc9bb0b6e283209dc001137616d44ff40f58996027a05ec2c3058a083c07a80bc8273000433185bd01ae3a72092c4a50d11047600086910d1a10f4252411780021d3a089c00112f9042e2dc86208213008c4be40e18002035e002897c8197035c04f40338686077401940c5800224a2061c303014902f60b887bc8177134c04f40b782f2027a052c0011429028e16d8a2e813f000448440978b7a05cc140408d84320a7c1b4827f0469022614d8e6c810f109407040778436080c2624073807e154402fc0d101b2003a029c27d00ed012e16f87df0211) (ReplayFast.packedGroup 6 0xaa44458149046607bc0d1808b0446093c1ca82ae81171adc055407b8022004c03d81690582037a02ec0110196092404e84990002004c134822104ce0c3c0ac80690b96027c07a8251021a0174243808a82d3004412480cb02b204720b1c28f0a8207642b187c710950566110830f05dd052e1108267061e01a42e581950269052624c8249055208f40348129049904f6237801280971adc4268d1d0095047e1258265050201043a780f5029100f6525884d0d6e00f207cc01104b204ec2d4807a812b09fc1b8827301f2047c09e809e80af000402b8a12804f09fc0ba802680af004412286f50002004c04a807700ae3c0c18c87830f0a290451b85b082330044062c2b70189042e11183f9050210a2042c49304b901ee127849904f101de2be8eeb0ded018e1d5817c80bb09a4110807b0295004610d80850022076c15e40118226004c0b48163010a086c02181af037a025400682ab00be01dc008805d04ae042c031405d8026058c02e806392c60b5c5e2405d801a06f4155805f00ba05b435a81b3000201dc4e382590b4a1be430080c10026058c085857f18b203bc138823300c611bc6b387830f0a1e24520882711921e5c3d08db7056a16040ac811882db088c24186b482d3044c011800d037e066a0a4c0fb093d021614281130026086c12c86b702920af413e800f8046066c00681bd037e09044b1829704862f0c00780c10bb6018c04241498226004c12c8023033605a4006859d037d04f60358880812b000404a411d8446060a07fc6b7077e147c19e813d041d026629f854104461ad2029c265057d004e00980530516026400081890de9035606a8d7681e701a417880cf838e04d2009c013056e014a05ac0b7062d01c61118281054d013613085f6802703fc509892900e202d4029828b04b2033c4b1828f002618043048ec1009a12640ec80bd056610240ef87cc8027014c06789630dae0b6c147892904b21adc009804d0a8207642d480bd06820acc23d84170f92213452585631bb61bb2026c053141a1264145824f02e209e40b68221045e0a82009c053019e258c147892904b201340ec80bd056611ec00987c8817b39ac4dd404d925209642d98053019e258c36b82db051e1adc47089a1085a02f41b1847b023a33440a486ed094212b425e8179018201340d5820901cb03cc11587f11a2d01362d986b714723264101804d194a1e0c3d680e519ce05541b34149819e123c4b1411d819e258c1478a29109502f602982230cc6033c4b186d705b60a3c49482590d6e26ec2f28055023a02f40d3835d091e1bb408b878314820acc0e984210d62120c3dd82aa817b1adc2d98cd100aa0a3c47089a11472247464c832b065e0cd4350822b017a1284256804f034a03043b9812d8f0a0baa05ec6d705b60a3c35b86ed04ee22343e487d31a2a02f208ec855109e1da444986ed022f0bac238830a81ff0ae40294071816a00044948a1313d212ec029828b04b2033c4b1828f01fe18043048ec10932045c20486910d1a01c4218411780a6126414580a702da0fa4110811d02e60c5a07fc6d705b606844f440cf8516098414c811702e6025c18b8275042d02d602980b70186014c145800100f2284c04e8963051e1b5c4948f0300a602dc145825908320d0405a8073141a05c424c816d049902d647089a106c610641a0846b05621b143e7821f0a8a200c2ae409d84c208b2039c5b308d623844dd848500aa0cc405a88290ffa30dc1b784eb019d014e0968113043609640008149001a06fc16e815f09c20af40bf801f137602742e38052803f057c16e800111c207b4238803f12c6191c14786d705621f243e787d50f1606e416180eb047e007a01fc47100e600fc1ac80c1119203fa0dfc0cb0419053614c814c8293000450981490b81027623d8409013a07e40df8532813b07440eb809c82ff0a0c74e412d8086044a067c3e9019d02761698409028e04b40e8809d02fe094400881d50b8a0f520bfc17f0ae20042025ca4b00961baa14fc22305c1053608b814d0081024e4268a370d6e1a8420e8a6d0125012e525884d0d6e083c372833d066e1b5436b804a84f309241798138804f01a409a809f020203f427185df004e08642844275851a0dc2135c29f05d909361108316848f0884156422f862e149c346421785420b3c15685990445045e14c82168187032c08b80bb009e11ec061422d8532085c0a68371008205d418b41e183c20a82036c2c100da04d2113c0b7019a14e412d8130829b09ac0a6421784ea0f620edc2470c41053607c82d0805b08e411a802d00dd052e206868c8273088c110814c806b173c0a5400d806a128414d829d001e0a64011819b0d62258c113800114260b6436b82170176130c006815f03b604e411642178046066c41187e514961bac37486010d6e07344ff400d8532258c113800114261b5c16c8005006a0a6c14e800f05fa008c0cd86ad0d6202ec26184cf02be00340ed822d002a09442ff82a7055e085c774422d942627fc35b8ec10921089e14c89630046066c01a82c705ae0fac268403585360a7400780230336017c14c86b3139622ac746834504a600d41178005045a089c2438148845b258c17e8259000208b450982d90dae1adc2488ec115ea093212cc00113fd09360008139142624a40b482d90dae))) (q (q (ReplayFast.packedGroup 6 0x545f7868d0e9e10bc2d184310c7217ec3dd854114c608d422a8859034e0cac42680ec805f096402786b70c120134000804f0022198c01b847b0dbe00bc14c80530986133c3a781ff043a186c44082cf06d2040c18882bb00e9014e043802f008211440db8219067e014c217823b04fe01ba029c12303fd00de008804f0da2009c000804b137600dc023c96305b60a3c02a847115560ac43e487cf0faa1e2c162811101d500de000804f009600dc506849900ae009c0f680470986133c03e874f043a1554029802c808f0a5c14c80870002013c0258037141a26ec01381ed008e03443dd82a91cd60e7417d82f4806f096430486b7006e01364b1828f03e2028a01bc001010e0a5c01b8e47009a1eec26181fe806f009c00881ed0cc617944dd80551342096435b846506ba017407480eb022e00dc0ae80c7022a055443481771afe223202ece6b002216343c140578b421332027c0011426148c2e04047809e094c0c08499004e07b414c8297029e01841a98239078208540b98097015e011a029c40f087a1a42026c17901b20eec0db80870432114406a82530475012e05b80c2808300bc1dd401988f600bc00c85bd09320b4c1dd817302f606dc1098233046a1714037403d8022031406b4027802200140628112803711ac20c801104b20ac4143852f0d8a1f2427b835b0a8628dc3fa83b9025500662de80b701760b4a009c0cb05820d2c02740118026009c0b08057096e006412c86090002268408c80110d6e0a4c4f48041044600f40c085d90036258c130829911fa0a5c2b68bc3020e069c026874f031a213c1d78803108a224c5d086e513761a7405981d50fee11541ad846508bd006e00089e90302058425b85b30c1223844d086b705b60a3c5e388991126225444b8799109e1e841e98cd10386012c131804d055634ec00d875303e6038a026c1a70546026448e404b8c1216cc35b8bc71126213c668816105b612dc44c879907a622543d087b7111a1f4c11486d71526339c33983ef03c60394164403d82c212dc2d98609018200e42378d670f0a1e1c4268a4b007a21040d580fe8083000412c80130022015c08c8019004e0a4c4f48161096e16cc30488e113421adc0258963008209840e0829911fa0a5c15585d9043a069c0838e23178206343a7884f04c621141d7889308de0cf404d4041800223844d080c10f76061c02085f280971adc1478063178d0106130822112c6023c032402780320464008800100ae004c12c8041004e27a2020c0410022032c18880530002032c0088041062a01b418983110302176412c801300ae046400c804b0446198c36f804d014a099408f8281044a01a43188238809b032c0368181000201343a783f90d6a0a7469d825b00d6027a026c0f5093604ba013c6df085a01344b181f5004d013617e805c80970134000804b13d201ec065896300a72f0c47e80fd03d5012e2d986090dbe0bf421684b100961f24029808b12c6009e013814c8117182436b828f00c613e2029c1f50bed013617e826112c6017403d40418032000408c801100ae0bf40098259013a258c026805d13d2032c0c0807b00e2010418b806d06e21d3c07d80f504f6127a020c2590026015c0088119003202744b182fd009a017403d816f02ea014c020407b800227a4065828f0dae16cc30486b700c61b94250804f0656058a031c1d91b290136000809d12c60a3c36b85b30c120bf41348221061e01a4026822300ba27a4065818102b201b404f80f50e9e04341fc8d2a80bb0a3c2d986090962012c01d404d80021adc2a08b510f922134525856309f21b9419589e90942032c027401982320044000805700260964506824901f2017404589e9009a04740088001141a092424c82590026015c08c80f900ba022c4f4804d062e0584470854103b2018c2ec807b021e023c00c896311fa078414b8bc30c72220408381a714c602c42f0886110b20ebc2378e6b0ed21f444268d71056603b414887f080330b6c36b801880f7050c0a0807b07ae1ab40f582aa80c700043dd816500021eec0c380c103b2058425b88e11342018c53186390542051c055810e80c71b5c16d86b710c221643cc87b71496046c09083f50dda181c115404d82c212dc0008a0d0492126447086b70dbe0984134822104ce258c04782db0dae02ac0c08019049e018c30086ed111a290402640638ae202b427f80a1047a172c031837c80330a3c5a887c90f9a1f543ce82c3058a298c2f780f1003102ae047800111c2268406087bb030e0a6c0db85f100ca093c2b8874f084a05b2032c28f0dae0b6c35b81d916a21f243e6879714961d8c09083f500c9022e02e80570526004a03dc147055901760088001141a092424c811903da022c4f480cb0302017418b816f02ea010412a81290d1a1a2403d843d06fe0dec22a405d8196004402e815901ea07ba045c001141a004412481190932015c009825901160c5c0b781750082095405580df02530a840f7849309360a9c09986ad04620aaa06fc0110002283412482590026015c08c813d0116126418b816f02ea010412a82a109d6054c258868d07d2145c684883c81570004154888b0252084c119408b885a092404e84990dbe088418780690116052c0ac809f092e07ba045c22100d2092404e8963051e1b5c24c8001054a) (ReplayFast.packedGroup 6 0x82c0ce8e69009e0b7c024874f00fa027c2fd86ad01de0044215404f816e017418982268017014c02b800713d2284c06b8069001618040274069800e27a4040892900ae014c4dd847700aa258c06b8003016e0b3402e80c115550176055813500d634ea005c0a30015014e02b8963051e035c00389e900d2014c02e84f7050d01a6037805712c60a3c50980d7000e27a4001848900ba28342048287056213ac3e481b1146e1d64166405d86c6015c4b1828f14261b4400389e913420ac429787c90f960d6c52588a10fea33641c5812a80af02044948a13000e27a403a807b1376002425d803d06560244027403d819211dc02a856a8063000c0038075141a015c03481ef00ba00f40928403079205cc018407d800e01d41558e570075014e0018075141a015c204805300fa1d3a03dc00914261b4400389e90326180403d4081856e035a03bc52301350196111800700ea0a6413082e480c70a7406680aa808b01bc05b828b044601d4022829b012a0e3c0e882cd05e2091a022c07b008a01bc03a80a3009a018c046822301660c8c6968324803301d4127806903320064204806500fa02fa033c0b7051614dc02dc0b705160a340798371044202d2013c5bd0812126401386908033088c03a824f00cd000e00c805b00ee02c40014077813a0062039c24500ed016e00c808b01ad006600389e90212284c15b82e31252001c4f486b909622684470807308ea283402d89bb00aa2edc2db800912c61b5c04788991126225c3b487b7103e211467b8d3701022ab40bb81fd0032063c20c815a811f1b5c1f985b700aa11d405186b90962001c03a84f919b21804302809100fe0cac11e836f1a7a0dc43fd87ff083604dc52088410256345455680e280b7028c111800713d201d4037808d00f6013469d860101320cac1558d2d0182220406d8d4104d6062a004c1f500b5000e039800700ea02940518003014e023c03f83c900920d4411d85d900b60024054408b814a1bd400380a300fe0c4c045400b800e01d401d83ab073e0d541a8823d0476002c139822481870a7c037810a816701d42108d590829001e00080070166284a058c2450135025e05280970162000a059c0a300ea029404b803b0163029401086f90646113c2ec40078dbe0004003400586c2001201ac035000902be0da8004815b04fc002402980520012010c021000900ce01980048007000c00240ab8c2a0012053c5190009029629280048147072c002409d82d6001204dc529000902663148004812f0734002409584020012049c237000902462b78004811f12d4002401980323272046c1cf00090146028800481171894002408983ba0012043c3dd000901fe073800480fb07ec002407b840e001203ac3e1000901ce2a7800480df10e4002406d8f4a0012034c3c700090196200800480c706440024061832e001202ec2f90009016e30b800480a72f8c002404d8aee0012025c5cf0009011e1a38004808b143c002403d8ae6001201dc579000900e62bd8004805b153400240278ac2001200dc343000900562eb8004800f284c00a897d001a0014070822303960aac3dd80d9000e022200ac4f1002600b400d8a0d002a00140e580270f760364003829b02d9005600284b702c2072c25789bb0072030400a402d80260b8c01380050f760a6c0dd80d101b207144dd86d10a9e011c0028219011a0e7430781e5098604140b985f305aa0dc4188849b046607a429c4027800a16240108615110200a474684c30c51005600284790b120f842a780210c2e2834440896307e60d3416d856f111d004e00280cb0b12008430a8881028a3a340098014803700141f083c70446093c1248139082a0a24179835c8033155c002401581ea1d3a008c357059602441b54005800a0b8c00840058032066c0008011004e00140898015003602dc14c81f5005a0b7c166874f043a0c44167401b92c6012c00880050226005402b88e113421b4401e8d330036004414786d104b211dc10284a9007611dc19885b30099005600880050226009c05b8015053207d401682df059a1d3c10e81ff05d2186c04a81eb024e08ca016c135025e01ac07e810103fe220200ac011000a044c01380b712c60a3c029802d002a011420482950a7101164b18053005a005401e804b002200640028113004e02dc03f803107d20112016c963007a0044002811304b2126402d8409005a1a4443084310fa2340a02dc011000a044c01380b7093200f40f6804b00fe01141f4868d0d22016c21e82df059a122a02dc019006101164dd805504b20cc409d81ed11c22684053836f097220143fe87690089014e01e88e11342004402586d10032170c699805306c6006e14782590d76106400d852f02a21b12029c011007a012c12c8019000a044c01380b70d7601ca026ca37109a024c13740278002012c013804d0022013e3688192809b032400884bb0dbe001408982590c0218247608057093201344dd802d0ece2162026c25911c2268402a82110259012e00880050226000450980378a4615f426a86f6805f072406982aa805b102434686910c72298c2184019802203840258037002200bc02b804d0002283424c80190812016c26184cf002a1a3401685fb0e9d01360178057006e11ec027802704b200040438a0d0932006420484c3099e)) (q (ReplayFast.packedGroup 5 0x1644d088e1000e12dc4dd800b0b5606a472681ad04be09b4334860d0c0a003c6c180128017002400089bb003a003402181bf000a007c509400780120014051801d002e00d400d800b00a2005429d86a900be001c00880ae802b006c00a8038803b0024089401988f6018200bc0e1001303140008003001202f2009c00306b21a5434b85831b520e92004c0010011004600183ab0109002600480770006002400889e9002601cc15b80251251004e001800902ae2834052809b056e006406e892880230024002c0a5012e0084014800480130ae450980030022002400b8023051601e40098663003a258c3ac881b056e29046818928803b0a2c14c8261003a085a011c01713d2004c0018009056e24a43ac8185103500660518bc306220c4c11e842f005602e44404013802e004400985c2802f0044044801b0032133c00b4019802211ec0198040802f024c3a740118002284c0048011052627a2008c2b7001224a400189a105c607642378161015a12dc1b1801712c60b6c147801105661f243e687cf14961e743c588450dd629cc0b381f7094e0ed42f4866706d9005e1308021052e17cc4404011978e0a3c6ca400b837a021a004c0010016284c00184f103b200644f486b901460024008801312c628341478023002e1284166841908d60264159803b103a1f22011cd330005006623d80bb019601b200bc28b016e016c033853906fe0de402640138096009a005c00b142613c400181d90012018c00889630dae0a3c00985d91102011c0488d9509f1004e001800912c60a3c0ec80c100261f1c40d401389621ae45fd401180c61ac4016802f0651002e00989e8800f115c35584571156020a001c001000e000c4f4800b006e0422005c00b12fa001c01189e88017000c0058a13000e27a403a8019002e0074018801109d20f3c1e4803c80630a2c0184011800e27a400e8010807b028c01d401d89d600743ac403182f605cc11082650541005e00c800300160a2c5098223000e27a40e882ad04c2005a00cc00300160adc1458223000e01d4018803d00320b7c3a780c300e2067c13381e68033000c0058065016e0a2c00c8007008a121429e81e9019e04c2022c0750006002c1118031016e004201ec00300160adc0224031816e0a2c0e882cd055a14e411080a1026204d4152838e8023002c001828b04460abc156853905020884202874e8017000c06b8077010224a400389e9142601d402989bb0016028c04c8011007612ec195803c8023035c00180b700a626ec0408929001600c42db8663000e27a423b805500ae258c50986d100ea028c04c807f007608f411d832b04fe) (q (ReplayFast.packedGroup 1 0x40028007000611e44dd40058012000400e800d008606fc0af8005142600644dd80f7007e258a001c0030012000400e800d008606fc0af80051426) (ReplayFast.packedGroup 0 0x2410d801d0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459928 : (runProg 6 (evenMask 217) (s2459928,get4 s2459928 0) p2459928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h22 h27 h31 h43 h60 h64 h90 h92 h94 h122 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459928 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z996 u28 28),Z4156,(R Z996 u28 28),(R Z996 u28 28)⟩,Z2049,Z2753⟩,⟨⟨(R u71 Z322 71),Z3840,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1223,Z2266,Z2891⟩,⟨⟨Z635,Z3973,Z635,Z635⟩,(R (R Z1627 u28 28) u31 31),Z2411,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z807 u76 76),Z4078,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1864,Z2613,Z3408⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1064,(R u57 (R u43 Z2080 43) 57),Z2792⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1280 121),Z2329,(R u57 Z2926 57)⟩,⟨⟨Z678,Z3992,Z678,Z678⟩,(R u37 (R u1 Z1678 1) 37),Z2463,Z3291⟩,⟨⟨(R u65 Z853 65),(R Z4097 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1892 101),Z2646,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),Z2145,Z2813⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,Z1447,Z2353,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z733 71),(R Z4011 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1750,(R u57 Z2490 57),Z3307⟩,⟨⟨Z903,Z4114,Z903,Z903⟩,(R u101 Z1932 101),Z2678,Z3546⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3792,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1187,(R (R u43 (R Z2195 u11 11) 43) u59 59),Z2858⟩,⟨⟨(R u12 Z557 12),(R Z3933 u60 60),(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R Z1525 u22 22) u26 26),Z2375,Z3168⟩,⟨⟨(R u12 Z771 12),Z4061,(R u12 Z771 12),(R u12 Z771 12)⟩,(R Z1817 u107 107),Z2560,Z3333⟩,⟨⟨Z947,Z4133,Z947,Z947⟩,(R u101 (R u71 Z1988 71) 101),Z2696,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,Z2054,Z2764⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1228,Z2276,Z2907⟩,⟨⟨(R Z646 u69 69),(R Z3977 u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2430 u107 107),Z3244⟩,⟨⟨(R u1 Z814 1),Z4083,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1868,(R Z2619 u59 59),Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1108,(R u121 Z2109 121),Z2796⟩,⟨⟨(R u71 Z368 71),Z3897,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2335,(R u121 Z2936 121)⟩,⟨⟨Z689,(R Z3996 u60 60),Z689,Z689⟩,(R u101 (R u65 Z1704 65) 101),Z2471,Z3295⟩,⟨⟨Z868,Z4101,Z868,Z868⟩,(R u101 Z1899 101),Z2651,Z3501⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,(R u7 Z1148 7),Z2154,Z2824⟩,⟨⟨(R u12 Z453 12),Z3919,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1472,Z2361,(R u92 Z3096 92)⟩,⟨⟨(R u71 Z745 71),(R Z4015 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1755,(R u121 Z2516 121),Z3314⟩,⟨⟨(R u90 Z907 90),Z4120,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u101 Z1936 101),Z2682,Z3574⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,Z1200,(R u43 Z2225 43),Z2863⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),Z3937,(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,Z1583,Z2380,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z777 12),Z4065,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1839,Z2565,Z3339⟩,⟨⟨(R Z968 u91 91),(R Z4137 u60 60),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2011,(R u37 Z2703 37),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1047 u5 5) u22 22),Z4164,(R (R Z1047 u5 5) u22 22),(R (R Z1047 u5 5) u22 22)⟩,Z2059,Z2780⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2291 37),Z2911⟩,⟨⟨Z653,Z3983,Z653,Z653⟩,(R u92 Z1639 92),Z2444,Z3255⟩,⟨⟨(R u1 Z823 1),Z4089,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1874 37),Z2629,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,Z2135,Z2800⟩,⟨⟨Z387,(R Z3901 u22 22),Z387,Z387⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2341,(R u121 Z2943 121)⟩,⟨⟨(R Z702 u94 94),(R Z4002 u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1726,Z2481,Z3299⟩,⟨⟨Z891,Z4105,Z891,Z891⟩,(R u37 Z1906 37),Z2659,Z3510⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3780,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z2834⟩,⟨⟨(R u90 Z476 90),Z3925,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R Z1496 u94 94) u125 125),Z2367,(R u57 Z3106 57)⟩,⟨⟨Z754,Z4052,Z754,Z754⟩,Z1760,(R u121 Z2529 121),Z3318⟩,⟨⟨Z913,Z4124,Z913,Z913⟩,(R u101 Z1940 101),Z2686,Z3579⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3827,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1209,(R u43 (R u12 Z2232 12) 43),(R Z2880 u64 64)⟩,⟨⟨Z602,Z3964,Z602,Z602⟩,Z1595,(R u43 Z2388 43),Z3198⟩,⟨⟨Z788,Z4069,Z788,Z788⟩,Z1845,Z2583,Z3375⟩,⟨⟨Z973,Z4148,Z973,Z973⟩,Z2027,(R u37 Z2719 37),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1054,(R u57 (R u43 Z2067 43) 57),Z2786⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2313 101),(R u57 Z2918 57)⟩,⟨⟨Z674,Z3987,Z674,Z674⟩,Z1659,(R Z2458 u64 64),(R Z3259 u125 125)⟩,⟨⟨(R u65 Z843 65),Z4093,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R Z1888 u5 5) 37),Z2642,Z3458⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R Z1126 u94 94),Z2140,Z2806⟩,⟨⟨(R u65 Z421 65),Z3909,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u90 Z1433 90) 92),Z2346,(R u57 Z2952 57)⟩,⟨⟨(R u7 Z707 7),(R Z4006 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1732,Z2485,Z3303⟩,⟨⟨Z897,Z4110,Z897,Z897⟩,(R u37 Z1910 37),Z2674,Z3519⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z2843⟩,⟨⟨(R u90 Z486 90),Z3929,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1504,Z2371,(R u57 Z3116 57)⟩,⟨⟨(R u12 Z765 12),Z4056,(R u12 Z765 12),(R u12 Z765 12)⟩,(R u43 Z1773 43),Z2542,Z3324⟩,⟨⟨(R u27 Z926 27),Z4128,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u37 (R u7 Z1962 7) 37),Z2690,Z3596⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3832,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1217,(R u12 Z2241 12),(R Z2885 u64 64)⟩,⟨⟨Z628,Z3968,Z628,Z628⟩,(R Z1604 u91 91),(R u43 Z2395 43),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,Z1855,(R Z2592 u122 122),Z3386⟩,⟨⟨(R Z991 u28 28),Z4152,(R Z991 u28 28),(R Z991 u28 28)⟩,Z2031,(R u101 Z2738 101),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 Z1001 92),Z4157,(R u92 Z1001 92),(R u92 Z1001 92)⟩,Z2051,Z2754⟩,⟨⟨(R u71 Z327 71),Z3841,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1224,(R (R Z2271 u76 76) u107 107),Z2892⟩,⟨⟨Z637,Z3974,Z637,Z637⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2412,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z809 u76 76),Z4079,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1865,(R Z2615 u59 59),Z3432⟩⟩,⟨⟨⟨Z61,Z3713,Z61,Z61⟩,(R Z1072 u69 69),(R u57 Z2083 57),Z2793⟩,⟨⟨(R u71 Z365 71),Z3884,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1316 90) 92),Z2330,(R u57 Z2927 57)⟩,⟨⟨Z679,Z3993,Z679,Z679⟩,(R u101 (R u65 Z1692 65) 101),Z2464,Z3292⟩,⟨⟨(R u65 Z856 65),(R Z4098 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1895 101),Z2647,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2148,Z2815⟩,⟨⟨(R u12 Z441 12),Z3915,(R u12 Z441 12),(R u12 Z441 12)⟩,(R Z1469 u31 31),Z2356,(R u92 Z3085 92)⟩,⟨⟨(R u71 Z736 71),(R Z4012 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1752,(R u57 Z2493 57),Z3308⟩,⟨⟨(R u90 Z904 90),Z4115,(R u90 Z904 90),(R u90 Z904 90)⟩,(R u101 Z1933 101),Z2679,Z3547⟩⟩,⟨⟨⟨Z247,Z3801,Z247,Z247⟩,Z1189,(R (R u43 (R Z2196 u11 11) 43) u59 59),Z2859⟩,⟨⟨(R u12 Z564 12),(R Z3934 u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1526 u22 22) u26 26),Z2376,Z3178⟩,⟨⟨Z774,(R Z4062 u60 60),Z774,Z774⟩,Z1818,Z2562,Z3335⟩,⟨⟨Z950,Z4134,Z950,Z950⟩,(R u101 (R u71 Z1997 71) 101),Z2697,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z4161,Z1023,Z1023⟩,Z2055,Z2765⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1233,(R u37 Z2278 37),Z2908⟩,⟨⟨(R Z647 u69 69),Z3978,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1632 u28 28) u64 64),(R Z2434 u107 107),Z3245⟩,⟨⟨(R u1 Z817 1),Z4084,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1869,(R Z2620 u59 59),Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1109,(R Z2112 u107 107),Z2797⟩,⟨⟨(R u71 Z369 71),Z3898,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2336,(R u121 Z2937 121)⟩,⟨⟨Z696,Z3997,Z696,Z696⟩,Z1712,Z2472,Z3296⟩,⟨⟨Z880,Z4102,Z880,Z880⟩,(R u101 Z1901 101),Z2653,Z3505⟩⟩,⟨⟨⟨Z153,Z3775,Z153,Z153⟩,(R u71 Z1158 71),Z2156,Z2829⟩,⟨⟨(R u12 Z455 12),Z3920,(R u12 Z455 12),(R u12 Z455 12)⟩,(R Z1473 u31 31),Z2362,(R u92 Z3097 92)⟩,⟨⟨(R u71 Z746 71),(R Z4016 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1756,(R u121 Z2519 121),Z3315⟩,⟨⟨(R u90 Z908 90),Z4121,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u101 Z1937 101),Z2683,Z3575⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,Z1201,(R u43 (R u12 Z2227 12) 43),Z2866⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z3938,(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,Z1588,Z2382,(R Z3182 u64 64)⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,Z1842,Z2566,Z3341⟩,⟨⟨(R Z969 u91 91),Z4138,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2022,(R u37 Z2710 37),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,(R Z4165 u60 60),Z1050,Z1050⟩,Z2060,Z2781⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),(R u57 Z2915 57)⟩,⟨⟨Z663,Z3984,Z663,Z663⟩,(R u92 Z1650 92),Z2450,Z3256⟩,⟨⟨(R u1 Z830 1),Z4090,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 Z1875 37),Z2633,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1123 u94 94),Z2136,Z2802⟩,⟨⟨(R u1 Z392 1),(R Z3902 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2342,(R u121 Z2944 121)⟩,⟨⟨(R Z703 u94 94),(R Z4003 u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1727,Z2482,Z3300⟩,⟨⟨(R u90 Z892 90),Z4107,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u37 Z1907 37),Z2660,Z3512⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3782,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u71 Z1167 71),(R Z2166 u122 122),Z2837⟩,⟨⟨(R u90 Z483 90),Z3926,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1497 u94 94) u125 125),Z2368,(R u57 Z3110 57)⟩,⟨⟨Z758,Z4053,Z758,Z758⟩,Z1761,(R u121 Z2532 121),Z3319⟩,⟨⟨Z917,Z4125,Z917,Z917⟩,(R u101 Z1941 101),Z2687,Z3589⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3828,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1210,Z2234,(R Z2881 u64 64)⟩,⟨⟨Z605,Z3965,Z605,Z605⟩,(R Z1600 u91 91),(R u43 Z2389 43),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z794,Z4070,Z794,Z794⟩,Z1846,(R Z2588 u122 122),Z3382⟩,⟨⟨Z974,Z4149,Z974,Z974⟩,Z2028,Z2722,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3707,Z35,Z35⟩,Z1056,(R u57 Z2070 57),Z2788⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2317 101),(R u57 Z2923 57)⟩,⟨⟨Z675,Z3988,Z675,Z675⟩,(R u37 (R u1 Z1666 1) 37),(R Z2459 u64 64),(R Z3260 u125 125)⟩,⟨⟨(R u65 Z847 65),Z4094,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1889 101),Z2643,Z3465⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1127 u94 94),Z2141,Z2807⟩,⟨⟨(R u65 Z422 65),Z3910,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 (R u90 Z1435 90) 92),Z2348,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z714 7),(R Z4007 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1734,Z2486,Z3304⟩,⟨⟨(R u90 Z899 90),(R Z4111 u60 60),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 Z1911 37),Z2675,Z3521⟩⟩,⟨⟨⟨Z180,Z3787,Z180,Z180⟩,(R u71 Z1174 71),(R (R u43 Z2191 43) u59 59),Z2850⟩,⟨⟨(R Z488 u76 76),Z3930,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1510,Z2372,(R u57 Z3117 57)⟩,⟨⟨Z768,Z4058,Z768,Z768⟩,Z1788,Z2547,Z3325⟩,⟨⟨(R u27 Z932 27),Z4129,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u37 (R u7 Z1971 7) 37),Z2691,Z3599⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1220,Z2260,Z2886⟩,⟨⟨Z629,Z3969,Z629,Z629⟩,(R Z1605 u91 91),Z2398,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z804,Z4075,Z804,Z804⟩,Z1856,(R Z2593 u122 122),Z3388⟩,⟨⟨(R Z992 u28 28),Z4153,(R Z992 u28 28),(R Z992 u28 28)⟩,Z2033,(R u101 Z2742 101),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 Z1013 92),Z4158,(R u92 Z1013 92),(R u92 Z1013 92)⟩,Z2052,Z2755⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1226,(R (R Z2273 u76 76) u107 107),Z2899⟩,⟨⟨Z641,Z3975,Z641,Z641⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2418,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z810 u76 76),Z4080,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1866,(R Z2616 u59 59),Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1075 u69 69),(R u121 Z2096 121),Z2794⟩,⟨⟨(R u71 Z366 71),Z3885,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u90 Z1317 90) 92),Z2332,(R u57 Z2928 57)⟩,⟨⟨Z685,Z3994,Z685,Z685⟩,(R u101 (R u65 Z1698 65) 101),Z2465,Z3293⟩,⟨⟨Z859,Z4099,Z859,Z859⟩,(R u101 Z1896 101),Z2648,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),Z2150,Z2817⟩,⟨⟨(R u12 Z444 12),Z3916,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1470 u31 31),Z2358,(R u92 Z3087 92)⟩,⟨⟨(R u71 Z739 71),(R Z4013 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1753,(R u57 Z2497 57),Z3309⟩,⟨⟨(R u90 Z905 90),Z4118,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u101 Z1934 101),Z2680,Z3550⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3820,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1191,Z2223,Z2860⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z3935,(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,Z1581,Z2377,(R Z3179 u64 64)⟩,⟨⟨(R u12 Z775 12),Z4063,(R u12 Z775 12),(R u12 Z775 12)⟩,Z1829,Z2563,Z3337⟩,⟨⟨Z956,Z4135,Z956,Z956⟩,(R u101 (R u71 Z1999 71) 101),Z2699,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1044 u5 5) u22 22),(R Z4162 u60 60),(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,Z2056,Z2767⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3873,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1235,(R u37 Z2285 37),Z2909⟩,⟨⟨(R Z651 u69 69),Z3979,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1637 92),Z2435,Z3246⟩,⟨⟨(R u1 Z819 1),Z4085,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1870,Z2621,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1112,Z2117,Z2798⟩,⟨⟨(R u71 Z370 71),Z3899,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u27 (R Z1362 u11 11) 27) u28 28) u31 31),Z2339,(R u121 Z2938 121)⟩,⟨⟨(R Z699 u94 94),Z3998,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1723,Z2474,Z3297⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4103,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u101 (R Z1904 u69 69) 101),Z2654,Z3508⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3776,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u71 Z1161 71),Z2158,Z2830⟩,⟨⟨(R u90 Z472 90),Z3921,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1487,Z2365,(R u92 Z3098 92)⟩,⟨⟨(R u71 Z748 71),Z4050,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1758,(R u121 Z2523 121),Z3316⟩,⟨⟨Z909,Z4122,Z909,Z909⟩,(R u101 Z1938 101),Z2684,Z3577⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,Z1202,(R u43 Z2228 43),Z2869⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z3960,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1589,(R u43 Z2383 43),Z3183⟩,⟨⟨Z782,Z4067,Z782,Z782⟩,Z1843,Z2567,Z3351⟩,⟨⟨Z970,Z4139,Z970,Z970⟩,Z2023,(R u37 Z2712 37),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z4166 u60 60),Z1051,Z1051⟩,Z2061,Z2783⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1253 57),(R u101 Z2307 101),(R u57 Z2916 57)⟩,⟨⟨Z664,Z3985,Z664,Z664⟩,(R u92 Z1651 92),(R Z2456 u64 64),Z3257⟩,⟨⟨Z833,Z4091,Z833,Z833⟩,(R u37 Z1879 37),Z2638,Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1124 u94 94),Z2138,Z2803⟩,⟨⟨(R Z410 u11 11),Z3907,(R Z410 u11 11),(R Z410 u11 11)⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2344,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z704 u94 94),(R Z4004 u22 22),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1728,Z2483,Z3301⟩,⟨⟨Z894,Z4108,Z894,Z894⟩,(R u37 Z1908 37),Z2663,Z3514⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3783,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z2839⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R (R Z1498 u94 94) u125 125),Z2369,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z759 12),Z4054,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1763,Z2537,Z3321⟩,⟨⟨(R u27 Z919 27),(R Z4126 u60 60),(R u27 Z919 27),(R u27 Z919 27)⟩,Z1957,Z2688,Z3591⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1212,(R u12 Z2236 12),(R Z2883 u64 64)⟩,⟨⟨Z609,Z3966,Z609,Z609⟩,(R Z1601 u91 91),Z2392,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z798,Z4072,Z798,Z798⟩,Z1848,(R Z2589 u122 122),Z3384⟩,⟨⟨Z976,(R Z4150 u60 60),Z976,Z976⟩,Z2029,(R u101 Z2729 101),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,(R u57 Z2074 57),Z2790⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2320 101),(R u57 Z2924 57)⟩,⟨⟨Z676,Z3989,Z676,Z676⟩,(R u37 (R u1 Z1672 1) 37),(R Z2460 u64 64),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z849 65),Z4095,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1890 101),Z2644,Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),Z2142,Z2808⟩,⟨⟨(R u65 Z431 65),Z3912,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 Z1438 92),Z2349,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z720 7),(R Z4008 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1735,Z2487,Z3305⟩,⟨⟨(R u90 Z901 90),Z4112,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u37 Z1913 37),Z2676,Z3524⟩⟩,⟨⟨⟨Z186,Z3789,Z186,Z186⟩,(R u71 Z1175 71),(R (R u43 (R Z2193 u11 11) 43) u59 59),Z2855⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z3931,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1516,Z2373,(R u57 Z3118 57)⟩,⟨⟨(R u12 Z769 12),Z4059,(R u12 Z769 12),(R u12 Z769 12)⟩,(R Z1813 u107 107),Z2551,Z3327⟩,⟨⟨(R u27 Z935 27),Z4130,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u37 (R u7 Z1973 7) 37),Z2692,Z3602⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1221,Z2261,Z2887⟩,⟨⟨Z631,Z3970,Z631,Z631⟩,Z1606,(R u43 Z2401 43),Z3211⟩,⟨⟨(R Z805 u76 76),(R Z4076 u60 60),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1858,Z2594,Z3390⟩,⟨⟨(R Z994 u28 28),Z4154,(R Z994 u28 28),(R Z994 u28 28)⟩,Z2034,(R u101 Z2745 101),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1014 92),(R Z4159 u60 60),(R u92 Z1014 92),(R u92 Z1014 92)⟩,Z2053,Z2758⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,(R (R Z2274 u76 76) u107 107),Z2906⟩,⟨⟨Z644,Z3976,Z644,Z644⟩,(R (R Z1630 u31 31) u64 64),Z2424,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z811,Z4082,Z811,Z811⟩,Z1867,(R Z2618 u59 59),Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,(R u121 Z2100 121),Z2795⟩,⟨⟨(R u71 Z367 71),Z3886,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1322 90),Z2333,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z687,Z3995,Z687,Z687⟩,(R u101 (R u65 Z1703 65) 101),Z2470,Z3294⟩,⟨⟨Z864,Z4100,Z864,Z864⟩,(R u101 Z1898 101),Z2650,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),Z2152,Z2821⟩,⟨⟨(R u12 Z451 12),Z3918,(R u12 Z451 12),(R u12 Z451 12)⟩,(R Z1471 u31 31),Z2359,(R u92 Z3088 92)⟩,⟨⟨(R u71 Z740 71),(R (R Z4014 u22 22) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1754,(R u57 Z2503 57),Z3310⟩,⟨⟨Z906,Z4119,Z906,Z906⟩,(R u101 Z1935 101),Z2681,Z3572⟩⟩,⟨⟨⟨Z285,Z3821,Z285,Z285⟩,Z1199,(R u43 Z2224 43),Z2862⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z3936,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,Z1582,Z2379,(R Z3180 u64 64)⟩,⟨⟨(R u12 Z776 12),Z4064,(R u12 Z776 12),(R u12 Z776 12)⟩,Z1831,Z2564,Z3338⟩,⟨⟨(R Z964 u91 91),Z4136,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u101 (R u71 Z2000 71) 101),Z2700,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1046 u5 5) u22 22),Z4163,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2057,Z2770⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),Z2910⟩,⟨⟨Z652,(R Z3980 u22 22),Z652,Z652⟩,(R u92 Z1638 92),Z2437,Z3247⟩,⟨⟨(R u1 Z821 1),Z4086,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1873 37),Z2624,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1115,Z2126,Z2799⟩,⟨⟨Z386,Z3900,Z386,Z386⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2340,(R u121 Z2942 121)⟩,⟨⟨(R Z701 u94 94),(R Z4001 u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1724,Z2480,Z3298⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4104,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z1905,Z2657,Z3509⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3778,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u71 Z1163 71),Z2161,Z2833⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,(R (R Z1495 u94 94) u125 125),Z2366,(R Z3099 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4051,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1759,(R u121 Z2525 121),Z3317⟩,⟨⟨(R u90 Z910 90),Z4123,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u101 Z1939 101),Z2685,Z3578⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3826,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1205 u22 22),(R u43 (R u12 Z2230 12) 43),Z2875⟩,⟨⟨Z599,(R Z3961 u22 22),Z599,Z599⟩,Z1594,Z2385,(R Z3184 u64 64)⟩,⟨⟨Z787,Z4068,Z787,Z787⟩,Z1844,Z2568,Z3359⟩,⟨⟨Z971,Z4147,Z971,Z971⟩,Z2025,(R u37 Z2716 37),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z4167,Z1053,Z1053⟩,Z2064,Z2784⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1254 57),(R u101 Z2311 101),(R u57 Z2917 57)⟩,⟨⟨Z665,Z3986,Z665,Z665⟩,(R Z1656 u94 94),Z2457,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z840 65),Z4092,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1880 37),Z2641,Z3452⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,Z1125,Z2139,Z2804⟩,⟨⟨(R u65 Z418 65),Z3908,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u90 Z1431 90) 92),Z2345,(R u57 Z2951 57)⟩,⟨⟨Z705,(R Z4005 u22 22),Z705,Z705⟩,Z1729,Z2484,Z3302⟩,⟨⟨(R u90 Z895 90),Z4109,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u37 Z1909 37),Z2666,Z3515⟩⟩,⟨⟨⟨Z164,Z3784,Z164,Z164⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z2841⟩,⟨⟨(R u90 Z485 90),Z3928,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1503,Z2370,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z764 12),Z4055,(R u12 Z764 12),(R u12 Z764 12)⟩,Z1765,Z2541,Z3322⟩,⟨⟨(R u27 Z922 27),(R Z4127 u60 60),(R u27 Z922 27),(R u27 Z922 27)⟩,Z1958,Z2689,Z3594⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1215,(R u12 Z2238 12),(R Z2884 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3967,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1602 u91 91),(R u43 Z2394 43),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,Z1849,(R Z2591 u122 122),Z3385⟩,⟨⟨Z989,Z4151,Z989,Z989⟩,Z2030,(R u101 Z2736 101),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R u57 (R u43 Z2076 43) 57),Z2791⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1279 121),(R Z2325 u125 125),(R u57 Z2925 57)⟩,⟨⟨Z677,Z3990,Z677,Z677⟩,(R u37 (R u1 Z1677 1) 37),(R Z2461 u64 64),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z851 65),Z4096,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1891 101),Z2645,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),Z2143,Z2811⟩,⟨⟨Z436,Z3913,Z436,Z436⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2351,(R u121 Z3027 121)⟩,⟨⟨(R (R Z728 u11 11) u31 31),(R Z4010 u22 22),(R (R Z728 u11 11) u31 31),(R (R Z728 u11 11) u31 31)⟩,Z1749,Z2488,Z3306⟩,⟨⟨Z902,Z4113,Z902,Z902⟩,(R u37 Z1915 37),Z2677,Z3545⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3791,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1182,(R (R u43 (R Z2194 u11 11) 43) u59 59),Z2856⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z3932,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R (R Z1521 u22 22) u26 26),Z2374,Z3158⟩,⟨⟨(R u12 Z770 12),Z4060,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1814,Z2553,Z3328⟩,⟨⟨Z940,Z4131,Z940,Z940⟩,(R u37 (R u7 Z1974 7) 37),Z2693,Z3604⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,Z2263,Z2888⟩,⟨⟨Z632,Z3971,Z632,Z632⟩,Z1620,Z2406,Z3225⟩,⟨⟨(R Z806 u76 76),Z4077,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1861,Z2604,Z3403⟩,⟨⟨(R Z995 u28 28),(R Z4155 u60 60),(R Z995 u28 28),(R Z995 u28 28)⟩,Z2048,(R Z2748 u125 125),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459928 ok2459928)
