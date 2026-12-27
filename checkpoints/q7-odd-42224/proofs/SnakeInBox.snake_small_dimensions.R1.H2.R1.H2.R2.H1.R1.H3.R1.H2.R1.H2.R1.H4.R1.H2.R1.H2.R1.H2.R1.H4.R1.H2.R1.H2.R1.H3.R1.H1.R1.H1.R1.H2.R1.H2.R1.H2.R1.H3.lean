import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2290151 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047249022) (lf 286725) (lf 286725)) (lf 486415151055323172) (lf 123709085524113) (lf 1007667)) (node (lf 13825851536) (lf 132503030833321) (lf 123709890928797) (lf 3227907)) (node (lf 88521223397525) (lf 12953575599) (lf 4353927053985891008550) (lf 3342687)) (node (lf 3020234789) (lf 128107668906183) (lf 110016824881924623630434348) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 16107823216) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 8523833403)) (node (lf 11879587985) (lf 409636) (lf 69825498701855) (lf 3293455)) (node (lf 6375596059) (lf 141300197744801) (lf 57731273269289) (lf 11543085063)) (node (lf 56628003282983) (lf 1794255) (lf 62129856897071) (lf 11543371820))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 12819226795) (lf 4501428942933745877018) (lf 69827243663455)) (node (lf 46731190542357) (lf 549471593488007194) (lf 53332488618016) (lf 3244337)) (node (lf 53330676293649) (lf 1614019) (lf 131957033582760) (lf 11543085080)) (node (lf 468396903785332744) (lf 15906513101) (lf 8855513644349823500462) (lf 126456320278586))) (node (node (lf 9887797121270329483268) (lf 62125695672337) (lf 53332555702301) (lf 141304359002305)) (node (lf 1269787) (lf 139101174472861) (lf 7181492323) (lf 3178833)) (node (lf 6644080675) (lf 12027628456416746422278) (lf 7584194667) (lf 102265050841116)) (node (lf 96218878664867) (lf 1958095) (lf 132507192107185) (lf 13423370312)))) (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577771) (lf 6107603027) (lf 549504032302579762)) (node (lf 2214731785) (lf 106114751733905) (lf 139103053717709) (lf 3326211)) (node (lf 86322065875085) (lf 17114325179) (lf 127558852591782) (lf 3309933)) (node (lf 3020201989) (lf 8560262142083443769480) (lf 139104396091597) (lf 13892911144))) (node (node (node (lf 11074117765) (lf 17047347326) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 15101272277) (lf 68727732019293)) (node (lf 1812111379) (lf 294932) (lf 140202833862875) (lf 3195163)) (node (lf 35736342749213) (lf 141300197695649) (lf 860233) (lf 1597447)) (node (lf 127004935774371) (lf 1925339) (lf 110620845065368920025317422) (lf 126455380754476))) (node (node (lf 79790579942186610048679940) (lf 8781505959783715651750) (lf 122060556427418) (lf 572024230805094462)) (node (lf 1946329093) (lf 104466222637226) (lf 123709890896033) (lf 3350935)) (node (lf 106113677893777) (lf 5704851525) (lf 7449976939) (lf 1597464)) (node (lf 128105521160357) (lf 15906611405) (lf 1974385) (lf 12885450816))) (node (node (lf 112711552868493) (lf 62126769446929) (lf 68725718491165) (lf 141304224686305)) (node (lf 120409073885339) (lf 35738356244527) (lf 7315726373) (lf 3195219)) (node (lf 3615787041520735256611) (lf 1646665) (lf 7315742765) (lf 109961632350236)) (node (lf 129205167038635) (lf 62128917192777) (lf 141303419314353) (lf 1695939)))) (node (node (node (node (lf 13020446852) (lf 139651399532616) (lf 13020446852) (lf 13020446852)) (lf 130303739125901) (lf 51132995624981) (lf 974951)) (node (lf 5436088337) (lf 8855234388183685070992) (lf 9298167940976811344076) (lf 3227913)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 7584161895) (lf 3309935)) (node (lf 95119098552483) (lf 745551) (lf 1135039063399416012) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 123159866671304) (lf 68727664902236)) (node (lf 1220629) (lf 12752191654) (lf 1843297) (lf 3244321)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 7584161833) (lf 14227767303)) (node (lf 15503515811) (lf 6241787981) (lf 140203907735787) (lf 105565599039546))) (node (node (lf 110510650499205) (lf 35737416622121) (lf 53332555816989) (lf 141304358887647)) (node (lf 117108525670533) (lf 106115557187757) (lf 8302034753247350751392) (lf 3227975)) (node (lf 105563922071696) (lf 97926090784102505085681668) (lf 8255299691) (lf 14227767320)) (node (lf 8560118009301034123428) (lf 1695823) (lf 62129722499121) (lf 13893107776))) (node (node (lf 385041) (lf 97318524526761) (lf 123709890978005) (lf 1157564759124345056)) (node (lf 1286173) (lf 69823350956063) (lf 57181181870116) (lf 3178845)) (node (lf 93469629776035) (lf 57729796874309) (lf 7584194605) (lf 123155772080156)) (node (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 9445818464107209818288) (lf 15033983072)))) (node (node (node (node (lf 2483200005) (lf 15034081376) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486564) (lf 50583239802900) (lf 8389615707)) (node (lf 11879456909) (lf 417811) (lf 9298167940976408625308) (lf 3162383)) (node (lf 2214846491) (lf 35738289045536) (lf 7584161895) (lf 3219847)) (node (lf 94569074278532) (lf 1695949) (lf 1957999) (lf 105564659515436))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 11879702695) (lf 8255152219) (lf 16980484285)) (node (lf 46731190509587) (lf 279255615845777434) (lf 53332555735073) (lf 3326247)) (node (lf 53330676293661) (lf 565315) (lf 132506789404841) (lf 16912449543)) (node (lf 26940786663433) (lf 7315497029) (lf 140203907735727) (lf 12482895930))) (node (node (lf 109962438246537) (lf 26941055115281) (lf 53332555767885) (lf 1153061708313116862)) (node (lf 2147688468) (lf 139100906021037) (lf 9445746396616225063072) (lf 3244363)) (node (lf 1335331) (lf 954875284611965122) (lf 15906726059) (lf 16912449560)) (node (lf 1400875) (lf 909391) (lf 508967238280806448) (lf 131954281152576))) (node (node (lf 647199) (lf 132503030849705) (lf 121510733455517) (lf 1157563658807279808)) (node (lf 3394345040695296950284) (lf 11732696719070832476190) (lf 4353927054535982596166) (lf 3211615)) (node (lf 3020202019) (lf 468414498119122952) (lf 8389501005) (lf 139648446742556)) (node (lf 59926403964965) (lf 114912724066449) (lf 974931) (lf 16107724912))))) (node (node (node (node (node (lf 548869) (lf 13422420040) (lf 548869) (lf 548869)) (lf 486415151055273996) (lf 132505178546321) (lf 811091)) (node (lf 1187857) (lf 106114751766673) (lf 139103322218701) (lf 3252619)) (node (lf 88521223397517) (lf 17114341567) (lf 131407277777095) (lf 3178861)) (node (lf 2751766533) (lf 8560262142083443769540) (lf 139104396091627) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 16912449615) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 1827033) (lf 8255266875)) (node (lf 14027071633) (lf 409620) (lf 12913153249393756454942) (lf 3326223)) (node (lf 6375858207) (lf 106115557171361) (lf 925801) (lf 12482723847)) (node (lf 10846892702916925472774) (lf 1925327) (lf 69826572574767) (lf 13892943916))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 14967087323) (lf 69827243663423)) (node (lf 1677893637) (lf 4501284809600976371738) (lf 123710025212113) (lf 3309873)) (node (lf 87045020344130017658339344) (lf 1630403) (lf 128108541313192) (lf 12482723864)) (node (lf 468400752277372936) (lf 14832738501) (lf 9372026984762365821102) (lf 131953878499386))) (node (node (lf 86321394720901) (lf 35737416572945) (lf 68725987057693) (lf 141304358904033)) (node (lf 10404224882845128286226) (lf 139100905906333) (lf 6913024035) (lf 3244369)) (node (lf 2886000675) (lf 12027736546106338197510) (lf 68727060930667) (lf 105563585773596)) (node (lf 102816082665643) (lf 1712209) (lf 132507192074417) (lf 647235)))) (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 103915460059301) (lf 5704933395) (lf 2072789)) (node (lf 3288473609) (lf 132504104607913) (lf 121510330736797) (lf 3350935)) (node (lf 121506572230797) (lf 140200551866543) (lf 1071984270166769830) (lf 3211631)) (node (lf 368677) (lf 8560262142083443753096) (lf 139104396091565) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 14564368585) (lf 68727664902236)) (node (lf 3422724115) (lf 1564857) (lf 17114603743) (lf 3244315)) (node (lf 35736342749209) (lf 7121298999747529801888) (lf 860201) (lf 13422362631)) (node (lf 11745435815) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 131952938975276))) (node (node (lf 79791760533807327459983364) (lf 1450033) (lf 1810525) (lf 572024230804963390)) (node (lf 5704491029) (lf 104466222637210) (lf 123709622460577) (lf 3178821)) (node (lf 123705863938193) (lf 4899512325) (lf 7315742819) (lf 13422362648)) (node (lf 128105521225897) (lf 14832738445) (lf 62129856946257) (lf 13087801408))) (node (node (lf 95118293049477) (lf 91880723694654925561987088) (lf 105180088500219139439820828) (lf 141304224686273)) (node (lf 12483526811) (lf 35738356244511) (lf 7315431461) (lf 3227987)) (node (lf 11208532131) (lf 44535120453701) (lf 68726792478765) (lf 10469629980)) (node (lf 102816082649251) (lf 53331750363153) (lf 9445818464107210014928) (lf 14227767363)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 130304007577765) (lf 46734814781461) (lf 8523800679)) (node (lf 5436219409) (lf 8855301943827497287824) (lf 8265136760400524181660) (lf 3326217)) (node (lf 8117414157133615939724) (lf 4362584112) (lf 860263) (lf 3342703)) (node (lf 95119098552453) (lf 745539) (lf 1135039063399415980) (lf 138549740404776))) (node (node (node (lf 7231862348606289805445) (lf 139652204838996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 1794139) (lf 8389492828)) (node (lf 1677893651) (lf 12953526441) (lf 53332690051153) (lf 3211559)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 62129453998121) (lf 15033171975)) (node (lf 15503581351) (lf 7315529805) (lf 132507192090799) (lf 12482797626))) (node (node (lf 110512261111941) (lf 62125695688745) (lf 68725718605909) (lf 140754603065566)) (node (lf 14228357269) (lf 106115557187741) (lf 9445746397716005191840) (lf 3342663)) (node (lf 123156108116112) (lf 117111747322053) (lf 7449960491) (lf 15033171992)) (node (lf 8560081976655523119240) (lf 663631) (lf 508967238281003088) (lf 116561118134336))) (node (node (lf 647185) (lf 106114751783085) (lf 139103322218715) (lf 1157564759124345024)) (node (lf 18143888236565) (lf 69823216705583) (lf 59380607778852) (lf 3195229)) (node (lf 1351717) (lf 44535120437257) (lf 68727060930637) (lf 126454307012636)) (node (lf 1053944578930204834) (lf 101553901350691461298487312) (lf 9445818464106941382832) (lf 15435874371)))) (node (node (node (node (lf 4630683653) (lf 15435874383) (lf 4630683653) (lf 4630683653)) (lf 8707655931444491223180) (lf 46734747664404) (lf 8389615675)) (node (lf 14026940557) (lf 3959840803) (lf 1826911) (lf 3211535)) (node (lf 4228128799) (lf 4362469408) (lf 62129454243881) (lf 196615)) (node (lf 94569275629700) (lf 1679555) (lf 62129856929895) (lf 11543273516))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 6241869851) (lf 16980353213)) (node (lf 5704425491) (lf 549473243359494186) (lf 53332622934096) (lf 3195179)) (node (lf 35736342700049) (lf 581699) (lf 128108608430249) (lf 17046683655)) (node (lf 216195324652584968) (lf 7315628109) (lf 140203773485287) (lf 13893058618))) (node (node (lf 1155085) (lf 62125695672361) (lf 68725987057749) (lf 140203706269886)) (node (lf 1677885448) (lf 139100906021021) (lf 843875) (lf 3260747)) (node (lf 2617548835) (lf 918844288368394372) (lf 16040943787) (lf 17046683672)) (node (lf 58827831877675) (lf 1712335) (lf 508967238012370992) (lf 138551351017536))) (node (node (lf 9961593105864873607174) (lf 132504104607919) (lf 139103053766813) (lf 3162371)) (node (lf 414348759850500116) (lf 12953575611) (lf 4353927054535982596134) (lf 3244383)) (node (lf 3020202019) (lf 468418346611163144) (lf 8389500973) (lf 94569274638376)) (node (lf 26941055082509) (lf 132506252353741) (lf 974899) (lf 16912449603))))) (node (node (node (node (node (lf 286739) (lf 13893173320) (lf 286739) (lf 286739)) (lf 97318390292645) (lf 132506252353681) (lf 811059)) (node (lf 2214731789) (lf 132504104607917) (lf 123709890863261) (lf 3285391)) (node (lf 103914654638235) (lf 140200686117039) (lf 130857454854342) (lf 3195245)) (node (lf 335909) (lf 7969930299079227113608) (lf 132507057873069) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 16913129596) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 1827015) (lf 8255135803)) (node (lf 14027202705) (lf 3355738132) (lf 12913288357382577569822) (lf 3178773)) (node (lf 1318945) (lf 106115557105825) (lf 7584161865) (lf 12885426183)) (node (lf 10847144907794593103878) (lf 1794243) (lf 69826438324327) (lf 116559775957036))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 14832853147) (lf 69826438225983)) (node (lf 46730922074117) (lf 105015911211163) (lf 123710025113761) (lf 3326257)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 131957033337000) (lf 12885426200)) (node (lf 468400752277356552) (lf 15906480325) (lf 9372026984762097385646) (lf 138550948364346))) (node (node (lf 95117487743109) (lf 62126769446953) (lf 68725718556749) (lf 141304358904001)) (node (lf 10404368998033204142098) (lf 1135011022429847708) (lf 7315677221) (lf 3342673)) (node (lf 3422871587) (lf 15503794375) (lf 62129722712109) (lf 10469531676)) (node (lf 129204361732267) (lf 62128917192781) (lf 132507057856721) (lf 1695811)))) (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 95119232770189) (lf 12470404363979179180050) (lf 2064596)) (node (lf 5435957257) (lf 132503030800529) (lf 139103053717661) (lf 3178761)) (node (lf 121506840682637) (lf 17114325167) (lf 130857387475110) (lf 3244399)) (node (lf 3020201989) (lf 647245) (lf 132507057627309) (lf 123156577386536))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 15101272265) (lf 8389607532)) (node (lf 5570207763) (lf 1515687) (lf 17114587355) (lf 3277083)) (node (lf 53328528793625) (lf 9445602264933595545776) (lf 7047028777) (lf 647175)) (node (lf 127005338443943) (lf 1679437) (lf 110621361574202983892762670) (lf 138550008840236))) (node (node (lf 79791760605864921497911300) (lf 26941189365801) (lf 53332555817045) (lf 572024230268092478)) (node (lf 5704425477) (lf 855787295844155546) (lf 141302345441441) (lf 3227973)) (node (lf 123708011454621) (lf 5704884293) (lf 7315742763) (lf 647192)) (node (lf 128105521160329) (lf 15906480269) (lf 62129856946225) (lf 109964048269376))) (node (node (lf 112711552966797) (lf 91882494582086001678942224) (lf 105181121531399715726917660) (lf 141304224555201)) (node (lf 14631010459) (lf 69823350956091) (lf 59380608024644) (lf 3277139)) (node (lf 11476967587) (lf 40136939708425) (lf 8389533805) (lf 13892812828)) (node (lf 129205167055019) (lf 62128917192721) (lf 9445818464107210014896) (lf 14228676692)))) (node (node (node (node (lf 2483101701) (lf 14228774996) (lf 2483101701) (lf 2483101701)) (lf 130304812884133) (lf 51132995510293) (lf 8523849851)) (node (lf 2951695242168969035784) (lf 483379) (lf 9298167940976811344028) (lf 3178765)) (node (lf 8117414155484147122316) (lf 4362584096) (lf 7047274569) (lf 3252619)) (node (lf 94569275629730) (lf 876635) (lf 1135037413930401964) (lf 139649252048936))) (node (node (node (lf 73735) (lf 126458870415456) (lf 73735) (lf 73735)) (lf 7449600047) (lf 6376104027) (lf 17249050861)) (node (lf 46730922074131) (lf 12886417576) (lf 53332690051105) (lf 3227943)) (node (lf 35736342732817) (lf 9445602263833815416992) (lf 7047028777) (lf 15435874311)) (node (lf 1384489) (lf 5436448781) (lf 140203907735783) (lf 13087752250))) (node (node (lf 110512261177481) (lf 62126769446959) (lf 51133398294557) (lf 140754603065534)) (node (lf 14228299908) (lf 139101174472891) (lf 9445746397716005126304) (lf 3162443)) (node (lf 123158188531868) (lf 117111478853765) (lf 4501501009324950700074) (lf 15435874328)) (node (lf 8560118009301034123400) (lf 647239) (lf 508967238281003056) (lf 123158187999296))) (node (node (lf 253959) (lf 132503030849709) (lf 123709890977949) (lf 1157564759124213952)) (node (lf 51129505521685) (lf 69823216705567) (lf 1892455) (lf 3244381)) (node (lf 2751766563) (lf 468418346611163204) (lf 68727060930605) (lf 131951865233436)) (node (lf 1053944579064422562) (lf 123709085556937) (lf 9445818463007429755056) (lf 15436636262)))) (node (node (node (node (lf 4630814725) (lf 15436734566) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 414377900465750036) (lf 8523833451)) (node (lf 10805715081) (lf 3959840787) (lf 69825498701915) (lf 3244303)) (node (lf 6375612447) (lf 106115691421873) (lf 7047274569) (lf 10469212167)) (node (lf 1368103) (lf 1794253) (lf 69826572574827) (lf 13087637548))) (node (node (node (lf 22541129293829) (lf 131956831289446) (lf 22541129293829) (lf 22541129293829)) (lf 16040468655) (lf 6376087635) (lf 1153060608667254972)) (node (lf 15944596496389) (lf 549473243359494170) (lf 53332622934048) (lf 3309867)) (node (lf 53328528744465) (lf 680003) (lf 132506789159081) (lf 10469212184)) (node (lf 468400752277372964) (lf 7315496973) (lf 140203773485231) (lf 116560715481146))) (node (node (lf 24740957921293) (lf 35737416605713) (lf 53332555767837) (lf 141304359002353)) (node (lf 2147688456) (lf 106115557073053) (lf 876643) (lf 3293515)) (node (lf 2885984291) (lf 954875284410613892) (lf 130857723322538) (lf 92369446043676)) (node (lf 10994736874783114616866) (lf 1695943) (lf 508966138500743216) (lf 139650862661696))) (node (node (lf 1433745) (lf 106114751766697) (lf 123709890928845) (lf 3187075)) (node (lf 414348759850500108) (lf 106115691405487) (lf 4353900032388126785574) (lf 3277151)) (node (lf 303139) (lf 468418346611146760) (lf 7315497005) (lf 102265856147496)) (node (lf 59926672416805) (lf 132505178579089) (lf 1007715) (lf 16913031292))))) (node (node (node (node (node (lf 548883) (lf 116561655005256) (lf 548883) (lf 548883)) (lf 97318390292621) (lf 8265082710607389065360) (lf 679987)) (node (lf 5435957261) (lf 132503030833297) (lf 139103322218653) (lf 3293443)) (node (lf 121506840682651) (lf 12819325103) (lf 130857454854310) (lf 3244397)) (node (lf 2751766533) (lf 8560226109437932765320) (lf 139104127639725) (lf 11274936360))) (node (node (node (lf 10000375941) (lf 17046683727) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 14899937478) (lf 2072701)) (node (lf 7674638256168252833928) (lf 3355738132) (lf 15101321435) (lf 3326229)) (node (lf 18144022470681) (lf 141300197695665) (lf 7584161833) (lf 548871)) (node (lf 11342766243) (lf 1925315) (lf 69826438291503) (lf 123156845821996))) (node (node (node (lf 40134926082057) (lf 139654889193596) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 14967070875) (lf 572024230805094494)) (node (lf 5704458261) (lf 855787295844155546) (lf 141302345490593) (lf 3277119)) (node (lf 87046201075363972919820304) (lf 5167980613) (lf 1925227) (lf 548888)) (node (lf 128104447402121) (lf 13758931085) (lf 9372022478413690945710) (lf 139650460008506))) (node (node (lf 95118293082253) (lf 62125695639569) (lf 68725718556701) (lf 141304358772929)) (node (lf 10404369013426501148690) (lf 1564735) (lf 6644342821) (lf 3162451)) (node (lf 3422904355) (lf 1035941177416278210) (lf 8389501035) (lf 13087506460)) (node (lf 102815948431523) (lf 53331750395921) (lf 132507057660081) (lf 1597519)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 1744981) (lf 1040503)) (node (lf 3288604689) (lf 132504104607889) (lf 139103053652125) (lf 3211529)) (node (lf 6936696433977169445004) (lf 1581121) (lf 1908841) (lf 3285391)) (node (lf 303109) (lf 630851) (lf 139104127393965) (lf 126455112319016))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 123709622493385) (lf 8389607516)) (node (lf 369322658980069395) (lf 1564839) (lf 1144037465621479630) (lf 3178785)) (node (lf 53330676293663) (lf 9445602264933595545760) (lf 7584161865) (lf 1695751)) (node (lf 15503532199) (lf 5436448837) (lf 132507192090855) (lf 139649520484396))) (node (node (lf 92918464454789) (lf 35737416622125) (lf 68725987057755) (lf 572022031244836926)) (node (lf 83418980732527781374738436) (lf 103366643761306) (lf 9445746397716005191888) (lf 3211591)) (node (lf 123708011454609) (lf 5704818693) (lf 7449960547) (lf 1695768)) (node (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 62129856716849) (lf 12885549120))) (node (node (lf 918828892453732493) (lf 91882494649641645491191824) (lf 105181121517887267174711324) (lf 141303419248833)) (node (lf 14631256219) (lf 69823350956079) (lf 59380608024612) (lf 3293523)) (node (lf 11476983971) (lf 57729259986953) (lf 7584194637) (lf 116558702215196)) (node (lf 837765199746654370) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 15033172047) (lf 4630585349) (lf 4630585349)) (lf 6936768500368374268044) (lf 50583239802948) (lf 8389615723)) (node (lf 10805715085) (lf 417827) (lf 9298154428528259072156) (lf 3244301)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 7047274537) (lf 3187075)) (node (lf 92370051022980) (lf 12175328519692063703106) (lf 1135039063399170220) (lf 102266124582956))) (node (node (node (lf 319495) (lf 131956428636256) (lf 319495) (lf 319495)) (lf 11879702699) (lf 6241869907) (lf 16980484317)) (node (lf 1946329107) (lf 1531963) (lf 53332689952801) (lf 3309863)) (node (lf 53328528777233) (lf 1597507) (lf 132506789404873) (lf 16107044871)) (node (lf 26940786663461) (lf 6241755205) (lf 132507192058031) (lf 109963645616186))) (node (node (lf 109960827576452) (lf 35737416605737) (lf 68725718605853) (lf 140754602934462)) (node (lf 18143619751945) (lf 103916399599773) (lf 9445746397715736690848) (lf 3195211)) (node (lf 123158188531856) (lf 117111747289221) (lf 16040960235) (lf 16107044888)) (node (lf 8560118009301034107016) (lf 778319) (lf 4169459615997977296944) (lf 126456722931776))) (node (node (lf 385055) (lf 106114751783081) (lf 139103053766869) (lf 1157564758318907584)) (node (lf 144131132739452940) (lf 11732417495893935505438) (lf 61029808136231) (lf 3277149)) (node (lf 2751766563) (lf 3837283095438648967176) (lf 62129722466349) (lf 138548935098396)) (node (lf 1417261) (lf 132505178579145) (lf 1007735) (lf 16107044931)))) (node (node (node (node (lf 9463472261) (lf 16107044943) (lf 9463472261) (lf 9463472261)) (lf 8707709974640019669132) (lf 50583239688212) (lf 8523833435)) (node (lf 14026940553) (lf 3422855189) (lf 53332690034719) (lf 3260687)) (node (lf 4228112411) (lf 141300197744829) (lf 7047274537) (lf 11274616839)) (node (lf 56627600613411) (lf 1925325) (lf 69826572574823) (lf 109962706092076))) (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 11745452199) (lf 8255168603) (lf 2089087)) (node (lf 1946361877) (lf 549473243359428634) (lf 53332622835744) (lf 3178801)) (node (lf 53330676293657) (lf 811075) (lf 131957033582792) (lf 11274616856)) (node (lf 3837138962656239321096) (lf 14832771277) (lf 140203773452463) (lf 123157785346106))) (node (node (lf 9887797112474236461060) (lf 62126769446957) (lf 68725987057741) (lf 141304359002337)) (node (lf 17593863929864) (lf 139101174472877) (lf 811043) (lf 3342667)) (node (lf 3422855203) (lf 1630279) (lf 1941613) (lf 94568469331996)) (node (lf 10994736881380318601250) (lf 1827023) (lf 132507192107241) (lf 13422362691))) (node (node (lf 1695889) (lf 97318390276241) (lf 139103322218709) (lf 3195139)) (node (lf 414348759850450956) (lf 140200686117051) (lf 4353927054535982366758) (lf 3318163)) (node (lf 3020234789) (lf 114912455614601) (lf 68726792233005) (lf 105564391079976)) (node (lf 216197523944275980) (lf 132506252353737) (lf 1007699) (lf 17046683715))))))
set_option maxRecDepth 524288 in
private def p2290151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86e0b9821a82171f443e5844b0216278e45787b093c3061439f49d5820e0cc24d2c0c70545260e4ab85ff0c5611162b9856313a105b64ea8627081e26944a589d502da112c2228983115e1df42258743018e277e0c28950939b16e432a49c1877e0f242f849bd818e25e24c1c2dd08960acc1958125115e1d0c4bfc0c701b1111616e8627081e26944c1844b133e0524033897912fe02c40b9810f0442085c22288fe8923031c4a8416d8c4e103c4d2894b0c4e103c16e82fb137e273419582b3139a0b7424883cb07920874487816d077e27044de819693ab112c4ea897893bb09c44edc27f0101276630a856d0c5526f64de822093af0a1c13a808093ab031c3a249bd804626f24dbc2d311da26da4e9c0ed059527464a88419030605d4205840910b5042e44181e9021608724e7c413082d042e16b810a939b05244e049cb8cca16d42f646af8d5e01ea0a1c07b02861abe34c87170d5d27261ef83db09ad271e065886a8e1f0e641d084968d8f1b1c03d469f8e1e1a7a4e0c49505ba27024e2c2210abe18aa43ac285029221d24e0c9bf1382270e1e48490938326944df84910796232c10e438787c60d7c1c349bf888a0b2a4d2c3990742124243ac40310e9266e4cd89a4937b029c1e58067092d26ee063873c86bb0d041ae49b985a226de17f8330936b1ed44418760936714dc2da85f29363049419849af81e2125a4d6c03b071126ae0358193043d042e08582ce8827180c20984f093530f841ee850a934f06ac15849a58be617d41e485570755268e22184269237183c48d49a18eaa23de29d88f687870f0c1df8382933f0c04040499d85f61df24ccc9990a6a14743c7499b86820d0c1c149998f0a147c40549978cce0c0c45f499581961cf24c9c2891149264615781ce931f0c34040498d87c20f6c2f9498b8896062c4bf498985a60b2a4c3c62f0bfe105a4c2c2890101260e1cd83a5092126061f485dc92ff233c1504499919e21da24ac499073a12524bec5fb054525ee30a862e92f3233c15149778612195a4bac55b03e125ce0c881e7042d06a60c881a903ce05c20d6c1ad0b6e141a4b8c28d12df01540ea42a7852a0a9a4b6c6150c9519ee38b867b00111b3638a86cc8d231c54348496b8b6a14124b4c0cb12cf253c15149658c36258e231862e8dbf1b7c1cb4961830a149c0e2495f87d60dea4a4c55f0af625224aec0bf01bd256e06380de92b30bec158495788b610624aac5ff083124de1a4893692a70fa41be4951854a253e3038418929b0cac4a5c28304e60202135c26b0d7f1afc03d494984421eba34dc69b00f5251e26d84f8928b01ec37087170d31250e2c7890e928306bc158493f82720c6a49ec3e9098124ee36c8396927304c418a493789b613b249ac3490a4a13ca499c19d037924c6063892f827e0362496c19d124124ae065892988ba248a493c4f10c06106a492c13301b1248e1a4841e92430b9c158491f8266247602380de92371844420491982e60a9248bc0b1022d2456063841a879b0f3408b49138a7a17d2488c1a705611b6e37b8685872e1a1436d490f80da0882486c04701b518c6318890b8bfa13ba484c29510ed241e29983e906f5241627789038bfa18b2480c0c70551066e17d82ca832b0654005819a91ff0f242ac83aa85f301ec17c86c78d3e1c3c36348fd8ada18b247dc0a101011a9600480cf0cf61c5c35248f98b0617aa13cc279010123de1b2888491eb16d4479c3650a0923c60d7850691df16d445548ed851e09ec04048eb86ca109a36ac0a1047a020233ec67d0daa0e5a474c4db09dd239e16584470cb5239630a862c91c7155c2e1824704860b22470c379011a0dd246fc0c711bb0a8c327c6070835193632785f70c99236e31082ba91b317ec300864a91af019c46648d5905e19a441548d38b7209e42f948d18abe0872467c6010c5d233604088c583c62312465c1e3010123262cf85d2918f1b5c1cb48c5860e0b22461c30b0101230632f88bf8956195a45ec191039d22de0f382ce8a9b0bf40404203859622dc16741df83fe080c2a681de87eb0fd426c48bb8c161dda45cc305010122de1208080916b0a042c585f4916716d432a48b18c2a15ec31648af8c3618ba456c4db0a2613c2455c3030ca922a611d8080914f09dc0d581d4914b09dc04048a385fe0b2a450c2ff0cad227e1b28508913b117420f46a98e321aa244dc89b04fa0a043ec489b8f320a2c3d546bb8e321aea3f6c7ed0021226640a8080912f0ffc26c48958f6a0042449c65f0fa9224614585ec911f0a2c2f9488d8b42166c445c07b072e1a6c38c86d69113117409c84bc910f04c418d4885835e1422441c48508ea0eaa440c3030cad21fe01d80dc90fb01ec02686990e2e1a3243dc06704411a8e369868b80f61a2c351487988c612f243bc17f054121d603380a690e7062c150487182920202437c14f010121b60c282a090d70a541514869844208740b681f490cf04fc18a4865880a1352431c00900f619fc38c869a90c30a5418487b690bf0024341c6830d01217614a82a090b700241cb86810e2a1b6242cc61b0c59215e202828d0be51afe34c87170d7d215616b82c50439214e0a5808090a30b740a68330909f14e40d781d4909b0d2420b43a7874e0042230c3e508c21302425c5230a2620f2424c25f0625) (q (ReplayFast.packedGroup 6 0x16ae1ec85aa87e30f4c1f845a987b216a22d6c3d90b5912961eb84a489470f5c251435186720d42026c0350099012e01a804a809300d4024436380720d8a1b0c03906c10fbe1e983ee87e70f4c1f941ad8a7206b24e2c3090cb51b561f086d492eb0f7c47d440787b6101a2e0c3e10b8112be1ef84ae86b30d041ac435b86820d6a2e1c3e10b8517161f085c48b8f0f842e3436786860d9a34fc24312e9078633389b8805f0784017869e9307100404049578606199419948cb8b3e1b6626d84fa8d3f05b4340c761043726ec435402f805e05b6233816c805f00bc16882fb06560acc19882b703c21cf43ae80c704361de430786150e7a031c3b587650e3a1a044f887748d031cf4063866f138a1dc210dc76b0eca1c74333821b0ee20b1c3ba44458d3e01ea163c45b1305086e33289b883c300bc0f083e107be0f4439787e504361eec46588290606196a10dc1e10e9e031c3f2872f07a20f7c1f0802f05ba0adc17d833106560acc3c4865b10521854307821b103219bc41084450a621a0436385630db1086e4ab867283c300bc16e840f02160b1c502821b0662199c0f085fb0c1e26943ad41e1805e0b74207810b058e281419582b304360cc433389ef141218544f9829510d618b415080b1018e157c0b981170e920864033806b03c127ce30a87b30e461ee43a187c30efa031c4f8c5310d021b1c2b189f10db327cc15182a90db2274614c82970306217a363c6490baa094c3634681818e18542ce85a30b3e1a0438a86d913e6107c31583b913a127ce22989f28d03031c34086b5141e181c14c8297122a00240d2803f003a0702507c18505491b1e32385d50246099c17bc6c705ed28263e3875b140f031c4354a0585ba0c044cf80670226045c06a80ef001600b41d48a0493df0b743378331133e019c4328113088e03ba10dc2c7005e042c10d497d818e25f210dc21b13de22bc435845b018e1d4a4f7c7430f7e1df406389c5830a19ca10dc2dd05660cac181899f00ce271408980e104350b1e01782dd0216103c17d82c7001a035446b811692af05cc3f489570bfe1c3c2af89ee8cff19fc00449c58e861efc063845b138a19cc275841e940b07d410b49fb809e073a4f9c465072d078604081e10021271622d88af13ca1f1a454c49b0cb51c3e22d862a8ce7116c4a8402f805e1c3c3e88207014227ea103c0a1115100be4f989c50f9619cc4f687d102160b5c3878207022603a41d58117081e035401789fb014a0f3c10482c893f70204138823913ef0ad415846738ce627ce3b18a0d0e8919ce33989c58f620a544d287449197183c502897a8ce71c3c11d82e70fa2042c313830905ae1f744eb80810c1e19cc04c80a5022e02c44b6849b09aa1f5422d89fb13ed1c3e3a280c714121d1450687630e1e1f4416b88cb08b61f540a588cc9317181427748cb8e8a28343b188cb13da0b5c38787d10f9612440b989f31316085c0f382cb01d204041d58011078a00cc04e88cc91971d140638a090e1e1d1450687630fa20c2418382d70fba02044298615012e1f5422d849102e62712387c745018e1f443e5810b081e28343b1870f14120b1e16b89ed1196281c036820d075603a416348cb93e6262c4654a0d818e282e23389788e1f1d1406387d10216103c3878a0990d61ec2387c30705ae0204033870f140f045c01680d4940b119422982950546033405d84110c360a54304862d054205842a5885a8437186c14a821a9407126c3254a0188b622ba4ffc4ef13fb181415249fb82e625424fcc4ab07fe10b426749f78fa2275c3ec87cf0f921c9422d89570bfe18ac2af85630ae6087c4e881e313b61dfa4c5c2d71315232e16b88cb022e044c10b80e90ab203541d5802113eb0f0405349f385ae27be10c822103ce01ac008420785ae081c164421b858218b415081d90abe086a4dfc1e70591262e10882c891970b5c465821691ff0334341c0e500121a0c35546d7872e16a436b87190e151c3e16b8113092b0b1410b410b9316042c22589bd0e8109ce24d84268217103c313810b0e1e09cc4a5849491070ac40d5886e892f0f241e5821c892b125430a844b0c5d12562258495115e05b43b044959106189c207870f092a112c16889bf092e0f241e5821d03c621bc198866702da1de2441c2fb0606112c4bd88af0f8d21462dc85f084e7042c13947b58326073a139c44b0ec605b606589788217112c0b6810b0f6a0a1413e82730506214404083e107be1114333865890a30bec45787bb01011ed616e814d08961ed4428832b0cce19bc1598445115e220a222c3d10e5e1f9441088290e9e1e24063844513c9220e23a80f1089627bc44180c712a205cc47f88d708961ecc39187b90f8e1df44da854713ca27c62b989d091ff112c11082170abe23fc4f2880091071d0c3a4888293df1fe43e1888393ce220a3dac44b115e0bec16e847508961eec3da899f00ce1d0c063895102e6088447f8216821705b43e887cb110627bc085823b089627c414387d913e627a43d849f3861227643ee49f18fa20202085c16d0fa21f2c441810b13df27ac3d889ed85ae279a4f5c44b115d27a630d88fc93cf07a416449e38b621952085c16d0896042c16b89e282171f443e584750896042c2af88ff13ca1f74184898f0f62019c14a821702e60a824f2c6150c55) (ReplayFast.packedGroup 6 0x1a8e3518360969b11f41fd84d89307260c26c40bd807e02f406f4b3f8ad22cfa5a5c2dd066916f62de865494a315ec5284b4989da180c20b4b4788a618ba443c265110d153e2a78608911b17742ea83ed07ca22325a2c46712f52d0e1b2880890f70a0c43d4b418816106a59fc4dd14a12cf60338116967716cc2f8411985d6046418a4b39853a102c3044b37846608ac0de411982320af259ac22b0dad2cce2d88652966324ec26f885e965f0a140174b2d84a20bbc1894b2b92762ca63688360964f14dc0d88506964b0d3c0c389269647116c4bd4b21822e01ac3a44b1f8d3601ec33f86c304de2bea58ec5670c592c6e361826e96330e5c3844b178812105a58ac13b06352c4e2ce86488db71b6c2354b1188ca15cc3154b0f87a60f5c25d4b0d867a0ce420b4b0b87a60f642e9417789be05da582ca59153a222a571cae3160a1df2584c26114852c16582878a960f04f406c4b05940e1cfa581c59b09f10ef609d8686840308040ff83bd00bd2bbe0208aee960300fc0c381c495ff17fc3118625154e1b7a57ec0c101b12bee0e2815b03852be60d281c295ef05643c14af580da0f3a53eca6914fa15bc3764af3816a0362578c70b0b592bbe09d80dc95db15bc2b084eb0dbe1a2420580b5083525162ea85dd046625141f74aeb8b321572574c825001e00343c14ae395c62b943de4ae7817e0a8a572c18510b9287640a8a1c95c72b343a18ae1852a27841504adf818e2b4a12cc25903892b762c5858f15b72084007800d00212b660ce84fa95af04fc18d4ad584b609943cc4ad3830a27fa568c1cd127505de0bb84ee959f04b406c4acd818e2b2e0c282a8959304dc2604a438bba290c1f6869a958f04e418a4ac584ca0c4a547ca8f08322a965538aa4958706f400a81c295830bb45114abf808e070255ec44d09792aee01a80dc957301ac38b4ab7893e12f255ac6610cda20ea449c8930fb92ace55988450cd220ea559c65f0cba20da558c3d307b2176a557c3b1075e107a463c26506310a6e14d88c6955b0f4c1eb84be9557209c33087ce95530f9422c84ba954f10641db841a954b1a1437b846c94372a3c50d4aa38d660692550c66d0cd620da54fca8f09452a7619e833908352a6e09582eb06292a6612882e906252a5e330866b10892a563108a93950e0362548c12b01b1286e2228a1a951f102421a8418951b0104545c13d01b92a260638a0f852a283a220c409089a12742204a87823604743254a858d5e051a541c3d907ae191a540c33d067e1822531c6210942298a521c5dd0baa0f945214a7f8c420bcc2d1864894fb29a4279834d0dd9016e07f841f00b60d140194a798f1229e253dc56f127529e6006800f0e29296e16f8a5a94ef0b843ae4a7587e212fa539c00b01a929c635a81a494df04c406c4a6d85da0c4a535c59f0c26191a534c56109ba13ba533c409089a1062532c59d0ac21752531c2f50c952986256865294bf06f40ce8506943b003450e4a5d85da24e252dc94b066928b63e88a2c943f003450f4a59806a036a52bc2ef05e21a1a52ac4db0a2e13ba529c3f10cfa1b82528c18109dd293e2ab85c0949b04fc09887709497030422e8418949318845204a478176033442d4a45869213c2521c59d0dd92906309859f0c9128fe26d84fc947b14b41a48926944300345104a3b85be28e62c5863c946f1274250888a946b011c29981c4946700fc0e04a318f461eac2c48a25801a2892517c40b083128b6007800d0ecd28ae2ce885a945315c449a4a2787ca222a35ec0090d7a0772512c00f0e09288e12b83129443003c44a4a1f801e1c62483c047120d287600787ec94371bf42514a1987aa1a8c1b14a1784be177250ac1810389284e16b8067042d284612a85631115282616b887a940b18544b68315062618bc08e84350946023c4f9c68b0e0127c62dd855c8b2300c42c88220936f03a44c441cd852e0a6442f41c7838e0734158499b86120b22466c49d0dbe1a143508689118f137c30448018ada1e423fec6330c5a115c234861712751fe60c2875c8feb20540f381e9001a1fb23f8c1e303ce1bcc04047e990be15e449d47e7843a085c2c2800f001a065a3f0c7d103d200340f387668f9719944db43ab85ae23321b3c3dd06cd0d8e1ea836286c30f541b0436386760d8a1b0c33b06c1003e00783aa801b00341d540118ff200423cec7f100211e0e3fe80108e931d2400847678f960042394c7f500211c663b380108e2f200400847158f060042382c79d00211bfe3f080108de71fa400846ef8fce0042364c72900210e961d2801086870d0c0084337866e00421cdc39b00210d061a080108d131b2434446c58d921b1235cc6c90d711a9e36486a68d271b24349440d8dfe10321cbc6ff072d01ee37f807a80131bfc00446e78e2a1b9a35ac7150d691b4638a86d08d3b1c6434e46ed8e32231a33fc7190cfd1bae38c87048dd31c6437946dd8e2e1b7234cc7170d311036377840c8dcf1bac20646dd8dce1032350c6ed08191a76374840c872f1b741cb407b8d4201ea34cc69900f51a1e34e807a80131a1c00446898d1200224c6c98d13351b5e1ec86d691af0b5c46b48e387c2238a43ec03510f9262617d898892e314f44b849b58f7626d24f7c51311d1229e15988a6834b00dc0d241a3806e068a206c33d0819))) (q (q (ReplayFast.packedGroup 6 0x17b20fcc29505820a840fc862c98f306240e64c778a520d245f94c7581d2044a639c5830c7931c6035822098df192c11a86468e2301ec38841ed85fa07b41644c6d83c6085a635c0e9059531a62ac82c880c70524031811697372e6c633c18518cb18041504c638af2318622f8632973706143f588130e621abe15482a1173630e20c1c18302ea217a0a2c6af028928562968a14986b16342c28ae897bb03a408a4b8183d216142d7855c965703a422448cd950223324a2c03712892a3e54e8a8e8b230d5c2c8459786762caa2c9c593073e165a466c3d711991b1e54186c6956309a45c045cf87a6173a4a2cab11289286e1eb8a1a911b2ac44464a8f87ae2a3a5cacaad17b91646015859096fb0ce461a4a038bf2280a5b9c2dd16e5289e1ec8b7c93930f4c51349839392260a51bc3d7146d2cae1eb8b2a930b0acc4c248a5856622925bdc51b17291b2e19c86ca8017002c5bd48b38cba22ca13bc2b304ed2f162c68bc4989718645a34c19852a2b9a49bc27f1895145628a89369787199460c44418c3e110243dc2dd10f5286601c8a1894632ad45184add8a6e2f0a55ac58715b9224e55a8892947719ac51d4a258f462892510c7bb1441317e16b8ab9022d3176189831b05d205043434c559052003462a4b038812102c34486d30dbe0d845814c5b83c60b2262cc47108fa003a62bc34b031e13c262ac829001e1c5a2e7c5d10b9d314e22d89bc98a3136c28a84ee84170b8c2c3863c840b019401880230416081410782cb014e0f3c08380ec93f70a244fd4c4f818e31361a4841a9897064c4fd47b580a61ed244fc53b113d2cae24e8b2a97df05f45f74277914e06ac13b8c4b00460742625c07d00ae229a624c1ab188f0c1c1584c4585c2310e247863c9883062c61fc571182930f6196832f04ee21c251fc515147d291628a84db148930ee1f58141098130e658e8ba2986f22c43ac4c35868e0d2c42d4c338c2a191a2cdc3090ca9076e2cd81db0aa930c601281ce985f17dc3164c2d86120cb2615c1ab061a0ac20eac1d10046075260fc57511c9261617d82b10356261460f4c0f833a303a614c61305de169c3244c278c2a2902612c56d11c9308e3e9825f0f4930863eb825f0f51307e16988710655307636286de98370bec1964c19860a273260bc56d182b136c28884ee9197184c4654c1387c20f7c3294c118aae171a607c4db181b144427d4c0b80aa075a2e7ca270b9e1552604c14106220aec0ae822510c50e0628383810a190d76012835c96a314b45a84c0781da0b3a602c0cb017e1d424edc23b13b5300e30a8962943f1db450f4c018cd6223a5e0c53b1781280e2ff8a0308910916120824502e1225e217889697ff25543154bfd830a0a6405982a4963b185c58e4bfb8af6062c5cb4bf98af62fde0c58bf58a462e5a5f9c41b17e3180c2764bef89d62bb4204841a88a3114424e84bc9663137459847fd8ffa1efc3a18925817e24925c8c463110702fc4bc47fd8e461ecc3dc88830f8a2fac0be818f17220a8c05b885f0ffa15e42b3893b17db115c5d24b918c02233c0e68b9097d70aa415080b70192180414b88cf10be2e46316845708d22e425f4c18b0af62f961508b598c0218b2441c74316b21ec43368be50f7602fc154818b0f2e09f4159888314b60c044374be7889618f25f2c743017e2b2c3be4bbd8b6222aa459c8b311da2ef24fec345016227f427846cb8cf61b2c1a84be38b7e0c1432a4be188ba25a25efc08b05f12f7611484c1097a024c091868697b71ad43434bd98456089c27d4b5996b229bc3a1437786c60dda5ebc65d11652f56302886c916b19a445a4bd382fa063c0e6867f17a302dc1514bcf854218142784bcb830a2f2a5e6c17d10bd2f2e0c5826c979316d45db4bc78b5e141a5e2c281121d2f0e2d788f297830d942854bbf8856109a5dec9b3080622e25ddc08b011a177236ac303065e1b541964bb9824a03625cfcb9f0c592ede25586630ca52ed60468089097d2ece255865897630a042f64baf82f22e625d6c15b05412eae30b856b0c592846134857314212ea6227845f0dd92e9e2278ba58c3218ba5d1c62f0c5a0eec227893a9743098c0a0831a973f17f42764b9d85520a845cdc0c303992e6634d86870cfe073405982a2972f262c1504b958ada06144744b738292267c5b94b9396ea13b25c8c56712752e3e0e6860896a30d245a84b8d830a13ca5c5c2651713149c0c281bc970f05cc1544b8582e602c41544b8385de0bc44454b7f8ac62dfa5c0c2551422222c5bfc6170c592df62d1859d11152dee0c9806b0442085c2ac81f496f30a8c4e882a896ef1444309859f128d232e28888ca96eb17f43154b7392960cb25b8c3e9097d017e34c869500bd2dae30e8b6a94f7158453d4b6f869607325b6c59f1482193430e8a3696d7187c4454b69868e0dd25b3c1cd05492d9630f8646944f0fb4513423d8bea17ac11e85c6923f02fc48f4a55830a2952523c44d08b2291a5b1c5710ba92d8609f831896bf011c06e4a4f860a293a452cb5d133e22941964b5d82920a2419a4b5b83160aa25a8c0c716a12d6605f874296af04bc18a4b558d9e0d825a9c3f7079d05be11f816e83e3063c152416f82de07c213cc28d04f1220e441833296a306144fe818509e11a8e27d84f903421a8a5a7c56110b5) (ReplayFast.packedGroup 6 0x1f9439783d10dba0a840e686fb094724ec2a486490c8e0bc425146dd881e0a7c36e874e900b05f442d46dd87761f941e880bf016611ac36d86f10a961b743044499928a143c410881918e232443c485390a7a207440284db18ae12645754c91904220643f2872f07a2324440e8c39030a0a8415488ad00360732648c50f10321f9439783d10a6e201461c818517aa315c647c1cd054131c64a2862e93b3183c4ec8663105131962a484a30c8d17a61ed83df049617a418d812509a930f6400882107b60f7c1f086630be2196412589f6982f05043454a8d88b61bce1a489868527143c400882107b60f843e882930f1214e429e828b103a20142f886650cde19ac4148819104a1e243e883a107460e645468bfb10d61e8c51082d11806287c3798b1f832631c2575c7e50e5e0f4461c81cd0545009e0c9802704411bce03f86f30fe2064410c4a8d8c2a25ec24cc44f09b618443f2872f07a2315c61c8b1d0c5a0734150860902fa02b43f4432582fe126406182a88527143c3e8874f052620641928815018e2a343d18ad182fe0aa2546c0c70fa2200441083db07c20a142f8866b104a2ee401743258fa2200441087e50e5e0f741e883db07be0f84213842b100a011c3058825128a243454680dd025a02cc06183250be21994414860f09322c7c63784b512f527c611381c089331f9439783d1093221dc5d5844f08be2b42192c24b050a07140bf87a2852720841ed880107c219bc2f882850f461d3c1d083a307be0e644f888250526287c192844b08fe2054060817f12a10c961ed83df064a18f24f8c66f050a1e8c4f888b110510c9619284d493b3183c4ec49a9855e1432400c82115d6143c4d4855f07420e8c4008a310302304c40e8537100a2d743058814982706044f74b5d869213ca4f8c3df07c227c2575c9a90abe0f741f08a550a0a2072538c2ed062925161d083a307be0e641f0861b0c2a251451049f1860619624d4c82113520e8455a8c350abe27c4472882893e30e841d183df07320f844f8862c935326a43c449fd84ba222a4d4c9a90f46157c0c589ef035e20724d4c9a90f4527de173831293e3186c4e28a20935326a441049db8cba304a4eccc13105126a64ec881d0a7226a24ecc55f12e7062c4f74945938a20a2400c801104a0f841ef89c51052157c47248019002209245bc44b099d20063dd860d8c36173e2af862c8a2317542e785d2852719b40a6848709a909161698b5d0a9a30f211dc52b0f21087e4eb858d0439084e08587d28363084c0ac86270c1905c6295878a82d72c3405d867e82b322dc0b58159191e30d4421415982d60b5c0f388d7043a05644eb884282b3079c46b82d7043a252c10f819102e6084c45b815905920914173820704761e4440f87370fee20bc149852b014a266c422860f1002003c2a3855d0b32192430085fd0c3e0a9427784f1019a02ec1dc885a82d70b5c0f3899b05ae22dc0f388d702b225140b58973043a085c2af8c8f02e61ce441188470f26148c3078265038a06f44ed8c15171a17742ea85fd096e02342d18a7114ad05ae1258171032205ac28881b105ce27da0d8c24b062625120b8c2d7116e079c46b821f0abe323c42385230baa167c41f81b102e1251628885c905ae22dc0f388d70fb61f7416482e7182e1dfc647821d040e08ec14980a50a46183c3ed81851002003c5758c650c91200624783cf13fa045a288c2d7116e079c46b894b12e6087464787930a562f544ed421385ae22dc0f388d70c1614440d48801192a0b9c64b817102e6084c10e87e70abe2764421852b1336211c30789db171a17f425b82fb0fb512de325826506322e240e285dd01222a1c1b983af096e25124ecc2d7116e079c46b85110352200410987e7192a325c0b88173043a157c29582e709ea27643fb89f10c2a183c318896d0c922cdc4ed8b8d086a13741db86d693e3266c42249d985ae079c46b8213043a157c47285110352235c40082d703ce325417382fb13363242109c1e70a22325c0b88c9511ae0b5c45b824b1296084c10389d719320b9c64d81170896122c4ec89f1001d276618987dd13b21f6264dcb8502e1326664a894b04960b9c30583130fb5325e0d88510992b0b5c4df480183ce182c3c988010c161e4c16b81e7043a157c64a480185ae275c4008c9591ca266c3ca451185ae14444df4c1793ba25ca4edc21d042e157c0b984ee8a23235c16b851113b625ca288c8d705ae079c2888173042e092c4a582e7030a0c4c3bf45c5830a1e42288c8d705ae182c12281e705ce305c2af821d0496252c28883130fb1144616b88b703ce235c122855f043a08ec04080a50a2215b441f84db09e20d144cd85c50aba003c649c48b079d305e30582fb05ce0c242888c171926210c60a883e9927324c474883c9927324c56287d69927309c648cac50fb9305e3c98791182e1e3a509c48109a109160f382d70592235c45b89d70fce079c0c88a13048a0202647c58f0b0e003a3f3c21d0b1a1f9a288c5110a2e149c41e45118f2214443c74c8d8ada13ca53bc78d0f26117453b4c8b8192073245bc2d701d222da644c08b01bd2fbe06381f117de0a92643c0c7083103160628b24990b02d45174c8384ce094c51b4c818c3e127432385cb09752a8e33f8aa298ff0bf41664c7d8b2e13e263dc5f30782)) (q (ReplayFast.packedGroup 6 0x246c632c8f713ad2f9e307883b17ce183c41387ff0e7617dc2fd8c6497cf183c53bc60b108d275e30789d7129a1e541818ca90c1e25343ca89d70c221e3c53b8ac911de1e4253bc94d0c1e1e544eb83030c221e3c2fc85fb0f26198464c8657095a29e4305878b018e321c1528a771326163c5f3494b88fa10a44a5800d0686109a654c667117d329e006800f0f39328e651883e994b04945af4ca3906a2e443b94ca187e212ea64fc00f068132760078c9b801a1ca264cc5bb11552ebe43d83aa91df199447747a389161e8a4ebc5fb129a275c4d2878a93af275c5d7894d0c221e3c64c8bc90f2132664a6860b15921e4a64bc60b101d3256305882c91d710b44754c7197920d9a5c5c65f0cc6210a36ec4ab0db9275e63889d712fa20aa4ebcc71142231c409f89d712fe1e2a4ebcc711716275c4be8830971731c45d782b50bf632544d28ae5171532563088c9192fa20b25c5c7bd06122f5c158882f033a2e2a645c1e9133531c62fb85fb0c1625343c387810e3e1e4c3c68c658546316606180b30d5e2f3461c496b8a6e25aa47ac53711e9303e00786fe97b716241fb85ea975f183c4a687949737214c5b9c6550b7202024ebcc5313ad2bae2fc8831189e203a564c5f711f9260e3e8898294b72d444184a1192fa1f4a36ac6d51155277641584870edd27664be880693af2e6c3c549c79732048c5b8499f81620d144cf49a98b6a141a4cfc44b0841264e0c581850ef5263e38084a4930b130421a84a4929b17ec436424583122eba03fc07f048906c603f81b0843f01fc10f47e780fe1f9a4a5c07f18b1056603f815891f701fc47d48ed80fe2612452c07f1149235e03f8b7290e301fc43848b380fe22ca13cc07f04f1230e03f894c917301fc52d400d80fe0032437c07f13b9003e03f800e90c701fc4cf420780fe081a429c07f131d20a603f88c2904b01fc45c47cb80fe1f2a410c07f13ad205603f88ec900301fc46b47e580fe21ba101c07f04050eae03f83aa8a9b01fc2a6408180fe02023e8c07f10a51eee0368217092e00b408b47a381a20d5c210476d868a10823a7cb1d0e5f05f43f440258326074c01280210841122603f899288ef02cc344441b8a4e13ba1eec07f12950f6e33b863c876312f41d884be87a3182c3fd429390621ddc245847915d1057e24684770912287a03fc82110022094305807e81cb05f45cc407f87ba1f4403f8801104a2054072815f10921e8c16c82e30f76271c3b6415f85ce0f6c400882500fe1f9439783d105da0bbc17887bb05b20b6c3d1876d04be032c18d82a3055204d40af82990312218a072c81507ba1f4407282e7052620a417782f10e9e031c03f87e50e5e0f441f0c9a51202181c0af841b003a2e641efc2691629039640a80e50f762bac03f852307c20f7c4e2882907ba1f4418982a31352180430286490b9a13b24d4c3dd0fa201fc3f2872f07a20f7c1f082a305520c4c18a860102be0a6400e826904aa271442f8687150e20a22aac59d0aa920760a0881984d20c6a072c3dd0fa2217414a886b003202c406580bb01ca0b9c17683db852620a2072c76d100220941ed83df06260c5409280e51032121c26a81110cbe038441486210579039603f825504d21f9439783d1025e1a6c60486a90cfe1894072815d05710f7640e83dd060620a224cc3ed15910f7640e82e7093201fc1ee83e113b21eec52489a893b30bec40ec07f052620a424c82b313b220742cf8c0f142129b61b680da942312644edc2b3056127664a0849893a302cc06186888f1309f4017449989321e224d4c81d035e14324a2c44f142115ce2b9863290430f741ef83e10c1e1844414881d1352196a24cc4991003251447e807e8fe315cc23486328bd315d43164499904a182c40a818512021d3a1d1cc8b05510c965ed81a485270f7c1f0865a82d3137c0b4407f85260f841ed8801104201fc2f783a3064a20643a7824b050a2b5c3e8432590321d3c41287a309321f4414583250f1112661258ad687471d3c149882507c20f6c400882100fe17ac2f7824b0fca1cbc1e8866f0cc61f4441483a30f4625ec18d813b02560c4c4728bab05de15fc648888a8747200441083db07c201fc2f782810f120a4c41285eb0cc620a430a866f0fa22764258874f04961f9439783d112f60c6c59688e515de0eec543868b0d361c043f8845318ca1bb21d0c9d112010e662258110852701fc400882107b60f842f785eb0cd619a440c87d104962b5c3a7407f852601fc412849907b620041f088210cd217c412583a107460e644ed882914da28843058815187a287c2f48969889625a22f4c3db10020f8441086690bd217c261ec48709470b6c31e449980fe0a4c41288190c162054498874e80ff143c03f8bfb0f4501fe14988210fca1cbc63884990962276461e882911ca0eec03f8c910946063c5ce874e9923114c3f8c81507ba0f7c36ec429084d01fe61e882911ca0eec410844b0bd212c440087e50e5e0e8403f83a307321b7443582a3055228840e6817309462fb450f82d70fe1128e37d86150fca0f4425146dd8dba2054575c0c70e9d1b7661e882911ca208422585e90962143c40083a100fe0e8c1cc86dd17da10d450f896d05da288416b8aeb02e61fc610c822100d61fc2575c0b10542181427883450852108236ec3bb0c2a) (ReplayFast.packedGroup 6 0x3f406483b503f6018250bc5250ae20fa450b49478a26251a65fc5290731227e5e2889e86f312841bc4cbd819a07c25a0c0bb168132e61ec83d70c9931f61388c6c82d725341898315049e0974343869b02d6116425a8b6b0c9505ae4b380cd02d6305e0e6817905411b5e3fd861515010f9e4e485a90dae1c4c1f3868a96330ecc58c4b35944e2dac3244a2f817628ba51cc2e3147104de2c18a1c81f311740658c1708321aac343840b026e039c260808701f1190626d8513093a22b41a4834d0c8219245208b350b4a32e40a0825d0631190630e864118f932ee561804a997327bc456834d16332c642c04c178196254420c840b03050d6e0978c16805700ac1ad4cb78122051262cc08f18b12ea65d4869a996b0aa462b829705321a92508c86b142221724e7c0830755271e4e389a9932e26a24e3cb2d138e0c544e7831a94a3136c28b8a5099230ee43654c59812612fa55ec49d157930be38585aa9813064443781ce97cf06ac0e74bd1862a0c4c047824f02892ec633f86b30345284600c829505da188415e8a7114220c4a5a6c4b511b12cd63248c290b4a28da575c76f180620c2564c48f18a9291e12e831a9427095c18d49cf84c6295a4e3c129026a1a1a4d4c1830745265e14c8bd0929b0bc45ab489f8b1e0f6a1d1c3a3054117ee03587ec8bef0d240c284f1073228f426e84df148d0e661a489cf12450de609784bc86ef31bc36b864680af015c3088755132e0ddc25583991792015c1bc87568733199c440437980ae1d142fb837911fa1d621bcc05706f206bc1bb8997113e1d2c2fc85f70bf6197c30588bf0ea20b9c18483490e862174151818b016230143a082bd062a105c39e82e301c204941cc437786f206bc1bb899700ae17dc3ac88fd13521d5a1bcc94d00ae1cfa1bbc997129a015c39f8377138e1d121bbc0570ea61c6c3a3874d132e0ddc17383090e86182c3a885f70bf60a8c06680bb06260c541bc82a0942302a41bc437780ae253439f87530e361d1c4cb86110bf62f5c3ab860b0ea2148c15180cd01762074150817d0d1219ec369868d009223dc3a5834907d20dda4ecc7ad05ba1dda4ebc00d001e1d22192c0370649265e30780570eb525f620189b292370a3c2fa4425884a196a478c539176122f613c884e8e9f2e6c2f580a5814a17b21bcc12f181109de2a48b3481cb013c019409f895a195a02bc37901ca265c1bc80e513ae183c2fb891b035e23dc3a788f1106610a445e884711fa211429c8bc704ee1f9402b8b4d094e315202bc8f70a7209dc3f282b3035e122442781d500ae027c26b494b8c1620ca478c60f13ae246c47b88110bf2313a3a7c30f096217dc3378893108a23f442343798bf60de4308874f134a20b23a7c37901ca246c25589d70852109c1b3874f0cc614f41ff8279099e11c44c6474f86f21844305883f159220f2281c65f0ca50de647883790a06275c0d785fb129616d43a789a51061252e4eb80e5113e2edc575874f8bee17ec15188fd018e20ba281c37911e2275c2fb85030fb6252c47e85b50fb1140e1bc88f113ae06bc07285fb095610a447b842712fa16d4658850315921d3a281c0e513ae17ec15180bf0eee0a84281818b0f5925f64eb8379035e23c407284ab0bf6141c5db865b0a1e0b9c4be89d90e9f2fec15187ab017e1d3c3ba49d991e20de40728bb70956196c1738ac912fb275c07285fb10860a8c05f877710921d3c3d6494b835e17dc283853918b124de238894a8a1714e42da850a86f323c430788470c1e275c0d7889f102206bc2fb85fb0a5223f45fd88450f5e14e414082a1185e22140b984eb06be0de2478c0e5117a197c47882e706120c3430584ab0ca616d44be80e5096217dc2fd88990f7a1f4c41782a3016202fc4ee876f057a21240a580e10f4a0b8c08848f19182039245ec60f0bf6182c4d288328e9f12ac2148427035e140c32d830d10a60aac3e8827f126e284c1a1809f1179140e24085bf0a0602043e8827f1426009404f83430322074a072c74f0c22324465a874f0bf603944d2882a81cb18443a78c910e9e17dc0728a1112fa20c440987eb0e6223c2072c5fb134a0394173874f10ce1f4a072c5fb134a2f9c5eb874f0fa627643a787bd105e04fc3a787310fd6204c2fb85fb05460c6c061826904aa046407282a093b304fc3a78be717ae20bc398881313ae183c15b88f713b20c6c1348255062a2dc409182f899470b8445246d58cc21b523a7cbe713ae17dc2fd874f196e184418182b30c1620fc65188fd107a1994145832d05ba21cc3d44cb78e9e32d65f389d7138f06bc18189da8e9f2f9c4eb8611138e1d3c3eb81af135217dc62cc8fd0fb11d3e4e386110bee1d3c39a88350fe6206c478cc59125d1d3e5f3874f0b6a275c29c88f086f3074c01d83788e9f271c313867917ce17dc2fd82a3018602cc150862d0c5e1d3c47e88368e9f04fc56b844f062a2aec55682e70cae126c25f85d10fee1d3a4e3c9c71967182c3ed49c78c22271c65589d717ce31960d789a98a7226a24e2c4251389271e3088cab195e04fc2fd8c6505460c6c061831505422aec3058229027e2ab43fd8843101e09a40be89c69963148c294880c995f182c41c4cad81d2329a0afc40f02be0a4a655c60b107d326616d82ca97cf183c2fc8be71066326462788109933)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c047811c8c9f172432741458b92337c327873d05b62c1c24384b1026a051412f8741036232da102c39d040915962948b5c83f3186c0fc41db8aca076a372cb0f0dc917e62fc8b02954b32e459a416b806a05aa2fbc615154914b629685f687470ce41d143e787b20f9a598c2d719a52c661e98b1896430cfc59849cf8362317a0edc62303b526860da8ae291330b6c44c43c785b226820acc58b186900ae1e3802a828b1cf431388490e82056416d8b07090e1d343a3871b09620c640928b2101622a943248a870b46273c0a24cb790921d0439e874d0e360c4c18a826904aa04940a28b21150e02c430082a2965b14c439f464f826a1d3438d8313062a09a412a81290c9e1a1a09ac2ed0e862cb409a8cdf0a461c6c17382f105de2c1c258873d05b631ac65b8741118a26fc4f6874913ae064c2c7808104fe243a65bc74d04be0c6c65b8cef8ae21772596c2ed165a1d0a676c2b1033a2e22596cb0719be0b9c09a8ce709622cb2675c0bb19d30a641514b2d861e1d3439e873f056a0b6c15882c9047e02040418b2c99cf00d401b871f04ca339629881c299c7032c15482f105de06143c083b4826b338c134813499c71c6c3a68a570c9f1c6c3a380cb05460e8c3274135826a0c6a1d1c3a3199a0a8a66fcb070962337c39c87fb1046210c67180c719ca337449c8aa519b72a4466d4ce590461fec39c82ef05e20f8606383e099c71d6466fc8e519be031c670c2a30c0e0aa4275891499bf30943ab4a058c2a192458384b1062608ac5024cdd827609a418c4aa58c3a187c5524cdb8c92192c2d18a1a954b17fc5524cd38362334a3e8c8c50fa2045a5cac12b17291a56189831504d2095434a4c0f801a303a66cc4830b1e18f266bc48705c618f266ac473143d2bee4e78b82823b04740a243bd82560ef257ccafb15f1334e08b806b0021334619c833f09d9333e02381c287430e844d24ccd803a0732596c265165a2b1418d82f10289302e2f985f50b06171a5f8c53d04f22fc40d581d097e314f413c8c0b010110765f8841c9993157c4f74cc586760cfc27c49d382de0ea44e94c3f830230fa0dfc04b037d27f612789fc994308ac35f4b9582761a6a583c63f061e103c03049c1808e14d40e248698ace18aa24bc49707962704121886895fb04c457e4aa5954a2552557c2571429005e22e889d01be005c04643db88f62caa030c0610e8a1f543e983db18a61f6a372c68b146e1b9465043db972a2abc03087d50fa61d1406387250f921f3c1ed87b10c420bcc17a817d031e331433f8b070d350f6e03087d50fa60f6c3ec8b9502e62abc173874519921dfc1f8845d0ec60b6c0c587991136162c4df8c79044133260c28b94993308c427d43db80c22e5455787d30e8a0f6c349ca070f610f6e2e482e70faa1a4c225845d0ec60b6c1ed818b193231a43cc80e9198f163c5164b9580c21f4c4808744955f01843ea87d30e8a031c5ca86938e8a0fc60638966811b107c26080df011a2abc1b983f1009a1a4c3724cc59672139c5a04c7980d61d9a5cacb95054531d61a781cc972b236425a80d893fb2eac4fe4b4d839a1b9c3044b2383162402575c3ab050e28224d5c9a518f224024d0c58703d2086244cc47b18e91afe35f826c8d330d3420f464188b20f942604451891e11ec4eb406180c219043a8882b0e621fac4098831027e0c6c5758a1104961ef443388e508a2157c0fe81730f4a0b5c10c8a0903c62262320c0610c821d4c41c80c70546181c154891509d62392320c93116461d620b5c607052e0a64627867f0d1e0132030c0610ea6205c3f787331056031c50387bf05460aa44b38607154e245400e81cd02d6293418a831b01be022c52b416b8dea1ccc40b862701e211b421a88d90316295c4e787a680c31a645e9894d00c205ac3a88813027e219c508831b05ce0bbc3de824b08a219043b780bf0546037c14b889f811600545cc464185b606140c5878b198a1e92228c13f173a295c122c08b01b905ae5f089310e7a112c3a68a110e860b6c0b589e103161d0444f89ab05ce02c418a8b4d054505ae3a68a110e860a841548297053202c4066885f198e05ac666873e80c325345e98699161e284412286410ea21dbc09f8867132e0c6c22882ef00c119065f089bb12cd09165e98699161e28444a686410ea21ef409f886705b60c6c26082e705de092c5ca809307c6326407489a10f4a09145ce464197a61a645878a1112ce28bc05880c7019a1d0c663873f0c823324666c74113570b6c4d5862702b22c8444f812519970b9c18a4cc982f2217c0b5464192ce031c34c8bd3161e28bc0668cc70e7e28443a182db0c4e0a840e6816b0e8226ac320416b82d6295c0a08a46998f25345d08b2d0d0e060c6474cc58c4e056464c82c901d21fb43fa81931285330e41688f7100d227e313815913da3264074874913ae064c44f49a1918a2264313815913da0b2450e87ed0b1e0814504464182b228bc5878951197e02c4066874b164204940ab84bd0106190452b864511ee1b4442f875506c2137c28984f88c8319044d049ab8c4e0564247847b13ae1d242c381e91355330630f849d0c952f4e19e83390fd624543a346ad876e0eec27946998e6224c438d469582520ed634d868717a60e8a030c4c1172a024c1d184450d321ab434a80e701f6) (ReplayFast.packedGroup 6 0x2bf25c5c7c107561ea2559c44b119d1bf618482b087eb0c54189812b0ae6312c558436f87ea031c67080c700ba0dbc3ff8c1d108e209c39d82a312ce237437e8d1317be0edc37183bd15660c441b843f586de017460e8847104e1cec5c586390c6e0fd45eb877887eb01741b78d131076031c1738d15024a0a8c685829510221f1c21683f518d2328268ac05d06de209c39d8bde9a2701741b788270e76344a5c5c36f00ba031c60e88471a2a2e2c31e4d1586de017460e88471202281c0c587c705b21eba689c13f17bd2f5e0988bde9717112c4b34aa78cba28e21b7cb8b05ce23041738b8b00ba25fc188813f027604ac06380570fde1ccc40b82a30c0a181c14a82970532245455382f91202007437e823504621a2437186d301b60dbc41a8bd71a2620da5efc0c700ba2f7a487c2c903c60204635815910420ff4102890e971730744118739018e01745c58839027e2f7e151831b052a08a45e88bdf12b52e2e60e87fb10461ce406382e7096222fc5c582a30c0e2454553890117a21bf41f086e30452344e27583709a230fb426048a98bb612fc2cc88a895ef2bdc33f49f393e61292121c55b04861702684c4090831338e29381810379337e3bb84851071333625683da994331ac62a4c3d87fa0a1c66f4c1d818e0a8c300890111ba13ac3164bd1823603625b9cc4b10b51406635800c86df140427d836f06c12d1e41085f0960b198c5b94afd98962dfc2b9888b15622c5255ac13f15592a7e16586571523111c07648e791ce03b22ecc46515210dc603882350bb217541b883ee952315fc3194a8f98962c74523888a94bb15e43194a4788ca280e1a689868ae711942b943a3848a0c6a07dc6bf04da1c9c60e405d8c1e01742368b07096204d407d8313062a023c098812b07461ce43fd8a47018e094412785f715210e8e30780fb062a04ac189808f00ba11b430a897b11ca192422984650456152450140fb85e20bbc5238b4501f6031c09d82f105de291c4bd846508a6183c472861500ba11b41d18b0681f70bc417780fb148f183c02e846d0e721fec0638901134a237414b801d0dfa2e641de831b1437022c4ad4a03818e2c1237ecccd120103ee307805d08da031c07d446d9506185441143a38962296458284450a921bf454f8646828b2c8427840fb92f61194307831b01be022c54e82ef05e22c1c25885f7168e2c74582405d8c1e2c1c09a814500ba281c3e18761194224040c5879680bb03ec0da8a5d00ba0e8a0a2c0fb0c1e2c1c2588135081e11b457e8a0319720c4c18a808f0256291c0a2824f018e2f4c52c8a1a948f04d43fb87370f5626ac127868694072bf423680fb0c1e2c1c09a8a47164605160a287211405291e17781350fee1cdc40f87ab1356039e52b83bd148d017630780c1153a04c455d8315134a039c02e446d81f606d4313860f160e12c409a840f03ee0b641d180c717a62a3c48089a512ce237452c801d039a0edc37a846d08662ad461e43a3826a04c4060831506362aec06f82ef011609b41d186c09437183c2fb8a1b0c9503ee2078ae301f6264c48040fb8c1e2c1c09a81f701f62b345e840fb85b2183c583813101820c5418d8abb01be0b9c0458ce30cd2162c31e844b01f60b2a671c135103e338a548c60f15221922650c4871a110906120808095232a446504d0f81d2343608a8067040534263348a38987b1dd40d88b8f80222bee4378b1e9407103c5e980c70c4e12c43078669151e1d7c3d08487187a17dc6398a0314612a3e334858b050218f457d844b02e61242501c0e91a1210cc2078bd3018e192c5018915190e2a9c547834f08da13745c786f49a130b9c6354cd9850e0eaa1d1c0cb0746237266acc5f019a06241544c5f982e217a502ca050ea12f463c886690ef6317c3ae4b1788a62c5a57dc14519b20f1c31e8c3d19a92816502860f026a2bec68384b10e361d343ab86691a121cf42438a390e82062c5e88315054218045434d099a1a341a502c60f15f61c6c3a68a050eb12bee3a8813515f60bb41738d070e861d5c684873d1a1b301409a87571a161d2c1ff874d0e8e1c6c4e382a90e7e062c29e88b50e81342e1a488dc9a1319a416d8c3d18d616244eb848718e5341e3078b070ea12bee57d87509a0b2f5465accb50541340e0c28bd509e12bee61b82ed0e361d1c3a687430eb21d0430a8b450c5a312c39e85790ace2bea07dc0e101f534060b98aea993f0d4c64f4cff83621ca267ec25f0f2133ee3b282d70f352576526895d0ee109de472897b077610d413b4cf9889e15ae2bf856b0dbd33de5bc83bc99eb015c0304b79973a060c0598b7899e706744654cf181a2045a66fc58d0be9337639481b10f51336e015842099af09541de4af587f6163457a4cd386da037265bc17910b5317e2c58cd68edb02c43b64c3585ae27b463589d696bb03443a44b358c161d62355c039006e13f2327c6b90e2504d609a86ab166a031c3274b3585e20bbc09a860f018e29642078bd3134a039c1f046ab95fa04d2073c601150501761788ceb018204c44d586ab14ae017407b80ff08aa039a581c339067e148c278464f826a296454e81350c1e337465c8b07096217dc66d41358c1e04d220ec34d0ade10720a2c2db05b21d7a09acb070962172409a81450c9e1d0c310874d0e3629fc325811d862a)) (q (ReplayFast.packedGroup 6 0x1f0416b81b1075620040688728913f04c405f893905460c6c17882ef052e0aa444f80de96870bb4177881b0fe61cd45ce8a57077a020c18d825d17152cf61fa8b9c95eb1854357cc3907ea1aba468ca57062a335c18945258ada149427647e7827a010426080930389152e2a58608822b05fc08a47e1816633a2103cceb16e504562ba8be4821b061429587db17d2338c3cc8b3d03621d1448087d31686043463c844b091611e43f087670c6201ac2af856d043a20843ec410d8a562fa43cc81b1030a24043e98b43167a0454225810d020e122c23c87e1059a18c410388d0822b2fa43cc81b10ece04942958185167a2fa43cc81b500d604543f384ef0bfa2bd431547e781d201ac2af856d0fb220843f3822110aa078c3f0808107fa081257ac1850a562cf45f4879900d60454074801312022ff439286ad15ea05dc2798b5f0d952bd60c2852b167a2fa43cc87250f9e1f242b686290fb20a8468181cd068a30e465b8af50fa931e60d88c79022d2cf65cb857b05ae1e62400c14b16791f4616b88010fa1346e14a89a51a33186c14a8057115e2c7431683bb0db6139464fc4370c1117665d585d9189624ea46dc057052a18843044553845e006446d82bd0c92154c0ae80a90d790d561aa8c9e998f331c3cc45a180322e6227fc5a1034213fa0e1c2670385345e2da859a9517010c545495d92ba1f6267ec55f163d331e2c38cc683af05cc0c5889b03ad338e42e87b0999f324427845218a42333a4aec799113625725eeccf50fb925760d882d717ba25743b34cd983ee226c58f4cb7945a1f842c28cd9043921a630b886899631b343714ca18592090c32a4c8b880617ca63fc2ed04ed31c60d8874098c306c43d1839a84ef1854307896d0c920c4c47285cd04ed24de30789371669307e227845f0c2a25343078c1f175627f41bb84b506352cd659a8a0498b7182c50242fd85fa316a090c2f5057a04843254c518e7e0b7c484874083fb07f42ed4c4f975618cc604c45f12752fd614a887297bf07a41ee821c94030b5c43881e318fd25962918c8c926f1d4c3a687470e362fa44b287410e8624dc30088cf1872118c0e6873d002606c43a449378e361d1c4b2874317d21d0458e874d05420a8c0c789e102fa24dc30c86150eb6280442d87e918c1280605880bb016e1d4439e82d703621d244b5806b1262322c0064937987218b449b885e92cb015c14a861b1402217443589650c5a063c0be86a5126f139449b4bdd83622d0a5ebc833179b01743ad4bc98ada2fd2117c2f3057608bc3244bb784b6338a5b5c6470c9a08a45b54b4381a21d9a582cbab1745069e0d38c0893e704fc25e8123155a2aec4f94399869214a449380bb019a0f841cc4afd8af62412547c25719f9255e1458957029e2c12506c52b030a2c945b34029832a00b401482dd021d27e60c281c4939b046c06e49b5876e13b2388c3d90e2216aa49bc0ad0c1121864308189173922de25586dd166624dc4fc8c70876304fc18d825d049e219c5d583b10d0e0be443080c310d50ec609f812317a20ec425e88b7018602cc2278cb6930701744188be90f4925ae16b819300d631f41ab804f010125760c9806b163e2f144988585001924c623c8bdc8b230b5c03580330b2207a410b48eb9a2e0a8a46fc15700fa09fc00545738a7a0ffc21784810ae5142e0d7850a9183122c23c8ca6917f24ec30c8ba290c3073443048b785422e74300893b089e18ba430c2a30166317a370c18b18a115ce469898287eb063c5e643e188b2113420a814486df00ec06d416b822a025c088412b840a2baa027c04f032600ca02ec05d02d61ffc413873b06de031c565879502560f84422412b80ba05ac095893110760fcc40883ff0a7a22d459187ae87e70d2446f412b80ba05ac3ff88270e76211c09583f5108904ae0b5805d108e172402e816b02561e543ff88270e7622fc42083f311ee2042095c05d02d61ffc413873b06de0c541898aef025609445474503844e0c4a0b5c16b1262140c65088368a0705ac2b986e1018e12ac32f88c10a06091c430842d0102100445b896690c326943038c4f10c11b861b7873910461fec5eb416b92621b842b988390cba1fbc0638b9b0106259c2258acb134a24040c7818b02d61e9c51c895c90cb020441489cc8dc312ac3318bc9176e195c2cc85b90102020c18486e1140e1f02370c0c700ae144c6628acb134a240406d818f02d515ce3708573126220dc3f788170e660fd22b9c6e1095615cc43288eb196225ac47e856d0bfa3344276834915f925ae3fb881f07e62032432c83d10361cd43f983f48ae70dbc30884db0a262f7c09586ab0626312c432856d0ae62c2c6688ab090cb184428984db0d561fdc40f88be8dc3172443289310fde205c39988bf106a0fcc4048b4312d50fce498836f069214a4625898708ca0c5458e813b127619f436886e106c60fcc1ba48bf86de184426d851317be04ac09d831317b22a3a432c663117e0c245db85b909562ccc0408a0d17be0494432844b115e26d268bc60111f934562b686329a27100c4894ce18102214c2df8654960b214c5824ca186de1fbc40b873307c130760c589348d33116434c4bdf86de0c525ebc84307c30c4c12a831502560f821fac36f07e927e633189f895fb0dbc18a812b0626200c395880d04aa) (ReplayFast.packedGroup 6 0x1cd4646863109de006c22f8b2101661d520cbc19700461446475883c832f0184655882c80c3008c41e884b1a62018422c841c80c3008c425883d1612293c69889ab02fa063c533881b0fe61cd40308bf316822d3a030ca0f0ee620fc2078057096218fc03082e102e6062c3d481850f1e09f44a1817d031e008c4258197107a206c3f9873509d6139c2888587193a343c3e08a1b0ea914465078773081e015c258863f00c20b84011884b107a206c3f9873510f6086469981d90f82188453f8a63167228ac2884a1b80ae188453f8a6316722b3c521813d143526ae011883d14ce249c1a689aa9613116c68a4a4f949e1d52583c19318f9293e011883d1096283c3b980c7160e293c41f4b0788b62bc62b68bfe949f210402e87d7018e0b84330863d0abe27fc0c587a90416163c64e84ad14c2293c32b4acf8d0e2b3c4454a0f924a1d52506cd2516fe2394319845f0dda2bc24b3c2eb05d22ea4457493d85ae347246ec255062224f45b8844f0246222a320c0cd11ba007415444b989120caa24acc5f0bb1065e011884b092a065c05884b9108219043c789670ee6283450787c0941b07dc41682d719ba1d5402e87d70202152c084866107ba00bc41f49678c821e3c0cb882d016211744ef4641832e034c25c8841032e20b424a875500ba1f5c13e8cf902021e244dc8661107d12e60cb882d0162015c011883d14ce12540fb84b10c7e01844b38a0d0c8212e4260845d0ee626ac0c2878f00ae12c458380b114ce008c41e881b0fe61cd447687c1052a29fc3aa80df17de290c045826a9357206c3f9873514d2249c49d834f16cd12e60cb882d097202c425984190c0e26aa567c3f514d126ae4d5882c941b065c41680b1097212d420c8607135726943aa44b992ce065c02b882d0162008c41e8a6710361fcc39a8aa9135612e409e87548973289c3238b6b12aa12e42ed49ab804620f40cb882d00ae2aa44b384b10c7e01840588a6710361fcc39a84bd097e11741f68773144e191c310861d0f8224ec5068cfe92cf02c4567875490930fd449d4495832e20b4011883d0162206c3f987350f52125469a8b591092308441f8661108215c43aa805714ce2b3c5848d3912ce168c4d5868692cf174c25989669a732aa469b4b0980e22c2269bca2716d6175269ac0231095308622d8978892b008c42587a916b2065c41680b110921254568878e9093015c011883d0f5212c440d87350fae308418d8b07103a21244b3811b05f212e411a85da892b065c5ac87c101a60acc03f410981a6040408480d507ba00b424a8330820304045004d2b866a0cbc141854c99ff23b43c74197832e33e63e08b59852a02c415141978162008c41e81970f52182c41f857516b20a8a5a1c2fb19f1065e09587730eaa2e44655412b81a233fa011c81b0fe61cd409587d71a561e3c0c28b430cd620fc5f48beb0f521dcc14282dd10ba1f04011880b073220b40cb855f1a02347443ac1b105ba122c23c8729193a01ac5ef41978e6a04ac3eb8b431a561e3c0c2881b0046202c295866b107e2e340bb84ef1a4a13745be8bfd0ea9008e695878f030a04ac3eb8b430cd620fc295885d0f82206c3f9873517d61dcc5f487a905ba19944208615032e0a9405880230abe16142c6862b193a112c0748a010221008e695878f02561f5c5a18185103619ac41f87f30e6a2fac3b98be90f5221743e081b11716008c43d419783621e3c0c2860509de157c57583ab0047065c01188749a670b7417e808096872d0c3e082951a5621b43c74d31818e1d525a1c12b0fae2d0c1698d3303da04ac3eb8b431a622d0c15b812b0fae26dc64e8d350b12311269acd2b0f1e14ac41f8bfb171534ce09587d716860204698c2d3051e0524696c2fb06612d0e09587d70ee634b416a8b43107d34b63b98d2d108234ac3c781850eaa300c41f860b105a11742484d2d82561f5c17f8a9e9a5704ac3eb881b0fe61cd43aa8d2b0cd6199441f88410d5f18543f086ae9a5704ac3eb82b3051634b4199833505f61f0414a8d2b05421dcc0c582dd0f5134b609587d71a5a34ac3b94d2f8a522e5a695c75502561f5c159828b172220fc60c8d2b0f8134b6159807f11ae1f045fa87a89823100c03e853d0be630446894d2b85aa306a693c06b0e5134064388a0103c6040c10e4c1f852a0b025a6c05716992c164308b0496872e443aa412b861e12c402b812b0c7e0184655812b0eaa219c39a87f31036227c3b98a110f8225ec4728c1f0abe2d0c68087a88257172440d87f30e6a21043aa805d027e24bc4168315063602fc17382290ee604ac3e08a9b10ba349c41f83b11a53091464dc6bf16f21a1a095c75500ba20b4420881b0fe61cd409583b1195504ae15b87a91716337464d81b105ae087c2c683fd02561ca2693c65d091a28e40c587a899bb1ea40358cdc9a4b1864227862a9a47008c0534ca985fe32a2690c4890669347e1a284f295fb14ac57e4d1d83621ca4678c06b19e133e6159891099af309441e454b85ae2804089441190d60a5431783bb00ae081c208854a993706c416b830913da31ac64d4cb78c5e33e43164afd83022bf263cc52b10361fcc39a8185172e15ec3d48ae505422fac15487c1119e1dcc058844b0fa12dce09f88350fc21dcc02e882d10361fcc39a8b73167a0ef25b9c48105d2))) (q (q (ReplayFast.packedGroup 6 0x266c3ec83cd041226fc462875718d22e443ba89b710e22b6c008802f079233c441743cd933631a42af87ab02de2564159879102fe0f345f28842879b266c634866107e2212c32a8a9f0c1612b43d486370d3e21c456d8a73079915ae2d0825d162907e630d862d115e07e421d856a8b430a54150817905462a6c2d082e9049e0c4a42ac56d105d041e16b83bf079201ac08383dd0f76088442a81e3040a0202442c3571925220e2508a8709791f463a486dd80ba1fb436e860b0f051b7636e86ef0d920cdc39746dd80ba1fb41a183a70e2e1f4422786dc8fa30cdc36487e1167a2c743778c0900ba1fb41d3871706861b7636e879c8e5f2c743f088cf0c5e18cc15081f10c321cba1d3c05d0fda182c307805d07361bbc3648337074a0e9c3c1861511ca23f44588957163a15e42af897b0fc20044382871908962bd43ce86db086a25b41768a2115d62e143e8484f8a721702426c615160919662dc83050cb1125622d856d092a17fc31544f589ea3042121c4f50485008e68b8022909713d4650484198ca008a41fcce10045142e2858022907b13d460548359282008a416c97d0045206e4788022901722f4011480191ea008a3f9c8ef00451fc647b80228faf2e0401141a98352008a3e0cbc100450e061c080228f532f8c011423d89ea08f23c7c8f300451dce56e80228edb2f1c01147559166008a39ac9cb00451ca659380228c9f297c01141ad835a008a2f4c9b3004517064428022836706cc011436586ca008a2dbc5b7004516fe2df80228b7716ec01145af8b5e008a0d7c1af004514e629c80228a7714ec011454389ea150a29bc537004516d627a85c08a1b143401145078a0e008a284c5090045141628280228b5b13d442545738b6a008a2a0c4f50a8114fe27a853e86cf13d41b34511909e008a24ac45b109910462298d0887e3198445043278a46176a0f8c0c303e107d63328656833301745024197801e07d2095c64f0b59045630d82951a1618b406682a102fa1042084c2a3019a02ec24a4023821220b465581150fae1d54011883510361fcc39a8197107a04ac3b983270cc60662193c109105a1cd43f9881b0eaa04543eb812b0ee6008c41a8197107a22dc0ccc89f108104ae0cc87a9064e04ac3e0432781e20424011881b0fe60c8e14a8d19054106660cb883d022a066415a8109105a008c41a88b1031615ec4208b970cc615cc294880a82570adc084882d004620d424081f70255065e084882d0eaa008c41a881b0fe623ac05f877309022f245f48d190f521f04095cb8b02560b5c4004115821220b40cc8197107a04542884197804620d41938197029a1dcc0cc87e506460acc3c78755017e306415487c102fe23143d44327821220b43aa8023106a112c23f8481107e220c3b941978eaa008c41a8109105a19bc44b880b033210a426c83e305661e3c4cc804701b61db41be410987e220fc3aa805d0fae031c0cc8023106a282c43587730f82053416981970f520424193802e832f1d5402e87d7033224040bf851082131d5402e87d7004620d406383f1107e282c3b9814d10d61f04085840f032e04221f8c3f10eaa01743eb85e914762c8c3d445e9804620d43aa805d0fae19b40638199107a212c2f4863d0abe27fc0c285108bd30b7c43a87a887e31d5422583f08a230acc3c741998eaa14444168199159a1e3a288c023106a0664305883f18f21e3a08accab10361fcc39a811516fe1ea44f487c10a221f5c2f4877317da1fc44d4893a8bd3008c41a814d090224f2288c1150f521d541328ac5110e2dcc18d41998eaa206c3f987350bd220fc0cc85c910962f242b6818f02fa18b42fe86190c2e1f842768633076e216a0ccc83d0bd220fc0cc8023106a144430a88b48a2320f428887c10bd220fc3aa881b0fe61cd4453855f0af61ea414087290ee6255e05f85670af21f8415182a9052e063c42d845788ae25e2394c1b105ae2c7c39448a78bd218b441f45118bd220fc28889e91079144628887d70bd220fc0cc8023106a229c45ac8410cc622da453c7f318fd17a630581988b8f0bb42a945118a22008c41a85c704fa17a43e082d1066a0cb40a7854c8bd31d5401188350a22171c13e85e918321dca2f4c14d1695171e28887550f52171c05f877300fe2fd43e045c78546144430082950f820bec2e38333065e0a2c16a883d0bd220fa2e3c2950f82008c41a8c490fc9066641681990eaa01743eb8511804620d4336866f0cce20fc66b88408333144441f875500ba1f5c011883507e6202c4d5828b07fe14f42fa88b51802160c29e828b004620d44ab8c110b8e218c453891117e2014c0cc49ab8eaa01743eb883d109626ac43a827d0f5114463aa80c70a221d5402e87d7051626ae3aa805d0fae008c41a8a070f820bec62487e50665042608b81090a9521ee18186610cad008e01187548aa718842a9487590e6062c2b8898a80c30bec1644023804620fc64a88750ee625a40304875804620fc030844b091a0fc4416402380c2112c011883d10ea1f5c09f886707be0c6c4bd8255174a27ca43acc53105a01842258023107a2e443b988af0c661f042af857510ea1ea20cbc1b11a4d0186030882d1956008c41e856d1a4a206c3f98735032e063c0be8b7f0c66117c42d87e10ea9065e011884b107a065c2b68d251036) (ReplayFast.packedGroup 6 0x1de0148147027e0c6c125886705ce01dc0b0833d067e1ffc46d88e50f66157c5f48339067603c43cd8cfb036227b463583a7001a01ac58f8c61110a1e0421583e30a560dd43ef41618052051c09f8aad15760c6c433822902c2060c178884d1a51060e0148147027e2ab455d83b1030605840148147027e2aec556831b10ce08a4694418382c221140148147027e2ab455d886705ce01dc175812307621f1c25f87af05ae06c44f683e318d61b7462a806b0b1a22120b0c029028e04fc55d8aad125e02c418d824b10ce08a403b86270b92097c5bf8265103a259c0b087c70f5e1e5417c81b1139a1b7401d81930b21058609f8aad15760c6c433897b05e22514472414780ee1f745ee87cf00521f243a286150e4a2c143f0897b11ca113c1dd8147163a21220a3c7450fc2189c086877f0f921c943e782a10552338c14b80c312ba2dfc42d4077805201dc3bc876500521cf43b5871d0d5d01de5c88c030eb500a6191878d005206140c1816100ee168441b87a7102e1fbc399882b0ee221743df87d705ae237c460806b19e224c40a38ca7104222144a080a302ad060e19180b115961e320a3c5a1106e1e9c2c2858d194d01de191878d105a20243a9804701ba0c8c3c6807703421d4c40b87ef0e66051c67b87d4828f1ccc40b816106461e342d08517105a20243a9804700ee06844be851f0c2220dc1878665107618545438a85011e27e203bc3230f1a168441688090ea6011c28f81c10a421e9c0fb88170fde1ccc48680bf0166060c35880dd011e09bc03b8251028d09be04786c1077a09ba4bec0bf01b5145e416880909b60c8c3c6851702c2168441b88170fde1ccc3088543030a295462b855f0af2159c4be81c50382092c0cf85ed0bea16643a98bfd10b610cc30c89991076191c21a872e9333168441b85b117360ff4653497d86461e344168809008e1d4a416c3230f1a20b40588aca909702fc154482d805210ac191878d02c200a40c288ad068a108455982a0905706145f5479d99e20bf443845a186461e340b085118ada149c09ac185172d00a6415884b02c220ac014877108ce20b441b8af101821d4a014c9a90f7e1e9c0148baf13521efc3d3813510760b4417f89bf0f3a01ac01485a103c607a44be81610c4e082428889b71385168616885a092fb0b4443883dd18d900a64d487bf026a20ec3d382d105fe26fc3ce8029041e266a014c7a7005a0f7403582d10646340408b8029020e2662288c7a700d60b4408b854b004203a404089f5194d04d6415882d106e04d43ea81610c7e1e9c313867112fa1dc41ee83230f1a20b441b853113521efc3d382d110561d4c06382fb06621444680497d92fa05824d4c82d106e27a40b0482d90561d4c02e882d064626843c6482d8f4e20b43ea82850ee220ac0b08941165d26663d3810f17be32b2416c82b02c2119c3a989bd02c120166898cc9105915665e1808086470c8c3df85590ee2058440b87ef0e660a5430d862d054615e42b380c9016e21745f6880492fb2d1441543238ab225f41918152914730ac040432386461f543d382d1056609f417d832d106a279c2ac877100fa025c3a980bf133220ec33288a30b6a239a4ccc1610f4e0c8c3ea827d11ca157c5c3822092fb0c8c3ea87a705a209f4292832305f61f522acc3230faa15643df897d0f4e06c416e88711402040c583879c92fb05843d381b10faa0b7413e802f10561e740c9806b19e2085c0f488c092831e9c16e8d01140216342c28cac8ab305843a980f1102e1fbc4bc452585660caa1dac06710c50c8e1da875282d705ac1014115822a0c8a1dac7a7076a250402e882b061e1e9c2928837050225f416b88df178a15624bec94101e2058440b87ef0f7e25e668d885c91bf1e9c0d8879c8ab31e9c03580d1163e085c2ac88c1194e33c449888de8a4b058440b87ef0e6614941b489718a4615b402e8bc90c5a063c0be85fd09da1f8439783b70d9514960b088170e6620245e487e116fe23f40be85fd0c322df4292495f817e0a8c30089570c5925065268771127b02fc06c43ef875e0d4465883ee8cb7090c32d48fb93a6018247bc57b12e506ee11881ba8f4f05845f487a691eb06bc159897110c620d2479c2350b5523c62b9865491df119c31948eb8ae6194a45ec1af0f81228615988a0916b16bc2ae48b38a7219ac14585830b5e17b2453c1e900c10ed60c981910f3904a626d805702520ed41748bd9062520e62b98a6082c332bc41c415b8b32056c0b084fa82530bac0948314907320ac41c884b90961f523a7c5730a721d3a41cc7531056031c1548839030a1e32288c55f15a50dbe1b78510910f153416548398ea620ac063888710720a8c15982950f7e228616a82fb0592348460d8893846e23ea443c75310562b3441c88870faa2a84449882b00ae1e343a980c705660a8c50386050f7e0bec41a82b10a32167c56c4897856233cc41a48879056212e02e87528fcb2d040668b2087e3010c4af4239865e08e447d41e183c20fc23d4c1e70362301a2c9c1f70b2516861ee821687e3182c421855f11ca21120f0c7d90f860bfc0f043cd88b618ca0f0c7d903c20b4c3ba82d510861d5c5c88ca9106d07863ec8c6903360f340fb81e1108621ec2238a3083c31f644cd83cd041223140f083f1106d07863f281e087e3)) (q (ReplayFast.packedGroup 6 0x81a47cc063189d176603185d891cf018c53d48df80c6346a46ec06316d523060318a5287c3018c1f0485b80c6216a07dc06301f5051603181448d2b018c34a48b780c62e0a445c06317290ef603183bc8bef018c2fb411d80c6047235fc0630d7d21f603189c690c3018c590435b80c60d6a17bc06305ed050e031814290af018c50840f980c603e22fcc0630bf121360318bee84d7018c135483b80c6317241bc063187120b60318b7c904f018c5f5482380c62db240fc0631745205e0318b9880bf018c02f46a380c61a8a409c06315fd20260318aec9007018c542480180c6295a3f7c06311151b6e03186da8fd3018c53e439780c60e5a33ec0630cf91a1603186848ddb018c37646df80c61b7a345c0630d15111603184448d37018c34d407b80c601ea3f1c06312751a1e03186868fab018c3f442f980c60be23e7c06310f91f2e602873d018e1dba3dfc3fb09b11e9e14a87a68f73031c15243918cda0e423d0cc050f411e9e3de80cb0ec11e863b789a50e791e3e5168787801e00343e8476b87ba0cd2397c4ab11d51cb63a0805d0f3112de200814f005111b61ff853707b30d94216838287a712ac213406380ae018a07ac5370f1d018e07a83d3103e12dc0318801104d018e031846c87a7018c41183d907a615b429185d28d6314dc35846ef84f217ca361c05501011ac61ff842f094e0d943b98355070503d607a88028d5f0fec23e84ce8a431014412451786ca2efa1ebc4d30146133a031c4b700c50f562558b328723120c31e438d87fe17d203cc265146901ce431832c80c7018c357880280c71cbc18787e307220e3403c80730e5a0f5c1ec83d300ae0f5435887870a2e19ac555866d103e2c3c22e853108961dac17086470bb61e34310824b04b6157c3dc87a1036234cc3778a09005a018a28bc0570a42207c3aa88270a2e1e9c40a86c28f4f14dc1ff842d09b216860a78081102a16dc2f945178a6e112c587848307fe11cc2d085168a430f543c386b107b20f4c29885d30bb6157c12d87a105be18f422581850a411e365858d3686e308a41b84789861e2cba117c621045d04863108120873303d41cc4771861e1e223a9c30911cd14b607a852c8e9b00dc5d847358ae22fda27fc51b09fd1cce2b88c1c8dbb0acc69046598cca196233cc479165519c623f89dc80ef19ac03b44b1896219c233ac4b10ce910c6258843082a712c40a941578962055a249c4b1092519de258867689af12c433c44078962101a0aac4b102a912be25884ae8053135c01444d189a200a226ac4d50051134e2698028899f133c01444d989b200a20a7c14f0051129e253802888eb11d4014447388e600a2238c471005110a62148028899b1334014442d885a00a2264c4c90051132e2658028880b101401444c5898a00a2200c40100510ffe1ff80288987130c01444c7898e00a2254c4a9005112ae255802887f70fec014447d88fa00a2242c4850051120e24180288cc7198c0144481890200a20a5c14b0051121e24380288cdf19bc014447f88fe00a2334c6690051197e32f80288ccf199c014414d829a00a2336c66d005110be21780288c1b1f2c5e188708b4316bc47c40778cba19a403b452189221d3228bc00f001a1bba1eac0f5100612dc3f840f581ea14bc58583d50c1a204a1eac3d507a6148207ac0f5005216843c384b7103e14e436e88270ae6198c42b8733104a1f3c33188b70a2d1cce331857317651cbe3e7874d00ba1ac236ec05708da1abe1ea83d30a521aba358c60b102503d62d0878700ae12c407a863f00ee1ac440f828b0d8711b45418cb9155a19ac31082e7024a0cc416a87b88d630f541e9852f08da1abe1ba860b0692204a07ac6af10260f641e9852901ea207c2e9860d8ada182c41140f5904e16843c380f5096e15cc14a87b9138a142a07acaad024a0f5c1e984bb0b421e1c41386af102603d43b5860d0f9e2ad43a6460d896e14e4145860b0f961cd4411860d0f711abe1ea83d30a5214822d0c3d507a61d3429a804706f514861a4837481eb03d415144b789b6015c28984b68a2f204c02e874c896f0f541ec84f887631d943cd8cfb0362161458f8336874f04fc5568abb0e5e04fc55d8aad0636219c114845f089e0c8c45f839710c21b0c1abc24504d90c8e40e844f08be04fc5568abb0636219c49788bf11ba2ac40618691009a2732107c44f08be04fc5568abb0fc2151c19187b3041e22fa191c0570c360a5442e8a811091097e611882e841f1f8459e418383620b5c1408b1f0db9051e288884680ef051c5ee80771965051e01481470306083c3bc80bf125d083e0c18029028e04fc5568abb00ee33d4305820e81cf04fc18d8867045225345568abb01cd083e3bb87fb113d060e0148147027e2ab455d807704be211c3fd820f129a219c18d822901cf060c073420f80ee097c0148057028e04fc4238a710f8a017441880f10f5a06c416b83a700d60344498832302be2ba4678896b06ae1e4c0ab81850a5602740518033110a083c2af858d05922e34485884305ce12da191c07704be051c42387ad005204fc53887c5199627b212fc14700ba252c3058cf4830704fc18d825d155a2aec49780c3182e2e620a3c0770eb21d6c3058d0680ef051c03b89370eb505864bd844f08be25344fe4077828e017403b8cf51065) (ReplayFast.packedGroup 6 0x2742f88c011016157c29e84db0b4e16943b484ed068e28da1f3c6210c1e192c24e86490b32298c38e8765148206bc53f859d154a28641f387c116d21da20a7c2b30cda053c50643c185660a2c1e0866f06590f06337814e8113036404480da843f2e5c2b382a1179e2dbc031420d831615ec69741078cde2242080c2b3035e2562016c34d10b5008616888a705a2041c1ee820d0202008462a80e90a96019c4434021836201b438b802d0f76008411081e30782029c040420d820e0f740d882d1139e28040a68d0110e2040c3ad80e903c61c5c62a821f0b1e2114423879d145620ca083c107079226dc62a4107820e0b441ee8a32820f0bec08382d1059a0834529410781d2041c62a4a5385a20f746808a52820f06c4083871694a706c4087802d0e2d28ce0d88ab9044128ae22d80c70ada25543874187830e28ca0e1c0410385259e03b896714561f724b3c96719461e524b3c9670eb528ae515848d17ad28ae5158c7305c229363058bd70fb9290e3ee805d129528ae5158a430f2928ae5158a390f5e062c5268a4f90ba1f1a526ca2b05b618f42af85890a5631540b580b115a5290e5218ca30fb9290e5e6894a945711ec564467780ee19da477c62d0c0217f430b8619054613b431988ef016e0edc41686ca9437209c4e3c5790ace2fb44cb8848934f1ffc39d89570eb525060d6808090af0aa405f875a9073218c4d38080903312043bc456b8afa15a42b545c78a7228aa2b5c17b10b50fbe3768c2e874f007400d82a8857b33ac66a42bb99d6312c31789870c66233c30b83b910920a820c1c18b179d057627983ef0bb900f6133803d038904663de81190ea2060c41787310fd62a6c42e87e102ba0916174820f87ea0ef440c868682bb1f8442e87310fd60c4c18a825507ea0ef200cc29505760c4c18a885d10d61f84112815d077a006442f41838e621fac0c182bd0e621fac3a888390ad61e94572899913fa1e2a0c1c1831066083c41c857311e220fc1738405144625043d289990be1083e420878a8307083c418861b0b92015c17686490306286a107c6270e5e20cc4e38671183228120adc655080a214a094c5b1168d04663de8ae502b604643de829500ae1cc43f5878b0a26136c151885d17ea083c40387510252171c41941298a262fd43d2885d052a0a8c39887eb0252045458e83a682532a6c059801909b61dbc4188a4d154e19c461d813f02520c52107c7510a7a1ef45fa87a50502217414a82a30b9209144cc85f5071a0f8c1fb813f098228741078a4c857b215c419415b8f7a3014435412980ae1cc43f582e705d21a6c33f815b0ca9046641787bd148620c414a85190546217400c87310fd605f415e8129023219c41758751102e095456b42bd84d20c6c09d875082331ef4417885d03161e940be84db148620c414a85190546006439887eb02521dbc171820b0c7a157c2c784ed143a10cc08c8623057a1f843a842bd8d4a216c54d8817075e09542ee4119852a015c08c8609015a1a0c33f8c1f057a08b434d4a4d83161e942258831052a015c39887eb0ede0b8c105863d0abe163c2768a1d076e10cc23786f50dee0fd434280ad0c461822521c7bd13d220ba518c14b010112de21684b6945716bc508c1af0a0d13d62398483143912de25584b714210a3614684f4943722c43d24a118cb20202507c18d069613c20a7c863029e1b72506c48906590bae1758b5694132c7436f49138502244a4fec573103509061108219012e09024fcc42d099d2776307896c9397053c04049c58ada18ac2fe841a848b10cc187882f048a0bb460c89c50ede20c423d89c6848b20bc41988390f4a0a5402b882f0e62144c26d89cb027e0a8418d818517b22a6c12286be93971cc43f589cb08e611d441889570edd272e14a87eb054230643b78aa711be20c24e3c8310e621fac50289dd0b1604dc3d289c70ede272c2b58b5b0f7a02c40b549f5894e133a4eec8310c7a272c4e9c9c70edd272e50287310fd60b6c17187bd0ad61e924e3c7310fd6227c50241378b1204da4e2c6150fa6239431783bb0c2a183c39887eb062a0c4c0478649150e152411587ee8de311bc33e86f0938715ec4f749bd85aa07b404049b38abe162c60987a493570b4c0a6833093530bfc4be49998b1a161450e438d8a7a0e324bec4ab0cad25e602a81d29283208413c87a514461e2a2fdc2d11a560cb40a7854c8b43015c1fa84e50532182405682a2878b078c3fa82c50102028c04e820500660f1411043c3836217ec08b418380ae07dc41787310fd60c3c50288e50abe16841e1894105da1e2c3b781830f7924ee38685a88b4318541898315011e08ac543893a87871f4c39887eb078505ae074816a87b311cc241878e87872bbc5bc880087130ffc2d0435d87fe14dc21683650b420f6426c838907860d722d0c66f0b4125c623e847118a91ac61b286b1177d259e566894a917f126c28b480386a21b343f140898112200a031c063117d058603181609093018c424482b80c620aa137c06304dd0456031811492bf018c4bc495d80c625c24abc06312bd042603181088253018c09447e580c61f924a2c063196d250603189569277018c64d489f80c6227a468c06311a124de0318a0c858f018c16341f980c607e2485c06315e915ae031856a864b018c192420780c6))))) (q (q (q (ReplayFast.packedGroup 6 0xac40ce816f037a2b0c2a381750fc6216c0e6840b015d1e963828797044a01843cc879f065612243bd824b00ee33b43d5479f80c221c411f89588f330cb4197823710e11c1614a82e505460d5e063874085cb0d5c17287af044a1b1e17382fb0f2e0a5402b879b0e4221742a9886a8a6706bc29d880a85cb1e9452f85330f560d5c3d78225061e1854363879911361c143cf82250566189c448866f1402312417248918f361c844ab4705844a0c3c44d87ab05661d042af853d105a2e443af88ed12221e5c382885d00a6075a416c66f07191e661ab87af0a661eac11287a50f361c843bd8993105621743af8797136e1e64457879f105a10ac44848af8f2e18543cd872112ae089433789ab049627043a047998a66264c3bd852b115e1e643cf48af8a561c841b48624905b19bc0a684810f391e663cd87210e82011c4e081c1033e068448680dd018602cc42f826e8d8f0d5c47287ae8a670d5c3d7822500ae1e9453987ad0a4615b442c89e50f2e112c36381010ef6264c20d8b8d0d5a18141a282a50162108429984288d8f1854112830f0e42309c2cf8a6b02461b1c2ea85d304521cb6049826a8cb3185402b88590d8d10960d789da86af1e9421283570f5619643cb89e914bd196611283030e8223b4305875f0f5a2e44333897c86af10941ab87a48a6714cc3a043578ef60d5c3d545338ef61c844c9856d0a6511ae11285310a3204043bd44258f4a1094235460d8cca19644e584d48bd320542f8450b8cca2ef2235c60b0f5a08943328303115616c4512846b0ebe142c5c887408a1719944be446b875a199447884db0f5a18343cb861b052a015c3cd8721054618b42b38609015a217445784371091109611286650606027a112c741044a1e6429581850f361c8402e84251a06189415083a7008e27040e6825104de0372212c79900ba1e9411283578c162832112c7210e8217a43cf852914fa1eb458e87e1044a23f45e4856d0bfa18640be882d09d9089611287990e821cb42f4879f14fa1eb423587af06121e6c39080570fc22cf43868b1d0a521dec3d5890b06ae29ec2858573084929ee26d84fb17b208c418946d9833a1b640d7490b94f616aa235c79b0e42015c3f08b3d0dea14a42ec861511ca25ec485857908d610d4637896d077a0e8c4004a7d8e5a29ce30587a48bd31cb43d28a5f06d21cb43a0877b0f321e6c390895d0f5614f43f08b3d14e60d5c2f4831315ae0b9c1778a2b0f5d17a63cd824b0452219c13b83ff0f5e198c2f443578d821d043cc8721077a0d5c18d4a7380ae1f8459e870d163a0da44ae851309b618940c7817d0cfe1acc53984fb0b3229ec1de85ab06362394485824b0abe0ffc2f74a7b846a08ac1894a73834608c42814a5f8c161eb2367c67f0d9e1acc504c36113a313e427e823303451a0e3f0874d052e2eb2312c2a1179e2e5c14b8299074e3242112c2250e5a1e92112c7410c16274209dca9b052a0a8c05980c3127200643128315062604ec40b8683044927463d687970c360a543cd872113a230644af49d1854205f4151862f13a2117c2278a0894af08a40238263139a0be2529c42b084128ce331897c9457198c47849698f4a0c3c08587ad089625a43af847b091e121c5128a2b0e81050e24e861f157a31bc0438883028528ae51785470f361c84063849114ce1a64424496992d21e92448c365112114ce5fe85270a66106c27981770d9618140f845338ada14cc5fe8177171a29a4692882c941b14443d641b7836e175241ec66b107922063328880940319bc4e58332938f218c18f828c90730acc41c496f86560cb425889ca8c6b18d41104891895e109a172c333065a05341724031806230c2405c2b310c612244b742bf895211cc26a42b982e6347a112c2250572180415f47bb96820f8232dc30905920b2c548865a84e309c45f346cd8332201a0ddc1bb108622441a8c60b105d06ee448882f0fee1cdc0dd880b0f220d445f486010c361eac15082a30f8605cc05887bb0eea118c4e3863286a31cdc3fb81bb12ae224441b862f0c5a1b3422f8351140213a45ce8756940316845e74351874e0d424abc62f0a52117c3168567043e168440f480b836a06ec3fb8737047617144058b970772159c15083a7039a018a1e9c42907a516b6219885a837706ec448882f12ae1dd424087570fee16b447b87ab12be1f0c0d88a010abe28ac50687909457224441781851a060aa41a280b1144710a421041bb94561e440dd852b0b8a2e5a0ddc1bb0f86255c3ab87f712bd06ee1878a2b056a224441789570eea120451981bb0f562cc40a580810366311a0ddc7910eae1fdc39b8a8f02fe0c6c5118ad116f2035c0dd83bc9467255c3ba8891105e034400881b10af61eaa515c891105e255c3ba84810eae1fdc4af8be90f861eac0d48a010abe283616b8b8e940318b430083ab0546052c0588b3092af1d5c3fb873712ad202e3c8823b1a051766413818f02fa202a15ec2bd0bb1273e22d82ba92d72174175817910be221c41d48a790a6195a448c05d0ead221e12e824f0d0d202e4e388ee8f7706c416b801100d625ac4988adb03d221bc10b479d885e0ffc26c45a787ba1eaa086c7430e7a31c45ae4091821a1d8a043c091097902160428087097d024604884ba8a97166404182b30e3a1d9433586dd0146) (q (ReplayFast.packedGroup 6 0x76a1f3c52f1301046e2b785610a62183c1f4804706fa13ac4e085cd1906099c5b8864d023623721bccc6f010e1a6a1b6c8b9013102d605a846510c1056e1428098825316c40ad812886c3092c12d833105fb0b4404c41298b0a04a2127c30b059108fe61e809883ff0b4417e41ef810e31bc37241d58f420a8a0d1c69f03de08fc283416785be0262005c00b13d21dda0a9c53b12f1002e39e82b317ea026413e82df0daa053c3bc81a30656054c005816682a70acc0d789110e32054c0c989fa8347148c173886301060f9a0b3c8cb033a07440ea81910e31015618781b5013205d413e8cfc8017059c29f83690a1e0a540a7811f0c2618845408097061e06d45fa809903461dd413e82b303fe0c04431800b00aa069c00841ff84fa0acc195891110e200440d587b48347184c26d86ab14c6167c53f8b7700be05d41b086d111cd059e08f8613012e053c15986d50cd60a2c36e88a5065a0b9c1808863014620f428781650ec21884325854b0c91059660c87fc823f025c15986d50eb61f1c08f896702c730643bc411f85661b544228057012e1f1c14a87ff0e761d6c0a781b50a32136c0f8811f054a05f4305883314ce1d0434c85f90c12204c31186b90fc62ca44e8411f818e252a076c0bf16b5025e15982fb03360ac40d588a109722d0c0408289065603b447d8097074a064c31a40f785a20b7c3e240ad8ad215f437640958a52283a022c045158e059c1278045027218442948a130f4a0d2c1a38339142e136c04a8163129a048c08f84bf06d628fc27c80ad13de15a4376870b11e502b60bd81fb03461d3407b86b3015602b42a786ec812b184429484db03be02540b2416389b614a430886ab0f4a0ce40b3824f04ba1a1c35a80450272284c0ff834702c61fba0ffc4db0a521844355816704ba093c3458701008a04e450987a5147e13ec1b583eb097e19142524167927e01120b2c36b09f102163058750808b18442948045049e136c3cd40458f4a0d1c1a4833909b614a430886ab008a13e427d836b06da2abc04286b3062e13040ef816508de1bdc34281638ad2058c4f741658af624140b1c17b0345021630885290f4a136c02284f906d613ec1a5834706920ce4355808502c61adc0b3860902ca0a6433f41df86f213020b3c167081a02b45ad41638c2214a426d86ab0f4a0ce41a48347008a13e41b5808506da2abc27d81630c12059c34e812f800a068a042c6e9010a1bb430b861d08de130425d812f06b6263a0b3c43d086e12ea0b1c1650345021621f84390975017e24e8b64808b1e941a583470672136c29486110d56285c0428181167e095c0de8a1509ee067c02283730ebe12fc09783170e22017c35d8ac103bd021650b86110a521e941a3834b09b61aac042839507d604bc0a083170e22017c35d849d0c3e192c18882ed0316136c0ef81ff02ce058c3048a3f086e0dac25d43eb8f4a285c18a80958c2214a41f5839509b61aac1f786b5012a1c443228643097a12fc21b836b0c1228fc0b289d0812b184429484db093e025425e84bf087210dc1b5860902ca28fa1f7c70d100216aa1f5cc3b07d60de621a84be812b048c04a84be862f04bc0a0869a810b285c30885290f4a0ce41a383ef0692136c35583170ad2285c308852909b61aac3d2833906920d1c1f783170b4a27bc0bd80850dd211bc37c812f06f212f237ccc3b0d56169434586870e021ad425284bb012b0dac4e840858c221aac35986f90f56129434d808504ba05041f58bb501291eae308812f13a20dac25f837982460c5218bc6ed0d0a0c5c38586f704ba16ac23783790fdd0fbe2bd88b11a4a2c741f743178dda1a1436f870b0dee0d6c2d5846f062e30ec45b47a589b614a40c584f08f3f113420b479b8f2e0c4a3ccc4170816102442d4797846a32623bdc23103451d7e26d86ab147e13e41198a370b561c44385849f0dd9175e47c862d18be18040c482a0814b029420345358c161f4c3bd878b0a6a175c335866d105e0fa4327c25b19dd175e3c5853505c224243de85d7105e193c4d9863d13120bec40a89d48c9f1e2c48487bd05c2193c2af8c450c7a11ec50e81ed83da26f4438828f1a59193e3c581810a6a1cc43f5875f02ee0d2c3a889c117fa05bc1268aa28baf06041b485c904b615c4620854512c21d7c327859906e6175a3bdc7d3194619ac39a882e89730acc3cf82fb09711d7e0c584f28e832134390472d94ce216a390c0c718ed17b62e4889b0a7a17b21c4c66b08fe0e243ce47058c2a23942b38579054225ec2d084e5193e1f8a363c56d0a462e7a1eac66307a9154628c888c8a9f15442a74489810609a40a083ed105222a2235c1411a210d5e65d8ce4865f121c31e42e58cda18f2163c61b12ad0a460968ab6847321a431585790dbd08de30b82258c321f8a0bac5d50e5a174a04cc2e5013208943a080c705662b2c3bd416f8a6a2afa04cc22501320c0c36387ae8133026411282e502de0a8c14a879705aa0b4c3d6816d0ebd05be1ab82e4815f08e41964099844a0b9404c875f019602bc196832f02de21ac3cb416f91260182057c2e50ebe032c1128a0b0f5a2f843364099844a0b94207879b0e421c143cb819b00c203843cc879f0656092c24482370ef61e9440a82910f5a25a43d5809908d6045c0588411058e199c3d786151622) (ReplayFast.packedGroup 6 0x111c4eb81bf0132163c1548143132906fe12d8b6280e305543a2832f0c1600b43ab8b2d051a071c0cd80e10ea21cfc3a384410fd21a3c3598071013230fc327825b145215c41f685d509e605dc2d1834f034a06fa038c1c702aa182c0168757165a1d4439f807101f303345924071865e2cb439f87470e3614b43a2828d0336038422087e9056e29a40f6836b00e2020c07c83ab0e790dae347804b0d3627c44b041ed89422aa464787e2838f21743a1414382aa1d14181828d0c7a11442de887107ba0cc2016c60b02aa1d140e389e1051a1cfc29587510e361d1c016855f0b06162427984ef02ee2b4c4eb834f069a137405d85ac805b0cbc3a2836b0e361d441cc874b0eaa1d6c02b873f0a5619ac3a3863d0552112c0f680cb0176033420984df09ba050c016841686d719ac3a8836b0eb6142c4f7855f0c7a0aa4228899486d7136c33589ef0abe18f40f6c44b0e7e14ac335875112a2032c209873d11b611440f68742838f05543a2866b0c161d4419782b30516328c39e845d06d61b7436a832d10c6071c04e874b197e05cc4c8436b82aa1d143358ca30e7a025c3a1860b0ea20b7c04c80cb03160a9a146c2d518a21d0a0e3c66b051a23d204bc2d5012d05560e3874302aa1d5c3058523065e21d404c81610eb60c2416c89bf0ea22f8439e8c350e92163c57d852302c21d6c187873f056a278413289330df905560b0875b038e1d0c32e81610eb60c2432a859900460c3c02b81550a26136c3a584fb033a1bf415a827910ca14f4402817312f1071e0b0875b065e1c6c3a382950c161d445f082a30e7a02ec066896b10ba02641fa836b0eae197455381c7097219521b5c81d05d620ec12a8686865f0cbc08ec65f0cda1d6c08e874486c3129c269432f865e1d140b0875b12fa0dac3ab852310ea02640b0875b0e361d1c1738853061a0c2434a87430e7a21ac17184871462019c48b432f865e13dc3ad432f86d61d5c291860b09fe1cfc4f0832f0e960d8439e8c0505510d8631f814d05c2121c571863d11c60bec1b0855f0bba30545c483e3033a0e0426c432f8c161d441b587570e6624d451e80990abe032c16f832f0e7913fe1b587570a46182c0a78ca305be1cf404c8c050ae2062c4ff44f98a6620d2211c3d7048e02021b5c2870eb604743a2836b1476026421182d517ea1d0a270c9c70a65108e334836b0c7a0a1c3ad811d0e8a28ec04c855f0846053c609873e884719a41b5863d0c161d44143875b023a1d1451d80990316157c2b2835d0e950dae1b584230b060a1c3ad811d0e8a19a431d88150be216cc4e582ab86620aac19a436b87fe1d2c23f8751090e1cf42258c0512450a1e27f8669050e157c2c4858b0b0602644eb84a912e623aa143c66906d60ffc143436b8cd20dac31e860b0bea09e4270436b8cd212ac32986570bc6177c1b544e18ea22784150829505521d0c06582db0e79011628980450997062c312442388e613821b5c3090e862b841c6828782aa1d2a0e3c58b10a60a1c184874302aa1d2c6898ae082ab0dac0aa87590a06132c27c8745008a02642c5865709362e6c14381c70c161cf4444875086d705543ac8503099613e43a280450132162c1738853050e071c563873c838f0b8c305806704421d440b98a4482ab140c38d874702aa0c240e341558a06132c38d874706d6157c2bd809902aa071e163874282ab140c02b84cb0a3a0da426d859b0cae16642dc85b109f606741588081095a20844eb83fd187a01a42a182b3038e07240538aeb02a90dae28e84db0a2a13b43a8834510b21d0c2cd86570b32126c252836b0976108c225846308422fec08645038a0625f228dc4ab0c19140e281875906121d0c30d862d0abe140c3ac84cb0a3a1c6c3a388f70132176439e81150e860b5c18483ab036230d44cd8aeb080a08143a445038996136c28e80570e8e13e43a2860b0ea20d24255897d168213c462b865305ce05f40c2859909f6140c3a644ff88e6120c1ea89d689f321ec28584f9095a275a27cc5890c16311439e8c050ea224a427bc4ab10f5132e011874309961d6430d87f3107e173c3a288f105ce186c2b9871b0e8e1d3c39f862d062a15e42b3857b01322d1c54c862f080a0c5c22786ec8997008c265874289c3120c4eb44cb8ae629842708583099513863a78ae0899716244eb435b8cc61cba0b0c16116690c462c185890f1d058630a811d140a1c6c3a38963174e18bc472873d0896157c0b0809906b60c4418a82e705da1d0c08682d7036230d4036839b022e221405183aa8623183c18884b50c950d6e22f860f06260c6c0a084b5116e1524619416184ee18540b0894506b60c6a08ecc5b0eb2138404c8615140a1c6c3a3862f11ca112c2af827709ee1cf408e82e705da1d0c08682d7186a06c40368749022e1e8c2658884823b183c08e864a84ef185461482ef04ed13de3a3871b18b61d6450d88e489c3316c61b44b98b621142115c22b0bb90f9e2b6852307d20f9c115c22b0ba512963088946893f146c2cf83e907ca017c24f86470bfa187427c86ed16a9127e28d859f07d20fb41f284a10d46138451b859709fd10fe2ad82c885a30a141688330887b11d42064241850a0b7c2c58241065910e6007800d06851036206848319bd10365748487143d0fbe2ba85d487d727242e941db89c2))) (q (q (ReplayFast.packedGroup 6 0x14e430584db108e146405f858f0ef20d1401581c5129213b228cc66f10d614643e3877905a60f020d6cbcf0b2a0aa2083c4290b2220442e48173030a062c3ca81e304da1f74337859b07f606b462a8259020e156c10c82fd038a05943bc41ad8cde10a423884a709a6272c21383670359166e21485f504b2085c4b889f518a909b63ff873b0fc20fd4360818b030a14a418d8315045209b4049808b06fa037c2cac3450b1d164620780570ffe1cec1b486b10a26136c3f08625030a05f40c786ce8b1f02c405f881908411466154816516b6061428c82b30f2916361da87d08b0f1f842c3458b851a018c63587868b0f2cf42c2c83718c608da2bfc05d002515de3ac805d1061153e3a5805d100d152e03f8790811f015c28984db011d0f860c2817d031e136c28980570d560a640e6867f0d821c3435983a7011f0c4c18a8bd9011e2f2a1d3c8f30ef613ea055c0570a262c7426d86ab13de22b415482a10af20ce41d382970156073410385d90cfe1c343528625121629ec252888b19a502e620580b908310b4602e873c813329a4279892709e215bc1f084df0f31009e013809884830b4404c41f784820262094c1290131068e0fb81a281ef03dc04c427184e20262010c021013114fe5a380988a3b266404c43c5878a026228cc5fb01310f0e1e180988a17244c04c450393fa026227fc1f7130513de3d4809884bf07dc12f44b990de0262250c76b013106a60d48098892f1f5c04c44778f12026222bc81b0131114667880988883250c04c41ff83fe026221fcd0f0131069e0d380988827243c04c43ed8b220262027c04f01310fae63e809887bb343404c43c7947202621dacb1f01310eae575809887330f1c04c41b183620262012c025013105660ac80988417082c04c4381937e0262102c20501310dee5e2809886d7230c04c434b83ee2b52171c7f501310b7e1ee809885bb28ec04c402f805e026216cc9b901310b5e4108098854f279c04c428d93da0262142c8c50131019e033809880cb019404c41e583ca0262108c21101310826104809884eb09d404c41e983d20262141c58701310a060fb859480d701ac04c41e783ce026213fc2e3013109f613e809880df07dc037421d843a0262036c06d013101a6034809884c3163c04c419583ee06520f9c1f703e5086610c80988443088404c42598b0a026210bc58d013108562c5809883fb085404c41f985b202620c9c193013106460c8809883db09fc04c41e3850202620f0c2830131071616e809880c70b5c04c404b88b621a45018a8d0c66261c5d08c4b00c62304275834f0dda1a442608317009609440e241db88f605aa0bcc04104b101fe03f8179037604043ec41d58faa23ba03fc07f0ead06262bf8c5f046d01fe308807f0eea1fdc39b8189108602fc0ea870511ca209c14c85790ace115c42441d582f206ec3ec807f0eea06244218b91108a199c4d4418982f206ec04b87d882f31d5c03f81650ee904261a7885a811b091c2da407f839e01fc421808d012e1f0a046c75700fe210c503835080ff1d5c046884503aa1fdc39b810900fe1f0c14a82a312f602c422581790132235c0ed410983c20624058808d0c4e12c40a68109105e12040ea8bf503b70c3c04c889b05ba0cac1da81168313042441781db013206240f141db91da2fd43e14109811a189c3ab81d50fee1cdc063886b0f8601fc258814d0ee20af404c408d83aa1d5c0ed808d105e01743ec80c7021201fc0f1c86b0f85042631f87f70e6e2a5c333884308b6253c084408d839e02340f0c8ed0f8502363058843011a1d5c3fb873702f30a540bc408d861e076c0ea809911360b74181832a802b031c339845b12b6005404641db83761f640a488a303ab0acc0e74189861e0b4c15b81e1036233640084179854221ac0fc8179031211da0e7c1bb0fb1042608481c78ee202620aac0bb11fd050e0f18098819f1a9c06740f3842e0262071c0130eb101ee204849d0c3e183c32385a30882220c1bc8a670f3e021c25e86870d52006c07980a910be0a6c07140718c3a2c4a02dc33b067e13f202ac985097d012603d8b1a805b174c2ed88e70da21a441b1837506f60d2c0458048804f163c16f866b050a125c51d401f82c21d12009c32f0e361d1c02b81550e8a182c3a8802d0eae01c404b8743003e015429180270eb629fc531801305ce218c66080830fd21a6a009c2b30e3624443f8874b0e920d2465f80130f76249a013c60b0ea205543a28071003e025c3a186611946009a02ac01f02aa1d1403880970e86182c3a88055023e0b840134055805a1d5c197860b0ea2146400f81550e8a01c404b87430566015c38d87470c4229fc531859f149229ac02f82e712221d2402a81db13920fac2ed857704c228da02ac0970e861c6c04c82df00aa009e39e80cb054d007e0aa874500e2025c3a182b3036a0cbc01687570c161d4402b871b0e8e05cc0a18519038e29fc531859f1492017c17389110e92073c04c817505be09f42af80550656009c110873d024a007c22e80cb00b5073e28c81db139207f41f541c78ea2050c04b8743052a047c17081d482870cbc29181af02e60acc0c5809904fa07440e7853b00761d2c1a4895280e327840aa87450c1600b43ab8b2d051a1d4439f81c705f6066c038875b0cc222ac43d8599087e) (ReplayFast.packedGroup 6 0x6263ad818903ea24044a54189831600840fa87950312002c13f814f1485062601081f50f2a02fc0c48a6f0fb907d601087ff0e76211c3ad802b0a9607d440887e116fe2f2436388fd07ea0d1c11241f580421d6c015854b108e0da43ff873b12ba269c5e487dd0016237c0c5851882ff12040054147817e002a010c0210eb600ac422805d1066182c0a3402183ea002c3ee821b108e182c419875b02fe008454487c682ff07d410d88470016259c0bf884484371d6c0158511108907d60c28856838f0534005417f830214ac2b8825b13de1754095c57103022edc59b8b3f02ee04ac0d2409f95ca1ff2005c1c70ede22ec00587f90eba027c3ba8523038e1d9438e8b7b0ada25944e2817708360edc30282a500361cf45fe867f0d961acc0b789c1005b094c0d2400b813e1dd4016800b0ec20bec04f8775005a002c3b081010566025c62082b104fa0bf40d5865b12dd027e016817f0ec20c9c0ff81c7043608fc04f8779082218543b2871d03ea255c3ae87f90a56189211fc66f139609020fac09f0ef207d420886150c5a157c0bf8761064e086c1c0802d03fe056c11f82210e320194040423f82fe1d8419381f504360e040c98718843705fc3b082fb005907d60bf8761013e1de401682d505fa22c43bb417f8822027c3bc871d0eca058e30782950e09027e0168303005a199447886550b3212941af89e3013e287c2ac83fd051e058c3ae81c70ede1fe452a88ad0abe0d1430585f50eee150c528885d08560e143b0809d0481058e0168665038e1dbc0bf816307161da44f1809f05b2287a0bfc02d0cca15cc53081af0435058e016828b0cca071c3b7838b13c607d42568559143e05fc3b0860b0eee23dc17e8163042e08fc03481c9044105fe5fa817e87170c0c01641f583ea00b216cc53d08560d541fb88d30d860e2a0bfc2b702fe00b43b2871d004e0b1c3bb421b805a0a2c29c8c7b0eda287a0bfc4ab110200b2047c66705b100b6208802d0e3a1d942c3873c805b104458e83e7005a136c28981c70eca086c04784ed0c660edc36d408f87ce104410d8763163a00b426d85130c22071c3b2856d0af21b6c36f86ed12f605fc35c86c50e1602ac047817d074d086e1d0802d09b618440e3876f0c3218bc22584370c120a7c10d88ac8823071c45d876e87cf071c3b780b111760e8639e802d0ec61d9415482a3163a180447e83e10e3a0a641fa86c1011e200413b836d877a322418d402d805a0c9e0e3876f0c162fa43bb402d838e1dbc016860b0eee0c9c29585290eba1fc43b443278542233c22582a9016218040e3876f0eca1c743128bcf12ae086e1a28a22805b0db43bc802d09d21d8c29187f90eea086c3bb8859064e1d821b6c02d09d2071c3b788e5117500b63b181c70ede1d941b6875d0c161ddc0be818f005a1dd419388410ec231fc3bc43278eca1c743ba873d0fc20fd4386818f02fa071c3b7860b0eee2c742c383270ef20c24515432780ae185413b88e512f616a419387d4805b071c3b2871d0ada23f458e86c70c6618641db885b0db6200c3f083e7126e0fa4016436d836a1fe2193c4350c8d0b4631082ed00310af63078a7e802b0054092802e848706042bd8564809714ac02e804a838f1a040e382d10ec60404193873c843701dc10a874e838f071c2ca41f783c60e320e3c1f70eee1d9438e82bd043607dc3bb81c70e7a031c5dc421b8e7a07dc3bb821b0c2a1d7428f830f0eca1c74063841104861dd42cf86590ac62c441d087e28487031c0fb8777177211da10dc21b0ec20bec17e877900c2066c3a98a9103ea090a0fbc1f7012e07dc16a849f0eea19ac3fc89ef0abe18f422589bb12a107de24f87750ec2168c3ae873d056619ac14a87b902e6062c0fb836c8b472b943b0459b8b020e5c384449f893e1d7400580970ec1127e39e81b5064f1fe448041b98a2618442cf88cb093e017c0d083271192099c0dc85610ade208c4e687ee8b2b0b443b14591854a2e344cf862a89c3015c44184e11982127402f8235010e0bda270c7e3039a015c44186ed06f2212424888cc84a3330424e8c6f05ed05fe467886c80933164024416385fa30b2015c02b02c604cc3bc813f0fba05fc42387ff0e761f845f4858500420fd4527416382fe211c01581630f2a14ac12887dd030a2e5c154885d0af602fc3e380210ef10946092825082c705fc423802b024a058c3ee8251826209443bc805d10661ffc4af87c717d206c403184510e2d058e145866f02fe211c015812507820acc19984e105f620443e3820d038a058a2c7c2fb048109b614582b306dd098e25384d484a301740988819106505fe3058833159a1e5401589670ef204c43ee8133078200ac4b3877902621f7416a8c190f8d00ae015817f108e1ffc39d858682ff00ac4b38779017e05fc49787dc82ff259c3bc817f0f2a062660c80970f8d05fe01585c9159a20cc53b87ff0e762e9c0bf87dd0636219c128826316f22b944f986870dc6117c0918a5714e905fe3f08b910ef21ffc39d817f01862b943e380210bae2eac62f8189103d05fe154886b02fd00ae015883304da2b343ca417f82fe146601087c684db00ac419805d0fba0a2c0638518835b01ac10e41078452247406f8bd100861afa015c591102214a42e48429035a05cc0c2818b04da041c3ca81e30fba)) (q (ReplayFast.packedGroup 6 0x3741f189ac8157022c09f8abb0b0d022e5f480ab0e4e0ce45e986c70fee04a43008295119e18b43d9844b0abe051c1548173030a05ac09889390636037c5e8822901161afa0b5c3ab0015051e14a87b3067202c405f829f001633ec5e788ad02d614a424b878703ea1f7a094c0ab00ae0ce436387f717a62fa431382a305421b5c54080bf02e60614010861b00161e043d981e300c60ec41bd8787095219e2055c0ab05460d6c0a340ab963a2fa402e830f0c020a5c14a88cf11fa18b40e7855f0af20db415480bf0db610cc21a8277004202ac331857305ae17c41fd81290f0d09de15480c30c5a23f413b89dd05e20ed4577852b102e00d601a803703810ed615480bf0016157c18781cf17d20ed438f872303c606c4031858c876b09dc15480c30fc22cf440b83bd07450db6300862d119e0a5c58e87e1031e0a7c52c8b3d0faa10cc21a83b5004209dc4ee836d10010ed6300862d030a157c18788fd039e2c745f4863f0cc60f842b9850302520b5c2f883fb14f10d6e02b8b1d0fc203c402e830f054207c41d285fd0c2a186401083b50c661b6c1db84ed0d8e144c1ad81ce876b05f402b856d09d21f540e786ab06b50e9658e862f0c5a15e42728c9f0db50e463de806307850e2e25c83b4871302fc063853500150d7605f8ad080f7113403d40a5814a17aa1accc6b00150d4e08b800a869707fc040431d90c60c7420285f4868310b425380288623100c48d41f586a607d2155c2df005d098e23d800a83eb122c0368b5283e70d2c00541eb80b2203a0cac479001505362bb87da81d707942ae40d389560082037c1f3049101660a681f5073a11cc04782dd04c61014037860b05560d6406980eb05aa018404b808103d6065402c8033074903ae0fa8473094e11240a680ea84c719a40fa847304c604940a6800b127a0cba155c1f508e619a41ff81f7894e27e20a6c66903ea11cc04782e1029a18f413184050bce218c198410583321c843e6408f865e07d4239808f0cd20aac1e38105085207da082c1f508e6129c224866909a6133c2138a31020a0ffc1b385b7036618f42f28506855707d423984a70cd20aac04780210cd2182c21681f7042a0c420fbc42d004207dc2af8311868206641f987cc8557134c1eb815083ef0084214818b1a5e1b343e641f583ea0c44305866903ea023c010834103ea023c01081990cd20e243c783fb03ee0aac3bf853904f217d2155c1f50cd20e241ec863d030a0aac15482a106ba07e43d34389811e00840fa866903ee0d040cc85af0556125c22b838a847b06342b541f78712023c01081f50cd208f42c1860b07aa18f4243800b07a608f42c1866903ea0e2430583d50c7a121c0fb839103d2301a1eac66907aa07dc0fc839087ab19a4155838505b61f2c5ad423d87120ffc047802103ea19a43c783d90b1218f411e853d0c160e440fc82db00160f4e15587d301da28121c8c08f004219a41c2819907171ec4572877e8713023c01081f50cd20e2c3c785890712182c1a0438983ea023c010838b0f1e162420783888717023c01086690b06182c1a0838983321f341a4866905560d7400580cb071218f4225841e871307e41e987b086bb19a424383c686831f4c1c287310fd6281444f800b0ce2128a155c18b071507d60fa8513055607d41a086690a5614a41ae87848683143c28983890a5614a43c242ab83ea0aac45983910b12003c00683410a5211b437f4391855622cc14581f50a1e19a41c885f507f614a460742ab8a2607d60fa832f05560b541ea816500150aae40a86690b0618f415589cb09922cea1eac669090e0b84639439185160e321c5c901065d0a1e23f84f483eb0a1c334838b03ea0a1c334839105ba18f416a818110ba28821c8c47f09ea189c206844b03ea0cbc06089de83eb19a40fa828707173114005839105aa0e2a1e9cc19065d0e2e0b2832e83eb29e4143832f07160b5417081f514410e2e334828b071a303c313863d0896103423f84f50182248a143c2870b1200340078343042a157c4278a79057f06045cb4287842a157c0c588e8811f12ac047838b0cd218342908656811f18dc1c583df011e146a13dcc190ef9023e14383df0cd20e2c13d89cb057e0f4c30583d50c4e120c20684f514f20a2c1c6874f181e291460c818b011e1ff21efc3df07150f4e1c583d307bf10144128a3287a70f4c143838b0c160f54334827b13960afc28d848309ea2d4460743d3871619a425b427b84f621421d0c77f00ba1e2a1c5c4ab0cd20e2c20288a6871728cc33483d510a601f41d0838b09aa28c4184800b050e0e9e60c87b087430e8402e832e874319a4184860b07090e2e239848314590e1608c87d28427084c3ed434b81e210f2193c25706961f62191c0910efd0b660c983ea85630f4c010428f98de24ea12dc0cb16b5090600582d300c108963cb812302e9086e06883ec838b0714005418997761f3a015c13d1776256a010c75b044a1f7410d8847031200843ff802b027e219c2a583df06362e9c11489f316fe0c8a112c21b108e062401087950eb600ac2a587ff0e7612c45c88ba7001622943f081c50aea175a10dc0210f2a089452682b3043613e2112c81100421e543ff873b149a025c3ad87c700560a542a587411295086e0108795012e047c3ad87c705c207d614a8ae70015) (ReplayFast.packedGroup 6 0x8212ac30b0041093e1828020848b0c34010423b8b7e008211ac2ff0041086e1818020841f16e4010420b8b620082102c57300410806328802083eb199401041db8cc200820e9c1850b21072e4418378839314c41ab408994b202220dfc6ab0d45055606581548377183c32341b1863e0c720d6c52b1a050666297895283230ce440141838a4e06fa0abc4090f3d04fe0ad85a6827718543244027873e009a08cc28b1059013e032804e822f160c45a40f382ce2762064c07f0475024e03f85c48033066400c408f80321f4a031c5f10bd609e42a1405b9462002a02ac4a90041013602a88730c0a2d6c058830f0e6a06ec026808f0322002c02e80190902062c02d842908420d1427888ad0a521ac4407404d80b6017400c83d100aa21cc14b8b5b018604fc55d87e1062a0c6c12b825d0316064408c867b139a048c346804d097e14a41b9818280ab045c0c88063035a016c39c87fb125e030c09f831b062a08a43f0863f01920bac42e817d07ea205c37d809300a9032609f831b062a0b9c12581ad00b60322031c05b022e06b40c8800b00ba0064240813b0f8a018c0d8878308a203cc518413b852a06b402d87fb0e720a8c06180b3153621740be867f02760ba444583a3102d045e02e80190042045c305805b0e721fec16841178322002c02e801900b6045c24081ad0f8a018c0d8878308a20a1451841178042017400c813f0636092c18a8a7105ce182c064c00b00ba006418787c5125e018c14680b10526162c1ee806d022e055c051809d01920b220d6c05d0c1600620c8c1311279039e073802082d7182c00c805d02520cba0aec65f004103260d8815d0f0601ac49881e9058a2ba406482050435057606887828193104c1468500816f032405b885a8283299c152892718ea1f8a08cc2a1052e073433f8697110e0c6c1898141062e08b410040458032011408c412980320114094414789c63032094c57f0aed046602e875880d301a41e782b90441028625c806503260882022c01908b601744c383390e36273a011c063001500661878129039e028400c80210e621d4427f80590cba0464022802282531cd4050411d93de04aa050c0a10ea103ce0a1824e81cf0c2415340a18032008402d88310142016432e8215027e04640fc863d089612f424d8976814320c400c80210fd61cc418781cf01ce07e4050865f01e60b9c4148695001619c40a3820b0296019c44c8a1c81e70064010865f12f90286418830f039e039c09f81f9003200843f5873101421a54463831900161e2c12581b10fda01ac0c980f30882333417140a180320084291848903f20b9c1c080a1023a09541188235127e2e242ea800b0f16157c1c587ec814307e400c802105ce0e0409f82b702462f4425e80b1017e266c142844b00160b2c2c581db01020e44036839b01420f1208ec2b700321cc417c40e79062006401087eb0e620c3c3de83850cbe04fc18a87e110ba2a6c12240798612008200cc01900b6281200cc019061e20c407380590e6a073a00cc01900160c3c41880e700b2073c09487eb0e62281409880bf0636024c0e4401980321ef441881f900f21e2c0c8811d0972110208ec0190f7a20c40fc80e7061e01640e7816b02ba06c403c878b0fd61cc4171878f050604720aec0190f7a27dc63540e79062274c00c87bd05b61fac502812900f21cc4073414784c2310a073c0e7027e0c5418d894d0fc224bc17382ef0126030c16486bf10021a0c40b81cd03b2083c0b441298252051c0ae8129140a20c431f87eb0e620c3c33b88d504d205ac00580bf039105ae41880190f7a01e43c58a0502d6064439887eb049606b413481f90882287421f80b1039323443f083f5055106460c881930fa106b614181e90732064408e416b940a092c00c87bd10620c3c0d6415d8252281412580190f7a20c4187814702ba05ac0d6c3d90ce20e6405f8b8682d705740948a051062051c00c87bd03f21fac398863d0506098450e84a707b6227c005415d82522814418814700321ef40fc87eb0e6204fc44f84c1097e002c225849b041618f413083db1439051e50288310fd60c3c12f80e700b104a603c878b025214a42898cc2825304a456b8a04825301e43c5883100321ef43f58731061e01640e785dd0bb6157c2cc859f10ea07e40d4810707b204740a1812905ce225c0d7850d0a0e02041a181c9039601941104129906200643de81f900f21e2c3f587310d2a0c64005812507220e2c06a411d83f20b24173869509721634005410783d2157206fc3af076613ca03cc63f140a06d400c87bd10621fac398830f056a061443e800b05b601e433b813f142606c406f824b04ca073c1e3821508f6123c17181ad0fd9037e29581bd125a2d8203cc52b17fa061439880590376099403c896117122c04020819d02ba15bc490831901ae0a9430282970d9613c200cc2ed0032219c0b04019861e0adc1c28831023a0bb431087eb0e620062055c6630041022e02b861b052a2a0202dc0570c4e0174055833b0e4e0ce419f83930fd61b1c3fb808b10ce04fc18d824b04522fa402d87df0a52041c4708bcf09da0a7c36b8a810c5227ca02dc33f0672015c21580df0a2622b4662805b09da340c0b98599033a157c3c0853d0bde074c1f1837f04e612fa06fc42b0a6e145c1b2849b097e)))) (q (q (q (ReplayFast.packedGroup 6 0x14602883f9014d04ae0958182826308140fa82688217050c16440f7924a1d62079c0f10e72042c079862512021d62079c7db031609f407982950f8a03dc159895918360bec0d5832b0346272a079c7db05461d6405f82b3026102a6079806700d61534054413781e605fc0e38353059e01ac3c14131831603cc02b82a3026220c4058827d0ff61ce40aa81a302fe071c1a9832b00ce04da0d1c173053e05ee5f8880e82ab03cc3fd8739066a0cb40a4813785ce15342a987c4826326943ac410b821604861f98758821703c43ed810b026204841504131852a04c2090c10b0ff61ce40c7836910621d643f0817d0d121b4c1b1818b01e21f6c15180b1017e03cc08c83f1024204c608087c48243015c1178121102d04660bf8429038e336c1a9410b80ae136c62b81b501e21f6c3fd87390eb2042c3e2816517ea0a54117812101e60a84341817d1196205c4218a8b0781042e3ac82b305f620e462488970512210c500892502920b4419540f181e2041e026875881ff181462b40fd809a007a078c60b003102a61c08782813b01643ac8793015205fc4188a5b013a203a054c059020d027602c840f013a0e7c1d489af07fe026c0788119015103c602c814c8153103c054866f0bd102a602c87930ab6082c00c87db121209043e2409d84b607ca04dc44b00b2157c04d809d015e1ce43fd815901e2042c3ed801902fe007c09886b113de0c5418d817b031a0bbc178825d03f61a1c07e80ff0152217a085c059015e1d640578059021605fc418809d02b20f24574855701e2032c3c981810a56157c08bc98b0f71042e04e80af02b201641e48ae90aae03c406581078f260d743ac40f180b20f2404e80af15d205642af80f100b2203c37085c681e301642af809d015e203c2948159057e1e4a057c09b0abe112c4f2409d8136157c225805908e2027433780f1011d0276238809b0abe112c02c809d13ca045a04ec4710136157c2258059013a2794418409d813611c400c8059013a042c3ac409d85b603041ff8bb90681026e02c809b08e202740838576813b02ac04d844308e2016403782128137026c2f085570bbe02741ff80ab07920164574898d085e28743c3810a813b02ac04e85130a5214ac10280af0f0902760558305013a04dc39587df00b2112c2af81170792155c1028c0f13de10cc16d818f03a904de02c844b0abe027408b80ab0abe04dc1a4808f02aa13bc0c5851d088601ba0aac55f08962dd209bc55f08962e4a08bc80f106214a41a48b48813b11c41e4809d04b210e4158409d80b20f2404e8280820f157c225863281e3007c02e89e50fb503be1278080819714f41ff866f111d02be29c802109861bba051c539035e074204ec0ab0aae0c1204dc0ab060901be10d8272801f19ac0058205001b086c134400b8cd6002c29b800f05aa059c0068bdb00de14dc394809b0872141204dc1a3022d01be006800f02ce0b54005866b075220541ab808103661ca4180806e801b003c31c85b7001614dc335800c801f002c1b2800b0a6e142433582af055a02ba006c3110101002e305800d0016157c10a818b1a5d002e005866b001e01f616282630c79009e074819a801b00340138acb0f09009e02c8027058a24943a540278cd6002c40382b3051614e402c85c9073a1b74196802708ba026c03e8247080e300204dc30f01021d2c04e81d70921009e0a48940801b201c063874a801719ac02c800d1166160c00588070f0a0d6c0c280ca801719ac006858300b20e7c2d780a50a1e22cc013878b030a0aa4058813705ba059c083815b01e217c4203809b014603bc0054137830a1cc43f5830f0712003c68240278cd6183c02c800d0b060e7c2d780a50a1e0d6c586811703b222cc1a48cbf1246055c20b81730bfe180c205888309da009c0c082dd02ce056c11080f10be2019c20340278e3e08f40be8155018e041c60f8742801b19ac02c800d181e201c2c4835b004e062c065c4910e95009e335858906da032c01381f905ba056c1e58b8704410036335800d143a04dc1b6800f80b22494009400d80b20dcc21c800f001a1b2419b852d109e29e21b9c0590cd61624495836d858a0ad431e435b88961174162863c86af14dc645433b8fb201643ed431f80ce044a18ec06706a502460c282a9120202fc047860b01210c6606984ce862703443b3430d80f209a2167c02303ce13dc07482ce8617182c04742d384fe0b4c5fa87b085ff0ad417f430983ce1d9a066c2a90542033414b885a860b034c01042d981a601e41394053804603a425c84f70ece014c03582d90102052c20080a6860701b4110408d8042023413942ff84c628b20eacb1d104e265c0be81d485f30f5c04042ed84b214fa0a8c1510042082c51684290d5d0546238805508520542175c20f04d1054601083d7041e0202078c0f10925043e07881508017043c00541138226002a088c111001509fe13f800a8297052c00542e9890e002a170c48500150b6e23a800a80cf019c005406b80d6002a068c0d1001505260a4800a85af123400542d385b6002a168c2d300150b16170800a80db01b400542b98916002a15ac48f001503a6074800a8207040c005429f8c7e12c2146c63f0ce909e631f84ae84ef18fc2e140218ca60082139c657004109a632a802084bf199c01042578b76) (ReplayFast.packedGroup 6 0x1a6011822100ce0232027c04f10b21d0c167810d172e240c0b984ed068a1d24046806b01c9013e2318632803b00842e484d7003a103c291856d172e1b1c3168d1510b2063c30c861708be1d0c06a8190803b15b41e6808e802b006c01087db0e8a005408a807f0e8a1f6c5c8804b003a144c29484970f9a01a415c81950f1d00765c8889b00fe013c3e6801d089601a601180e700f20234516835500ce085c5a9401d8f9a01fc011840f003a157c0738079011a28b41aa806705722d4a00ec869004634945c98631003a06441d680e700f21e3a027cb9100461f24392804f089605340738079011a28b410b83fd00d105363148956809f2e4401182cf009e157c0738079011a28b408ec0a10735045601085c909ae148c3ed801b0e8a015c5c8804b004604543e680e7061a0a141038599011a16d436c81ed02a50456010856d0a4603561f4828b0ba50056010801b011e2c240da808f11360052025c7db0f921c943d880338c36012c42e403180d6064c01880328037006c08a80d50c160e8207ac26101e9045606a801b030a043e480830a821714ac0c28491018e29a422c814081ab004c00d407980f20d62067c04d0efd006e067801b009a1f6a067c01b009a006c0108b910645006e00d873e809716142d0885880371d64025840f004214ac0c28b970ace15e443682a9179e2e9c14c88cf00360ce436f8463019d012e39f8745011e00840a6845b01aa2c3438d804a81ab0994293845b092a15b45238ce7161a21a43878d2508d6175411b86ed0d22072411987ef062e12f409188c681a708ec13440c981aa0d4a05ac523019102ae0e381c50661017612b8268805b11f43df4029808e28d401681c0804307ec02e860b00420134014802100ba1d64055873517f623dc03f850f040a2842055c71b0e8e090c38d8747016a0adc08a82a30e9601fc21782810a7a0ffc0f180ab00b6083c2f940b582fe1d0c0868023011a019c0a5835280bb0084047805d016a0ab2057c3ff015e0e3205ac05d0e361d1c15d845308ca33ac3208b1d019a05f442d40558a4615b402a408d8046042a02acceb19a22e5c319862d07ea119411b40218052008402a815d01561f6c03f872505110156010874501a609cc03c83a680430084014805502ba02ac3ed8bf900fd015602a817f01a610a417c824504e501563a280210052023c02a805900fe15c4291818b022d01560148055015602d403f4055816a1f643ed8745004200a406980550f9a14f41ff842d011a133a02ac08f0e4a015205ac7db0a462fec010408d80420b6c1708183145a082c2f54055869214a42bd8b170aca31dc5a484ed031a02d2010c10f0fb6182c08787db02ba00a4047874500420b640b2402182ba031c02b805900fe148c13f82e90c7a157c66382830e4227fc02a808d0f9a05cc010853b0476166425c80810db225e2087c11d0e4a0544144810f0fb10a262b68523179205f40c788ee82a3047414487d90156034c0a842b180ae1f243d882950c360e9442e42898ada21643d882cf004605fc142808100ce052c3b380d106a5081e16781930ecd013e42c87b1059e008c3188b9302e60d143b380d100d6013c1f58080823b023c3e487250e8a2404523817d031e2c74103402980520472121c1d5104e05f40c78bed163a216c05b8ce881eb0a0c53c4029848600a414480f4854727a43a1428b8b320c32144c2b10a22073c087c0ab021d07562348a5c8053090c047805d01ea0a243ab82ad08ce1bcc2a783ff0156034c2168029024a075418a428980ba0ab42338d148487090c07a410f81a610a435782a30f1e11c426983d7021d097610b878e84870614425874481eb03d408ec77f009a1cfa07ac25d01ea2bf415840f584ba1d1407a87db02ba0164174832702aa034c18287cd04e610b421140f584ba047405580f502fe090c1ff842f0631090e2bd8181051503d62bd808f1826081412180f50f99047619387d90a5606041f7857b0239097612e828885630134156425d84ba0abe2958185009a2f543a3871b196a1892156c32f0eb10976207805d065e05340c2825c851314ac3a2828902ba0ba413f863d0c16157c56f808e8547082c18242898fb60a243a281851202023c0bf885d0f62008c151814b02150a8e21480ab09b2101412a8080851734bc3e642898a221f620e9c6050852074a140c0ab07fe00a426c805505c2026c3c3820b0a7d097e1a4852918ee1f94276425d85420aa40d68415119d095612a82ea833707d41ab819a84b70acc17d82fd048231244e540af815e133a0fdc25f03f5091e0a4834a8217042c040424184fa149211ec2e7149214ca108c2610605044e074831f0226153410882cc845f086c006806f05661b7408f823b12ea0cb2104c1ff00c20bec4e582090661084e22382df063e03bc19841e582b6086411081e500ce02020fdc0d300dd07ce0408149066107be15c806d06a50226549808880e712840a482df00e5075e0a4808083ab0b9c139410b84aa042a052c77301fa16bc1cf87250f921f340ea87db00b2160c03b80a50a721dfc296830a83ab1f24392816317d2125c3d841d1910607ba0d9c1330979066e07781308307026c2c94155808e2852032c06507920efc6918220814f019c0f0821b0eb20a9c167819b01d21e0c5748051101e296c068815f06a5)) (q (ReplayFast.packedGroup 6 0x21dc51b8817139a236202ec52b09b61aac265405780fe0212010c0210a96003402e800b0f26040402b405d801a03c43ed877f014a007c03b853905fe0b4c31e860b0abe023c2e08365020900862a5800d01e2008402c87db0f260f04168805797ea1f12010c5130a9600340c5860f004200c44f7855f00ae03cc3c94057858a19ac31e82d70f160a8404b82950f7900c628984db0316103c4f7857d0ad21aac5e980310eb2013e0638140806324040094021801a03c43ed810f003d006e00684dd09be2184466885f051e017a00ac2f50d0d004622286a0801b00c4008800d17220082008c031001a02d400a80110036061442e8bc900ae01943e1401b80ae07142a5821b003602340a4836a803727a40e2877d04822f24092814902e6020443f8270802300840068031016a005400885110042003400a80b5006200444f4801b0566013c3be403382060b3200dc021001a005405a803100222c244f481c505661df43c582cf00f2039c53c805d0e290046019818510ba240400881490652020400d804f0f850046036821b038a0cc40fa87c3105e0b3c03c80e715b60174008406d83c2056c04687c28067152c0fa806d006601bc0a48081041e0acc186877c80df056c0fa81c504360cc2019c08b006501b6159871e80cb0b7c036405d81a207ba02bc1c503ea056c0724031806200340da80b5002a0c3c3a3871b13c2090c10d81c510ba1d0c167808d00ae07840338149073600bc0328751021a0d4a018c00d00621d1c38d82428063003405a801500ba00c40fa854b0e7e09f4151806d838a08d4027832a80bb0054159873e80af0b2c16480e903d2275a027c149011900c60e280e504fa1cfa006c00d0c1601f4006860b016a00540108759006206d40c28bfd014e07c41528057009e07d4421805d06d205bc4838545033a0d7c284405d830a14ac53482a503e22ff43fd8739081e01740de81c101ae01bc03684df02ee13c42e881df032101be1f286ad098101b60c28a690d96216c5c685d103bd0176407819d00dd013e058821b038a0174027816f1382089c05e8b5e809f086c02e815f016214ac407804f1086034c03684df09e20d14529406d8a5607143fd87390cfe217c359806d034a03540de406d82be1fec1298b370bb617541f1855f11ce10cc1aa8ae900da0f3a02bc75900ae029c0f88bfd030a14ac3fd8739081e27bc45683b901b207d44218a6901de1b2c33f885b02de27041f481a104ce077c096869a81df067c0a385cd0379029e0e282950f8a02340a480a681b31d640c2821b038a103c06c89c10496329419840d9830a14ac39c8624806300343058759016a00540e2879304fa086c1598911048204940a480810356036406e8783016200ec01840bd82be1fec39c8125027a04b41a9869b00d62bda037c51706ca0804286400d801a01bc03ec0f7004101be006802100fa14ac03787510e6230140c2813317fa2b4c15280bd123e181414b8cce80df01bc006407d816a00540b381db00de08bc3c5406f804200540ed845d002601bc24d81b2801b02d400a8021038a003439c87fb106201f40fa88430eb2031c085879304362ee4120407d90621d6456681c50f2609f415980e4809f08140ad819a801b02d400a81db001a013c10d806f00ba034c03e8013159a2874130836c80fb076c0e2826301dd013e010800d002a076c05a81c5030a27bc2af863d0896086c037849b097a0b7c4d84045959a004a006c01503b602d40068045043601bc02e80d3009e098c15a8a78809f076c0e2863d01de03d2022c1db038a08ba006c021002a076c05a81c509b6144c08e87810e3e1e2c39f80c7120205cc0c7817d14ce01142a5854110121454276821b001a01bc3c2834501f6166424d895b097e129401d8386808b076c0e2821502b6011402781e506da01f40cb8218823b071408f410784c62872077c1d70425035612581f2816b02d406a801501de14ac5fd8bf50f8a08d4098812b108503be06a801501de08140fa800c816b035400a800f016a182c083812b022b1d5c566882e820f035400a800f01df1cd42a540e5865a0cd40a480ee81ab005406a80e481f70494096833104961542072cc4111ee1d645fa87c501da210c40a804e8173117406080b90e5901fe0c086110a26136c566807e81ab0054308851309b60c3c0c58013120201fe15486ab07121892027c1f5046a0b4412a81f2808b076c00dc24f05d50056022801b002a0c2c5918744808b0084027801b802a006c01080e500fe03ec083857b008a103c08a8369023a136c28989c30c5a18cc0c686190c2e117c06a411d840a22f408ac04d041a1d2a07dc01517d21f6a072c7350029013e3058128802b013c0b5801480d30d240ab8b4908b2097a027c0150616008400a801b009e1d12021c52306920fa40ab819906ea010c1b18a190da2239c115404f924a1a4c13f82cf00f2039c0468cc7023a1e3a00ec34f031e22b200ac015009a1d6400a801b0042007402785290e9601fc28982051179013e022807f03c6013c07287470e36090c207871b0e8e157c31281730b0a168430d80690e8503962078b970c6618b40c7845f089e17f430b80d5832213b2027c07f03c606d4027871b0e8e159c2bc80d50abe0b1c10f874302e601a206ac463027224fc563887918762e9c114812301f5) (ReplayFast.packedGroup 6 0xf43c9407188960074010866d05ca053c104827a80af0ab402b83f30119015e15680c1153a015c626860714b21d0202bc2ad003a00843c2803d84b6059200ec00d002a006439287c9011e008400f80c1168a0cec3ed85c90a4630643d881f900ae1dfc031810513fe2fcc0c7817d069a0a1400e81af00ee115401e807080ef1c943e48a2f1a12216c2a382770f8101c600680150032023c3e48725003e2d1419d80570a46018c06089ff031e05f45f98455002a023c1a6800d0a46006439287c90c1e00844d287e1039a216c371859d00e20dc40ba401d802a023c00680190f921c9400f8b45003a0cea031c56f0ac2213430382970532321c48a8455021100760068057119600744d28601052e0a6452082310e99015e29180c1018a2b4c0c28bfd0ade15844268491052e115442d403d8182183c093802597a22bcc038885a802b00940318015081e0aba00ac42900c6008400a803d001a00943e4872502c61ec401180570fb205fc29582cf0626108403b834500b6052c5c682750286080c2af81030439018e01280630079015e016803d802a01f201bc52b001a167c4f781b711950056012852b081e061400a803d00c600dc02b83690e6e189201bc025002a018c0c2885d004200f409f80370eae1d0c33782fb015500de0bf8021027e071c0e2802501221edc3e180370cde02c40558353012b019c4314091838e00840e2817f004a0bec15380ab0cde203401b80b103de04440748ada80c706140d681d505520a845f68b1d067202fc14b871b016d00f6012852b001a18540c2856d03a6106a00ac01500c6182c4218057002a00843058843004a027c17d81ff047d00de0c2816f006e00f4152408d83d6203201ec52b030a18142788339004227040b7891d18ae089c0e6826e802b0ab401281850a5600840068bfd160629a4031842f007a182c0bf81c5038e1ce404687c50c420a5415e82a503e202c42108111068a038427888ad09be2a8c35e885f03860054161408d8c1604dc167807e807b0da4012800d17fa0614295860f061e103c05f885d0c160a9439c86010c0a0a5c20d84f10ade1b2c01e8b0104a61734324864702460bda031c025030a0ab40108063038a0aa4058811880c7009405f890d192d00960318025001a182c6128792810b07642aa407d801a03c46594063804a00340318c2501e1018e031807d196501fe068878280fb0094291800d004203cc03cc167029d01de1a9806b0ecd01be006860f0a4615b430a802109b6167c613822514d5018e012802d984a0032012c0250e7e033c2a5866f0042056c037800d004a1c7c3c0824302c6267405540258a9600b4031806f001a007c02686b10a26136c29e842f07fe0034307802103c61f24392824302fe058c3d8802300f20b9c153807706be13f40ce8025059e0d0a03cc00d0c1e1854010813b0c96166424d84d100b606ac03e4077885e2efc1c184a706a900b6031806f0a9600b403b81af004214e4006801f03c6103c214804d0f921c9403c8243035205fc012876680ef01dc289800d0c1e136c00f86ab06ce185420780210852109c24d84a712da31bc1738079009a1f24121802301120a9c05881ef0f1d01de1b384cd098e109a016c06300de152c03b85c700fe10a4016878f08e20d8203fc54b00de018c03b81af0042078c207800d003e008402687c90e4a01e4121805b0b6e01f6183807c80ef003430a836700ee00340108429005a109c24d84a703761e3c2cc825905da1014075808080ef00341b3802103c6185403b407d8286092203cc00d003e01340b282b080ef00840068429084e126c26284a7037616642f882ed04b9018e2a5866f0042078c006806f0c2a018c21780cb015e166424d81ba80c701bc2a5800d0042078c30a82b300ee18b42af8367001a183c3378429084e126c0dd864b0b320b9c03184c5066501de1e081e30a72109405181fd036101be2a58059001a03c419d879300b21d6401083c104b605940e2401788b625ec006400b8a96003401080171062023c3c582dd001601bc1b38431134609e4213406f811e19ac01082dd089608540b3850b07c6130409286dc802f003400c806f0f261dfc2a5802105ba08540b3873f002e240415a826302e6079453c406f8a960084037892b00f20714159807300ee048203cc00d07e6007a037c021001a00642a5806f01c6031c00b81c5056609b4039851300ee03ca037c0211136152c00687db0f9a007c10a8077018e005c2f682a904fe18f417f81730ab60862036cc4903ae0902032c2b5020d008639a802080bb239400640578cde071c0bf879c809f22fc3c2403191ea203a00bc0c10266005a010cbe9004200c407682ac80632fa40108be101ee03b4042402197d20034078802100620cec02788430c160452027c2ad038e06d40c58059013a19bc02788310f3a203c48481550f8a092c1688d2c809f240415640318a56062c59f803110861cdc3fb8757009e0d42018c0570062003430789090a5603c40c5800b0e721fec3ac817900ba27040b78b5f049a04b419282f70d3605dc66080ac80bb062c295800d167e015c018800b0e721fec3ac8625009f031c34c804e80af00340788091003d00c60c5800d115a0ce43078a550afa14ac26d86ab167e03c401880570eb205e402e89c102de011c04a824d033e))) (q (q (ReplayFast.packedGroup 6 0x7141598073053e00c4012860f00561724002803513de13b40b9834702f500d6010827d001207142af8b1907721304456812502e6090404a8220805f00240068021038a0acc039829f002a20c401785c702bd00c628985290061001601081c5001a183c004801900021e4c00a8025005600a43e2829503e20acc039829f0b92188413e87390cfa0e5c37687030d6e072c2c088cd000a02cc1b782a509b6144c0d184ed14da2742012c0190002008400a800d0f2600a43e2829503e2188439c860f089600bc26d851311b610dc012846f0de21bd42d286b509f619243bd8005169900961dd89b480030064004800d0c1e0c3c00a861500021cc401a878b02e206145fe803b02c6009201ac01500021cc4010800d0052014a000c00d0c2a0064004860f061e0004295818517fa217401a803b004b18ac43488830fce00942bc82510fde2c041138186807714ac0c28035006e2e5a01cc0090a56008401f8b01139a0122019c03f01b9000600686150012183c187803309b6144c35581630072220c01d8001093a021c1284001801a006426d860f0a261aac0b1877d0c2a0c3c01c862b0af2157c434802100de152c0ad81c504721f8c35c86d1000200940e680b3054a05cc020403b801a006430a830f007218ac2bc855f10d2008426d860f0a261aac037854b02b6058c0e282b3005200ac11c87e30d721b440008025039a02cc152817301b6088401d806b034e2252000c4db0002315c5044039801a136c30785130d56185431680378012117c227800d0c2a00542b3814d0fc61684312403380320084019871f005200bc4f587228067003400c86150c1e00840e2830f02c600cc68a862b10d2152c2af857902b600dc3be80390a5200f401280b300820a6448c40418442086403581e70e2900f607f81f080730024006804f03a100de0108029005e171c15c8195144100ce0068019089600bc472800908be113c00686150c1e15b42b3814d009e0dda017c00d001200840e282b300e60a7c212826d10c60c84058831c80570024010800d093a330425e82e7024a0902014c2b3038a0bec0364025801a00240b1861513ca21a42bc84e0803b07140a482df0a9a02040a1803304390066009801d0eb2008400c80b110d6043200cc00d0e3600840e281630e860bec15382470031007600a8750803300640f7811101d2275a00cc2b9032a275a00ac009081e005400c800b008a002420780150032002c56687588033002400e8925001a183c0048523003a0084207801500522f4c01780190fb61dfc06386990e4a01ec2e4827f00b600ac08b810517e600dc0be818f09ce1ec40128285144e1e342e981750db217542598bd900ed00be014801d001a0024017803900ea1c7c5bb87f100861caa017c01d001a183c0048523081e006403d802f08ba04cc0608a4b113a12644aa84610c0e0d3c4418037144e192417b8231045208b453285d5017213ac0b44037801a183c004852314c629fc03d8029081e0064010826b14ca1fba017c02f0012148c006807b00520074307840f00320084063805b0d3200ac08b8bf302e605f40c784e7006e0094513803d14fe05d2012c00d0c1e002434c807b003a04b4012403d80120084006860f0a4600a403487b70efa01ec2078019144e05d42ea8bd90fe100de0e282fb012e0a9c01382df042229e2017c021038a00a42e480150012003414f8793056601ca016c6b30d3601041338af88053148c0c280f9005a00d4014402d853202ec1524029801200342918b0300f629a404c834d0199007600980150eb1005e0418aa4802b005c004c02f0a56007400a802d011e1fac398800d00421d4401e805710620154417885513ca00dc0bb818517fa2e3420d86ad0c0a07c400486cb0d6e00a202bc1c50cda0ba410482e4807b00f4017c02d002a1e2c017802104b6023a017c015005a1e2c006802f10621fac398805382c61ef2017c01d002a00b40478021038a053a016c02d001a00bc566801e805b014c0168055012624043ab4055803a071c010866f0b1d014e017803d802a2682016c02d005e2b34156402f801a014c00a8019007a1dfc0108055113600bc092897f003d01560068053002a006401e872500a9014e156803d001a005400c8021003a1f6c13f82e906761dfc39287c900ae01643d8828500b60414029831f0101016e4268607122a13ac4804059801a005400c803d018e00743e485f70c1e29fc0444057801a005400c803d018e0cec2918021003a1f6c13f87250f92183c092805b12b6088c14287b1052a2a5465e884d0e82062201ec00d007a00740e38021002a0064155403d803a071c01081c5007a152c02c866f0dba1e4a01ec01d038e00840e28015007a1e4c17482e501ea044c571403d801a00740e38021038a053c120825b055a1ce43fd87c5047a0a543a0880e803b00546028057007a005439887eb105620c404f8021003a059c0c2852b054a181417d84ef054e157c14382e480af00f400a805710621fac398824280af00740108015007a01e43c5403d82da0ab4566801d0042015c01e854b00b219bc1ff87930a16026c0fb8158807b01c4010801d055a03040068523007a059c52c8c8508322a744aa8d09083a180c0a7827b09220fd40318061010a1f8a038c2ad003a008401e816700e100f6156801d0042) (ReplayFast.packedGroup 5 0x183c00480210f9a17b42cc84a50b2e30ca001c00d01e21f6a000c01500021fac305800106721fec00180050f020614456400580020084014808b0f65000e0008393071e0cfc19c800700061c9c19e800d11b61ecc08087810a5606140a240018002189c00c801500120084006860f00561cc4002852b001606e441782dd089601940c28a550fce151c45683b9004a006a005c00b000a14ac09a400b802a00ac000800f105e001429580190e6200840e28009001a157c00b811b0f7a201c17d8285004e0184153801d01020b8c03282df00ce01440644005802a00ac3988009001a183c000830f004200143c58523012e1ef453182bd0016136c465859f11b6017c0ba88e70d6a04bc373400b80020014006801500561e2c04b87bd0c1e002415e8a630e62002c01580150f1606bc0008005001a025c3de860f0032002429182bd14c60084398830f02ea00442cc826b0bba0fa43e08806801715bc00584248057182c00040178ac215bc006860f00120af45318621004200b435d86ed00be32042e6843708762c0414d867f03ba0a741604011827a2eec06e400b8012003430782e710c6330400b40058c4e0024010800b0a960b5c16e400180320024010800d0c1e000439c80050a56061401587e7002206e452a88ad0772006c1ca80258c3e12742c086eb0395006e52a84db17fa0024010800d18ce220c2cd85a509f606840cf81bf0d0e00f442f4011801200142958019000200340c2802b0fce1ce4307830f004a00441ca861f093a017c1488c6f09760944345801b0e26180c2d485cb09dd009629580151062002406f84bb0936145c4078047068e0df2008c009000a14ac00c800100420054418800d030a00ac3f38bfd0e72183c6338883005e151c26e829309de157c2a48649004a1f1446d82f3002100be37680090a5600343f38739002a20c4307888303961fbc24d8b370c92145c11489c1101d00ae0008021000a0614295800d0012006439c860f061e1ab401783950c3e12746608437005629ac63784db14aa160401c8609039a1c1a017c00d0012061429586ad17fa005423786f10dea137430e84ef0a9206ec25a8033169900ae0068009003200040108015106200140c2852b0d5a112c5fe87390c1e0714219861f093a330421b8c6f05ce006c3e282a7004a157c0ac817715a62e3442180b101861b2c05e8b7080372ff400a8009001a298c14a829b11b607c433f802d003500960e280a9003a0d4c16f807f03ce0872002c00d0012006400080210c1e07143c982b3005201cc3e2829f0c4200c401780050b4a192436c8920800b00640008793005e136c004800d0042)) (q (ReplayFast.packedGroup 2 0x157c00080030ada073c003851309b60084004832303c61c942bc8567001a185414681630096001401b8c57003e008401180010e4a157c004800d09c20a6405982a502e6088410c806b0611001e010800100120c8c006828d08ae16dc0008009064600840258023035202040508766800b15e42b3855f001a) (ReplayFast.packedGroup 1 0x18013001224940004003800200340048c0301ed0006006800100061f24026816080070054000808f0c160014000805d00050016000800d01fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2290151 : (runProg 6 (evenMask 217) (s2290151,get4 s2290151 0) p2290151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h58 h60 h64 h75 h91 h107 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2290151 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1098 u30 30) u150 150),Z2055,(R u57 Z2925 57)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1221,Z2368,Z3321⟩,⟨Z679,(R u91 Z1584 91),(R Z2620 u179 179),Z3757⟩,⟨(R u50 Z877 50),Z1852,Z2777,Z3985⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨(R u71 Z368 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2392,Z3388⟩,⟨(R u7 Z720 7),Z1642,Z2657,Z3901⟩,⟨Z924,(R u101 Z1895 101),Z2813,Z4006⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R u71 Z1169 71),(R Z2299 u173 173),Z3225⟩,⟨Z453,(R (R Z1472 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3547⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u114 114) u124 124),(R Z3941 u76 76)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1934 101),Z2855,Z4060⟩⟩,⟨⟨(R Z270 u5 5),Z1198,Z2344,Z3294⟩,⟨Z599,Z1542,(R u57 Z2499 57),Z3689⟩,⟨(R u1 Z821 1),(R Z1787 u43 43),(R u50 Z2754 50),Z3964⟩,⟨Z1050,(R u101 (R u71 Z2000 71) 101),Z2889,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1106,(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z339 7),Z1225,Z2372,Z3327⟩,⟨Z683,(R u91 Z1592 91),(R (R Z2644 u113 113) u123 123),Z3816⟩,⟨(R u26 Z881 26),Z1869,Z2793,Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1137 7),(R u107 Z2250 107),Z3166⟩,⟨(R u1 Z392 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2411,Z3443⟩,⟨Z761,Z1651,(R u60 (R u50 Z2661 50) 60),Z3912⟩,⟨Z947,(R u101 Z1901 101),Z2829,Z4012⟩⟩,⟨⟨Z162,Z1177,(R (R Z2325 u105 105) u125 125),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z457 26),(R (R Z1495 u89 89) u125 125),Z2476,Z3613⟩,⟨Z798,(R u50 Z1726 50),(R u37 Z2703 37),(R Z3947 u76 76)⟩,⟨Z1011,(R u101 Z1939 101),Z2859,Z4065⟩⟩,⟨⟨Z289,Z1202,Z2349,Z3304⟩,⟨Z635,Z1555,(R u50 Z2554 50),Z3699⟩,⟨(R Z833 u145 145),Z1818,(R u50 Z2760 50),Z3968⟩,⟨Z1058,Z2028,Z2903,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4113,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1112,Z2124,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z343 7),Z1231,Z2376,Z3353⟩,⟨Z701,Z1614,(R u50 Z2648 50),Z3824⟩,⟨Z891,(R u37 Z1879 37),(R Z2800 u114 114),Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1146 7),(R (R Z2275 u76 76) u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z440,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2435,Z3471⟩,⟨Z770,Z1656,(R u60 Z2665 60),Z3921⟩,⟨(R u91 Z958 91),(R u37 Z1907 37),Z2834,Z4050⟩⟩,⟨⟨Z180,Z1187,Z2333,Z3245⟩,⟨Z484,Z1528,Z2483,Z3645⟩,⟨(R (R Z805 u76 76) u79 79),Z1734,(R u37 Z2714 37),(R Z3951 u76 76)⟩,⟨Z1018,Z1958,Z2875,Z4069⟩⟩,⟨⟨(R u7 Z305 7),Z1209,Z2356,(R Z3311 u124 124)⟩,⟨Z652,Z1563,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3742⟩,⟨(R (R Z859 u89 89) u113 113),Z1830,(R u50 Z2766 50),Z3973⟩,⟨(R Z1072 u69 69),Z2034,Z2909,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1124,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u71 Z363 71),(R u57 (R u26 Z1245 26) 57),Z2381,Z3382⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2652 60),Z3868⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1889 101),Z2806,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R u37 Z2284 37),(R u122 Z3202 122)⟩,⟨Z447,(R (R Z1468 u30 30) u157 157),Z2450,Z3506⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2680,Z3935⟩,⟨Z976,(R u37 Z1911 37),Z2841,Z4054⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z1194,Z2340,(R Z3262 u123 123)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1535,Z2487,Z3665⟩,⟨Z811,(R Z1759 u114 114),(R u101 Z2736 101),(R Z3958 u76 76)⟩,⟨Z1023,(R u37 (R u7 Z1974 7) 37),(R (R Z2883 u64 64) u184 184),Z4075⟩⟩,⟨⟨(R u7 Z315 7),Z1215,Z2362,(R Z3316 u124 124)⟩,⟨(R Z674 u142 142),(R Z1579 u27 27),(R Z2615 u179 179),Z3752⟩,⟨(R u26 Z869 26),(R (R Z1842 u44 44) u164 164),(R u50 Z2770 50),Z3979⟩,⟨Z1083,Z2050,(R u57 Z2921 57),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4103,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1102 u30 30) u150 150),Z2056,(R u57 Z2926 57)⟩,⟨Z334,Z1222,Z2369,Z3322⟩,⟨Z680,(R u91 Z1586 91),Z2626,Z3810⟩,⟨(R u26 Z878 26),Z1865,Z2781,Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u107 (R u75 Z2203 75) 107),(R u57 Z3123 57)⟩,⟨(R u71 Z369 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2404 u43 43),Z3390⟩,⟨(R u7 Z725 7),Z1644,(R u60 (R u50 Z2658 50) 60),Z3907⟩,⟨(R Z938 u27 27),(R u101 Z1896 101),Z2815,Z4007⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R u71 Z1171 71),(R u101 Z2304 101),Z3226⟩,⟨(R u26 Z454 26),(R Z1473 u157 157),Z2463,Z3550⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),(R (R Z2697 u114 114) u124 124),(R Z3944 u76 76)⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1936 101),Z2856,Z4061⟩⟩,⟨⟨Z284,Z1199,Z2345,Z3298⟩,⟨(R Z620 u5 5),Z1546,(R u57 Z2503 57),Z3691⟩,⟨(R u1 Z823 1),(R Z1791 u43 43),Z2755,Z3965⟩,⟨Z1051,Z2011,Z2892,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1107,(R u57 Z2074 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u7 Z340 7),Z1226,Z2373,Z3328⟩,⟨Z687,Z1594,(R Z2645 u123 123),Z3820⟩,⟨(R u50 (R u26 Z882 26) 50),Z1870,Z2794,Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),(R u107 Z2251 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),(R u91 (R u75 Z1373 75) 91),(R u107 Z2414 107),Z3445⟩,⟨Z764,Z1653,(R u60 (R u50 Z2662 50) 60),Z3915⟩,⟨(R u91 Z948 91),(R u101 (R Z1904 u69 69) 101),Z2830,Z4013⟩⟩,⟨⟨Z163,Z1182,Z2329,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u26 Z459 26),(R (R Z1496 u89 89) u125 125),Z2479,Z3632⟩,⟨Z799,(R u50 Z1728 50),(R u37 Z2706 37),(R Z3948 u76 76)⟩,⟨Z1014,(R u101 Z1940 101),Z2862,Z4066⟩⟩,⟨⟨Z290,Z1203,Z2351,Z3305⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1556,(R u50 Z2560 50),Z3701⟩,⟨(R u65 Z840 65),Z1819,Z2762,Z3969⟩,⟨Z1060,Z2029,Z2906,Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,Z1115,Z2126,(R u57 Z3010 57)⟩,⟨(R u7 Z344 7),Z1233,Z2377,Z3359⟩,⟨Z702,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 (R u50 Z2649 50) 60),Z3825⟩,⟨Z902,(R u37 Z1882 37),(R Z2801 u114 114),Z3997⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R u7 Z1148 7),Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z443 26),(R u91 Z1425 91),Z2437,Z3500⟩,⟨Z771,Z1657,Z2666,Z3925⟩,⟨(R u91 Z961 91),(R u37 Z1908 37),Z2836,Z4051⟩⟩,⟨⟨Z183,Z1189,Z2335,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R (R Z489 u73 73) u76 76) u90 90),Z1529,Z2484,Z3651⟩,⟨(R (R Z806 u76 76) u79 79),Z1749,(R u37 Z2716 37),(R Z3953 u76 76)⟩,⟨Z1019,(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184),Z4070⟩⟩,⟨⟨(R u7 Z306 7),Z1210,Z2358,(R Z3312 u124 124)⟩,⟨Z653,Z1568,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3743⟩,⟨Z864,Z1831,Z2767,Z3975⟩,⟨(R Z1074 u69 69),Z2035,Z2910,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1125,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u71 Z364 71),(R u57 Z1253 57),Z2382,Z3384⟩,⟨(R u7 Z713 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2654,(R Z3895 u76 76)⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1890 101),Z2807,Z4003⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u71 Z1163 71),(R u37 Z2285 37),(R u122 Z3203 122)⟩,⟨(R u26 Z450 26),(R (R Z1469 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2683,Z3937⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1913 37),Z2843,Z4055⟩⟩,⟨⟨Z247,Z1195,Z2341,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z1536,(R u57 (R u50 Z2490 50) 57),Z3666⟩,⟨(R u1 Z814 1),(R Z1761 u114 114),(R u101 Z2742 101),(R Z3959 u76 76)⟩,⟨Z1032,(R u101 (R u71 Z1988 71) 101),(R (R Z2884 u64 64) u184 184),Z4077⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1217,Z2365,Z3317⟩,⟨(R (R Z675 u30 30) u142 142),(R u91 Z1580 91),(R Z2616 u179 179),Z3753⟩,⟨(R u50 Z871 50),(R (R Z1843 u44 44) u164 164),(R u50 Z2771 50),Z3980⟩,⟨Z1088,Z2051,(R u57 Z2922 57),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1103,Z2057,(R u57 Z2927 57)⟩,⟨(R u7 Z336 7),Z1223,Z2370,Z3324⟩,⟨Z681,Z1588,(R (R Z2641 u113 113) u123 123),Z3811⟩,⟨(R u50 (R u26 Z879 26) 50),Z1866,Z2783,Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),(R u107 (R u75 Z2214 75) 107),(R u57 Z3124 57)⟩,⟨(R u71 Z370 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2408 u43 43),Z3412⟩,⟨Z758,Z1646,(R u50 Z2659 50),Z3909⟩,⟨(R Z943 u27 27),(R u101 Z1898 101),Z2817,Z4008⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3231⟩,⟨Z455,Z1487,Z2470,Z3551⟩,⟨Z780,Z1712,(R (R Z2699 u114 114) u124 124),(R Z3945 u76 76)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z1937 101),Z2857,Z4063⟩⟩,⟨⟨Z285,Z1200,Z2346,Z3299⟩,⟨(R Z621 u5 5),(R Z1551 u90 90),(R u50 Z2548 50),Z3696⟩,⟨(R u1 Z825 1),(R u107 Z1799 107),Z2757,Z3966⟩,⟨Z1053,Z2025,Z2897,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1108,(R Z2086 u43 43),(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124)⟩,⟨(R u7 Z341 7),Z1227,Z2374,Z3351⟩,⟨Z693,(R u91 Z1597 91),(R (R Z2646 u113 113) u123 123),Z3821⟩,⟨(R u50 Z883 50),(R u37 Z1873 37),Z2795,Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),(R u107 Z2254 107),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),(R u91 (R u75 Z1375 75) 91),(R u107 Z2420 107),Z3446⟩,⟨Z765,Z1654,(R u50 Z2663 50),Z3917⟩,⟨Z950,Z1905,Z2832,Z4015⟩⟩,⟨⟨Z164,Z1183,Z2330,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u26 Z460 26),(R Z1497 u125 125),Z2480,Z3635⟩,⟨Z800,(R u50 Z1729 50),(R u37 Z2710 37),(R Z3949 u76 76)⟩,⟨Z1016,(R u101 Z1941 101),Z2863,Z4067⟩⟩,⟨⟨Z293,Z1205,Z2353,Z3306⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1557,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3703⟩,⟨(R u65 Z843 65),Z1822,(R u50 Z2764 50),Z3970⟩,⟨Z1064,Z2031,Z2907,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1120,Z2135,(R u57 Z3106 57)⟩,⟨(R Z360 u136 136),(R u57 (R u26 Z1242 26) 57),Z2378,Z3372⟩,⟨Z703,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u50 Z2650 50),Z3854⟩,⟨(R (R Z912 u90 90) u114 114),(R u37 Z1885 37),(R Z2804 u114 114),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4148,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u37 Z2278 37),(R u122 Z3195 122)⟩,⟨Z444,(R (R (R Z1446 u76 76) u90 90) u124 124),Z2439,Z3501⟩,⟨Z772,Z1658,(R u60 Z2667 60),Z3929⟩,⟨Z970,(R u37 Z1909 37),Z2837,Z4052⟩⟩,⟨⟨Z186,Z1191,Z2336,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z1530,Z2485,Z3661⟩,⟨(R (R Z807 u76 76) u79 79),Z1753,(R Z2722 u181 181),(R Z3955 u76 76)⟩,⟨Z1021,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u7 Z311 7),Z1212,Z2359,(R Z3313 u124 124)⟩,⟨Z665,Z1569,Z2594,Z3745⟩,⟨(R u26 Z866 26),(R (R Z1839 u44 44) u164 164),Z2768,Z3976⟩,⟨(R Z1075 u69 69),Z2048,Z2911,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,(R (R Z2142 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u71 Z365 71),(R u57 Z1254 57),Z2385,Z3385⟩,⟨(R u7 Z714 7),Z1634,(R u60 Z2655 60),Z3897⟩,⟨Z917,(R u101 Z1891 101),Z2808,Z4004⟩⟩,⟨⟨⟨Z153,Z4158,Z153,Z153⟩,(R u71 Z1165 71),(R u37 Z2287 37),(R Z3208 u125 125)⟩,⟨Z451,(R (R Z1470 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2692,(R Z3939 u76 76)⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1915 37),Z2847,Z4056⟩⟩,⟨⟨Z261,Z1196,Z2342,Z3292⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z1540,(R u57 (R u50 Z2493 50) 57),Z3668⟩,⟨(R u1 Z817 1),(R Z1763 u114 114),(R (R Z2748 u113 113) u125 125),Z3960⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R Z2885 u64 64) u184 184),Z4078⟩⟩,⟨⟨(R u71 Z321 71),Z1219,Z2366,Z3318⟩,⟨(R (R Z676 u30 30) u142 142),Z1581,(R Z2618 u179 179),Z3754⟩,⟨(R u50 (R u26 Z873 26) 50),(R (R Z1844 u44 44) u164 164),(R u50 Z2772 50),Z3983⟩,⟨Z1089,Z2053,(R u57 Z2923 57),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4105,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,Z2059,(R u57 Z2928 57)⟩,⟨(R u7 Z338 7),Z1224,Z2371,Z3325⟩,⟨Z682,(R u91 Z1590 91),(R (R Z2642 u113 113) u123 123),Z3813⟩,⟨(R u50 Z880 50),Z1867,Z2788,Z3988⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3158⟩,⟨Z386,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u107 Z2409 107),Z3420⟩,⟨Z759,Z1650,(R u50 Z2660 50),Z3911⟩,⟨(R u91 Z945 91),(R u101 Z1899 101),Z2824,Z4010⟩⟩,⟨⟨⟨Z161,Z4167,Z161,Z161⟩,(R u71 Z1175 71),(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u26 Z456 26),(R Z1494 u89 89),Z2471,Z3610⟩,⟨Z782,(R u50 Z1724 50),Z2700,(R Z3946 u76 76)⟩,⟨Z1006,(R u101 Z1938 101),Z2858,Z4064⟩⟩,⟨⟨Z287,Z1201,Z2348,Z3300⟩,⟨(R Z625 u5 5),Z1553,(R u50 Z2551 50),Z3697⟩,⟨(R u1 Z828 1),(R Z1814 u67 67),(R u50 Z2758 50),Z3967⟩,⟨Z1054,Z2026,Z2901,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z342 7),Z1228,Z2375,Z3352⟩,⟨Z699,Z1606,Z2647,Z3823⟩,⟨(R u50 (R u26 Z884 26) 50),(R u37 Z1874 37),Z2799,Z3994⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),Z2260,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z410 u11 11) u137 137),(R u91 (R u75 Z1384 75) 91),(R Z2432 u79 79),Z3469⟩,⟨Z768,Z1655,(R u60 Z2664 60),Z3918⟩,⟨(R u91 Z952 91),(R u37 Z1906 37),Z2833,Z4016⟩⟩,⟨⟨Z179,Z1184,Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨Z462,(R (R Z1498 u89 89) u125 125),Z2482,Z3644⟩,⟨Z804,(R u50 Z1732 50),(R u37 Z2712 37),(R Z3950 u76 76)⟩,⟨Z1017,Z1957,Z2869,Z4068⟩⟩,⟨⟨(R Z297 u69 69),Z1206,Z2354,Z3310⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1562,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3704⟩,⟨(R u65 Z849 65),Z1828,(R u50 Z2765 50),Z3971⟩,⟨(R Z1070 u69 69),Z2033,Z2908,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1123,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R u71 Z362 71),(R u57 (R u26 Z1244 26) 57),Z2380,Z3375⟩,⟨Z704,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u50 Z2651 50),Z3866⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 (R Z1888 u5 5) 37),(R Z2805 u114 114),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4149,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u37 Z2281 37),(R u122 Z3201 122)⟩,⟨(R u26 Z446 26),Z1447,Z2444,Z3505⟩,⟨Z773,Z1659,Z2679,Z3931⟩,⟨Z971,(R u37 Z1910 37),Z2839,Z4053⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1193,Z2339,(R (R Z3260 u123 123) u125 125)⟩,⟨Z557,Z1534,Z2486,Z3663⟩,⟨(R (R Z809 u76 76) u79 79),Z1756,(R u101 Z2729 101),(R Z3956 u76 76)⟩,⟨Z1022,(R u37 (R u7 Z1973 7) 37),(R Z2882 u184 184),Z4074⟩⟩,⟨⟨(R u7 Z314 7),Z1213,Z2361,(R Z3315 u124 124)⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1574 u27 27),Z2613,Z3746⟩,⟨(R u50 Z868 50),(R Z1841 u164 164),Z2769,Z3978⟩,⟨Z1076,Z2049,(R u57 Z2919 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1127,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u71 Z367 71),(R u26 Z1296 26),Z2386,Z3386⟩,⟨(R u7 Z719 7),Z1636,(R u60 Z2656 60),Z3899⟩,⟨Z921,(R u101 Z1892 101),Z2811,Z4005⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u71 Z1167 71),(R u37 Z2290 37),Z3211⟩,⟨(R u26 Z452 26),(R (R Z1471 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u114 114) u124 124),(R Z3940 u76 76)⟩,⟨(R Z993 u148 148),(R u101 Z1933 101),Z2850,Z4058⟩⟩,⟨⟨(R Z269 u5 5),Z1197,Z2343,Z3293⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1541,(R u57 (R u50 Z2497 50) 57),Z3670⟩,⟨(R u1 Z819 1),Z1765,Z2753,Z3961⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),Z2886,Z4079⟩⟩,⟨⟨(R u71 Z322 71),Z1220,Z2367,Z3319⟩,⟨(R (R Z678 u30 30) u142 142),Z1583,(R Z2619 u179 179),Z3756⟩,⟨(R u26 Z875 26),Z1851,Z2773,Z3984⟩,⟨(R (R Z1097 u30 30) u150 150),Z2054,(R u57 Z2924 57),Z4101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2290151 ok2290151)
