import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 106115691405495) (lf 1044961022799544484)) (node (node (lf 95117487743109) (lf 16644243480) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 14564253893) (lf 139654017433774)) (node (node (lf 117108257235091) (lf 12483739706) (lf 117108257235091) (lf 117108257235091)) (lf 8707709974640019669132) (lf 51132995510293) (lf 3482023)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856916) (lf 68725987057741) (lf 3522875))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 6644080675) (lf 7084410014100092207262) (lf 1044962122311188646)) (node (node (lf 927837191354318982) (lf 16644276252) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920688686960707141640) (lf 1794243) (lf 679987)) (node (node (lf 7822230220957885309074) (lf 13087752250) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226795) (lf 12617996332616565440534) (lf 3326223)) (node (node (lf 88521223397525) (lf 126459138850916) (lf 88521223397525) (lf 88521223397525)) (lf 104465887019158) (lf 139103322218709) (lf 3211591))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 106115624206496) (lf 109412288176133265261609002)) (node (node (lf 14027202705) (lf 126455112319016) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 15906611405) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416572945) (lf 16711885015) (lf 3490077)) (node (lf 4228112407) (lf 855787295844221082) (lf 1585320401457348640) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 2080903) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499043) (lf 15369609413) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 17047060524) (lf 46730922074131) (lf 46730922074131)) (lf 102266259726498) (lf 15101206673) (lf 2089198)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 6241869851) (lf 3162411)) (node (lf 35736342732825) (lf 139101174472885) (lf 15504007331) (lf 3457381)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 106115691372719) (lf 61029808365607)) (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 10847144907794593103878) (lf 14027366537) (lf 1657385143260282928)) (node (node (lf 86321931657349) (lf 1491023) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 12544200348022960848916) (lf 3211529)) (node (node (lf 102815008776339) (lf 17047388244) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995733) (lf 51132995575837) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 11208532131) (lf 1581121) (lf 128108608659625)) (node (node (lf 5435957261) (lf 98967321215016) (lf 5435957261) (lf 5435957261)) (lf 1333091880732491784) (lf 5436448781) (lf 1728691)) (node (node (lf 17044108140563) (lf 117660227125306) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 118761685926086) (lf 3277079)) (node (node (lf 121508719763613) (lf 16644882534) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 139103322218653) (lf 3244363))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 55528357437477) (lf 680003) (lf 7315742765)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 32438613270563) (lf 647239) (lf 1711436586065690716)) (node (node (lf 18143619768329) (lf 138551351017536) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 136904298930389) (lf 3326241)) (node (lf 10805829787) (lf 106115557187765) (lf 123709823844512) (lf 3539287))) (node (node (node (lf 11342520453) (lf 98966247473176) (lf 11342520453) (lf 11342520453)) (lf 95119098552453) (lf 15369543813) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 11068532859376786292748) (lf 6107603027) (lf 17114710206)) (node (node (lf 972861642219094152) (lf 14227767375) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282405043) (lf 14698569883) (lf 3440941)) (node (lf 35736342700049) (lf 103915996946589) (lf 1603340847750594628) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 7084274890716363292816) (lf 140200686117023) (lf 13208364209366475784230)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005338443943) (lf 1044949476048404616) (lf 974947)) (node (node (lf 117108257235077) (lf 15033876576) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 117112149942421) (lf 3195149)) (node (node (lf 981886983952629915) (lf 16644751446) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517749035156) (lf 105181121531399715726917660) (lf 3473729))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 1441187619047604256) (lf 16712016101)) (node (node (lf 5436219409) (lf 11274838056) (lf 5436219409) (lf 5436219409)) (lf 128104984289447) (lf 7315628109) (lf 16712007896)) (node (node (lf 10256777031044682629126) (lf 16644522042) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737416622121) (lf 118211594469526) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 2081016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11585104751532957843482) (lf 139103053652125) (lf 3178833))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 29140078338053) (lf 1728707) (lf 7315693645)) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (lf 58827831861283) (lf 1695943) (lf 1711436586065690716)) (node (node (lf 1261025489527685128) (lf 14362001475) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751766673) (lf 136903762026649) (lf 3211559)) (node (lf 12819095707) (lf 103916399665325) (lf 1859683) (lf 3408225))) (node (node (node (lf 11342651529) (lf 10201096216) (lf 11342651529) (lf 11342651529)) (lf 99517413499013) (lf 125908377182341) (lf 1957999)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 103915460059301) (lf 14430150867) (lf 3227907)) (node (node (lf 32437673631771) (lf 2031695) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 68725987057755) (lf 3391797)) (node (lf 88521357631641) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 8265006124671624741008) (lf 140200551866543) (lf 131407277777063)) (node (node (lf 1302663) (lf 117658213859356) (lf 1302663) (lf 1302663)) (lf 127005875364007) (lf 630851) (lf 1007699)) (node (node (lf 117110136348821) (lf 16912924796) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 990909030104334484) (lf 3211535)) (node (node (lf 51129505521677) (lf 126458870415456) (lf 51129505521677) (lf 51129505521677)) (lf 105015642841239) (lf 139103053766869) (lf 3178821))) (node (node (node (lf 10000375941) (lf 1490951) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 869299194305052832) (lf 1117020816129425576)) (node (node (lf 11879456905) (lf 116559507521576) (lf 11879456905) (lf 11879456905)) (lf 8560081976655523119240) (lf 14832771277) (lf 16712007896)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 3288703017) (lf 119311441764505) (lf 3326235)) (node (lf 4228128799) (lf 105015911276699) (lf 1843297) (lf 3391829))) (node (node (node (lf 22541666164741) (lf 2031751) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 55531042021381) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 6510223377) (lf 16980476092)) (node (node (lf 119307280507029) (lf 15301640259) (lf 119307280507029) (lf 119307280507029)) (lf 864788446912512144) (lf 16711884953) (lf 3408169)) (node (lf 18144022470681) (lf 139100906021037) (lf 6913024035) (lf 3342691))) (node (node (node (lf 42334217805837) (lf 117657945423896) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855906) (lf 12027736546106338197510) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884133) (lf 14430134419) (lf 3326211)) (node (node (lf 50029859659795) (lf 2080847) (lf 50029859659795) (lf 50029859659795)) (lf 12550824083) (lf 68725718605853) (lf 3522869)) (node (lf 123705863954585) (lf 35738356244527) (lf 130307766132901) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 106115691405487) (lf 1062975421309026468)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 56627600613411) (lf 15638077639) (lf 202317522370640)) (node (node (lf 99516339626131) (lf 12886392896) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 3514795)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 53332555702301) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 2886000675) (lf 9371810785588751483038) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 1333091880732508196) (lf 119860593524930) (lf 13651140118577370775602)) (node (node (lf 7822230218758660702340) (lf 12482895930) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 12618104422856248672278) (lf 3358995)) (node (node (lf 88521223397517) (lf 16644866148) (lf 88521223397517) (lf 88521223397517)) (lf 100617260679318) (lf 123709890928797) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 55528894275619) (lf 106115489988768) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 16644374568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 25841543503907) (lf 14832738445) (lf 8255266875)) (node (node (lf 7895918115861830975622) (lf 125357211287616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477609) (lf 14564384921) (lf 3522845)) (node (lf 6375596055) (lf 855787295844155546) (lf 1585320401323032608) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 85772107743256) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565667) (lf 13758931077) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 12215287860) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 1008921229322190992) (lf 17114710206)) (node (node (lf 119307817394325) (lf 16913031292) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 6376087579) (lf 3195179)) (node (lf 53328528777241) (lf 106115557073053) (lf 1035953273856082082) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 106115691372703) (lf 65428391780391)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 100616656707747) (lf 15638143173) (lf 202317522141232)) (node (node (lf 99516339658901) (lf 1695926) (lf 99516339658901) (lf 99516339658901)) (lf 3154468903) (lf 1531274456545656852) (lf 3227913)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 99517816152213) (lf 68725718556701) (lf 3375425))) (node (node (node (lf 4630618117) (lf 10200743943) (lf 4630618117) (lf 4630618117)) (lf 11476967587) (lf 1441187619047604256) (lf 16712016103)) (node (node (lf 2214731785) (lf 12215189544) (lf 2214731785) (lf 2214731785)) (lf 92919941079177) (lf 6241755205) (lf 15168323762)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 118761685926038) (lf 3375385)) (node (node (lf 6936696433977169445004) (lf 138553901154406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11584834533905444192282) (lf 139103053717709) (lf 3260747))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 29139809902597) (lf 811075) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 12215222316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831877675) (lf 778319) (lf 208915598884972)) (node (node (lf 10330320810210796666888) (lf 17047224384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751783081) (lf 123709622493337) (lf 3359011)) (node (lf 10805829783) (lf 106115557187757) (lf 123709823778976) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 12215058456) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 125908377247941) (lf 138554371768524)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786243596) (lf 5704933395) (lf 3162371)) (node (node (lf 972865490711134344) (lf 14228774996) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550840499) (lf 120960977617050) (lf 3457325)) (node (lf 53330676293657) (lf 139100905971885) (lf 1603340847750594596) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 105015911309487) (lf 13208400238163494748198)) (node (node (lf 1187975) (lf 13087506460) (lf 1187975) (lf 1187975)) (lf 127005875314855) (lf 1044953874094915720) (lf 974931)) (node (node (lf 117110136316053) (lf 15302312036) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 990910679573217476) (lf 3244301)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 846776247694688404) (lf 123709890978005) (lf 3506497))) (node (node (node (lf 10000343173) (lf 11275395112) (lf 10000343173) (lf 10000343173)) (lf 15235080355) (lf 1441187619047604256) (lf 136904835899561)) (node (node (lf 10805715085) (lf 13087604776) (lf 10805715085) (lf 10805715085)) (lf 128104447385737) (lf 6241755149) (lf 2040040)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 4362477615) (lf 123709622509781) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 17047715964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11585104749883086422042) (lf 8265136760400524181660) (lf 3211601))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 55528894341157) (lf 1859779) (lf 7315693613)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (lf 10994736874783114616866) (lf 1958095) (lf 208915598770268)) (node (node (lf 1261025489527668744) (lf 14362894422) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106114751733905) (lf 16711950553) (lf 3227943)) (node (lf 12819095703) (lf 103916399665309) (lf 6913040483) (lf 3440993))) (node (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 8412670172895966150788) (lf 7449960551)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 130303739125925) (lf 14698586323) (lf 3252619)) (node (node (lf 32437539397651) (lf 2031823) (lf 32437539397651) (lf 32437539397651)) (lf 12282388643) (lf 53332555816989) (lf 3424565)) (node (lf 106113677910173) (lf 9298023808194401697964) (lf 1603340847750348836) (lf 3244399)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 8265006124671490523280) (lf 140200551866527) (lf 131407143526599)) (node (node (lf 1433735) (lf 123155772080156) (lf 1433735) (lf 1433735)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1007667)) (node (node (lf 117110136283269) (lf 2080950) (lf 117110136283269) (lf 117110136283269)) (lf 12819243183) (lf 990910679573102740) (lf 3244303)) (node (node (lf 10478164982626875818004) (lf 16644833376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 100617327796375) (lf 121510733455517) (lf 3195205))) (node (node (node (lf 11074117765) (lf 1491079) (lf 11074117765) (lf 11074117765)) (lf 24741763391523) (lf 106115624304816) (lf 7315742763)) (node (node (lf 14026940553) (lf 117659019165736) (lf 14026940553) (lf 14026940553)) (lf 1044928033423917192) (lf 15906513101) (lf 16712007896)) (node (node (lf 118209782161559) (lf 12885549120) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 15101272279) (lf 3375389)) (node (lf 2080595991) (lf 105015911211163) (lf 53332690051153) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 16912449543) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552483) (lf 11953868503918561476612) (lf 68726792429645)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 12396644407632502292496) (lf 16980345020)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 864788446778294416) (lf 1794139) (lf 3424553)) (node (lf 35736342749213) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3375461))) (node (node (node (lf 9887797112474236461060) (lf 123155503644696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412490009117514285188) (lf 15503909063) (lf 140203773452463)) (node (node (lf 46732801122309) (lf 16644472884) (lf 46732801122309) (lf 46732801122309)) (lf 6936768500368374268044) (lf 14698569875) (lf 3350935)) (node (node (lf 50031738740763) (lf 2080975) (lf 50031738740763) (lf 50031738740763)) (lf 6863008549520194945170) (lf 53332555767885) (lf 3359035)) (node (lf 123708011454623) (lf 35738356244511) (lf 130307497435301) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 106115691405471) (lf 1062977070777794724)) (node (node (lf 112711552868493) (lf 17046896664) (lf 112711552868493) (lf 112711552868493)) (lf 56628003282983) (lf 15638143175) (lf 202317522370608)) (node (node (lf 117108525670547) (lf 1491011) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 120407060603027) (lf 16644735060) (lf 120407060603027) (lf 120407060603027)) (lf 1387137825643986964) (lf 68725987057693) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 6644129827) (lf 9371810785588483047582) (lf 136904835916005)) (node (node (lf 1140957193) (lf 17046929436) (lf 1140957193) (lf 1140957193)) (lf 10920688686960707141640) (lf 1679437) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 13893058618) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 12618104419007622332438) (lf 3490067)) (node (node (lf 121506840682651) (lf 138553766936676) (lf 121506840682651) (lf 121506840682651)) (lf 104465886920854) (lf 139103322218701) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 1695879) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078370853) (lf 565315) (lf 7315742821)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 4362477585) (lf 136903762043033) (lf 3522847)) (node (lf 6375858207) (lf 846779546229620890) (lf 123709823844560) (lf 3408215))) (node (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436579) (lf 15369674949) (lf 139104127590573)) (node (node (lf 46731190509587) (lf 102266661453876) (lf 46731190509587) (lf 46731190509587)) (lf 11068262641749675245580) (lf 1728595) (lf 2089150)) (node (node (lf 720660063086346376) (lf 2080835) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840803) (lf 14832853203) (lf 3309867)) (node (lf 35736342732817) (lf 139101174472877) (lf 1876069) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 140200686117047) (lf 13208400242012121219142)) (node (node (lf 253969) (lf 12215091228) (lf 253969) (lf 253969)) (lf 127004935774371) (lf 15638143185) (lf 202317387923504)) (node (node (lf 117108525703317) (lf 14228570196) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 119311307530437) (lf 3293449)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241173668) (lf 68725718491165) (lf 3408193))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 12013838499) (lf 175926223028272) (lf 136904835915945)) (node (node (lf 3288473609) (lf 102265856147496) (lf 3288473609) (lf 3288473609)) (lf 128104447402149) (lf 7315497029) (lf 7986798679)) (node (node (lf 47830836387863) (lf 125356808634426) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 972895731106496662) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 17047535718) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104751532957909034) (lf 121510330736797) (lf 3293515))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 55528894308389) (lf 1614019) (lf 68726792478765)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 32438747488291) (lf 909391) (lf 208915598884956)) (node (node (lf 1261025489527685140) (lf 14227767363) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106114751766697) (lf 16711885013) (lf 3178789)) (node (lf 12819112095) (lf 106115557187741) (lf 123709555343520) (lf 3342685))) (node (node (node (lf 10268844169) (lf 102264782405656) (lf 10268844169) (lf 10268844169)) (lf 125906229469349) (lf 117111747289221) (lf 138554371768492)) (node (node (lf 46731190542357) (lf 12080242740) (lf 46731190542357) (lf 46731190542357)) (lf 97318390292645) (lf 6107619411) (lf 3187075)) (node (node (lf 972865490711117960) (lf 14362001487) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148170915) (lf 1810525) (lf 3522861)) (node (lf 53330676293649) (lf 139100905971869) (lf 13134568224772871192612) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 8265006124671624773784) (lf 105015911309471) (lf 131407277777123)) (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 100617059360931) (lf 1044953874766020744) (lf 974899)) (node (node (lf 99516339626117) (lf 15436529766) (lf 99516339626117) (lf 99516339626117)) (lf 7449600047) (lf 990910679573217428) (lf 3326221)) (node (node (lf 1286173) (lf 17047404630) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 139103322218715) (lf 3522881))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 15235113123) (lf 175926222913568) (lf 15638241449)) (node (node (lf 11879456909) (lf 11274936360) (lf 11879456909) (lf 11879456909)) (lf 792726454291169416) (lf 7315496973) (lf 2040024)) (node (node (lf 118207768879251) (lf 17047175226) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605737) (lf 14564384981) (lf 3195163)) (node (lf 8117414157133615890572) (lf 105016045559987) (lf 53332690034775) (lf 3244369))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 55528894275589) (lf 1613893) (lf 8389501005)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 1712209) (lf 139104127525053)) (node (node (lf 88520954929301) (lf 15033172035) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912544936) (lf 15101272217) (lf 3309863)) (node (lf 855771900802187414) (lf 139100906021045) (lf 7181475939) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 10201194520) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 1630279) (lf 7449960495)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 130303739125901) (lf 14295916691) (lf 3285391)) (node (node (lf 50029725442067) (lf 16912449615) (lf 50029725442067) (lf 50029725442067)) (lf 12282388627) (lf 68725718605909) (lf 3473717)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 128108474425509) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 140200551833775) (lf 131407143526567)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 8486322024707362447494) (lf 1679555) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 105565599039546) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 1761367) (lf 3260687)) (node (node (lf 10478164980977407000588) (lf 138553498501216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 105015642742935) (lf 139103053766813) (lf 3227973))) (node (node (node (lf 13221601413) (lf 12482723847) (lf 13221601413) (lf 13221601413)) (lf 29139809902627) (lf 106115624304800) (lf 7449960491)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957384) (lf 14832738501) (lf 8389615723)) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (lf 4362477613) (lf 136904298930391) (lf 3391773)) (node (lf 4228112411) (lf 102816351084699) (lf 53332689952801) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 16912539772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517145063587) (lf 11953940561512599404548) (lf 68726792429613)) (node (node (lf 15944596496403) (lf 16644407340) (lf 15944596496403) (lf 15944596496403)) (lf 95669055742114) (lf 15101206733) (lf 139104060407996)) (node (node (lf 119307817394327) (lf 2031683) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 6376104027) (lf 3457321)) (node (lf 35736342749209) (lf 106115557138605) (lf 15504023779) (lf 3391845))) (node (node (node (lf 9887797121270329483268) (lf 125354526933016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 139654017630414)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 8707655931444491223180) (lf 8043744303020015894674) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 68725987057749) (lf 3440955)) (node (lf 88521223381137) (lf 1432179870104141854) (lf 1062977070778040516) (lf 3441009))))) (node (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 123708011454621) (lf 140200686117051) (lf 1892455)) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 10846892702916925472774) (lf 15638077637) (lf 1657385143260282928)) (node (node (lf 117110136283283) (lf 1597622) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 1531270608053633044) (lf 3178761)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 169328347742228) (lf 68725718556749) (lf 3326271))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 87650737709102135901454371) (lf 9371806279240076607646) (lf 15638257893)) (node (node (lf 2214731789) (lf 94569274638376) (lf 2214731789) (lf 2214731789)) (lf 1333091880732508168) (lf 5436448837) (lf 1859763)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 12618104422856248573974) (lf 3211543)) (node (node (lf 103914654638229) (lf 17047519332) (lf 103914654638229) (lf 103914654638229)) (lf 855784546461073558) (lf 123709890863261) (lf 3195211))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 24741763391493) (lf 581699) (lf 8389501035)) (node (node (lf 1812111379) (lf 17047027752) (lf 1812111379) (lf 1812111379)) (lf 58827026571307) (lf 663631) (lf 2072701)) (node (node (lf 13745439023113) (lf 16644571200) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 15101272277) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 855786745484361882) (lf 1013430876934635680) (lf 3473751))) (node (node (node (lf 10268778629) (lf 94568200896536) (lf 10268778629) (lf 10268778629)) (lf 99517413531813) (lf 14295801989) (lf 130307497500845)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 11068532859376786292772) (lf 5839167571) (lf 17114710206)) (node (node (lf 972865490711134356) (lf 2080963) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959840787) (lf 14832853147) (lf 3391789)) (node (lf 53330676293661) (lf 139101174472861) (lf 59930162274341) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3228023) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 140200686117039) (lf 13208400242012121219110)) (node (node (lf 385041) (lf 102265050841116) (lf 385041) (lf 385041)) (lf 100617059377319) (lf 972891882010476680) (lf 1007735)) (node (node (lf 99516071190661) (lf 14362787926) (lf 99516071190661) (lf 99516071190661)) (lf 7449468971) (lf 119311307530389) (lf 3178765)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366241173652) (lf 105180088500219139439820828) (lf 3440961))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 15235063971) (lf 175926223028256) (lf 15638257833)) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (lf 97318121824393) (lf 5167947789) (lf 205616661184598)) (node (node (lf 47830836371475) (lf 126456320278586) (lf 47830836371475) (lf 47830836371475)) (lf 35737416622125) (lf 118761685827734) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 16913465468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11585104751532957909018) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 55528088969221) (lf 1630403) (lf 8389501029)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 58827831894059) (lf 1712335) (lf 1711436586065690716)) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97318390276241) (lf 14564368537) (lf 3309861)) (node (lf 10671579287) (lf 139101174472891) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 11342585993) (lf 105563317338136) (lf 11342585993) (lf 11342585993)) (lf 125905424130181) (lf 125907840311429) (lf 130307430383788)) (node (node (lf 29138736029701) (lf 13893009460) (lf 29138736029701) (lf 29138736029701)) (lf 97318390292621) (lf 5839151123) (lf 3195139)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 53332555817045) (lf 3375413)) (node (lf 87046200935750735069642768) (lf 139100905906333) (lf 1603336999258325028) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 8265006124671624773776) (lf 140200551866551) (lf 131407277777095)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 1044953874766004360) (lf 1007715)) (node (node (lf 117108525670533) (lf 2031798) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 972894631594852500) (lf 3162383)) (node (node (lf 15944730714125) (lf 125359358771296) (lf 15944730714125) (lf 15944730714125)) (lf 105015642841255) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 13221568645) (lf 12080701492) (lf 13221568645) (lf 13221568645)) (lf 8338730055520019054755) (lf 106115691323553) (lf 16712016041)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957412) (lf 14027432133) (lf 16712007896)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 136903762043093) (lf 3277083)) (node (lf 2214846491) (lf 105016045559963) (lf 53332690001951) (lf 3375445))) (node (node (node (lf 1122313) (lf 2031623) (lf 1122313) (lf 1122313)) (lf 88253503491431971867082756) (lf 55531042086981) (lf 8389500973)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (lf 96218878664867) (lf 6510223437) (lf 16980476124)) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (lf 797232803100295312) (lf 136904298930329) (lf 3375401)) (node (lf 1318945) (lf 103916399599773) (lf 6778806307) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 116558433779736) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436549) (lf 12027664488512300269574) (lf 7449927727)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 130304007577765) (lf 14698602707) (lf 3293443)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 51133398294557) (lf 3506485)) (node (lf 106113677910169) (lf 1564735) (lf 125909316706469) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 2885984291) (lf 140200551833759) (lf 1071984270166999206)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 1384489) (lf 1794253) (lf 811059)) (node (node (lf 7822122132367603810436) (lf 12482797626) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 12618104422856248672326) (lf 3293455)) (node (node (lf 10478164982626875768844) (lf 17047486560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 104465887019174) (lf 123709890928845) (lf 3342661))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (lf 55528088969251) (lf 869299194305052832) (lf 7181459499)) (node (node (lf 14027071633) (lf 125355600674856) (lf 14027071633) (lf 14027071633)) (lf 1044931881915941000) (lf 15906480325) (lf 8389615707)) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 3288702993) (lf 123709622509721) (lf 3440925)) (node (lf 6375596059) (lf 855787295844221098) (lf 53332555735073) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 2080775) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905424130211) (lf 14295867589) (lf 59930162339885)) (node (node (lf 29138736029715) (lf 138550008840236) (lf 29138736029715) (lf 29138736029715)) (lf 102266259734699) (lf 123709085556881) (lf 139104060407996)) (node (node (lf 119307280507017) (lf 2031811) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 8255152219) (lf 3522857)) (node (lf 53330676293663) (lf 106115557138589) (lf 15369789603) (lf 3424613))) (node (node (node (lf 86321394720901) (lf 126454038577176) (lf 86321394720901) (lf 86321394720901)) (lf 8412526040113757855876) (lf 14027382981) (lf 131407076245678)) (node (node (lf 99516071190675) (lf 17047126068) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486540) (lf 1744981) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347856932) (lf 53332555767837) (lf 3473723)) (node (lf 106113677893785) (lf 1432179320012783646) (lf 1062977070778040484) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144a4dac33d0859 0x16d42e049b788ca 0x160c2e149b98ae6 0x7d4050458389ae) (w 0xeec17f49bb840a 0x207c3b843bb87ae 0x26fe36086ca937b 0x1b5a4e0c6ff0ee5)) (q (w 0x20443d449c38b42 0x2716004849b0de2 0x271e04a80970841 0xfc24e4c81f0f71) (w 0x1e524e5c40d082e 0x1f0421587958e0a 0x273e1af837e939b 0x1dd44e8c8010fc1))) (q (q (w 0x1bc24eac5eb13a7 0x1c4c378c0090de6 0x66c379c07d02e6 0x206438c49d7833e) (w 0x276600480910dde 0x178a4edc8150f1d 0x5c13d49dd845e 0x20a43f349df801a)) (q (w 0x27862a886b48fcf 0x1e344f1c81f1039 0x279e21786cd13cb 0x279a4f4c9e5085d) (w 0xd7c1c049e783d6 0x27b638187be93d7 0xe044f7c9c11041 0xdfa4f8c35f0da2)))) (q (q (q (w 0x9141bf49f384a6 0x27de2c285c093eb 0x1bee04886fb0e41 0x1c1a390c0830605) (w 0x24402f8717102e 0x27ee02b815093f3 0x2824fec8050d45 0x162c36649ff8416)) (q (w 0x40427a85149403 0x28164f687769407 0x2014503c8291035 0x1b92402c6a30d9a) (w 0x190c3654a09881a 0x283640f872c9417 0x13c42944a0f8ee2 0x1de638287789423))) (q (q (w 0x284e2d385970945 0x10d250ac6430db1 0x13d43554a1783c2 0x286e1b483a09433) (w 0xeba50ec1e70861 0x79c2e04a1f82de 0x4cc1d04a218afe 0xdbc083838e9447)) (q (w 0x289e4f187fa944b 0x1f42514c78d0869 0x170440e8a2b903e 0x28be2a886b6945b) (w 0x1e4c3eac7d70fa9 0x28ce4f284349463 0x145251ac6250d65 0xfdc3724a378b42))))) (q (q (q (q (w 0x28ee2d786da9473 0x1aaa51ec5a30a29 0x14343004a3f8bbe 0x74c0a14a418d4a) (w 0x1e9a521c39f0746 0x24424d87191032 0x291e33b8673148b 0x1aea524c5370d69)) (q (w 0x1b844d34a4b8c66 0x15642a18990949b 0x29461f086da949f 0x72529c6310d75) (w 0x1f7a490c921107e 0x13d406c47df902a 0x2956080801c81b3 0x295e2ac854f1309))) (q (q (w 0x1aea4a7c94f0039 0x18dc35d4a598ab2 0x297633286de94b7 0x5a23b1c8190ec5) (w 0x1e3252fc54f0202 0x199436c4a61937a 0x170c51587b894c7 0x299640a87689457)) (q (w 0x299e1b780ff071d 0x1dca534c63714b1 0x207c3b34a6594ca 0x1cd2535c78d0ecf) (w 0x156452947359032 0x29be273850694db 0x1a942ef8a550a2d 0x124c25b847294ab)))) (q (q (q (w 0x101c37244b7892a 0x29ce1b6838c94e3 0x28aa53ac25d0719 0x207c3ee4a2b8afe) (w 0x28253cc7fb14ef 0x20043b54a7b8696 0x1d0a53ec8230ed7 0x1c043ba47438e0a)) (q (w 0xa2c1b983a294ff 0x2a0e0e680a09503 0x1f5c4124a858636 0x2a2620483a4950f) (w 0x20043de4a8b851e 0x10140504a8d8fc2 0x1c0c3bb8386880b 0x2a462838a8f8f7e))) (q (q (w 0x2a4e1c189d30bdd 0x2a56226844f0925 0x1dd41c24a97803a 0x180254cc7e10e02) (w 0x153435d4a9b88ca 0x2a7e4008822953b 0x29f61758a7d0d95 0x1cfa35dc5530d75)) (q (w 0x1b32550c7bb102a 0x2a962848aa38d32 0x162c553c6c10d99 0x2aae23d852c9553) (w 0x1f7437ec6fd1451 0x1bf637e87709453 0x1b944cf4771870e 0x2abe1f5838c955b)))))) (q (q (q (q (q (w 0x1b5a558c2930575 0xe82559c4bf097a 0x29841c34ab5883e 0x1cf640f873c956f) (w 0xe4a55cc261155d 0x17742fe4abb84c2 0x2afe1f286da957b 0x1f843808775070d)) (q (w 0x97c15d4ac18bde 0x2b1619080a09587 0x2b1e1bc83770039 0x141a564ca050709) (w 0xa3c0504acb940a 0x2b3e20083a0959b 0x2b4620784110141 0x13742e74ad3887a))) (q (q (w 0x2b5e1f686da95ab 0x16a436d4ad98b52 0xbac31d82d495b7 0x19743694add85ca) (w 0x2b8620b83a095bf 0x16bc571c3db0db5 0x2b9e37289b095cb 0x2b12574c3470141)) (q (w 0x2b161e083c5039a 0x100c20241c98392 0x16bc2788514880b 0xf1616d83c495d7) (w 0x2b22576c25b0569 0x106c0504aef86be 0xd7c1c24af18832 0x7e40e68aac95e7)))) (q (q (q (w 0x2bd631b86b2955b 0xefa3a0c7030e81 0xf441e04af78826 0x1e9e3d3849a95f3) (w 0x17f257dc5df0bfd 0xb6457b4afd88ca 0x60420a83c095ef 0x2c0657b80a115ff)) (q (w 0xefa581c69b0d99 0x1efc5524b0585b6 0x1ddc37f87031042 0x20543dd47038ee6) (w 0x268a552c8210f77 0xdfa583c8fb049a 0x2c2e2f78b0993a6 0x3cc1c086a10a0d))) (q (q (w 0x2c3e2738522961b 0x85610a80950435 0x1a041948323077d 0x7460e8818c8437) (w 0x1b2a588c8151041 0x2c4e1af838513de 0x1a3258ac62f08f9 0x2c661a28b1789b2)) (q (w 0x17aa58dc8190ddd 0x1e9424d4b1d8ba6 0xc740504b1f8dda 0x44428b4b21817a) (w 0x2c9627985129647 0x282503ca070ef5 0x11c43004b27826e 0x189c3004b2984de))))) (q (q (q (q (w 0x1462595c5dd08ca 0x9bc15d4b2d89e6 0x1c743fa8782965f 0x136a3c1c09107fe) (w 0x24438b86ed0f62 0x2bc15183110ddb 0x1ec61b5838c815f 0xd4c2204b318792)) (q (w 0x3c13f4b338412 0x10041e0427984f2 0x20a43e1427f86e2 0x2cd607983868f87) (w 0x2cde2d085490a35 0x1c3a596c5991659 0x126c03d87a5102e 0x1b2a3d2c4d709b2))) (q (q (w 0x1b2a59cc1eb1466 0x207459dc5eb0d2e 0x279421647dd8fba 0x18b4453481d8d96) (w 0x174c129824d11b6 0x188246dc5e90be6 0x2cf62ee847b0c4e 0x27fa59fc13b0745)) (q (w 0xd7c4fa41f983f2 0x2d0634b85ea93ff 0x20843f08b438da2 0x1dcc3ba86ff0e02) (w 0x2d164ed872e8dff 0xfdc5a3c14d0856 0x2d261d1839f024e 0x1cc25a5c4690c01)))) (q (q (q (w 0x73c0c94b4d8fae 0xc7c11882e0969f 0x126c37a87aa96a3 0xaa23d5c7cb0deb) (w 0x11ac3014247848e 0x2d56145839e96a7 0x141a0adc15b0569 0x4ec1d04b5781e6)) (q (w 0x2d6e2ab86b496b3 0x141a5aec5450d69 0x17aa5afc5ef0d3a 0x26b25b0c5d30ca6) (w 0x3545a74b638ba6 0x2d960f5814c969f 0x2d8e3158b630bd5 0x1ee25b3c13b0a59))) (q (q (w 0x78421747b9941a 0x1ea63d4849a941b 0x1d6a5b4c13d0745 0x28c42e149db93b6) (w 0x2dae13983929463 0xaa23adc8150eb5 0x8a452149db93b6 0x2dbe149839e96db)) (q (w 0x1d7218bc31705bd 0x156435a47018e02 0x2dce2a986b496e3 0xe3a5bac62b0d61) (w 0x44c1c74b778232 0x283e507815296f3 0x10ba38cc7190121 0x1c143994b7b8f1a))))))) (q (q (q (q (q (q (w 0x1cbe40a872e8e0b 0x1cc2399c64f0d95 0xf741c64b7d950e 0x1f8654f87e096ff) (w 0x1f842f44a9f8d92 0xd240504b818d96 0x193c4d34b8386a2 0x2e1e1458a42970b)) (q (w 0x2e125c4ca270d19 0x14f435a4b858c66 0x2e3655285049717 0x29fc3ae4b8f8da2) (w 0x29fe35085048ebb 0x1a642824b918706 0x2e562be85049727 0x1b445cbc7e10bd5))) (q (q (w 0xe525ccc69b0d3e 0x166c2514b9b87be 0xda448d4b9d8b5a 0x259c4bd8b9c973f) (w 0x2e5455286cc973b 0xe841928a829743 0x151c28d4a838746 0x16642b54ba38b46)) (q (w 0x1f5c3bb8380974b 0x1f72398c1530e62 0x2d1421a47dd903e 0xa041d3481f82a2) (w 0x2ea612682a8974f 0x2eae1b583d10725 0x126a5d6c0f30e61 0x161436647af8f5e)))) (q (q (q (w 0x28142824baf8d82 0x1aca5d9c3811763 0x17843554bb58c5a 0x1c2e408870a976f) (w 0x1e725dcc57d0da5 0x1bac004479d9022 0x7f40da46eb902e 0xb6c11b4bbb8106)) (q (w 0x96c16d82fa977b 0x2f06093852a977f 0x1b325e1c4170dc9 0x2823b9c7731622) (w 0x1dcc1c0483f907e 0x1a543498bb28ee7 0x2cbe0348b2e9623 0x1b325e2c2930749))) (q (q (w 0x139c2924bc79042 0x1efc54386d28a4b 0x2a1e32b86d28f7f 0x1b925e4c06b0185) (w 0x4ec0b54ad195a2 0x2f3627085cc9797 0x2f3e20e841f0141 0x29ea1cec39d0569)) (q (w 0x91445f4a7b86a6 0x1bfc1bf4bd184a6 0x10240504bd39732 0xfc0924bd58816) (w 0x2f66099816497af 0xe841cf81371599 0x2f6e2738504959b 0x2f7622a80db0a11))))) (q (q (q (q (w 0x11ca5efc1350a55 0x20c0d54473889a 0x2f8e2b383c097c3 0x2f8c0d58087158d) (w 0x93446c4ac78ace 0x1c763fa871c97cb 0x10123facb1f0f31 0x14ba5f3c40712f6)) (q (w 0x21142514be988f6 0x4e429748439086 0x211607c87728273 0x109e04b8095084d) (w 0x284e483890b1425 0x24438b88170e8d 0x1a0e33886828e8f 0x1ba25f5c5670355))) (q (q (w 0x101c3734bed8ce2 0xf5c1b88b008dcf 0x2fbe5d883829603 0x2fc6432824d10f9) (w 0x20fa5f9c07102d9 0x25ec5ea483f924a 0x14ba5fac40d10c2 0x1b944424bf78276)) (q (w 0x2fee5c686cc97f3 0x130e26084c305fd 0xe8253fca7f0701 0x4dc0ea4bfd827e) (w 0x300650488e097ff 0x176c37c87890fb1 0x20a44fe45db8012 0x27f60c183c08fb3)))) (q (q (q (w 0x17aa601c13d0741 0x177c11b4c058d3e 0x2a1605e8a84980f 0x1dbc3bdc8290ef5) (w 0x1e5c3c04c09875e 0x302e03182b48f03 0x22606c2e105f5 0x92c37846ef8dde)) (q (w 0x2112607c36306c2 0x2c6c39348458b16 0x1c7404847278012 0x2c6e5c986cc8e3b) (w 0xb72608c5d30c1d 0x113c23e43238646 0x178e22985e288fb 0x1a024eec45313b9))) (q (q (w 0x134c33e468189a6 0x13f622884fc8cfb 0xa6a33fc4d30cfd 0x14c14e429b80a6) (w 0x5060288140853b 0x138a0a1c0510285 0xdb455c44cf899e 0x2ae62698b2089c7)) (q (w 0x4c2590c4170dd1 0x131c26d41318092 0x11de026847689b7 0x172026c04d08f1) (w 0x11c02f405d808e 0x116e222845a80bf 0x117223cc4cd0cf1 0x12c143445d888a)))))) (q (q (q (q (q (w 0xa260258288850f 0x2c5233cc37115ed 0x13cc5d24af7889e 0x2e961b883a0962b) (w 0x27e2609c41f0dc9 0x2a5425b49f9808e 0x29562298a54896f 0x86a04fc09f0391)) (q (w 0x131c3d241c989a6 0x1e962508ac68437 0x22057c4c7015d 0x1bdc00446f98df2) (w 0x1bde38d80908013 0x24238bc7170121 0x1c9406540918e3e 0x32e39180ca8e37))) (q (q (w 0x89a0e3c745038d 0x1eb424d42278e96 0x1c7e3f686408937 0x1a8a320c7ef0c81) (w 0x20243514723900e 0x1c9640686ae8d47 0x1aba3a2c80b0d5d 0x203c357474b9026)) (q (w 0x32e41480ca8d5f 0x1c7a113c829044d 0x20043ff471f9052 0x1c6e3eb871a8f5b) (w 0x1db2391c8150e45 0x1e5c3af476d8f2e 0x71e3cb81c68ebf 0x1fc23b0c8170ec1)))) (q (q (q (w 0x205c38b4797902e 0x1d1640b87448e2f 0x1e6a388c8190e21 0x2064377479b9032) (w 0x1e9e40c87a68ddf 0x1aba3a9c8110ea5 0x1f3c38646af9022 0x263e780088e1b)) (q (w 0x126a048c7cf0121 0x1e2438a449b8f9e 0x1ce63c487388e2b 0x1e1a3a4c7890e91) (w 0x1e2437c47878f12 0x114e229801c8df3 0x72226c44d0039 0x114400e449d893a))) (q (q (w 0x113e227801c88a3 0x72250c4a10039 0x22cc00e478991a2 0x1f5e4b3801c8f9f) (w 0x723f6c95b0039 0x254c00e47ef9126 0x1ffe475801c8fe3 0x72400c9390039)) (q (w 0x257c00e4807920e 0x202e439801c9013 0x72406c9630039 0x64251401d92ae) (w 0x4600884a28033 0x11da00dc01b0945 0x111c0264477888e 0x111e2648476809b))))) (q (q (q (q (w 0x11f2026c4c90099 0x154227447789a2 0x11f62688af6889f 0x1f3a251c8350f11) (w 0x21843eb44d19066 0x1f3e42a87ec8f13 0x1fc23ebc82f0fdd 0x21244a747ed909a)) (q (w 0x1fc641b87fe8fdf 0x201a3ffc8411001 0x216440448019076 0x2026416880a900f) (w 0x72405c85d1019 0x26404f401d90a2 0x20363608b12813f 0x2ba3d2c3d70f49))) (q (q (w 0x196c12c40af8372 0x1bac378874d0f52 0x1d36226851884b3 0x44407c0190fdd) (w 0x1462408c96b05b6 0x1af43d448138d52 0x1b4c36585790b1a 0x2840c083c2902b)) (q (w 0x193c45f4817880a 0xd241a888169033 0x105c1df43498796 0x10541e1481786e2) (w 0xd8c37848298302 0xbcc022482f86c2 0xddc25042f585ea 0x105c1e3483586f2)))) (q (q (q (w 0x19ac181484186e2 0x2e92335c4710086 0xf2c21c8b83026e 0xf5c39048498802) (w 0xccc3238a44909b 0xf5c04182fa90a3 0x22d445889d890e7 0x22ce1f0838e9127)) (q (w 0x2d82468cb4502a5 0x244c48a88eb8492 0x29dc3588a530c56 0xcd40f084350f1a) (w 0x24e619c868c920f 0x1b744a183e111ed 0x2c724a7c6430ca6 0x6440349538492))) (q (q (w 0x28e447f49578036 0x243c2bf8bda92b7 0x27242a985411222 0xcd40f084350f1a) (w 0x2944457495f81da 0x203e00d880e92c7 0x1f5a4b3c3eb0db5 0x248254ac01b0032)) (q (w 0x123a490c01b0032 0x15044c94ac788f6 0x2c4e19a842c95ef 0xe3a5d2c4d71489) (w 0x1b6a60ac36f0206 0x9841c64c1787de 0xd0c2194c1986da 0x30762a086b09837)))))))) (q (q (q (q (q (q (q (w 0xd0c2164c1f8c56 0x308e07983809843 0x30963c689bd13e9 0x201a613c8671626) (w 0x239a614c1150206 0x443f84c2b957e 0x1412616c01b0032 0x11e43444c2f89d6)) (q (w 0xcdc03a82ea9863 0x30ce37288e080eb 0x89a61ac6e51149 0x255a113c2c90bb2) (w 0xd4456945d98022 0x190c36b49578886 0x2b9e1fb8ae695a7 0x248261bc4d50d19))) (q (q (w 0x150452949218022 0x1b741f588669873 0x219a61dc6430ca6 0x30f611c8249155e) (w 0x30fe19c896710cd 0x218a620c5410d69 0x1b8c1f683f7143a 0x1a1433888850db6)) (q (w 0x1f9453b87950ff6 0x174c61d8c3d0bd6 0x18c443f887d187e 0x172a50ec6b30c56) (w 0xca43724c3b89aa 0x21ea61ec29b0dc2 0x1ad41b48a1d0aa6 0x9ec00b8b6c943b)))) (q (q (q (w 0x1b741c6803f0bf2 0x21bc4b383e11166 0xda43598c41143a 0x17e6435882d10d2) (w 0x200c416c6710d09 0x27fc1fb87790dc6 0x190c3328867184e 0xd0c1af88850dae)) (q (w 0x1b8c321882c9167 0x10b41fb88850dae 0x1dd44de87ad0f1a 0x15ec3d74a1d939e) (w 0xc7433f4b6d8ade 0x221420686e30882 0xc76459886f146a 0x2712459c3431439))) (q (q (w 0x12a416480e701f6 0xbac17383850d1a 0x1de43fd86c30d8a 0x1f9453b87d90eda) (w 0x1ab42e985eb0fb6 0xce4329862b10fe 0x21bc55f88670d66 0x21d441588711166)) (q (w 0x21f45f884e706be 0x17e46208879063a 0x17ba18ec86d10d6 0xda41c645f988aa) (w 0x5c007811e9167 0x309e192829a943b 0x30fe076857f0a09 0xa6a53cca790d09))))) (q (q (q (q (w 0x310e1d183250452 0x2002395c7c30e55 0x242c00d80110032 0x22344af8906988b) (w 0x1b6c1f583ed1196 0x78444d490791c6 0x256c216495f83d6 0x1a1433886e092b7)) (q (w 0x1e443d68343188f 0x256c47f86d70c86 0x3126066814292b7 0x312e1cf83a303a6) (w 0x1b8c30c83270cfd 0xfdc0f0839f114a 0x53a193c42d086a 0xe441d180db024e))) (q (q (w 0xaa415382390502 0x9242f542a786d2 0x227c4a9889c989b 0x28741c8489f9112) (w 0xa8c19282390536 0x2d2409382810742 0x18c444f80ed029a 0x172c1b4895f0c56)) (q (w 0x1b5c321868d09aa 0x29dc397875b0f5a 0xc9c3c6878f0f22 0xda41f583ed0d66) (w 0x30b2193c6db0686 0xc9c4ad48ef91de 0xc9e18e8343120e 0x92461f8a8d0bd5)))) (q (q (q (w 0x253c4a189078ba6 0x25043158631128a 0x1acc2a9893f09ce 0x22444b388cf0d6a) (w 0x1b6c2a083e107da 0x256e193831d0d6a 0x23e44a7890711ed 0x139c47a862b0c62)) (q (w 0x222c2a0855311e6 0x1ad435986db07ce 0x256c4738c2b1192 0x1dc2193c31d064e) (w 0x241e46688f3848a 0x27aa4a7ca61085d 0x199436b495b8dfa 0x241e4ad8907143b))) (q (q (w 0x2d5c01584af00f5 0x30ae12282eb0e22 0x262c616c5530b91 0x235c6158718989f) (w 0x1ac42a9884f12de 0x30e4615cc4f09ce 0xfe436b86430cca 0x27b43b5878d085a)) (q (w 0x27ac3bb8775137a 0x24aa627c34301e6 0x78462786bb8d76 0x241c0f581dd03d2) (w 0x1dc2483c34301e6 0x313e4ad892d049a 0x20b6452882d0dc5 0x20b41f78c1d1855)))))) (q (q (q (q (q (w 0xfe436d86d70c86 0x1eb43c6842d07ee 0x1dd44de89ed0ed6 0xd0c07989eb0eee) (w 0x7740f481e10d76 0x3cc4838c4f03d6 0x9345b146bb8686 0x53a416ca4d0dc6)) (q (w 0x20b20a7c049008e 0x1b5c32186850ce2 0x1eb43c6842d07ee 0x27ac3ba89bd13a2) (w 0x2ba416c34301e6 0x236c346842d095e 0x27443d6878d05d6 0x1dd44de87010ed6))) (q (q (w 0x305c4668b350ca6 0x20f4496888f049a 0x313c0f581e1105a 0x3cc1a186bb0c62) (w 0x20b61228be48d77 0x30fa46dc0111529 0x250449f890789ce 0x1ddc4f685530a82)) (q (w 0x22441af86b11846 0x1b6c1f783e5123a 0x2a5656985ea949b 0x2d8e31589450ba6) (w 0x27445b14be5849a 0xd7c1268c230eea 0x1b6c1f2891d1286 0x1c6a50eca4d143a)))) (q (q (q (w 0x1bec27581730252 0xb2c3d487af0de2 0x3cc1af82c9058a 0x1b1427486a28253) (w 0x1e409486090c16 0xd7c17582e70d0a 0x18c435941298096 0x29365f289428c17)) (q (w 0x222446b890711a9 0x2664483898e96c7 0x18242f58958931f 0x227c263898f0252) (w 0x2d8c416868d0d0a 0x241c4cb412993da 0x4a4329898d113a 0x1ad42a9854116c6))) (q (q (w 0x293436d83e70c56 0x16c02c82a313da 0x24ba094c82d0552 0x194c2f5862b0ba6) (w 0x1acc094892d119a 0x1dac38087790eee 0xe1c3ba87ad13a2 0x1aec50e860b105a)) (q (w 0x2d8a094c31d01e6 0x110c2a9854107ce 0xcb419c88cf0d6a 0xe1c3bb89ed0252) (w 0x3cc50e860b105a 0x2e0a094c31d0d76 0xc76221843d0816 0x1ec1658b1f0e1d))))) (q (q (q (q (w 0xc9a304c2eb05ce 0x1fd422d41298252 0x160c17385ed0596 0x174c32982491372) (w 0x260c4c0897d12fe 0x18ac31885410aa6 0x1d6c3ea82a700b2 0x1e4c3b38a770e5e)) (q (w 0x78421a878d0f1e 0xfb419c893d112e 0x25a44a686db07c2 0x259c46986b50d66) (w 0x256a193c92710ee 0xfbc44b80eb03c2 0x26f44ff45ed8db6 0x25fc0f584350f1a))) (q (q (w 0xd0c2f688d30aa6 0x1a141fb8bec8d77 0x1aee35d8a528feb 0x10b425781eb015d) (w 0xbac2f9868d086a 0x1dac4e887ad0f1a 0x27d43ba89bd0e02 0x91435d89810ca6)) (q (w 0x211c1a185ed11a6 0x203a2f6c8f106be 0x29841bf46bb8022 0x249c2f68876901f) (w 0x174c31589828bdb 0xdfc3ba89d10bd6 0x91431889810ca6 0x1acc4788abf11a6)))) (q (q (q (w 0x23c41af85ed127a 0x4a4493890d064e 0x27404a83588253 0x1744140861e864f) (w 0x17f22f6c5eb0546 0x26c244fc4610c4e 0x1eb436b8643188e 0xd0c0f084350f22)) (q (w 0xf841f688a1128e 0x1412483c8810db6 0x5324b3c4e90ade 0x17542f5498f824e) (w 0x28244d84a1d8c8a 0x10b255fc917149b 0x27ac4de878d15ce 0x3cc55f89470686))) (q (q (w 0x2d8e440898511f6 0x2d8a5f2c3ef1141 0x4a60948931120e 0x308a483c7530511) (w 0x28244d94b6386be 0x30ae2a98a52983b 0x10b41fb86e51365 0xd0c4f589bd0f1a)) (q (w 0x23f40798c1d1292 0x24644998883130e 0x313e2a98b74983b 0x66c2c186f3033d) (w 0xfa4451857f0de7 0x92411f88b311be 0x2d2414082a30472 0x1cf41b4896110b6))))))) (q (q (q (q (q (q (w 0x1643c987d50f1a 0x1d6c39782a700b6 0xd0c0f584350f1e 0x1cc1aa80c298a3) (w 0xbac20e8bcf09aa 0xa04329839f0d1a 0x8e41f482a311be 0x3b41c8838f1146)) (q (w 0xa9c02b8c5101b6 0x1d9c1b4885d12ee 0x1e3c3ad872f0f1a 0x7ac21a87910f5a) (w 0x50a153c9490686 0x18ac2a0829b002e 0xc641ee8357012a 0x286c220839f087a))) (q (q (w 0x1ad41b489b3081a 0xa9c4d24c518d66 0x26cc2a98631133a 0x307435986b518a2) (w 0x24644998883130e 0x221a094c129135e 0x27b461f86db07ce 0xf9418e42a78eee)) (q (w 0xe1427382a6983b 0x154c5e888bb117a 0xd7c07986310a82 0x307445386b50d66) (w 0x229a153c833116e 0x221c36d833d07de 0x139c0f58c3f12b6 0x15042a988bb117a)))) (q (q (q (w 0x3cc4f5877713da 0x9c12a8b5e983b 0xd1419983fb13f2 0x7ac4ad8bad085e) (w 0x27443bb89ed06be 0x27ac4de878d0eea 0x190c3414c5181e6 0x231c5e786d70dc6)) (q (w 0x22f42e784d509c2 0x307452988bf18a2 0x1eb445b88b51066 0xa9c45789eb0eea) (w 0x6426842a781e6 0x2192341c0110036 0x1ea2153c8b9054e 0x1fd42184c1d8ca2))) (q (q (w 0x1f043de87950f5a 0x229c443833d187e 0x1b5c1f583ed0c86 0x139c0f588c70db6) (w 0x15042a988bb117a 0x22a443288b90d6a 0xa9c4548963054e 0x9c41ca42a7915a)) (q (w 0x1a0e45b86828feb 0x231446182a71155 0x115c3d341298252 0x1bba153ca1d0be6) (w 0x1f6245bc50708b2 0x11724b1c4490896 0x13ac28285070956 0x1c5c38c87990dde))))) (q (q (q (q (w 0x13ac393813098a3 0x70c0a6472789ce 0x29744d341c383ba 0xcc41fc842c98a7) (w 0x7741fd842e8663 0x1124222850698ab 0x316625385c298af 0x1bd637a87cb0b21)) (q (w 0x12ae28284ab0a0d 0x316e02c80310551 0x317622884530d55 0x1a2e26384cd0d15) (w 0x54262fc369071d 0x1ea2630c049008e 0x1bbc37887190cea 0x319625586f498c7))) (q (q (w 0x54a633c1e7085d 0x2e9a634c05b03d2 0x8fc2f54ba787ee 0x31ae41787a8847f) (w 0x31b619c8343119d 0x311a637c3f70dc5 0x19243d34c478f5a 0xfdc372897898e3)) (q (w 0xcde19b82a898e7 0x218a63aca391625 0x25ac35d4c7787de 0x25ae0f5842e8d77) (w 0x202a63cca091219 0x25dc00d80110032 0x1a3418986ec92ef 0x10341d046ed8d0a)))) (q (q (q (w 0xa9c32887a698f7 0x93c15442a7943a 0x177c3014c7d80b2 0x32060f486f698ff) (w 0x91a641c40d0879 0x19cc306424780b2 0x321e27b86aa990b 0x32260a78c571489)) (q (w 0x322e2ee86270bfd 0x1b2211fc5d7047d 0x72646c5870caa 0x323e44d8103022a) (w 0x235a3d5c7ab0b1d 0x10d2648c89b07d2 0x32561a08c9383d2 0x1c6464bc23d0ddd))) (q (q (w 0x11641278b5e9933 0x2dfa5afca771392 0xc545224b7f84e6 0x1af435f858703ba) (w 0x1b2c3698435085a 0x175c3784c9b992a 0xdb440045d78f52 0x278c4df4c9d86de)) (q (w 0x6de0db83ae993f 0xc2618983090545 0x328608a81030fdd 0x6de1fd81b7085d) (w 0x1a12651c5d51899 0x1c8264dc3431936 0x1eec281472186a2 0xdbc3554ca59042)))))) (q (q (q (q (q (w 0x28cc3664ca789f6 0x32a636081eb0686 0x32a24f3c57d13cd 0x135c5234ca98afa) (w 0x291e346868509b2 0x7660b881d90335 0xe4250bc343142d 0x40c1c94cab86d2)) (q (w 0x13e45554cad87d2 0x4544004aab827a 0x30542514caf911a 0xf744ab4cb19112) (w 0x32ce29e86b092af 0x2a9a65ac65d1899 0x8e41504cb793de 0x36c1d18cab0502))) (q (q (w 0xda40a88153024e 0x1b2c4f7837e9973 0x32f6327824d1977 0x32fe4e888230d95) (w 0x3282660ccb50cba 0xfa41c788b304c2 0x208464d4cc386d2 0x26f44e087ad0f1a)) (q (w 0x193c1268b350eea 0x1b345528bda9937 0x289e5138684954b 0x33164e888230da5) (w 0x1b4a663c3df111d 0x1a9428b4a339466 0x2762664c4650c02 0x1132665c12d0256)))) (q (q (q (w 0x2712666c37306ea 0xe8a277c4ed09de 0x192c6514ccf86d2 0xe8414c8b269947) (w 0x54a593cbd5073e 0x1722668c05901d2 0x2f6c57b4cd38b26 0x4841b4891895ef)) (q (w 0x2bda090c19501a2 0x332a66ac7d11392 0x183c14d8677043a 0xe841d18281064a) (w 0x1c140a68cd1024e 0x1edc3e081210fce 0x264c2e98af70d5a 0x18c42a089ab134a))) (q (q (w 0x216c2e184d90c56 0x335427f897512c2 0x78c2bf8637118a 0x48644180db133a) (w 0x287441789b90f51 0x335e26b824d0706 0xda46558c431435 0x33440938cd711fa)) (q (w 0x1de438289d1029a 0x264c57b87c10f7a 0x18ac3188541134a 0x23140908cd50b86) (w 0x25d44b0885b0c6e 0x15fc0f180ed028a 0x532090c919133a 0x48435a4af79782))))) (q (q (q (q (w 0x2f0663784328243 0x6f403e87110e31 0x17220dec19b033e 0x2dcc0904c4383ae) (w 0x334656583828243 0x2b3a64cc24b1931 0x11542474acf86e2 0x26f44e48b0c99ab)) (q (w 0xdac1e8838c99af 0x8c416e4cd984ce 0x27f61bc89fc99b7 0x3342582c3771609) (w 0xe0a668c025004e 0xc45ab4cdd84aa 0x26f44e4838319bf 0x3bc66881530e5a))) (q (q (w 0x336e18f8cda99a3 0x1dc421a802511a1 0x1e8422348d181de 0x139c27586130dde) (w 0x29845b14ce18d26 0x27943654ce3885e 0x162c5c68aa899cb 0x1e42673c0ed171b)) (q (w 0x7ac5d64ce98f5a 0x33ae0eb816c975b 0x33b65ca8a050701 0x2462677c1df085d) (w 0x1b7a678c9010d82 0x1452679c5190bf6 0x276c21a4cf58d52 0x2486492892093b7)))) (q (q (q (w 0x1aca492cce90869 0x309c50d4cf78c66 0x33ee0f1814c99f3 0x5325c3c36d170d) (w 0x1a12395c5230e56 0x152435a4cfd99d2 0x34063ec876e99ff 0x78428287b90299)) (q (w 0x1b84194867e9a07 0x341e49a8d058dca 0x24d2293c5bd0a4d 0x110a2dec9011412) (w 0x103c33f4d0986a6 0x19fa685c6e50dc2 0x343637086e5083a 0x21b2687c1eb0865))) (q (q (w 0xfdc6878d1196e2 0x1a1433889350dc6 0x1f943ef87950ffa 0x24b449785d3189a) (w 0x2dcc49586310c56 0x344e2de891d0686 0x93447283eb1165 0x1e3453b85eb0472)) (q (w 0x24d437183f71a1e 0x174c49286850ce2 0x18c4315892d125e 0xd0c5b9892b03d6) (w 0x344c46685bd123a 0x2854492c6b31a22 0x93407583869a27 0xfac1f788e5111e))))))))) (q (q (q (q (q (q (q (q (w 0x24b268ac653119a 0x1e344de8d150c16 0x24941a18d13086a 0x24745b9892b03d6) (w 0xc543c145bd8b7a 0x16f62de8d10924b 0x1b6a688c9c90a09 0x1b643378d138982)) (q (w 0x345e2a68b749a2b 0xe0268cc6530d09 0x79c07c843514c2 0x16f62de89009a37) (w 0x16f44568bb51a0d 0x341e1268b1c8b7b 0x2e9268ec30d0f05 0x119c5914ba589b2))) (q (q (w 0x347e2cc85149647 0x3072690c4f10a25 0x139c28f46458c8a 0x1c5c387807a8a3f) (w 0x348e1338aae983b 0xe1428485e70da1 0x1f643bc87b71036 0xa5c1d346a38d46)) (q (w 0xf744594d2586e6 0x233411c824d11ca 0x16f44998cb50bd6 0x291c0e084309a4f) (w 0x157c2df86990a46 0x208436986cb0b76 0x20f448f89230f1e 0x10c22afc68d0d5a)))) (q (q (q (w 0x209c3ca8743037a 0x223c0f385850da6 0x32ac45980db07d2 0x8e4018824d11ca) (w 0x17a465a85eb119a 0x157a2dfc83d1246 0x16fc3ed87df0f86 0x1a342e98b1909ae)) (q (w 0x157e1a186850cee 0x32ac11c8cc50bd5 0x1a6c4de837e8b7f 0x13c44db483d8f1a) (w 0x23362a08a5a911f 0xaea48fcd110fa1 0x1b32491c033007e 0x15f45d04a2d945a))) (q (q (w 0x303c1c04ba189ce 0x1af43654c0f870e 0xccc4288a45198b 0x33163238cc49a23) (w 0x2a42694c6371539 0x322c2fe823908aa 0x9341514a918bba 0x34b605f848e9a57)) (q (w 0x1b3461186991761 0x29fa5d8c0f31606 0x209c41087790f76 0x1b225d8c0f31762) (w 0x15f45d84d2f8d2e 0x154c436892b1a63 0x1ad42de89330ab2 0x2e265c486d29a67))))) (q (q (q (q (w 0x249c69ac54d0d69 0x193c6834d339a66 0x34e6602837e9a6f 0x2ea43ac89bd14ee) (w 0xe0269dc64f049a 0x1bdc377882f01be 0x3bc4174d3d8e32 0xe1a69fc38706fe)) (q (w 0xce45c44a0f941e 0x193c318892c9a83 0x350e35985bd1266 0x1eb4693855f1239) (w 0x36c5ed87bd13a2 0x24a42be85d30b7e 0x24ac493892d125e 0x1534318862b0a82))) (q (q (w 0x2bd44568d430aa6 0x1acc35a85bd1266 0x29122afcd3311ca 0x10d22dec5b70b6a) (w 0x17ca2dfc34103da 0xd0c15148e58c9e 0x157e2af89009253 0x1b2c25885710f51)) (q (w 0x1afc366492d8d9a 0x349e34d86ca925f 0x34ce07080f10ddd 0x1b926a1c57d0b81) (w 0x14bc27c814103a6 0x16043d341418a52 0x195442845298ae2 0x2e526a2c34510a3)))) (q (q (q (w 0x278c4e4857d1546 0x2e560f584349547 0x351e35e864d0d95 0x352627885370a29) (w 0xe026a5c2411a79 0x5260a38149129e 0x282498c55f1261 0x17ca4a7c20303e6)) (q (w 0x90c3784d4d849a 0xdfc34f85ee9a9f 0x354e07183809aa3 0x90c12a882f0dde) (w 0x355e354852a9aab 0x2b023a9c7530ded 0x145428980db08aa 0x5b40e581689583))) (q (q (w 0x356e09b816a9ab3 0x116a6aec3450869 0xdfa375c6eb0f32 0x349e129865d1a4e) (w 0x2f4a497c579125d 0x4cc52f4bd384a6 0x28409b83a49abf 0x2f561a9834b17aa)) (q (w 0x17a22ebc5d50bad 0x2e4c3644d618d3a 0x359626986e09ac7 0x359e00c80110239) (w 0x35a627d80cf0ad5 0x47a539c26514e5 0x5c52885990b3a 0xc9411b4d6b801e)))))) (q (q (q (q (q (w 0x198c2ec43218642 0x225446d4d6d92e6 0x236e1b58af8912b 0x9bc12f844f0c41) (w 0xdd45b44af98bba 0x35be2c28a2c96d3 0x35c607c80eb10ed 0x35ce15b80b90575)) (q (w 0x2f6a6bac373089d 0xcc0b54d778b16 0xa5c1d14d7982ce 0x14cc51b4d7b86e6) (w 0x1ea416786f6946f 0x50e0e78142859f 0x73e31b8071057d 0x66c367817710a1))) (q (q (w 0x1f9c60846cf868a 0x170648f85c090a3 0x113248fc64f1639 0x35f628a8513020e) (w 0xcae21c832b129d 0x358e4f688211ac5 0x193c48f87e30fbe 0x24f419e88d29aff)) (q (w 0x24fc19e88d49b03 0x361625f84729b07 0x17c2420c3231081 0x32ba6c3c8210fbe) (w 0x30541c6838f04ba 0x9ac1ca4d89911a 0x1f3c081889c9b17 0x162c3df85049b1b)))) (q (q (q (w 0x19c434447bf81da 0x362e08a8d8a9b1f 0x1fb453ac36d14e9 0x157a3f6cc151b16) (w 0x15fc2e04d918d82 0x9bc15f45c183ce 0x3540a14d9380d2 0x50e14983a281ab)) (q (w 0x1a603484690921 0x2ca408b86a50a31 0x2d561b98b549b2b 0xd3c0318269057d) (w 0xadc01a82bc9b2f 0x193c65f891e856f 0xa3c20e839e997f 0x14402983a29b33))) (q (q (w 0x36466c886ca9b37 0x36542d6859b0021 0x9ac2284d9588e2 0x1aa41c84d9d84ba) (w 0x1b926cfc4f51b3a 0x1fc0d54da1979e 0x368e2cb856a80ff 0x157a6d2c6170dc1)) (q (w 0x36a63608da79786 0x36ae02880530749 0x194c1298a991639 0x36b633f86e09533) (w 0x2e3a6d7c3eb0db1 0x36c6273858b01da 0x110c21d840f129d 0x19cc16586409b67))))) (q (q (q (q (w 0x36461e98d908c83 0x36d644e81151b19 0x36de1d181d3073d 0x36e61eb81830365) (w 0x36ee27c813d0a61 0x2d826dec4f50a31 0x3541d04b6184a6 0x9fe1e7837104fe)) (q (w 0xe7a152c75f0549 0x1d7e1b8828f0826 0x9fa521cd9b1485 0x18d4597427f8802) (w 0x14c4242852a965f 0x302e1348c0a890b 0x201a6dfc25311b9 0xdd44034dc1822e))) (q (q (w 0x13140d2818e9b87 0xbb417983c10186 0x34021803505e2 0x13c44c842f18102) (w 0x362c3c442f3930a 0x1e226e2cc1514ea 0x371e4bd801b0032 0x145a6e4c6430da5)) (q (w 0x9ac1c84dcb88ca 0x15c1524dcd821e 0x3e42bf8bee854b 0x33ae02b8cea97df) (w 0x340a3aec75d06fd 0x111c6424d038b16 0xa6a642c7a30f5e 0x1be46424dcf8462)))) (q (q (q (w 0x371a642c4e909d6 0x1bda6e3c97b0022 0x10b421a83f903da 0x21c0c187889ba3) (w 0x374e1eb81b5035e 0x11f223bc05508ed 0x25cc2ec447d80aa 0x25ce08c8ca08bb3)) (q (w 0x1c8204fc095013d 0x177444f472187c6 0x32861b78cac913f 0x1a2656c6351b25) (w 0xd3c60540698c6a 0x89e1b282269817 0x2a0a57cc62915f1 0x20c44494a839b36))) (q (q (w 0x1c9e02487269127 0x2e1a277c44909dd 0x11143754b87802e 0x332e0248cca8dd7) (w 0x2e922dec4cb0b79 0xf433544c7898e 0x19ae6b28ad0807b 0x3382266c4cd18c5)) (q (w 0x1a2c5234ad18d3a 0x1a2e34586ec948f 0x3142376c6271521 0xd146884a9198ae) (w 0xd5404b835a974b 0xd6e2788a3686ab 0x2e1a393c4490e4d 0x11b401e4a37802a))))))) (q (q (q (q (q (q (w 0x2e1e0768d02807b 0x19fa568c44915a1 0x12c3454c51812e 0x1b3e36086ce8d17) (w 0x17f2631c5990dad 0x61c2b54ce18d4a 0x3e42738bb29a07 0xf5c1e04d118afe)) (q (w 0x178412d8bbc9acb 0x13842e24bbd86ee 0x199c26f84c49b27 0x1d1e3a381ee9bab) (w 0x1bc26ebc53f0b91 0x1b4a6ecc24b047a 0x1ca40984ddb8b02 0x13e45ef41318e3a))) (q (q (w 0x2f7e0c383c08e53 0x20026eec2d905f5 0x29f26efc10304c2 0x32ba6f0c65d0492) (w 0x378e1ca838d06da 0x10dc20881930355 0x379e362821a9bcb 0x1b8c21e81f31571)) (q (w 0x37945f581b49bd3 0x246c6d98de9086e 0xdac1c5883b1216 0x30546f18c9d0076) (w 0x1a745c74437832a 0x194c360857d1982 0x1aac2a084fc9217 0x245c35a84ff1ad6)))) (q (q (q (w 0x32bc06d890b1232 0x242e0858901032a 0x242c4888a130b95 0x10f418d83570182) (w 0x29cc489822f0886 0x4546ef88cb195e 0x10dc1c78d891156 0xd5e0ca8c151bc6)) (q (w 0xd5c103890b1221 0x4546ef88cb045e 0x244c6c488ab1bc6 0x10dc1c78caf14e6) (w 0xf0a1abc195182a 0x101c1df490b8806 0xd5c5f5c91b1427 0x10dc1c78caf0456))) (q (q (w 0xd5e0ca8c151bc6 0x10c28b854d122d 0x378c1c786a9193a 0xd5c4868a250232) (w 0x86c3464357832a 0x35ae0798504886f 0xf126c4c54d136d 0xf161eb8187106a)) (q (w 0x311207ac0f5105d 0xe3a6d9c5990b56 0x2c0c1c04ddf86d6 0x1b626f1c9bd13c6) (w 0x7843b84d139a26 0xf5c5824de581d6 0xc6c1a484249bd3 0x37b6333801a9bd7))))) (q (q (q (q (w 0x6a6f7c6690035 0x37c600a800f078a 0x3c1e280890035 0x199c5a94df3802a) (w 0xd0c4544b5384c6 0x29dc69b89a69beb 0xc0269bcc210f1a 0x246a6fbc2631bda)) (q (w 0x105c48b4df98802 0x37f669b88fe9bf7 0x37ec4d84dff9296 0x268c32789ae9bf7) (w 0x37ee69a8dfa9c03 0x545df834f15d1 0xf5c6fd8b0495d3 0xa361468bbc9bf7))) (q (q (w 0x1f7661087dd0f19 0x2ef606d856d0369 0x2462701c7dd1205 0x2202702c9b3102e) (w 0x15045634e0781e6 0xf142d8801a958f 0xf5c36e8015001e 0x38261eb82db1c0a)) (q (w 0x3812705c3f71609 0x6c2702c3d705b6 0x37bc7024e0d8982 0x3c00a83c51c12) (w 0x381613088fe9bdf 0x193c1df83f71c05 0x382670587dc9c07 0x5c27e8377176d)))) (q (q (q (w 0x5400783c51bf6 0x1de43dd8b909c1f 0x15f436488271042 0x100c58246c981e6) (w 0x2e461eb8015129e 0xddc16d83d717d5 0x48c26181b497d7 0x2e445f588490036)) (q (w 0x5c1a482fb04c2 0x5400783c507ae 0x21266fd8df305b6 0x188a5c8c297073d) (w 0x205c707847b0392 0xb6c1bb85e1052e 0xa3445581c987ae 0x380e701891297d7))) (q (q (w 0x27044e888211675 0x380c5f54e0f8eea 0x37dc6f788490392 0x5400783c51be6) (w 0x380e1bb83d705b6 0x2fac701824d1225 0xf1416d8df31bee 0x7241eb8015001e)) (q (w 0x2542128b0497d7 0xf5c0e48849012e 0x8dc18c8358884b 0xddc2128e0505f6) (w 0x17846f982db07ae 0xa365f58849051a 0x245c5db8ac709f9 0xbec05c80c1002e)))))) (q (q (q (q (q (w 0x2fac0e488e304c2 0x37cc6fb8dfb1b0a 0xefc578800f078a 0x541bb82db07ae) (w 0x93c22c88e48173 0xc0405c828c884b 0xf5c16d8df304c2 0x37fc3ee89a08173)) (q (w 0x93447c428d8852 0x231a3eecdfd1342 0x8dc190829d102e 0xdfa14ec2db06ee) (w 0x1f943bc8cbf0d36 0x8e4130891f1152 0xa7645f88c1053a 0xd244a1824d11cd))) (q (q (w 0xc861eb823905f6 0xdfc1c38bbd1605 0x30843c689bd13c6 0x238c1fb8a851206) (w 0xa3432789a09093 0x212458248e59a6e 0xf5c00a8df31bde 0x240c70489129093)) (q (w 0x37bc42482ff0c86 0xf1416d8df31bee 0x21261eb8015001e 0x2124489824d11c5) (w 0xf1416d8df31bee 0x21261eb8015001e 0xefc18d8dad1bd5 0x212413082fb064e)))) (q (q (q (w 0x5416d8df306ee 0xa7218dc29f07ae 0xb6c5df82fb045e 0xc9e18d88aa853b) (w 0x2ba418081811c19 0xa74542832704b6 0x37cc6fb831b1bd2 0x5400783c505b6)) (q (w 0xa766f88def07ae 0xd2417d82290655 0xb6c1eb8df3002a 0x101410184428603) (w 0xd24509867d0602 0x5416d8377053a 0x37fc4a2429d87ae 0xc0620083008637))) (q (q (w 0xa36463828d0635 0xc6e46387dd0641 0x252c32788e511ed 0xa3618d88c7051a) (w 0x22ca18dc1d70865 0x19f4180828d04c2 0x5400783c51bee 0x20a457488171bde)) (q (w 0xf5c6f982db053a 0xa760e0814c851b 0xa361eb8e0b0519 0x7245f588e30172) (w 0x15f451940b9851a 0xc0620b89b28393 0xc863298a7916c1 0xc9e5b082531611))))) (q (q (q (q (w 0xcae26986e112f5 0xf161268b091a0d 0x341c202c9d3139d 0x91417344d3849a) (w 0x49c1d0467d866a 0x14c609d85308fbb 0x2e52414c1ed0df5 0x9cc5d54849866a)) (q (w 0x2516122838691cb 0x11424bdc1330745 0x42c62f49d389ea 0x1d4e3a9828894f3) (w 0x1b2a07ac0f5070d 0x16343694ac78cae 0xfa453c4ae98caa 0x2ef632a86d2960b))) (q (q (w 0x34f25dfc6551bb5 0x15846a24beb8666 0x33262a68cc89a6f 0x95e004874f04ad) (w 0x35723a7ca150d09 0xfbc51d4a1583da 0x376e1ec86da9b0b 0x29e26f4c3d90db1)) (q (w 0xf3c36c4a7987da 0x11ec29a8a109bd7 0x37c61b883a29bdf 0x16bc2cc85ab1129) (w 0x16b42cd89769be7 0x26ba6fbc9871146 0x37f64c288a10b5e 0x15346ffc4650a35)))) (q (q (q (w 0x1a3c34a8cbc9c07 0x1a5440784349c0b 0x1a543ae82a8901f 0x3826234844c8ebb) (w 0x382e4e0856d178d 0x38362d285950bb1 0x194c6264e118db6 0x14d44db4e138d22)) (q (w 0x36c22a8a929c2b 0x1a4434a8d490a26 0x2002549c53709e2 0xaf26a4c0d106ee) (w 0x308a05dc0bb0182 0x176237ec33d0dfa 0x228270bc5990b56 0x2bae06d80eb15d6))) (q (q (w 0x386628980410a29 0x36c0758a3d1141 0x38760798b649c37 0x387e689859d1b8d) (w 0x64008884318b9 0x18125f1c32b17c6 0x146a237c27508de 0x11ba236c11708da)) (q (w 0xfc0da446f8cce 0x130e04482fb0986 0x6ac0da85670325 0x387e70f86da8327) (w 0x26ea710c9d506fd 0xcac05049bb8656 0x2c061958b008143 0x7e2562c32b1589)))))))) (q (q (q (q (q (q (q (w 0xcac54141f98656 0x2b361958acc9507 0x2f3a578c32b15e1 0xcac5424bcf8656) (w 0x6e195801a950b 0x2e0a1a4c32b0691 0xcac00c4b838656 0x4619580108033)) (q (w 0x255a593c32b164d 0xcac18e49578656 0x253e195894e863b 0x36826cac32b1b29) (w 0xcac6b34da18656 0x2f561958bd49acf 0x29ea6f6c32b1bd9 0xcac1464a7b8656))) (q (q (w 0x2e619580b8851b 0xcae2328ce11b11 0x3386365864f1225 0x27043c78a39085d) (w 0x20b44534e2383d6 0x1ab44d5482d97a2 0x3896356890e97a3 0x26825e8cbd11325)) (q (w 0x262a4c6c98d0d5a 0x22ea4c5c9990d5a 0x2a4a4ccc8c10d5a 0x1a54126837f1c16) (w 0x389448a49a18d1e 0x382e51c842a9527 0x225c712c3ef14c5 0x2f42713c98711a6)))) (q (q (q (w 0x9342f586430dae 0x1172714c691131a 0x315c62d8b1f0f32 0x315e079869316ae) (w 0x1b943708c51179d 0xc1c4fc4c5b80aa 0x10bc50a84350382 0x7ac5d68b6519a2)) (q (w 0x1ddc5a680f30d26 0x1a5461189c10f1e 0x241e483871296cb 0x262e2a085531315) (w 0x38ae4c186ad12f9 0x315a716c33d1729 0x18b448a4c57998a 0x3541e04e2f8d62))) (q (q (w 0x26b435689949c63 0x38d631586b29c67 0x2744282856d1c51 0xe0c3bb877513da) (w 0x26340798d31049a 0x15042a68e2b1332 0x182c35a86930d2a 0x167435d498d9c6a)) (q (w 0xfbc68986db1333 0x18dc4c64e2991a6 0x16a444b498d8d66 0x38d44c54e2b92fe) (w 0x231a4c5c98d0d6a 0x2824549498d8c6e 0x38de50489109527 0x1cca71cc4e11b41))))) (q (q (q (q (w 0x31440504e3b8d1e 0x38f64c589b098a3 0x35b42798599136d 0x38fe31385dd15fa) (w 0x39060f58343101d 0x8e43328c6d101d 0x189c2ee8b2b15fa 0x2c1c7204c6d928e)) (q (w 0x1ab44d48c6d1c83 0x251c4cd899103d6 0x1762636c98b06fa 0x385c70a4e438b32) (w 0x266c7208e4589e2 0x31b44c5837d128e 0x32ea636c98b1186 0x2cac57e82390c86))) (q (q (w 0x1a3c34a86270bba 0x15b406d87729c83 0x14d470a87738a2e 0x26a4356899105e6) (w 0x1a3c34a84651c82 0x32f44d14e1589fe 0x262c34786951c2a 0x370e1b98dc29c83)) (q (w 0x31b44c58e41135d 0x39061b886aa98db 0x230a723c4670a35 0x1762636c98b18da) (w 0x1bea724c5b10b3a 0x52421a83070382 0x2d5c22e879f0d2a 0x2d344f6878f1c3a)))) (q (q (q (w 0x1ddc4e0857b00b6 0x17946118b11175a 0x3344079885712e2 0x262c34a869303d6) (w 0x305c71688dc8293 0x30fc6b588a10ada 0x1ddc4e089ed0f1e 0x26bc0a48b070706)) (q (w 0x266c4c280f31a62 0x1a4c34a88c3128e 0x526636898b06fa 0xedc4fa8c091261) (w 0x2c5446e83f702de 0x1b6c6b686650dca 0x1a3c34a85a11386 0x18241ed8930876f))) (q (q (w 0x10ac01581991142 0x23741fb824505d6 0x19941a1855b0dca 0x2d5c25586431ada) (w 0x15b436d86d718d2 0x25744b886931622 0x1ddc4f68b4d01e6 0x27043c787750ed6)) (q (w 0x262c1db89851846 0x262c4a388c30d2a 0x27520ccc1491c7a 0x1a544e1837f0c86) (w 0x1a4454a479f8d22 0x1ddc4f68d6b0ada 0xe0c3ba89d10d26 0x268c3cf898501e6)))))) (q (q (q (q (q (w 0xdf40cc8b070d2a 0x5264c588c30292 0x26120ccc2971485 0x5244d7898b1c2a) (w 0xd0c62b43839316 0x2c442ba85870bca 0x270441087750e02 0x308c3bb89ed01e6)) (q (w 0x230c4b883830d2a 0x262c4a38149135e 0xe0c70289a28707 0x262c0a489af1186) (w 0x1b941fb8c208293 0x14ec2d0888e8707 0x3340d3811c8f3f 0x14ac70c86db0b92))) (q (q (w 0x13c429985a106b6 0xd6e707837e834f 0x390a447c37115c1 0x11b24eac6db1a26) (w 0xf9c450446d8b5a 0x2c442b6857f0db6 0x2a5467689ae952b 0x371a54ac6930d2a)) (q (w 0x2b8636d8d130b32 0x16ac5d6c6630dad 0x6400d844c9813 0x11ae238846b1086) (w 0x64008801b0039 0x1b942068916982f 0x2eb62d28bac98af 0x315e71e898b18ad)))) (q (q (q (w 0x151c56a41498292 0xdd46ba4ad58b3e 0x33b62ce86da98db 0x2ca457c8dc31431) (w 0x18bc14985dd1656 0xae41348dc29433 0x49c19688dd074e 0x1e3c0a684351c5a)) (q (w 0x1ddc4e08057169a 0x262c34a83810e62 0x8626bac1eb0292 0x6bc0d981cb0166) (w 0x94c19e880e9c87 0xe9c06a8e429c97 0x17645968467199a 0x37f41f786df0cd2))) (q (q (w 0x35d406d80eb1142 0x245c4cd885909fe 0x5144c58947135e 0x26f411c89ce9aeb) (w 0x1bc1a7878d0572 0x105c5e7842f1262 0x392c46e8d7507ee 0x21643178a191346)) (q (w 0x524149899b03d6 0x38f44c58947122e 0x2ca46e186aa9aeb 0x35d2594c6290bba) (w 0x385c4d74d759bde 0x3140db89d89bdf 0xfbc1ec811d1262 0x9542f486430dbe))))) (q (q (q (q (w 0x386456084550486 0xccc6f785130a2a 0x27443c78435142a 0x1dbc3ba89c10ef6) (w 0x2bac725838111ba 0x1a5472285351346 0x5141be86910d1e 0x7ac42b895d12e2)) (q (w 0x1ab41798991135e 0x26a44cd84ff1316 0x262c4a38d751316 0xae466589fa9583) (w 0xdfc07782390486 0xd143bc87050702 0x2ce4413832d0666 0x18bc4d18e011c76))) (q (q (w 0x25c434786951c2a 0xa4c36381eb12ba 0x52435689a9122e 0x27ee4c589911316) (w 0x1a54575ce230701 0x2ca62788b289aeb 0x268c700824306b5 0x3bc06f86f91652)) (q (w 0x257434a874b1aea 0x181c28e86c710ae 0x245c4c5814913f6 0x262c4a3899b1582) (w 0x3854700474b9c7a 0xe044e088210d96 0x262c363868f0d2a 0xfdc5f686109653)))) (q (q (q (w 0x1e8c2178287088e 0xccc3f387950eaa 0x206c41380090df2 0x32fc71d82431672) (w 0x1a3c70a89a31c02 0x25740a4829f0d22 0x147436381eb10ae 0x62004c98b13f6)) (q (w 0x22143c5ad0b36 0x2b0459480ef01be 0x26a471e89471336 0x282004c98b0e96) (w 0x37cc6fb46f9851e 0xdc41d3474b89fe 0x16ac60b47a3882e 0x2b063388b2093f7))) (q (q (w 0x31b2004cc570011 0x1a9c1498621056e 0x264435689a8856f 0x2fb633485d89653) (w 0x25c40a4829f16c9 0x244c289471316 0x266c54a898b1336 0x262c004898501e6)) (q (w 0x16842a38d928013 0x370254ac859179e 0x2a543724b65820a 0x38f254ac98b0012) (w 0xbe415c4c578dca 0x172c1028a851396 0xa4c317806f09c2 0x1b6c36b8859179e))))))) (q (q (q (q (q (q (w 0x3cc588856d18ae 0x5241be8a95130a 0x1be4c580091c7a 0x13cc5d1845f0bb1) (w 0x36c0758e1b1142 0x38ec4d1445f8a8e 0x27044108a19152b 0x262c34a845f0702)) (q (w 0x262c4d781490012 0x1a3c50586ec8013 0x3cc4c58a950d26 0x1a5461189c11042) (w 0x262c4d78009130a 0x11f430f400980de 0x2448b406f8c46 0x34344d840099316))) (q (q (w 0x264c58009122e 0x5266e18c03100d 0x221222fcbbb1601 0x188e35a85590012) (w 0x201a376cb5d1c65 0x262e59e8aab052e 0x161428a810d1141 0x2d2c4c54a0b8ada)) (q (w 0xa824c5c5dd0c4e 0x26c250cc42d174e 0xfc15a4a958c46 0x1946bc8169150a) (w 0x248c54281649557 0xa4c1d283a3056e 0x79c4074ba380ca 0x27043c78382974f)))) (q (q (q (w 0x1c5a5ddc69506fe 0x34ac61087070622 0x315e380878f00ba 0x2826baca270d95) (w 0x4dc0504d9380da 0x2f3c1cf83a10532 0x1840b64dc19b36 0x1a4434a8b0a9bdf)) (q (w 0xb40738c969617 0xb634a838106fe 0x21fa64bcb5d10dd 0x2dc4356c8790d5a) (w 0x15f45e34df78012 0x386e61c8df6978f 0x194c5d38c7710cd 0x190c36c80090686))) (q (q (w 0x386c43e8bf1078a 0x2d74432887b10fe 0xf166fb80090d2a 0x13c44db84650ee5) (w 0x18423b9c68f0d2a 0x1c6422383110cee 0x285401681b90f42 0x1e543bc8c21086a)) (q (w 0x1b3440d88270fce 0x1a3c3b988770afa 0x21c443a851d0d22 0x21fc1a180091056) (w 0x21ec44185410012 0xf146fb800910ca 0x21da223cdf716ba 0xdfc4d089c1178e))))) (q (q (q (q (w 0x21ec441887d17e2 0x24347869510ca 0xf146fb844716ba 0x2471a8df7192e) (w 0x1ab2223cc4f078b 0xf14004844716b6 0x2b0a1e2c3c51716 0x2f3c56644478516)) (q (w 0x2f3c5fe48759b36 0x2bd41e2487f8142 0x26862a78e3e878b 0x7bc09980ab1431) (w 0x98c3a48dc3089a 0x23743d784690472 0x195c2ba8abd1916 0x331436681b90c86))) (q (q (w 0x308421a86cb191a 0x2704380878f1042 0x21644ae89710eea 0x1a5442280091102) (w 0x18820f7c3430d1e 0x11fc62e8749852e 0x165c35585c709f6 0x11a423085d91b86)) (q (w 0x7bc1bf82390c02 0x8042ee88590aaa 0x1a5442288a11336 0x7be00488810d1e) (w 0x384c36d83ef11b9 0x37f41bf877513a2 0xdf458389a30d2a 0x315a230c8a10d8e)))) (q (q (q (w 0x270422c81df03da 0x2c2c407875d0eea 0x25c434a846106fe 0x2e9c4d1800910ae) (w 0x11861be8b070686 0x220222fc3d708bd 0x171e59480091342 0x171c4d0ce15135d)) (q (w 0x91471288dc8b8f 0x1a5468888a11776 0x1e541c14a199322 0x26bc2be86cd104e) (w 0x1a3c2e389851432 0x266c1db89a08707 0x363a1dbc8c30706 0x172c370864309aa))) (q (q (w 0x1eb42ec85950dae 0x38422e3cbad0eea 0x27ac46e80f917ca 0x24c40fc85c713fe) (w 0xd0c3728417083a 0x266c004888110b2 0x189c0f745c78706 0x26865e1893083df)) (q (w 0x26142e381ef135d 0x2ca44618383076e 0xe0e461846103df 0x125a1dbc8591c71) (w 0x15541db848f1b4a 0x2c2c3ae845500ae 0x266c00488810686 0x2c1c4d18b290706)))))) (q (q (q (q (q (w 0xe0e1be88c303de 0x26ba1dbc59f0bb1 0x7bc4d183831c0a 0xf144a388c3152a) (w 0x201c00f805c83df 0xf6c4fe8d250542 0x308449883f70622 0x1c043c78dd10dee)) (q (w 0x27040ef81ed1142 0xdfc4078ba70eea 0x215c4b880090d2a 0x14e450543838686) (w 0x14742be898505e6 0x8e42a1898a8b8f 0x1c1c357813b0706 0x220428e86070e8a))) (q (q (w 0x375a1c1c4610012 0x13dc0fc85d90b4a 0x14fc372852b083a 0x4ec42c83831336) (w 0x14aa1c1c0091102 0xb44c282f30a72 0x171c36688270ef2 0x4ec42b895d0d1e)) (q (w 0x181c39280091102 0x137c2e644618a3a 0x10745e781f90bb2 0x14fc29584f70dca) (w 0xe0c4d784611336 0x230c4a38859152a 0xf1444081ef0276 0x7c6e143838012)))) (q (q (q (w 0x1bdc1d3870b00ba 0x3084140828507ee 0x7b4380878f1252 0x1d743ba89c103be) (w 0x2434a837f101e 0x11861a1885712e2 0x1abe00488810276 0x22842b680f91621)) (q (w 0x199453183ef0dae 0x2614357824511ba 0x1182357c9a91c8a 0x4ec1be86af160e) (w 0x11864d480091102 0x10745e781f91799 0x11844cd853f0dca 0x2444088c310b2))) (q (q (w 0x20842e386cc83f3 0x1a3c34a837f1382 0x1dca230c0091102 0xd046e845398a72) (w 0x1a5419881b70e32 0x19e414d46af8d1e 0x24c414687a307ae 0x39c4508dd90d5e)) (q (w 0x14e44c28845005a 0x1dec3ca87790702 0x2374366881b104e 0x118458382450b8e) (w 0x25c41be868f0d2a 0x4ec461885712ba 0x7e44d780091102 0x14fc62d852e805b))))) (q (q (q (q (w 0xe0c016899b0276 0x244408a9503de 0x145a016c3c5128e 0x201c354892308ce) (w 0x201a0f7cb55073e 0x7e6605834f15da 0x1a9c146c67b00dd 0xe0e14988750142)) (q (w 0xfec257802b1839 0xebc17585f107f2 0x1dd43bd876b13a2 0x1a4434786950ede) (w 0x17c422b860888c3 0x1df43bf87df0ed6 0xb244ec452f8d22 0xebc1d983f907f6))) (q (q (w 0xe1407d80e70a5e 0x24c45a7855b08c2 0x6b40da816f07b6 0x1a3c34a81951c92) (w 0x118642b895d12e2 0x194c2308bef1141 0x370a230c0b51346 0x21641d183a51556)) (q (w 0x14445db88068a5f 0xa4c0f7839908ce 0x2b2c4c241ef8c5e 0x115406d81ef070a) (w 0x2ec05e849702da 0x1a543178071057a 0x4dc1c181330d26 0x220459482930a5e)))) (q (q (q (w 0x2e8a0f7c8590012 0x21641d18dc30c5e 0x1182288cb290526 0x2ac415e8af9065a) (w 0x1a4c34a862f14ae 0x2374051815d02b2 0xa4c099815f03f2 0x4dc1c180091102)) (q (w 0x2ca442c81ef0a22 0x268a0aec0091102 0x35cc46e862904a6 0x4cc1c1806b03f2) (w 0x8e41498859026e 0x302c6df89a282bf 0xe946e18bcf165e 0xa4c42c815f0746))) (q (q (w 0x11546c386ca82bf 0x125c32b89a303df 0x18bc55880bb15f2 0x7e446e86910d1e) (w 0x1c5a230c29300d6 0x148437885b70586 0x1ec23a87130e1e 0x140c22a84570922)) (q (w 0x3ec07c80e705ce 0x1f0c3b687bb1346 0x208457c857d1742 0x2ec52b881b104e) (w 0x18bc23086cb1562 0x237419e865714fa 0xe0c051806b03f2 0x49c09b8133135e)))))))))) (q (q (q (w 0x1a4c347851102ba 0x216442b895d12e2 0x2ca40af82931322 0x14ba0aec0091102) (w 0x118659482930aaa 0x248c2d485a10249 0xdf40b6862f0b92 0x1ac14981330416)) (q (w 0x2ca423081370706 0x155442c80091102 0x5744cd80091102 0x36c2aa816c8a23) (w 0x1b2c4138779070a 0x82c0fc88dd0cae 0x4dc099838300d6 0x266c28889af08c2))) (w 0x2ca4149815f02ba 0x220442c868f0d2a 0x15d8012 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,7986389017),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(22,864791745044340789),(30,76170185836009530773053573),(38,21878325319),(46,1188963496839159812),(47,1188972292932182020),(52,1031438677166071941),(55,8781690634858845773990),(58,90673421170501635002310673),(63,56825417187140972093513861),(72,14942214005766452543494),(79,846779546229547167),(80,95668115996806),(87,49183383155933096137111791266395594758),(92,102815948365981),(93,1044950023857815697),(101,124824616366432827151122451),(106,117658147291287),(108,7859114700806403817619),(122,983017480915911201266231123974),(144,76171514163677233965932569),(148,66498742336053757865033852),(152,212949262507803467967247810566),(156,972895730300870809),(160,9408812373322172383384),(161,1040432131183288470),(164,9150553438945709146244),(167,153933305774087),(173,53198971810228306418278551),(174,631424381332390762403601063989),(201,465521675725584822268471689356),(204,69823362113464981811036306),(211,9335065929424987127960),(219,96725650673923516201844767),(222,25942680003083386629978382538154258800297690316804),(225,10330604558978157584404),(227,130869688240410236721250326),(228,37782916796572980434305056),(231,1121493075581239449),(232,860289793879400594),(236,85837127659277656353087508),(247,59544208851537449188081700),(252,74959784150756118626443400),(266,1008911880453062808),(269,262472608100405034159400132612),(275,124825391170226766032961571),(287,1603340847750127651),(291,10920688689159931633669),(299,1338767792904755849467804898082820),(300,11419197076555677939049360733958707010131013451780),(316,1026919682631073957),(319,9335016377732713341080),(323,121510330343571),(324,1324114368627269666),(326,77077544414125838975705254),(333,1035923583082487970),(334,10330460425648139870228),(338,15975497387372452298788),(339,973128469002902271657532473380),(347,8560329682332482404521),(359,65798611401359282513404559324264660998),(376,2431064375634437656085536154981390103377748101),(377,136353602519124),(378,71636086715060426458071173),(384,1135012122008674428),(388,1333126515751460900),(395,102266461061291),(397,1441240395807178800),(398,7121289989798757662854),(400,4058747622506614882349),(401,131403183644834),(403,463926290513543213),(405,9187541525778134696149),(408,1441187618846269481),(411,10920675176161690656776),(420,58337570675921678262050950),(426,105564995944616),(427,869298094390812829),(429,4612172462716038299684),(462,57732960187655974944956552),(475,1117016417478852821),(477,584365431650461100515561529484),(482,136902083534901),(514,196266785415204),(530,13134644785965663854597),(531,1144019321196298385),(539,61146678568815932634318381345419665412),(547,8560320675132556468360),(550,887298196832829572),(551,109412279795844),(552,950348591616016516),(553,1022406185653944452),(557,1459212463857246212),(558,1459221259950268420),(559,544750141319921844904694808710),(565,125908712857797),(566,972894631258988677),(567,1044961021390069893),(569,1026937276964839556),(571,15436792007),(572,1648378493627318318),(574,128107467563177),(578,128107534762134),(589,14942340130748496445506),(590,923326993851793540),(592,986377388634980484),(593,774708206148550700),(597,1531270608053706772),(603,70126110225840184721735812),(609,507612242114560930430376452229),(611,262472608100405034160608231430),(614,18444864046566870888793636277804122116),(615,123159329734800),(616,756693807639068712),(617,3984960646212179370025),(621,1513262256791060496),(625,139100369035427),(631,262469585527588075253608267780),(638,981902380739747986),(655,12618104422856248696902),(658,12618104419007823659030),(659,846786653761938947593807863830),(660,118781573940590636859768898),(663,74961370633798503040753814),(664,968389381894627481),(687,16711630906),(705,1585320400316006429),(734,2150175607069896720337866078683142),(735,1441205211434917905),(736,29319919496391667547873300),(747,2048768509300306193827614299308036),(748,16644784332),(749,2150187987981889525463080228667396),(753,126459139874978),(758,59156649995001022158925768255099707428),(764,1603389776018030628),(772,27404360062709763976092039114932252269254893764612),(773,2040037),(785,139654687809589),(800,1039906509222196338817910661165),(802,14610312254268725903426),(821,140200685731974),(830,90673421260580225223573545),(831,16040902830),(832,17047609518),(833,119860459012136),(837,911156513453286639428283121680),(849,170161456580979378439659007933887854034964),(854,1035945572240908312),(861,119860996178004),(868,309521886043776930732528926745),(871,284375701607084907073009647046406994147816392953593862),(883,140203706032315),(885,25390246427773483714920452),(886,1144051209986056311),(887,14499438098204019703812),(888,14647012050793696116740),(889,263423613822098648064228874757448870350895880211578884),(890,2515281263158786803703400460992540),(891,14610172612439680614406),(892,6752269531134546804870),(893,15089787958356128956422),(894,25692071982258723265708057),(895,11400650846886330859556),(896,3481897),(897,11400650838089163898900),(898,3547417),(901,3252489),(902,3318025),(904,3219725),(906,3350797),(907,14351918195407746891782),(908,14462598659850004201478),(909,129660319644891343849947155),(910,14794640053176776130566),(911,124826092376219787239112746),(912,8707732492637753811089),(913,15532708014095745040434),(915,3136320309993406652420),(916,118761685459091),(917,292182262238213470250569220116),(919,3449113),(920,1955580069388444925960),(921,208915598884965),(922,3219739),(924,3350811),(926,3416349),(928,3514653),(929,3547421),(931,1947304454500553425822304321011718),(932,8560329705973257527459),(933,121510330073116),(934,544758000333823975430472908932),(935,1657463763710623792),(937,252563343764976175208785379334),(941,3449129),(943,102816619552937),(944,3186987),(945,3219755),(947,3416365),(949,3481901),(950,3547437),(952,2398315446753187594260),(956,3547445),(957,3383611),(960,3547451),(961,23576378033472625478598662),(963,3350847),(964,139648849559684),(970,3547457),(971,3187055),(973,3219781),(974,3252549),(975,1139536614907371733),(977,1148520721598955670),(978,4482954797575102453441908524089478),(979,14499618272979467206722),(980,14610298737421724516418),(981,2150173130585465956269840052797468),(982,3481969),(983,15053020595190753755202),(984,103366643851428),(988,2793753),(989,3449173),(991,4612172453921891262489),(993,3383639),(999,1026909785281298532),(1002,3514721),(1003,729668911339962396),(1004,15237560108916392214578),(1006,104465887019031),(1007,3449189),(1008,3121509),(1011,3383655),(1014,7896053239794778742870),(1015,954852191243370580),(1016,810737003167514676),(1018,846776247359012997),(1023,864780198695960640),(1024,100066430959748),(1026,37783433399989785114329138),(1027,136350314676356),(1028,729666712316706840),(1029,1134996176338190460),(1030,4612172439626294001684),(1032,65894279507321682803384404),(1033,990909029164671124),(1034,119697676230353639839383581),(1035,1148521271623344298),(1036,1026913082406707240),(1038,4612235516959917588528),(1039,2398292919958219440136),(1044,1012664271464551554390421651462),(1046,1026915284315185189),(1047,14647012061241271173124),(1050,986391134744920196),(1054,176479871082532),(1055,837765198806908986),(1056,77077839386373590229467290),(1057,14631403655),(1060,11806353092075116109849),(1062,71333523232275341860118673),(1064,15237542090120171921446),(1081,56523776100114064710279313),(1082,9408663734191557648528),(1087,77076953924640905016508550),(1095,140200283398294),(1097,415961757322706005379592093700),(1098,119860458913820),(1103,129757876101325),(1113,103366375415972),(1115,65305221562288814459220574658107686918),(1126,16711868585),(1128,2398315446752919101445),(1133,855786745685713050),(1138,1031427131153162388),(1141,1603338098971090985),(1143,119860459110452),(1145,19647000139807061178581012),(1155,1211524377943007266),(1157,7121289991997915218074),(1167,1603350193733672996),(1168,119860459159610),(1170,33550569470140122663092230),(1172,1333101226581344292),(1174,980563363679120083354257047618),(1175,208915598630941),(1176,1523770),(1180,1657384041869320233),(1186,1387137825308483604),(1191,869290396399935622),(1193,13134568225872583958569),(1195,9408708771837367287942),(1197,2398342471100536193044),(1199,1008892082800304153),(1201,1860053724232704050),(1203,1531277205727518740),(1205,1441205211435089945),(1209,815240603533221972),(1211,138553096503420),(1213,824256599484997779),(1222,139654688743464),(1223,1261090910939324436),(1228,9335047913376606036052),(1232,17114259514),(1242,175926223028269),(1243,1031445275444158674),(1244,12986944727088997072925),(1245,1013405584475791494),(1246,3416373),(1247,208915598770235),(1248,3449141),(1249,139104060448981),(1250,2150158270771006118228631549427716),(1251,864796144299327633),(1252,3416405),(1253,77076068507949713904205980),(1254,1535763211222384672),(1255,169328750534692),(1256,3481957),(1257,959382729979379844),(1258,139104865657020),(1259,25942680000359466078481550488527759928556655788036),(1261,2398292924906760044552),(1262,126459139874981),(1263,1026915284316102803),(1264,16711852185),(1265,3416445),(1266,3121473),(1267,37783433305407044301864985),(1268,209461327675424),(1269,169328750534676),(1270,3514709),(1271,3121461),(1272,37783433354950488090910740),(1273,1387164214124494893),(1274,1387137825644060713),(1275,12987070831177568092189),(1276,23575750763100529028571140),(1277,9335061429124230455392),(1278,855787295844049043),(1279,1387141124380270633),(1280,1711436586065502237),(1281,990910679572750483),(1282,2793781),(1283,3121467),(1284,17114341559),(1286,1441187619047448601),(1287,1955517018993661739016),(1288,118761685950662),(1289,9408708775686597656746),(1290,175928370536465),(1291,1441187617638162457),(1293,104465887043734),(1294,195720251220004),(1295,11585253403306211369010),(1296,12986944728738130567197),(1297,855784546460967059),(1298,117110606307475),(1299,209464347951152),(1300,196267188027424),(1301,12581116354168382291997),(1302,4612235510914550038560),(1303,136904768659609),(1304,1445708812874547232),(1305,4612172457769041264672),(1306,16711999717),(1307,7896030721796641939608),(1308,2089023),(1309,139102516641949),(1310,8302007727800892760212),(1311,125908175700131),(1312,8560320693827207323812),(1313,7896030720147173081234),(1314,2150158270771006118235229424582662),(1315,7464194160325719286939221154316294),(1316,16711868629),(1317,136904567357609),(1318,16644579511),(1319,14563876950),(1320,139102986444981),(1321,16711983320),(1322,567045152502920110435027959940),(1323,14563876948),(1324,16712007833),(1325,16711876777),(1326,1139536614571606189),(1327,959350843336974472),(1328,2629941),(1329,139103590383789),(1330,2531629),(1331,103366240968851),(1332,16711491737),(1333,2629933),(1334,16711983257),(1335,1531271707766587412),(1336,17114341563),(1337,125906699329699),(1338,103366241099939),(1339,3416421),(1340,1139511323186667673),(1341,869292046204256390),(1342,37783433354926297895436300),(1343,12545173129390964776980),(1344,100616656674966),(1345,824256599149428880),(1346,105015240040582),(1347,208915598639149),(1348,869295345141858454),(1349,869295345141883030),(1350,2924885),(1351,187470289600532),(1352,462800636086621570619022708338091664392196),(1353,1148544363179548791),(1354,17046626357),(1355,70125667260751747770007684),(1356,3800484171886946000916),(1357,1044961022799683748),(1358,16712007893),(1359,1607853794636169308),(1360,2793757),(1361,1878069770600488980),(1362,4612235508165301149716),(1363,208915598639163),(1364,1711436583582261277),(1365,534847829414918055874192785541),(1366,88521357598816),(1367,1139510223473844388),(1369,16980222149),(1370,1148518522240098454),(1371,176475173322772),(1372,1076457628526428294),(1373,6936791021115491508372),(1374,1062977070912282820),(1375,2031809),(1376,140200283398255),(1378,56826413405900393277423750),(1379,208915598884909),(1380,1535756613347213332),(1382,57430728741759516167766150),(1383,106115422937238),(1384,886396201104507665721719832580),(1385,16980344941),(1386,123709353992352),(1387,139102986346653),(1388,139103321890973),(1389,139103321948317),(1390,6085460710890110692861538700902412),(1391,1711436584656273453),(1392,139654957015228),(1393,139102986395805),(1394,139102516633757),(1395,2031679),(1396,208915598516253),(1397,77072599961546025733398548),(1399,1535759912083423252),(1400,1148522920890466438),(1401,1387141124380196884),(1402,2039977),(1403,84632777334853255508992020),(1405,1062977070777532579),(1406,1062977070778040533),(1407,6936818045462370312349),(1408,6899906537417474179206),(1409,208915598639155),(1410,824258249222234265),(1411,1117018063993380901),(1412,196266382737444),(1414,12545173125541533229081),(1415,12618104422856248696854),(1417,1441187619047579689),(1418,139102919499930),(1419,1657384043010195473),(1420,1657384043010334737),(1421,14021056788618216644628),(1422,1603340847884836900),(1423,14352044320389790793794),(1424,140203705983159),(1425,972894631594500229),(1426,990912329042010308),(1427,69822587350213885338714246),(1428,136354878636151),(1429,127008962683044),(1430,1139531116543770772),(1432,106115422920868),(1433,869299193029795985),(1434,1387155418031357977),(1435,9335174021313602289812),(1436,37783433354953237272592409),(1437,14021128846213328445476),(1438,127008962699430),(1439,968374537145335961),(1440,1603349094557589540),(1441,114861087508179586625798180),(1442,2629913),(1443,19647332181193240051105812),(1444,453139857702033824449130864660),(1445,1044961022799282309),(1446,3514649),(1447,119859250946199),(1448,12483649703),(1449,8449626716386507464867),(1450,104465886945443),(1451,12544168821175362166809),(1452,968378385771675801),(1454,16711868569),(1455,15385039467768126275589),(1456,1603338098971156525),(1457,1387155418434150425),(1458,1117009816449163413),(1459,7969961829224420925593),(1460,118209782268051),(1461,8449455562006669402260),(1462,123314344747336099095494722),(1463,1040435979809603753),(1464,2039961),(1465,2040033),(1466,16711999704),(1467,959370086871089309),(1468,959370086871089305),(1469,228702781161504),(1470,3121433),(1471,1031430429688086701),(1472,4612235516962333802564),(1473,869292046472691846),(1474,9372067513856114532461),(1475,37782068178780597851987990),(1476,563009333223882800),(1477,16711950551),(1478,4612068869479650795540),(1479,37783433354950489835978772),(1480,1040435979809603747),(1481,1531291499445788692),(1482,1441205211434975257),(1483,1715930838434856996),(1484,4612172462718655553572),(1485,869294244891959444),(1486,139652809531549),(1487,17047134387),(1488,4612235510914080219156),(1490,63140865323836744350787136037151031302),(1492,10920927384338698674184),(1493,842272647731773588),(1494,139103590686925),(1495,1711436584387567645),(1496,563000536660877337),(1497,3394583760614417907732),(1498,16711999657),(1500,1711436585126076501),(1502,208915598639181),(1503,208915598680141),(1504,11807064755925338685472),(1505,17114292407),(1506,1040435979809530006),(1508,62870636635070971071570060),(1509,7969961814378463568008),(1511,1148522920622030982),(1512,1135033564296872055),(1513,4612172462718655569965),(1514,58337423101966889293914246),(1515,7822230225905956069522),(1516,6752228991040648011912),(1517,1531274456680013844),(1518,12544673261168878067794),(1519,8080529691580627828893),(1520,56825896815999337094086801),(1521,66800678661077631243796642),(1523,869299743993495686),(1524,127008090284182),(1525,3434420939639644749683349256953638294986473476),(1526,1139547061073166509),(1529,972870438983245972),(1530,106115691372688),(1531,972895730301067417),(1532,12751929368),(1533,4612235508165166907412),(1535,7010586994713040208025),(1536,106115154411564),(1537,968378385771675795),(1538,1603340847750209572),(1539,8449410519962276364451),(1540,139103590588621),(1542,465521676315952699018382164108),(1543,119997251088368065889599494),(1544,13208400242012121243686),(1545,17114259615),(1546,103366241001619),(1547,123159933714528),(1548,103366241132707),(1549,1441187619047546912),(1550,1582216129874555527191914881269764),(1551,16711999703),(1552,175926223028265),(1553,1387155418031472665),(1554,1445684620799877161),(1555,1035932928931324066),(1556,1116992224263118997),(1557,16711983329),(1558,136904298954912),(1559,1531274456545263635),(1560,911234489611508778457467584558),(1561,12752093228),(1562,12751962140),(1563,202324166148144),(1564,16711983319),(1565,123709823385681),(1566,1148544360092328098),(1567,12544222866021097381913),(1568,2040023),(1569,123709823844385),(1570,14631403702),(1571,233663334547504),(1572,963857191877664917),(1573,7896030720147173081237),(1574,13134568224772871004201),(1575,16711999713),(1576,1076486766456979590),(1577,9372085521109073895524),(1578,1441187618846138393),(1580,12986944727638082101280),(1582,801729803912790148),(1583,103366375415956),(1584,153933775577095),(1585,139104060399829),(1586,3791295481418417005295087090829540971006623764),(1587,1441205211435089949),(1588,10330469437794794242065),(1589,2150158270771006118239079124484100),(1590,109413689352324),(1591,17114710079),(1592,118780983572712237614776365),(1593,647231),(1594,1441292072853545001),(1596,140201961201748),(1597,1148524020133937302),(1598,10920927381589449711621),(1599,1062975419295498403),(1600,980472087565787576298069237766),(1601,1148524020469522592),(1602,32702415019458286060445511714569291211615653380100),(1603,124259512541362),(1604,3791507817615253956627998588333557120564887568),(1607,8264956585624875040796),(1608,8264992624863697272860),(1609,1441187618107891729),(1610,1441187617638129681),(1612,12961311729172319095035640455412973574),(1613,20771236167982662500094916836267859974),(1614,100067706298500),(1615,229256563884091),(1616,815246651317002387),(1617,1603340297994346537),(1618,1715922041267961924),(1619,124259512262803),(1620,37782510914149167776735257),(1621,100617461989524),(1622,125905893924997),(1623,6715430083433273114652),(1624,56826192017950459277180956),(1625,136904768757975),(1626,13134644785966536302633),(1627,169882935853115),(1628,6004286544417928443361621740560392),(1629,4612235516959112183844),(1630,4612235513110821486633),(1631,563017030543646756),(1632,4612235513113841344553),(1633,7822243745502072119380),(1634,25502392427),(1635,7121294495048188510236),(1636,9187523509729283571860),(1637,1764762774112797123438590556241924),(1638,887309743919513732),(1639,100617462005910),(1640,25692699171557228517990405),(1641,1013430327178862752),(1642,972891882009985093),(1643,1878047778421514265),(1644,102816485318825),(1645,11544125607),(1646,11363649242107861958661),(1647,102761830983060319459549189),(1648,1711493214941192314),(1649,25692072022796068251238425),(1650,176480005865580),(1651,4612068869479650795545),(1652,3023169),(1653,972861642083934217),(1654,139102919295133),(1655,1441205211435089951),(1656,138550948839547),(1657,626466878999102131233380147348),(1658,990910679572963476),(1659,16711983273),(1660,69519986951416057980797078),(1661,10330613546385800347668),(1662,176478999117872),(1663,16711950549),(1664,11400637341584805478450),(1665,990912328639144093),(1666,2089190),(1667,13134568225872584024105),(1668,869298093518225553),(1669,17114644673),(1670,17114644663),(1671,11806353092076257017881),(1672,3579060210200035606557),(1673,16980222140),(1674,139103523274924),(1675,16711999701),(1676,1657385142790258733),(1677,29319587364910404303454237),(1678,23576378033470976211156998),(1679,9335038908376978964628),(1680,990910679707459780),(1681,1139510223473844393),(1682,1040435979809480854),(1683,14020912673430744506413),(1684,16711852201),(1685,10920927384338698674214),(1686,7969885260331690893448),(1687,1711436585126092892),(1688,563003285439946777),(1689,118780098020886115820675078),(1690,2040021),(1691,20771398447066532342024390612902699014),(1692,13135468948546837192740),(1693,4612140911130032021512),(1694,419240837358325359305714266051415610802180),(1695,119997251088368065554096134),(1696,4612172457770047873065),(1697,12987070831177568526368),(1698,2535571098588731946571302363709446),(1699,208915598762029),(1700,842273197890117764),(1701,3434420939639401343435736071774076892465905668),(1702,13134568224770857803817),(1703,982954919004746136508650536964),(1704,13135468944696331903012),(1705,1387137825643929619),(1706,8053089726611606117099180201844742),(1707,118761685672086),(1708,972864940955304072),(1709,7969817686545936883848),(1710,175926222782481),(1711,959367336212717704),(1712,1603340847750471748),(1713,129672789981700228234518548),(1714,7010605019008093888666),(1715,8043699249427864813717),(1716,120960977117331),(1717,12544200348022960726041),(1718,1139547061073256666),(1719,4612235510914549547037),(1720,954846687443263509),(1722,563017031013466160),(1723,12544348967910376710164),(1724,972865490711134341),(1725,127005875265686),(1726,544758907139085341769740632196),(1727,37782732347150491481047060),(1728,954868685662224433),(1729,963875884916981809),(1730,139102516519069),(1732,1121522216062329042),(1733,846776247090651269),(1734,68915450169053607925415964),(1736,114857140193218324866244716),(1737,783713206849839238),(1738,8560320691625230835845),(1739,1044930232648343685),(1740,1148518522240229545),(1741,12282380423),(1742,7785341243557791547526),(1743,7859263334438789087366),(1744,140200014643334),(1745,1013430326775750810),(1747,140204444147770),(1748,1148554806459080827),(1749,12752183431),(1750,17114644654),(1751,139104060088493),(1752,37783433354947741056475161),(1753,139103053717686),(1754,8412530538214551486492),(1755,100617260679327),(1756,66497819940297229112336524),(1757,118210789040275),(1758,990909029164417171),(1760,9408879909723054481552),(1761,136351724232836),(1762,1144017671593205917),(1763,17047437516),(1764,208923115102300),(1765,1031443076219551892),(1766,815249400431583365),(1767,1035923583283822759),(1768,8032626513990533241755717719015430),(1769,628940037776913479627451900052),(1770,567044548187548226914440323212),(1772,119988322805682997972582406),(1773,139102986395821),(1774,56826413396900891879309452),(1775,103366643851412),(1776,37783433323401100503883788),(1777,1878069770264682516),(1778,2398315446753187569689),(1779,2494998853856923758228501835128836),(1780,139104060137645),(1781,139104060186811),(1782,1067479020399337635),(1783,7969714099905478402181),(1784,102816619479190),(1785,139103053717532),(1786,810740296265924657),(1788,139650930303163),(1789,959369536578281629),(1791,1031445275444158612),(1792,138555109965933),(1793,1121522216062328980),(1795,1116976276176281621),(1796,1031432627436011654),(1797,1441292072853569568),(1798,139104865755357),(1799,1391681011582804004),(1800,139104865755324),(1803,139104865722581),(1804,990910679573217413),(1806,84628386424216047893815318),(1807,139654956810397),(1808,3984951637363254509604),(1811,8449563617055335612444),(1812,1139527264494059564),(1813,9335047913369357680668),(1814,1441205211434950681),(1815,1121515066686251110),(1816,64684541958910216705867927),(1818,2040039),(1819,140202766508128),(1824,124258908332215),(1827,990910679572709509),(1828,139104865722525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c0afc5430a5d 0xa9c38c43838276 0x18440bb81710cee 0x268c2bf84750336) (w 0x1046568985091e 0x215c4ae89710222 0x2912230c0db00e2 0xb3c37882cd05a2)) (q (w 0x14240cf84af0056 0xeb42bf817702e2 0x4041fb8985075e 0x11844038149018a) (w 0x1f9c3a089ed13a2 0x1dbc3bb87750ef6 0x1a443478695070a 0x215c4ae89710d26))) (q (q (w 0x5a406d828b0502 0x2f405f80a303ae 0x1c40b581fd1142 0xb3600488810276) (w 0x1a442f48a8d0a11 0x1bc416742d18d26 0xeb40b9817702e2 0xb3e3478695075e)) (q (w 0x1f9c308867118de 0x115c4eb873b0ef6 0xb462bf869105a2 0x179c4eb8aa10a11) (w 0x15fc23a82d10ca2 0x4440208985091e 0x215c4ae89710d26 0x95406d80091102)))) (q (q (q (w 0x1cea230c24304a6 0x19444eb82cf0ef6 0x2d9c2bf847505a2 0x40427c83f7130a) (w 0x90c23088070292 0x18d44d1825504a6 0x22841668239057e 0x28c05f80bd03fa)) (q (w 0x24c442b895d12e2 0xa041c189a9111e 0x75c0b480db0516 0x57409d807102d6) (w 0x21d20a4c0091102 0x524166c13b1aae 0x526004888102ba 0x5ac0a4820b1335))) (q (q (w 0x57409d82cd00d6 0x201a0a4c0091102 0x594166c10901fa 0x150c0ae42cf83fa) (w 0x57c0a480091102 0x251c016815d0276 0x2a5400483c51102 0x52630c86e0805b)) (q (w 0x270c36b8c6313f5 0x57e3d28d0282bb 0x2022168c1fd0141 0x97c40343838032) (w 0xb448b446184de 0x4ec567402d878a 0x14465b88884878b 0x243118a0910d5))))) (q (q (q (q (w 0x2a4c37688848a43 0x38d429085450012 0x282004c02d0d6a 0x180a290c20903ee) (w 0x14e6238852f84ea 0x15166e18b91100d 0x245a2e3cb970d95 0x2f5415e40098012)) (q (w 0x282454a45e78526 0x1e4175402d805a 0xfc40340798cb2 0xf9c72486da8c23) (w 0xb400446239142 0xb61498bd48013 0x1a1a314c1371569 0x15f455346799876))) (q (q (w 0x148414c8a888d0f 0x1abe02587528d23 0xe0e008801b0705 0x3172376c00911fd) (w 0x662383c1070236 0x10c2484199802e 0x17843a44725806a 0xe3c308838c8e77)) (q (w 0x9ac403461194ea 0xcd4479474584ba 0x3f4084880a8e93 0xdc46cd8b008ea7) (w 0x1dce2ac89b08ebb 0x1dfe07f810f100d 0x376407ac0f506fd 0x76c0f286f68f4b)))) (q (q (q (w 0x15fc07c8bda901f 0x23ce19a8434908b 0x282491c1e71add 0x262e009818317c2) (w 0xefa027c04f1b25 0x26a620983a5063e 0x270e2ce85b11b8d 0x373a055c0ab0e8d)) (q (w 0xdc41df839f063e 0x26f44e48a7e863f 0x344434d8ba093b3 0x167460b4a0b81f2) (w 0x29fe68089ce9433 0xe92544cc27199d 0xb4237ccdab0df2 0x7f40b242d183e2))) (q (q (w 0x11443a64a8d80d6 0x5940f880a08e9b 0x2a360328109151a 0x2a4e12e826b0fdd) (w 0x28254ac28f0569 0x96c15a8347069e 0x1aa46368b669543 0xd061a086f69563)) (q (w 0x1baa55ac24d139d 0x2dc54144ad895a 0x2b0e09d816902ce 0x378a565c5d31969) (w 0xd8c6a94acf8b0a 0x15a427e47a58f4a 0x2b0c6bd877e95db 0x388257cc3690276)))))) (q (q (q (q (q (w 0x29fa585c69b0d2e 0x37c42114a7f86be 0x14c04c809b1b56 0x2fc541442380a2) (w 0x2a5c666813302d6 0x111c24a849308d2 0x201a54bc0710c6a 0x111c7044b118222)) (q (w 0x21644d186350926 0x214642887b6888f 0x2cbe07f813302d1 0x9746ce844d0a2d) (w 0x5a41c88dcd00a2 0xda40388b2f0226 0x2cbe1988c9882d3 0x24d25adc253070d))) (q (q (w 0x25144704b9795c6 0x2e8e4f589350172 0x1dce4d887730d69 0x1c624e9c47113a5) (w 0x99426845298a52 0x11642f74ba784ee 0x2eee3328de8976f 0x27ea414c1df1051)) (q (w 0x9c41c949fb8b32 0x99413b8806978f 0x93e1278bb6979b 0x2ede25b80430925) (w 0x2f861f683ef1191 0x1fd25f2c62b14b1 0x39c61747f5821e 0x1144236801097df)))) (q (q (q (w 0x11b66fd84f309ea 0x1aa427a8ba70721 0x20bc120837e97e3 0xe3c1b787448483) (w 0x2ff653a877f072a 0x2262605c0fb19b9 0x355407a4c27919a 0x347a07ac7190dee)) (q (w 0x3fc1c84c2f89e6 0x1e840264c3b86de 0x10d43d2834098af 0x1b721a0c7950ef2) (w 0x149236ec5b10cd2 0x43c3c44c5798ae 0xfb470f4c5b81fe 0x28ee1f68a3a98df))) (q (q (w 0x11144a68b5710e1 0x20bc1bf44498892 0x16c11e8a9098ef 0x2a4601280f3049a) (w 0x322e2d8859d0705 0x32362bd84d70b85 0x164625585610b21 0x325e27484eb02f9)) (q (w 0xcd41228ab70855 0xe042ba8c6a956f 0x54a635c9bd1bc6 0x378c3964c9980b2) (w 0x1b7e33186de996b 0x2da60668cf916d1 0x3072666c3691a45 0xdbc2514cdd8042))))) (q (q (q (q (w 0xe541c7826b04ce 0x28c42194cf994ea 0x1342518c34509b2 0x229c05c8103022a) (w 0x8ac62e4d03910e 0x33c4598423007e 0x31945c9442398be 0x29d4647838e98cb)) (q (w 0x16c436f4c8f86d2 0x347e16082e68dbf 0x30a2691c1151015 0x3c464c4d538172) (w 0x4c602481309933 0x305401f826118b9 0x35561f4838d071e 0x305401f82611015))) (q (q (w 0x355e1f4838d071e 0x354e46e8d531141 0x72691cd231145 0xe7c01f80cd0452) (w 0x764598a1b18be 0x201a57dc26515f5 0x237413882611446 0xda45114d6f86d2)) (q (w 0x8c4250818e9447 0xe7c1e083bf026e 0xe54085810f0742 0x8c65118dab06d2) (w 0x229c138826109a1 0x97413584a29447 0x219a251ca2304ce 0x2e9a511c86d07a2)))) (q (q (q (w 0x1d144614ba784da 0x361e2ba86cc9ae7 0x2c1646e8b051141 0x138c6c7c77f071d) (w 0x9744054d9387d6 0x9c4130880684bb 0x369619e8d189b3b 0x14226dfc06b02d9)) (q (w 0x159c0c84d619ac2 0x159e08a8c5c8323 0x28026e6cab308e5 0x174c6604dcf93ca) (w 0x278c6628c6a9983 0x2df65be814c98d7 0x22346508caf1755 0x165c2d380189943))) (q (q (w 0x6bc0418ac4995f 0x4c0c18caf1b72 0x37c6018882e9baf 0x6ba6fbcbdf12ed) (w 0x3632657c183195e 0x22cc62f827104c2 0x1f3a6c6c89d07d2 0x36d45d582711bae)) (q (w 0xdac44e88d90172 0x229c6818baa913b 0x194c33885ec91b3 0x29dc1a182491b4a) (w 0x1eb43c7875b0f1a 0x40c69145ed8f22 0x298459a4bab9146 0x7746404d039842))))))) (q (q (q (q (q (q (w 0x3b45be8a009903 0x22400c4b7d83c2 0x190c55e4d239b72 0x36d62d48ae2957b) (w 0x341a622c6691889 0xb8c3374db98c86 0x34f46408d5c9baf 0x154c52d4d5d905e)) (q (w 0x37f604388069bf7 0x3192055c0470155 0x49c2924c658d32 0x35761b08d5c9c0b) (w 0x2cd46ae80311619 0x1e543bc87bb1846 0x215c4ae88271042 0x3b40a64b0d92e2))) (q (q (w 0x79421a4d5d83c2 0x384e0b783c09c13 0x385607383630701 0x364e46e8d9311f5) (w 0xad270dc69d0a11 0xda464e4e2180d6 0x35261b88d48993b 0x2d4a4fdc5a113f5)) (q (w 0xf7c1ab4b538bbe 0x2e461b98b9086af 0x2c8a195c6310655 0xdc457f4b238a9e) (w 0x1b761f786dc95ff 0x26a20ccc3730331 0x5455049a986e2 0x2a360058a8c9543)))) (q (q (q (w 0x32ba00ec3690039 0x1b0c3204caf87ae 0x374e05c8dd28c83 0x262a555c00b1555) (w 0x112c2eb498b87ae 0x33760528cdc8baf 0x108a53fc00914fd 0x24351442386d2)) (q (w 0xbc604a82f08d47 0x3212548c0471521 0x192432046938d26 0x32160238cdc8c83) (w 0xbc2518c1ed1461 0x139c34942f1893e 0x228453c88fa8d27 0x22045fe88fa94f3))) (q (q (w 0x19446b04bfd9186 0x128c1ca465188ae 0x4400d8c5c99bb 0x35e06b8aec9ac3) (w 0x30546148d730729 0x4c2576c8c314ea 0xe9a064c1bb0192 0x4ec44141318526)) (q (w 0x35bc1184c299326 0x972118c8dd07a2 0xfdc589425d84d6 0x43c13b83909adf) (w 0x46c08388089c47 0x37be0888dee9c4b 0x30bc59b8ab30d05 0x11445a9801a966f))))) (q (q (q (q (w 0x13cc235851b0222 0x1cee39d88069c67 0x391a71ac0430899 0x4045884e398222) (w 0xede2c983b68203 0xe541c6836d12e5 0x2c461e98b7692e7 0x4142264e3b86d6)) (q (w 0x35f271ec5131c32 0xcd44ed4d7d9c32 0x390e4b1876e9c7f 0x1452722c1170369) (w 0x37c6074e3d9c7a 0x2c42723cd3f1bb2 0x92471f4b1186e2 0x184651286109c7f))) (q (q (w 0xf5c0da8caf1bf9 0x94c6f24a258172 0x3ac5074caf867a 0x305453a87ee941f) (w 0x18426fec3ed1b16 0x2d94512461186d2 0xf4c1e88888944b 0x222c1eb88c89c97)) (q (w 0xfa445348c99c96 0x29844794e4d910e 0x17e62fc84929c9f 0x2741928c491435) (w 0x35f204ec3691896 0xe1a192c6a50bc2 0x5c5b44c49849a 0x2e5453582e696d3)))) (q (q (q (w 0xda460a8a4294d7 0x394e4fd86da9ca3 0x201a3dfc4e70f7d 0xedc4db4e558516) (w 0x2d921dbc5470d4a 0x290454d85190bbe 0x36f43a64a4188ca 0x3654520825f16ca)) (q (w 0x97e23288590c6a 0xcf44618ccd11b9 0x8a46254a418686 0x180c01f88071b2b) (w 0x1aa427a84f31ada 0x151c1db89b70a36 0xede23285a10f3e 0xaa23cfc36916b1))) (q (q (w 0x3e41c34dbd80ba 0x90612086f09caf 0x90407d8251070d 0xd7c68089ea9cb3) (w 0x8ec31e82d49a03 0x2cd211dc2eb05d2 0x1afc6c34df19be2 0x2ef62c38bbc9b0f)) (q (w 0x221c4fe84a311b1 0x363448948d99c96 0x392c6ef4b6b96d6 0x325272dc0db1b1b) (w 0x222272ecc69168a 0x336453a8cb11b16 0x2ef464448899c96 0x278c3978d87198a)))))) (q (q (q (q (q (w 0x10d43c6878f1392 0x222446c8e5d0686 0x265a658ce5b07ee 0x350a44ece4b113a) (w 0x22324cbcaa30fa2 0x32864598ca10172 0x9cc44e864f1675 0x22767258ca10472)) (q (w 0x1e3453b89e31866 0x7144cb8343086a 0x396c44488d91962 0x227446548d987ee) (w 0x8a4627829a913b 0x2274459839f003a 0x363406d8d531546 0x1e3453b89e31112))) (q (q (w 0x23641828307086a 0x2226725836b07ee 0x22765be8699170d 0x2b401084b50379) (w 0x1c143a18153033e 0x28043698b930f82 0x2274024858b01da 0x8425781bc91b3)) (q (w 0x54c0cf850b015a 0x208438287430f76 0x162c07688d9104e 0x2802024c89d0092) (w 0x1e344e489e31726 0x162c0768049086a 0x236c61940499112 0x162c39e819b02de)))) (q (q (q (w 0xc1c21a40ad81da 0x2224056878d0092 0x2b619e804987ee 0x24420dec6610da5) (w 0x108c48d401d803a 0x108e1e083bf0dca 0xffa444ca1b1209 0x28ca046c08f011a)) (q (w 0x30d2047c5870cc2 0x2e2c4a843ff87a6 0x23403d466192ba 0x1ebc046c7150f0e) (w 0xa41d4801d0cc2 0xefc16082e905ce 0x1d9c1b583f707fe 0x23200ec4350f1a))) (q (q (w 0xba417387af0052 0xefc06a82c11112 0xdac1d483f70782 0x72400e851d07fe) (w 0x361c6a3808f0cae 0x10d43c6876713c6 0x1241fb8145015a 0x23632b8a32803b)) (q (w 0x742c58049015a 0x12618a8684803b 0xba4173802900f5 0x1d9c3fd80488053) (w 0x12658f870f0052 0x23e18a8657144d 0x1aaa024c30d0091 0xefc27e8323046a))))) (q (q (q (q (w 0x2b65ef89fd0dc6 0xdac1fb83ff0845 0x7600e81e10852 0x2c820dec5870379) (w 0x4545e342358646 0x76639801c85d3 0x26c2135c26b1955 0x11dc24843ff96e6)) (q (w 0x231c5b782ad0556 0x32ac6aa88e11092 0x140c06d88a508aa 0x26542738ba119ce) (w 0x1f542e184d51882 0x208441287950f76 0x7ac2be86cd104e 0x24c436083ff133e))) (q (q (w 0xda44d8839f10c2 0x741fb8a391236 0x29145d28c92803b 0x25b2155ccc5177a) (w 0x502211c4c90a3e 0x1ee45ed41418a7a 0x10d4635878c8993 0x3cc0f4834511a2)) (q (w 0x1caa27ecbb10b0e 0x266a28fc1b90382 0x2442330c8fb1a62 0xa72395c8e31a62) (w 0x20845d2429d8372 0x1e3c41082aa8f0f 0x2d8a3dccd870557 0xaae3c182ab1382)))) (q (q (q (w 0x12228fc1c50a3d 0x12632b808f198a 0x2ec42ba84fd0555 0xaae2658422811f) (w 0x91433e8a651669 0x7740f48d1c8847 0x195c07987490846 0x278c5de8c6a8847)) (q (w 0x10d43b8878d0496 0xcf404644cb8686 0x35444e83c11192 0xdc40a283a1024e) (w 0x1ee641087b8811b 0x28e448d48499382 0x183c14e89249113 0x7c63587e90e5a))) (q (q (w 0x4f414085d30f12 0xe841cf89a7135a 0xfdc5258b5516de 0x244b2897910be) (w 0x161c49a837101e6 0x37546e3413d9762 0x2f7c4fe81230082 0xf5c5808dd30106)) (q (w 0x132c4d388e103ae 0x4f44638c9b0846 0x2ec42b6858b114a 0x514444837109fa) (w 0x21844bc885f09fe 0x26c429e80f312ca 0x34c44cf83f7126a 0x265451c801d11fe)))))))) (q (q (q (q (q (q (q (w 0xc1c02441239472 0x371c26f85ca8093 0x238458083d717be 0xc1445289bb0092) (w 0x15b42ba85870b16 0xdc427e8bb1011e 0x48c273851f1236 0x2594430897910be)) (q (w 0x34c44cf80f30012 0xfdc00e88ff126a 0x21245b140499472 0x259402483f907f6) (w 0x28e442f897911fe 0x15fc0cd401d803a 0x228c2d3899c8093 0x48e12482a2811f))) (q (q (w 0x141209ec2e918b9 0x2eac1c8429d89d2 0xda44628a3704da 0xc1e7248ad6860b) (w 0x266a211c4d90b85 0x19a436b44cb9c22 0x31044d844e98b4a 0x256a27eca39132a)) (q (w 0xfbc49a88e1067a 0x3b40cd484987b6 0xd7c5d9488983c2 0x15b447f893501e6) (w 0x1b6436b83ed07b6 0x139c00e8a391366 0x37ec4cf489d89fa 0x1bf40eb81eb0252)))) (q (q (q (w 0xd7c00e84ff028a 0x1b544708a39126a 0x23fc70f83db07de 0x2b9c00e89b318de) (w 0x4a651c88a5113a 0x286c09384c91ab9 0x13f451c83f71236 0x3572264c12901da)) (q (w 0x246c396835d0fba 0x132447f89d91766 0x26cc1fb86d70ada 0x13f4273801d1472) (w 0x267a36ac12901da 0x28e4264857f16e6 0x2222264c12915ce 0xd7c3a189351c26))) (q (q (w 0x35ac5d987c106ba 0x26cc1fb86db0ada 0x3b427e84e7003a 0x28e426488ff0252) (w 0x33dc65789a68dfb 0x23840f08749118e 0x744d9893507b2 0x132447f80ed15ce)) (q (w 0x1f7637e8a390252 0x37ec4638a910bd5 0x269c6ae812b0bae 0x27444cf85770b12) (w 0x1cc43328b4d13da 0x1dd46888bb319a2 0x2d8c1af83f10eee 0x1bf43ee83a907f2))))) (q (q (q (q (w 0x132447f86ed0a3e 0x217c21486d50c86 0x7451c89b312f2 0x65457384fd09ce) (w 0x7609480ed03c2 0x4a64d78aa31335 0xba4264cc151001 0x13dc6d142e98172)) (q (w 0x22341b582e889fb 0x30418142e99196 0x237413985cb0106 0x190c32b8e010ada) (w 0x1e344f186cb0d9a 0x1b044dd8343085a 0x1b94498841d179e 0x228457688591786))) (q (q (w 0x8d228fc917003a 0x27f41c98d9d0456 0x4a440b841701b6 0x10bc360878d1262) (w 0x744cd81eb13ce 0x245c450851f06d2 0x2b416d813c846b 0x4f61b4881713fa)) (q (w 0x22f216dc3691b35 0x8d44d7451f991e 0x16264f486ca846b 0x237419e86571039) (w 0xf4c49886c107d2 0x8da36ac01d1142 0x34cc45b46ed85be 0x8d436a89ae8dfb)))) (q (q (q (w 0x15430b8c50846b 0x50420d84190dc2 0x22ea02ac6e51966 0x362c26441418fda) (w 0x22aa264c8ab14ea 0x1b044f389111bf6 0x7426483d31262 0x7ac5bd44c9846a)) (q (w 0x2e2c06d851f1546 0x50600e814118be 0x147e5c58dfb1175 0x195c21689e51b21) (w 0x1b566488617867a 0x24c436089e70a3e 0x50600e814107a6 0x394408a822918b9))) (q (q (w 0x147e4598c5f182a 0x1b5216dc2db06d2 0x24c436089e716e6 0x50428e82db07a6) (w 0x8d400e81450992 0xe7a264c88d0283 0x105c04646d5882e 0x15f44f386c10abe)) (q (w 0x14746fd889b12be 0x50444384c9184e 0x23611a837d003a 0x1b04589865719c9) (w 0x1e344f18ce08283 0x1b0400e8343085a 0x51402a89311856 0x1564878235011a)))))) (q (q (q (q (q (w 0x2a8c46580db16d5 0xf4c3c686570c9e 0x157c2168a3306d6 0x32a41a181eb0afa) (w 0x15400e84c99222 0x156446808d046a 0x19dc051807b0475 0x91c056868515e2)) (q (w 0xf4c17482e30cae 0x8ee41d83a906d6 0x33c43998c2b1225 0x13fc48a823b0753) (w 0x1c3c24d87650a3a 0x24244828cc5163e 0xa211dcbbd1b0e 0x2bc423c80a3061e))) (q (q (w 0xb8c32b80ad0d0a 0x20ec1b583d305d2 0x1c3c11d86070752 0x2ef424d8b1f0fee) (w 0x1d6c3d68d87198a 0x1e3c3c8876713c6 0x24241a18c210f1a 0x8d400e84ff120a)) (q (w 0x132402a851d011a 0x22340468235003a 0x105c1e9813c80ab 0x27604e829a815b) (w 0x22cc62f8e5104c2 0x50446b413d87d2 0x18ac360813d13ce 0x1acc62080ad1262)))) (q (q (q (w 0xa7c00e84ff028a 0x159a056c3691b36 0x27f44598c5f0456 0x366c20b83d3077e) (w 0x2dcc056413d86d2 0x195c4648c5e815b 0x2a8c51980db0283 0x1b043c683430abe)) (q (w 0x257c2be89e7085e 0x1540568b731136 0x8d41be801d011a 0x2312046c91900ab) (w 0x2b602a82351bf6 0x3c411dc0a300bd 0x49c5a48bcf103e 0x50c1498b6f0e12))) (q (q (w 0x3144d582c90dfa 0x8e412e8b1d05ce 0x26945d586531956 0x264c1828a3709ce) (w 0x1d9c4e48a77119a 0x26740f58e2d0f1a 0x514462833d015a 0x24cc4b0885d10b6)) (q (w 0x8d46ab88df027a 0x154451808d06d2 0xa6c3218afa815b 0xe8c4b3841d148e) (w 0x49c09681471436 0xa0c4e240f186d2 0x291c11c86491252 0x3842da85b71956))))) (q (q (q (q (w 0x745a38b0f01b6 0x2f4407881eb066a 0x269461c86311326 0x25d442d89ab11d6) (w 0x1e2c3e1829f12c2 0x1eb43c68a771392 0x1cbc65c8c990f22 0x1f54646878f0eb6)) (q (w 0xcd40f5842b0f26 0x2af430440e1803a 0x3c6283896708aa 0x16d43d08c710c11) (w 0x1362928b0f009a 0x34cc4e2817b0e31 0xebc16582c9058a 0x13434a868f075a))) (q (q (w 0x202c06280f1028e 0x25844ba885b04ee 0x13611c84e70c0e 0x32ac02685ed1349) (w 0x307c4c981991756 0x16c64680e10c56 0x1d6c3ea8c991972 0x1f0c3b389c90e5e)) (q (w 0x1e343c787930ef6 0x26740f5842b0f16 0x237c056833516e6 0xda409e8d571266) (w 0x8d402a88a3011a 0x1caa026c01d028a 0x156026891716e6 0x53c018897118d5)))) (q (q (q (w 0x2cd43c7872f19ae 0x1e346f18587137a 0x2c345d2408d81e6 0x15d42c381dd0666) (w 0x2345d8842f085a 0x744b8895d10ae 0x37ec6fa408d91f6 0x136a056c01d085a)) (q (w 0x17a4346850118d2 0x23dc32785d30da6 0x37ec4548df51856 0x2ef466287a70f66) (w 0x278c39787ad1b0e 0x1e343c7879114ee 0x23a447685b9015a 0x2b462788f8815b))) (q (q (w 0x2ec42b68c2c815b 0x2b400e842f03ae 0x369a070c04d011a 0x3843c689bd16c6) (w 0x13402a808d015a 0x23d46d489e6811b 0x3402056c661003a 0x37c45ab40e18d82)) (q (w 0x27043dd8c230d42 0x77419987b91902 0x255400e842f085a 0x3c6698884f12de) (w 0x2ef43508cdf18d5 0x27244f18b351846 0x213c078878d137a 0x34c4079895512de))))))) (q (q (q (q (q (q (w 0x13402a808d015a 0x26941268d0280ab 0x37ec462801d1856 0x223a046c8fd135e) (w 0x157c3978e1d024e 0x26bc2178ce30f1e 0x2344ce81eb1232 0x74026805511fa)) (q (w 0x2b645b988a0809b 0x2ed46824055809a 0x2e546238790811b 0x2343418343182e) (w 0x344c2ce8643060e 0x1341f68ad70db2 0x3c60e68420815b 0x1ea02ac0550159))) (q (q (w 0x8fc18480ad920e 0x23ac0918da505d6 0x305a096c2490ca6 0x34120a3c42f03d6) (w 0x22840a7c6b30c56 0x666471805580aa 0x107433889bb0cf1 0x1eb42d486e50dc2)) (q (w 0x1b5c32188370f22 0x2b6c5f0833d0b52 0x2f8419e801d085a 0x222c026819915b6) (w 0x1674477419980aa 0x2c6409642358b62 0x22a464c860b11ee 0x2f84321833d15ea)))) (q (q (q (w 0x222c02686db0dae 0x1cbc3c68a770ece 0x32343c887ad0eb6 0x1e3c47d87930faa) (w 0x23d400e81eb085e 0x13411a80550332 0x24c202ac0551116 0x2402096c01d19c6)) (q (w 0x2dcc48b419986be 0x1e3c4b58910846b 0x2b8c0cc8c231382 0x51a12ec235003a) (w 0x3cc00e89d90f1a 0x16742d8856d046a 0x154026888d04ba 0x1b0c3628c64828f))) (q (q (w 0x18fc2b086f4846b 0x8d43ec83ad075e 0x287c27e425d8556 0x172c26f85d9046a) (w 0x16e436386e5179e 0x25744b888590b52 0xb142b08c888557 0x8d41d683af0596)) (q (w 0x26442738bdb0956 0x75c0ee81e90556 0x25c44ae833d0856 0x16e4363801d11ba) (w 0x325c2c88bb28557 0xb1438e87370f96 0xd7c11a83ad075e 0x8d621581dd03d2))))) (q (q (q (q (w 0x25b44a888d51b06 0x1b1c00e84291096 0x1dec2dc80f3009a 0x1e3c3bb89ed0ede) (w 0xba602a8b631382 0x2f6c255844904b9 0xaac5c582e909ce 0x1f0c5a689ed0f1e)) (q (w 0x1dbc3bb89c10ef6 0xfbc4988b6306be 0x13fc0a28adb1b6a 0x2402686c7003a) (w 0x16e40a3805501e6 0x2f3c05f85c484bb 0x1074627867e8557 0x97445086e50dc2))) (q (q (w 0x7ac096425d828e 0x25ac4cd42e99256 0xba45b189c10f1e 0xcf411a42e9803a) (w 0x27b43b7877b01e6 0x213c4b789550eee 0x2d8c4e0878f12d6 0x286436d4235803a)) (q (w 0x8d446b83ef0dba 0x2d8c4e0878f12d6 0x745e182e90abe 0x51c02a804d0d8e) (w 0x2f0c096404d84ba 0x51c12e804d12be 0x373c217404d80aa 0x36ec30d8c8680ab)))) (q (q (q (w 0x13dc2b5818d06ea 0x1e8c1b483f0828f 0x50a098c2930262 0x4c609889cb06d2) (w 0x63654280b70579 0x26bc02a86c11341 0x245a02ac1e1003a 0x14ec2e242359a1a)) (q (w 0x51c2ec425d89be 0x2f3c20b841f04ba 0x383437088590dca 0x4c462688c2828f) (w 0x1164093812b0bae 0x2f6c5378d5d0aee 0x1e3c4e48a770e5e 0x237419e842b0f1a))) (q (q (w 0x215c21484a509d2 0x8d40a3899112e2 0x740ca81e101da 0x15436b86430db6) (w 0x2eb44d1804d122e 0x4c6026891700aa 0xa4c02b862f0571 0x230c1af873105f2)) (q (w 0x29041a188fb07e2 0x7840ca8429065a 0x1cea0a3c93101da 0x18042e284690902) (w 0x13ec31384e1179a 0xfac33785dd0d56 0x26f45b188fb06d2 0x17640a3842b0f1a)))))) (q (q (q (q (q (w 0x105c5e789310262 0x216436d86d70dca 0x78448b8055046a 0x154706801d009a) (w 0x319a02ac04d122e 0x3b400e81290f1a 0xfac3a741299336 0x30c338814306aa)) (q (w 0x13545e786e11a0a 0x2904372812700ae 0x54c2e1807306d2 0x1f540cf88fb1aba) (w 0x1cf44ec872f0f5a 0x1e343c787910f26 0x15fc0948917085e 0x78400e88591336))) (q (q (w 0x51402a821501da 0x136214804d032a 0x3c114811f1955 0xe8c20e829b002e) (w 0x35da02ac3691436 0x2d14217411f81da 0x4c63278a328253 0x1b4a026c14f0099)) (q (w 0x181c33f414393ca 0x85669888fe828f 0xffa11ac04d1235 0x2e14359425d809a) (w 0x1344cf857d0da6 0xae61f68dc48537 0x192c16386750e3d 0x1e9c03e845d0baa)))) (q (q (q (w 0x27e438487110f36 0x2e4c2b1802100be 0x54c0e18a310a16 0x15fc024819f1442) (w 0x1344b2897901da 0x1e344e4873d0f16 0x1f54646878f0e5e 0x7ac00e842f0f26)) (q (w 0x1c2411d80a080bf 0x49c3778aff1352 0x21241b080251236 0x2cd470a8e1d02a6) (w 0x23fc079812d1846 0x26cc02f88a50572 0x218442f829f0536 0x278c4de89b112ca))) (q (q (w 0x10bc3c7872f0f1a 0x9744cf81eb003a 0x3b40a0405f809a 0x28cc48d893501b6) (w 0x1e342be8ca91546 0x9744cf81eb085e 0x17c4638343003a 0x1e220a0c37d009a)) (q (w 0x2abc62f827116d2 0x23ac47083eb09c6 0x30e460f89a7135a 0x147a0e1c369118e) (w 0x229211dc36907da 0x2654273823b187e 0x5044d982350386 0x27244d88861028a))))) (q (q (q (q (w 0x74217878d14ee 0x9744cf805f03d6 0x15b46294141809a 0x31244d988e107b2) (w 0x34c455b812d13b2 0x231c0a088ff01e6 0x10bc3c689bd00be 0x7412e899f03d6)) (q (w 0x9a4022401d809a 0x278c5a1404d80c6 0x2cc0d7405f94ee 0x167456b40638366) (w 0xa3c20e83a6825b 0x45408187888283 0x70e12a8d4e8367 0x30544b98b771525))) (q (q (w 0x22f211ac3d306d6 0x74486423b99fe 0x95467f891084ab 0x1b04563425d922e) (w 0x27043c78e2c8537 0xcf46788b388573 0x22ac48c82350cae 0x37c1204235803a)) (q (w 0x1af43d482418702 0x26f42c085710d36 0x1e345198b3911a2 0x7ac7168657067a) (w 0x242441c8905058f 0x27ca174c9191196 0x1e3459c89bd0d36 0xbe632e8e2d067a)))) (q (q (q (w 0x232c11a82e911c5 0x37f445c423584ba 0x2a7212ecad70b5e 0xba600e890d0c66) (w 0x24442a48b611c5d 0x27443c78e2d121a 0x94c4e787751382 0x2b9449882e91226)) (q (w 0x97448688ab11c6 0x232c00e8235122e 0x8e40f78518846b 0x1aac2e882871346) (w 0x268c32e801d130a 0x367c360874504da 0xda408c89310722 0x744c288591622))) (q (q (w 0xfe40778d4a83df 0x26d44f589cf03d2 0x1e543bc81b7086a 0x1b2c40d88270ef6) (w 0x1b041af8657067a 0x25c442b8bc31262 0x26bc0f788fb12ba 0x20bc12041b791ba)) (q (w 0x1ea435f892c83df 0x8d40db88c28483 0xb9c1868c80836f 0x1e543b68435085a) (w 0x19746938d3f104e 0xfb430842e984a6 0x2f7c4fe8d60860b 0xf6c1b884170dbe))))))))) (q (q (q (q (q (q (q (q (w 0x256c06d8dfe860f 0x7ac19e85af04be 0x744c2830511f6 0xedc18389311336) (w 0x744c28859028a 0x2b5466985d884bf 0xcf470581d70a8e 0x24c44e789c10f1e)) (q (w 0x94c00e89851786 0xb0419e8a6a860f 0x273a184c3db102e 0x94c18489310572) (w 0x97c4d183071336 0x744c2830511f6 0x23740db85af15a6 0x8d400e88c3130a))) (q (q (w 0xb6c51c8616836f 0x32fa12fcb8b11e2 0x260c12f82531616 0x24c212fc981176a) (w 0x2ce447886c1027a 0x360412f897f05f2 0x744c08429028a 0x261c11a81b719ee)) (q (w 0x383c174413d803a 0x6dc694813c84bf 0x195c32989a4827b 0x4f60db813d19ee) (w 0xae600e8cff1171 0x2fc435585f70a31 0x22a41b481190722 0x278c369856d058e)))) (q (q (q (w 0xae445e8e2d0f1a 0x22e441888b1116a 0x2ce215cc657003a 0x33fc36088bd067a) (w 0x7445c8b111262 0xb1e15c88bf0cba 0x22c445a833d04bd 0xae445f865d1062)) (q (w 0x22a441682c71152 0x4f446282b9058e 0x1e3209ec1b7046a 0x105c2178931193e) (w 0x34a4469425f87ee 0x4f400e81b7114e 0x94c2028b60827b 0x1a0c2798d888573))) (q (q (w 0xb1e00e88b91812 0x27445b08d171181 0x22fc416837f0eea 0x22a42d7835f058e) (w 0x24c457a88b9114e 0x6dc09e8bc304ba 0x201a09ec01d046a 0x50c71641898312)) (q (w 0x13c457b41438cae 0x8d62a68a52836f 0x22ac48b8d2904a9 0x4fc05f821084bb) (w 0x14cc2e2852b0b92 0x1b4c2b685851336 0x195c21a878d13c6 0x23742148145067a))))) (q (q (q (q (w 0x261427888a103c2 0x27aa09fc9af003a 0x36b2108caa713de 0x13c43558859064a) (w 0x366400e89851c2e 0x261409f853506d2 0x4f412e88c3003a 0x1cbc29a81b685b7)) (q (w 0x3ac4cd8e2d0f1e 0x51416d88fb034e 0x261445081e111ba 0x4f412e813f003a) (w 0x1b8c06a8840827f 0x28dc1fa8417111e 0x7bc40a40d58c22 0x1e3412889bd13c6))) (q (q (w 0xcf432b84351bca 0x10a40a280d511f6 0x25744b8885704ba 0x237400e89851186) (w 0x4fc09e88a103c2 0x151c6be40d5935e 0x1dc4e241a78b42 0x1f5417589b90b06)) (q (w 0x1e4c16482cb0ece 0x266c7168a6b0f1a 0x268c19e8653034e 0x8e43a2826d018a) (w 0x24c43838d9f0722 0x18441b483d5146e 0x25c442c8857028a 0x26144c881e112ba)))) (q (q (q (w 0x272c37241a7803a 0x744c281a713aa 0x4fc06a88a111ba 0x35612e813d1186) (w 0x1b9209fc5850285 0x2bd445c41a784be 0x29240dbc01d01aa 0x34a40db42db81aa)) (q (w 0x4fc11d42e981aa 0x4f444380d5036e 0x290a09fc2e9114e 0x32ac13d800d187a) (w 0x1aaa11dc3690e0e 0x8a41198cab0a1e 0x8ce1b480171486 0xbe62fa8bf10d55))) (q (q (w 0x9ec00681491485 0x1c1c65582f90476 0xda435986b50466 0x1a0a0a4c833028a) (w 0xb1c60482338b32 0x1e3c19e8e0a8477 0x8ec41683871382 0x23140a488a901d6)) (q (w 0x221c45381e1027e 0x97409e82db05d2 0x289206ac0d5036e 0x52a09ec5a30172) (w 0xfdc55080570252 0x2a045aa8db7024e 0x41c0f088070516 0xe4445080db0236)))))) (q (q (q (q (q (w 0x18441b4826707d2 0x962094c01d130a 0x18ec063856101de 0x273c55386cb043e) (w 0x278c1d683af13d6 0x1e2c3c6877b137a 0x31e1af86c1085e 0x27042c085710f0d)) (q (w 0x4fe4f5821112b6 0x3841d9822505a5 0x1d946a284ed0ac2 0x20840488cc50d96) (w 0x1dbc4e083450ef6 0x244f5821112b6 0xfe41fd835f0d82 0x52629985c881c3))) (q (q (w 0x215c17180c71341 0x4a447d895d12e2 0x230c48b8a39135e 0x34dc36541b781aa) (w 0x1e3c41083af085a 0x8443b789c10ef6 0x8961af86c113d6 0x34f427682210e45)) (q (w 0x10b436583331a8a 0x27043c5881b139e 0x1b04004877d0ef6 0x8ee11280ef06be) (w 0x5bc0d680831b41 0x89406d823b075e 0x24c44c886c106be 0x266c2d1813d0292)))) (q (q (q (w 0x7740f481eb1142 0x28e40db81d703c2 0x3544d7812911f6 0x25744b8885910ae) (w 0x245c00e89851186 0x33c2a385148253 0x13cc3728b1503a2 0x36142d084e90bb2)) (q (w 0x27aa067c9d507b2 0x28e44b5878d137a 0x3ac49880cf1336 0x275447d88a107b2) (w 0x245c0948ccd1b0a 0x744c288c301aa 0xecc276817c819f 0x1cd4110821f0fb2))) (q (q (w 0xdfc1a287191a7a 0x1dec3ca8779086a 0xd7c004881b104e 0x16342bc87868253) (w 0xfec108895b1382 0x1b3c21a413d93d6 0x5f632789808293 0x5220d3ccf7034e)) (q (w 0x1cbc39e89e30f1e 0x286c093814d0e5a 0x5260f083f707f6 0x330c44b81e1034d) (w 0x69e00e88f1121a 0x24c406383fb027d 0x211c4b482e31786 0x7ac06a81a7129a))))) (q (q (q (q (w 0x33c45c8b8b12fe 0x384063413f803a 0x223c1eb8e3081c3 0x25fa0dbc371082e) (w 0x33c45c81d19bf6 0x161465a41e9803a 0x6dc0938897029a 0x7ac0708931111e)) (q (w 0x95409f897d03d2 0x3541718145034e 0x25344238969019e 0x4fe00e89871172) (w 0x13443984bf1021 0x21c134834f109a 0x69e1338caa829b 0x21fc4fe814d0fdd))) (q (q (w 0x2e41eb8d9b17be 0xdc420b875f036e 0x7a61ba8c02829b 0xb8c06381eb03a1) (w 0x24c44a6884712d2 0x1b941fb8897029a 0x22e40d388f11ae2 0x36c0a280d5019e)) (q (w 0x261c09f8255003a 0x33c694813f803a 0x7463608930829b 0x4f606380eb0279) (w 0xf5c043803d0089 0x87e321832a807b 0xa4c5b786a70c41 0x8960a688aa8443)))) (q (q (q (w 0x16b45f1423b9786 0xdc405c83d71c7a 0x96661c80ce84ab 0x6541b48e4d16ed) (w 0x374450a8bea84bb 0x90c51e86f1117a 0xdfc06d80ef01be 0x974454835f13d6)) (q (w 0x1de441888b1116a 0x1ccc413879518aa 0x12bc03e42c78d82 0x67c0a585e9004a) (w 0x230406d85d3197e 0x1614251862b1956 0x286c45e81e9024e 0x1c444548b8b0d6e))) (q (q (w 0xfe41a2871901ea 0x784506825f086a 0x1f7c62a82c7110e 0x1e543bc87050e86) (w 0x206439988271042 0x13c41128259117e 0x4fc06a82e30a6e 0x20c445888b5019e)) (q (w 0x231411d89310d82 0x3a44fc4025829a 0x286c093814902a2 0x170c1fb83f90162) (w 0x1c143ea896b172a 0x209c41285b70f2a 0x257c2c28baf145a 0x97467f8887117a))))))) (q (q (q (q (q (q (w 0x4fc06780d505c6 0x1b0441888b1116a 0x22ec462823b1262 0x2c6112814d004a) (w 0xb8c51c8c43018d 0x20c445888b501aa 0x22a411d8931118a 0x33c2a4814d0162)) (q (w 0x274a074c13f0b46 0x271428a851b043a 0x15b42b88581117e 0x4a43668733198a) (w 0x20c445888b51066 0x15340f581950d82 0x3bc06f83f907f6 0x7ac07080c701b6))) (q (q (w 0x35417180e9117a 0x22c445a813f019e 0x22ec11d89311062 0x231405888a9004a) (w 0x78409e4025829a 0x2c44548025110e 0x20c4462823b1262 0xb8c0a688b51162)) (q (w 0x105c486402581aa 0x23406740b18dca 0x344c11986da811b 0x1b941558cd2818f) (w 0x15242748b371ace 0xfac6c288330b42 0x2bac45e40df818e 0x3ac455835f01be)))) (q (q (q (w 0xfac1ec88a91262 0x22e46c28887018e 0x3540678025011a 0x34fa012c01d028a) (w 0xe7a046c1ef04a2 0x8b41cf40c786d2 0x366c62e40cf8452 0x99422840df86d2)) (q (w 0xa4414640e184ee 0x3be32e8b3a81d3 0x48a07ac28b1541 0x1e5c23c41238672) (w 0x127c33741298f32 0x262400e8884827b 0xda404e8c4a827f 0x52651a8d04813b))) (q (q (w 0x242a0a5c1e70869 0x5361eb894f05b2 0x34120a8c35f13e5 0x278c58d41ef8c0e) (w 0x150429542259392 0x3b44c7893f09ca 0x1ed2119c1e30e5a 0x8cc4a3423b8f3a)) (q (w 0x162c1128c3f023e 0x195c03e423381da 0x1c5439c817f0002 0x2a425486bd0f5e) (w 0x361c36986cd037e 0x2084024819f1552 0x8cc3e087bb0e86 0x8943e885c313ee))))) (q (q (q (q (w 0x162c076893b126e 0x1f84565400183c6 0x2a61e9889080fb 0x22420bfc36d1575) (w 0x4ec44740018002 0x2c2c34f85c6837f 0x12bc2f9422586b6 0x144a119c65f05d6)) (q (w 0x4400c844d08a2 0x3822128c8430036 0x24bc5748a45174a 0x9341124259998a) (w 0x197454f425d8c9e 0x10ec1048be684bf 0x97c565428d8886 0xa462c28a8684bf))) (q (q (w 0x4d627c81350a59 0x1ea2095c12b18ad 0x6f66a381bd1b0e 0xaae038862f0575) (w 0x3ba163c1e3141d 0x3be4f18a770492 0x3322169cded18fd 0x5340d842db8c62)) (q (w 0x21c72242e987ae 0xebc50386ca85f3 0xa2c7108874860b 0x34144d6430786e6) (w 0x4cc54483a08613 0x2f62192c369002e 0xdac509432d81fe 0x91e19c8246868b)))) (q (q (q (w 0x2cba1adc6571271 0x20846e443a78b7e 0xe1c52a89c10bfa 0xeca1d4c0db0222) (w 0x68c17f43b386be 0xbfe4a7814d05b2 0x35021dbc3431729 0xd445f343ff8cae)) (q (w 0x532202c443087a 0x150c5e541a18342 0x10ae1a1814a8843 0xfec1fc8529154d) (w 0x12064f68b928893 0x126e41287e31685 0x1a9c41a80410a5d 0x94c3298c04893f))) (q (q (w 0x2a2c29044a593e6 0x12ae038813b0842 0x2762257c7a50f51 0x29dc25244c98b16) (w 0x2ba44de84ae894b 0x2f9a257c92f198a 0xf3c146843d06a6 0x20fc3d1886089bf)) (q (w 0x264049805300a2 0x2152049c83b0136 0x1e344de8ab50c62 0x4c06f88371842) (w 0x1acc049800b002a 0x14c1d283f710b2 0x20ca028c83b00a2 0x4c3ff80510c6e)))))) (q (q (q (q (q (w 0x2164359800b002a 0x1e242068daa80a3 0x54005801300a2 0x15d414e400b9076) (w 0x5651a83088027 0x11da028c6070c71 0x177418440538c0e 0x26630385e28127)) (q (w 0xc2204dc60713b9 0x185418440df8c3a 0x11de3108308853b 0xc22272c61f0611) (w 0x18ac18444e98c4e 0x13de317830889e3 0xc2227dc62d0611 0xa4c18444fd8c4a))) (q (q (w 0x14062f083088527 0xc22283c67b0611 0x11ec184450f8c32 0xa5e14b830888f7) (w 0xc2214cc2990611 0x2cac1844513967a 0x14a660f83088a3f 0xc22296c89f0611)) (q (w 0x2ed4184452f964e 0x14de68b83088a6b 0x342a2b1cd250611 0x2fa418445678c0e) (w 0x15de5c883088aeb 0xc22037c06f0611 0x151418445798bce 0x160e34883088a8b)))) (q (q (q (w 0xc222c6cbc50611 0x181c35642b7856e 0x16863038b288b23 0xc222d8cdc10611) (w 0x2be4184402d805a 0x17766bd83088ba3 0xc2218fc607063d 0x2dd418445e196de)) (q (w 0x88611083088bc7 0xc2202ac60700a9 0x181c04e42ab8556 0x179e5f28308813b) (w 0xc92074c0e90611 0x1b045d043098c0e 0x1a6c3508b8e864b 0x1ddc4e08d628bdb))) (q (q (w 0x162c07c85ed070a 0x17d672088008bdb 0x743f7854d04a1 0x1aac1bd8a090ffe) (w 0x114c24e84a1100e 0x1b6a1bdc00b08a2 0x1fbc3a68d610712 0xdec52887ff003a)) (q (w 0xdee005849d0942 0x24821c4cc9d18b9 0x36c2b682110bea 0x1134250851704a2) (w 0x1fbc2288453093a 0x201c2a6800b003a 0x1fc22fac01d0fde 0x17d600585f50712))))) (q (q (q (q (w 0x145a1c4c00b0711 0xdec2d7811d0a9a 0x1e241c488011c82 0x5142288453089a) (w 0x743f785f51016 0x127425085d90016 0x3ac67d437b8016 0xef417880a08713)) (q (w 0x130c18183bb05b2 0x21c0c081a51706 0x2c1eb84b90982 0x2ac409d8d78834b) (w 0x19b45c1803c8777 0x45c2388043006e 0x2c05040378016 0x10e0058be6807b))) (q (q (w 0x2ae2050c00b1589 0x2c56643bd8016 0x12760058af0889b 0x2a122fac00b179d) (w 0x2c1a445f78016 0x114600584508693 0x114a250c00b0941 0x2c5c144538016)) (q (w 0x184600588348c0f 0x14ba30ac00b18b9 0x2c4ab452f8016 0xc76005831c8c2f) (w 0x19aa30cc00b129d 0x2c5ea461b8016 0x187e0058a7a8c3b 0x160a2bcc00b0af1)))) (q (q (q (w 0x2c29045838016 0x57e005815e8a43 0xb222fc00b08bd 0x2c54b402d8016) (w 0x11b6005846c8c43 0x952312c00b1c65 0x2c0c642558016 0xa36005828c831b)) (q (w 0xb42313c00b1c69 0x2c0a642d18016 0x38600580e0829b 0xea2174c00b05d1) (w 0x2c17f43a98016 0x1016005840485ff 0x127a0d0c00b0341 0x2c255449f8016))) (q (q (w 0x2e00584de8957 0x101414681f70c0d 0x72c05e803c880b 0x4720e5c43d0632) (w 0x38dc4cf44df807e 0x11b412a462b9282 0xd043d2880e84ab 0xf6472943418ef2)) (q (w 0xca40a3853687b3 0x11b64cf86e10dca 0x18ac00e8b7110f5 0xf2236c46d12fe) (w 0x18b6546862b826e 0x1c22155c2930555 0x18be02e807b0e22 0xa32319cbf50881)))))))) (q (q (q (q (q (q (q (w 0x10c1e0428d879e 0x11b6236899a8c73 0x18ee1fd81db085d 0x148410484090899) (w 0x2fd4226463f8d52 0x13c0eb84208cbf 0x19ae1b48e228cc3 0x4d2336c0930d55)) (q (w 0xb8c68a447b88f6 0x9233ac3e10cdf 0xbb41914679853e 0xd1421d86e30456) (w 0x145a191c7b1080e 0xe54354836d0c4e 0x299c0898551071e 0x19ee37f8384868b))) (q (q (w 0x181c177818105d1 0x7fc220467f8692 0x89612982248d1f 0x892348c3710da9) (w 0x8246df42258cba 0x1a8631a8b4a8d2b 0x129c22d823b09b5 0x136e1ba897a8477)) (q (w 0x21d217ecb5105f9 0x4cc44746ad80d6 0x18c05081ae8d6f 0xa3c0ad8a8a80c7) (w 0x1ac31940a18a42 0x6be5fa843a82b7 0xd22319cb990cf5 0x181c6ee42ed85da)))) (q (q (q (w 0xd261e581f30c32 0x303c6ec80fb18ed 0x12be4f184ae8cf7 0x18ec1a0882704b1) (w 0x966257878d0662 0xb6a1a0c55102d9 0x273c06d82db8472 0xb6440983be895f)) (q (w 0x7cc30c82ff006e 0x2d0201bc67f05f2 0x3c08e463b94ee 0xf2c202411d802e) (w 0x1b3612e89b2880b 0x269a367c1871ac9 0x2ad446246dd84ba 0x25e237ac9a51266))) (q (q (w 0x2b9449841ef83de 0x1bfe27886b28dfb 0x154c23641ef83de 0x7be0f789708aa7) (w 0x11b2296c6630a59 0x81c23645478a8e 0x15262a4846c840f 0x11b229ec53d08d9)) (q (w 0x152c23645578aae 0x16a62d4846c8a97 0x11b2102c20508d9 0x168c23642018402) (w 0x137626e846c8b47 0x11b22d2c5a508d9 0x167c23645a78b4e 0x1386270846c8b3f))))) (q (q (q (q (w 0x11b22aac55508d9 0x14fc236453b8a76 0x14ce299846c8a7f 0x11b2106c20d08d9) (w 0x165423645938b26 0x165e2cb846c8b2b 0x11b20fdc1fb08d9 0x83c23641f583ea)) (q (w 0x82e105846c841f 0x11b22e7c5cf08d9 0x172423645c58b8a 0x172e2e5846c8b93) (w 0x133a236c5cd08d9 0x16e42d944cf8b72 0x8662dc82188b67 0x84a10bc5b9042d))) (q (q (w 0x27ec71542138b72 0x17362a78e388b73 0x32f223dc54308f5 0x1b0418247058d82) (w 0x126e327849a860b 0x1ad2383c5570d69 0xca40a3453d8a7a 0x172405f85c48e13)) (q (w 0x13a40498afc8e2b 0x1c7e2a486b48e3b 0x1cae270820f08d9 0x1cb6433801d119d) (w 0x22cc398c01d10d5 0x74404826107d2 0x1cb408a81030216 0x15a435547358216)))) (q (q (q (w 0xfa445989028ad3 0x40c08a87ff04c2 0x456085872d0e6a 0x123a39ac0830085) (w 0xf84459473789c2 0xe8409985448e73 0x1d1670389848e77 0x1bda3a6c1ef0f05)) (q (w 0x7bc3d446f783de 0x1c5e0f787168e9f 0x1c62048c1ef0121 0x7bc37d471983de) (w 0x1d960f78b1e8df7 0xa9a304c1ef0c11 0x7bc3d542a783de 0x1e1e0f78a448f07))) (q (q (w 0x13ba3cdc1ef1995 0x7bc60e44ef83de 0x1e8e0f78d3c8f43 0x37423d3c1ef16d9) (w 0x7bc34947a983de 0x1d1e0f787468d27 0x20a23d5c1ef101d 0x7bc2eb47af83de)) (q (w 0x1ec60f78c848baf 0x322055c1ef0155 0x7bc4e240c983de 0x19160f786448f67) (w 0x1aba0dec1ef0379 0x7bc1d346af83de 0x11260f78448874f 0x90212cc1ef04b1)))))) (q (q (q (q (q (w 0x4cc66741ef83de 0x8e4547850a8483 0x142e2fe85ff08aa 0x294a2ffc6f10ded) (w 0x1c1c4c247b58aa6 0x116c3ce874e8f73 0x1f461b486aa8f97 0x26da1d1ce050745)) (q (w 0x15d23eec4f30b26 0x18a3f0c5550276 0x5ec1d74063830e 0x1ec405283fb0c12) (w 0x35341198027058a 0x27445d482e705d6 0x1dd43bd87010ed6 0x2c2c55a835f0ede))) (q (q (w 0x1b044f84027849a 0x1fb624e86e4814b 0x22e2058c0b11311 0x295c31b8877076e) (w 0x285c45c47f1930a 0x1fc43dc88770cf2 0x330c35986b5112e 0x1e5448687b9930a)) (q (w 0x249c36086cb104e 0x24f23f8c9890162 0x26243f887f798f2 0x1fd453387ee8fe3) (w 0x1b8420e81468fff 0x1ffe27187fe901f 0x1ffa408c6b31309 0x30323ffc98707d6)))) (q (q (q (w 0x205630b840f0bee 0xb8433c835905f5 0x2054194893d138e 0xe44c486e50dc2) (w 0x2c413888b3072a 0xa7201cc4e307d6 0x262437086ab0136 0xe43f7836f155e)) (q (w 0x1b6c2b2866509c6 0x21dc33486bb07d6 0x1fc44c387ff1022 0x209c3ca87b88073) (w 0x249c4c386c10d96 0x243401c8daf0162 0x304c303843a8073 0x24f41ee890d081a))) (q (q (w 0x5f201cc9890072 0x190c6d789870c16 0xfec67740398072 0x5f62fa86e48137) (w 0x1eca01cc0391309 0x1d320b9c17302ee 0x33a421842e1862a 0x261452b86b485f7)) (q (w 0x1b140bc83ae86b3 0x1b8c3b2871707ee 0x116c33883670f32 0xb2416582c50dd6) (w 0xb9c11985f31b4a 0x1dec3b38a770f5a 0x1e343c8805b00b2 0x7ac5ca8e3f0f16))))) (q (q (q (q (w 0x5e6124833d0ca6 0x5e43dcc5530d69 0x2c44938847129a 0x22e44c0803911a6) (w 0x21dc4c489850cf2 0xe64c487f706b2 0x2c631b85530d71 0x18a20bcc5a50dad)) (q (w 0x182c01c435986d2 0x8ec3464039930a 0x8ee3d689d10be6 0x18a61b983750f11) (w 0x3f608480fd0f11 0xe1a3f7ce151cb1 0x197a018c031005e 0x138466a46298c52))) (q (q (w 0x1fc64c686b28cbf 0x28ec4d947f7853e 0x1fde3fb89b08fff 0x27443598b1d09e1) (w 0x2dc44428b350eea 0x298c4d38643049a 0x1aaa408c9b30db2 0x138c2788099173e)) (q (w 0x159440888ff0d66 0x1b6c5318d131b8e 0x1fc457089891366 0x317c48d48119366) (w 0x2f6c6b580db11fe 0x139c4a987e313da 0x18c42788995134e 0x34d44c486b31882)))) (q (q (q (w 0x190c2b6881111c2 0x26cc3f886d90db6 0x13c419389a69023 0x23841af86b30c62) (w 0xf841f2893511fe 0xc9e4d98811079e 0x193c24d84810d91 0x12062be80f3049a)) (q (w 0xc0c04389fd0f11 0x6943c446c98172 0x10fa0d2c0b90306 0xbb61e582ed05fe) (w 0x6960c381a51b8d 0x169a176cdf905d9 0x12044d3443f9a62 0x371c3678597093e))) (q (q (w 0x23fc07e8885087e 0xbbc46381ab0366 0x10c36483c3069a 0x2e41e582ed0e42) (w 0x2e744c489c31366 0x2212021c1a5029a 0x2e40d980fd042a 0x2e744c489c31366)) (q (w 0x10c2608dc70b2e 0x57c39a81aa81fb 0x13046e3856501fa 0xf2c0d2814d0086) (w 0xdc24089888087 0x23fc4d388c71366 0x9c413a82690cd2 0x100c1a487891b8e))))))) (q (q (q (q (w 0x68c4428183030e 0x53410382ff0c32 0x2e41e58dd303fe 0xf201bc0430cfe) (w 0xc0c16c84bb0186 0x1e2401f84c30066 0x2240d881830302 0x184431c40338172)) (q (w 0x61c1748083010e 0xdc0d080331b8e 0xce1e580430cfe 0x93a01bc4570f65) (w 0x10e07b84591c36 0x6cc3c482771735 0x2232044ca73182a 0x53647180fd86ae))) (q (q (w 0x57e038854f02d9 0x14820c1c26f0d41 0x331c48e41878696 0x6841e480a88343) (w 0x21b471d88628153 0x15545f941a190ee 0x152c4fd8a028347 0x6ae0e6803c834b)) (q (w 0x1bda0d8c7090dc9 0x173a0d9c33b065e 0x1384236421589c2 0xca4078424f8416) (w 0x1b8437285f5093a 0xfc2078c7150b92 0x1fbc0de426f85c6 0x13d422841bd93c6)))) (q (q (q (w 0x82c556803c85d3 0x56e050815a85db 0x13ec4d842ef856a 0xf407482ff8af2) (w 0x1a9c2c681370276 0x2ccc181c52f17ea 0xcbc2068680865f 0xc0c04b829300de)) (q (w 0x31b4298432f8d4e 0xcbc09d8165007e 0x82618182090d52 0x8242f0840d05fd) (w 0xacc15b852e8413 0xbbc016820900d6 0x1872016c293005a 0x18a20adc15b055e))) (q (w 0x2a64470420986a6 0x10430088ff134e 0xd74353802d0412 0x1874158834d06d2) (w 0x56c09b816501b6 0x102c372861f03ee 0x1f78c3e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034195288656483206037529),(4,974901),(5,9334921798840795529369),(8,14631403653),(9,1531292598890307604),(10,16711983206),(12,14631403667),(13,14631403683),(14,5704785945),(18,140192094945305),(19,17946626629894065510107665866214940700),(20,6085386449600359341903236829511696),(22,869295344739098726),(24,169329421623301),(25,1144020420774961309),(27,17614319690375003425671461013129576452),(28,14228562004),(30,11678236816),(33,881516070392514679995069865989),(36,85837312243812533516058644),(38,59243748495756043683463301),(39,95668116070537),(40,1117020815994716263),(41,14362927207),(42,5172539390822867684757583414083687),(46,1188963496839159812),(47,15385147566807594008612),(49,66499000599488435621961876),(52,1031438677166071941),(55,8781668110260619231334),(58,90673421170501635002310673),(60,11068393247788337758237),(62,14056981990751726837801),(63,56825417187140972093513861),(68,9371977419874610094237),(70,119997251088368066158075910),(71,9298154421375527026716),(72,1823983139865886726),(73,15369789542),(76,125359560605799),(77,1441205211435065375),(78,529893651848868175432467521639),(79,846779546229547167),(80,58337423097463289532391577),(82,4612172457768638652436),(84,851279839670779932),(85,29015916919841163728584713),(86,2068993960362527685788170719436804),(87,49183383155933096137111791266395594758),(88,16711491680),(92,102815948365981),(93,1044950023857815697),(99,104465887043750),(100,387334858533429264),(101,124824616366432827151122451),(103,104465886912675),(106,1148512467341869081),(107,117661972979867),(108,7859114700806403817619),(111,131406874599526),(112,1031440325292630162),(116,9408857408767146664038),(119,1878069770868596777),(120,1148538865755619424),(122,6752287546632903573640),(126,106115087376412),(128,1117009816449130645),(138,7084364962158684577836),(142,810737553594581141),(143,12544348967910376710169),(144,76171514163677233965932569),(145,1333121018059104294),(148,1463730908905127982),(149,970648358311206202707257008147),(150,139102919237789),(152,4612140932571649671200),(154,972895730300821651),(156,972895730300870809),(158,130307430506668),(159,139652205051969),(160,9408663734191960432790),(161,4612122918173140164633),(163,16040444007),(164,17114800357),(165,1441205211434975261),(166,106115086319644),(167,2089209),(168,1387164214527172653),(173,7121267464103435378825),(174,139104060350560),(175,959359640101134484),(180,7969952807180618244249),(185,2150123604822501335320604474130436),(188,139104060285024),(190,17114259600),(191,846776247359135892),(193,125909249368197),(195,869292046204280985),(196,9150427322761369313412),(198,8560149530649933652113),(200,995397782834741403),(201,465521675725584822268471689356),(204,102266795630643),(208,6678405948009598910488),(209,761196308224704608),(210,1139527813981954144),(211,824258249222332564),(213,105015038714000),(215,869298094457880720),(216,17114718311),(217,14610114067294798987270),(219,77076917049169904818954392),(222,1032535084664186336395477229574),(223,1148536115030319257),(225,119989614136321549866778630),(227,130869688240410236721250326),(228,37782916796572980434305056),(229,7121298999747059966103),(231,1121493075581239449),(232,12483272827),(236,85837127659277656353087508),(244,118210252169363),(247,119697676230352541602906178),(250,88521357631584),(251,58337423110978486796583065),(252,74959784150756118626443400),(253,106113677910112),(256,88521223381088),(258,88521223315552),(259,106113677893728),(261,88520954880096),(262,106113677860960),(263,106113677795424),(264,563000534916046868),(265,5940563246247708852321),(266,990910676015915104),(267,7084274890716363227233),(268,7084274890716094791777),(269,262472608100405034159400132612),(271,1121522216062328941),(272,8560181067393338253414),(274,68726255165485),(275,124825391170226766032961571),(280,74960411421128766241579052),(281,107605466447052119063502884),(282,16711983317),(285,8620291507129364670777258296868868),(287,1603340847750127651),(288,824258248752439443),(291,1333090231464960005),(295,118757524643936),(296,990911779286196428),(298,65289853427952121523052701),(299,1338767792904755849467804898082820),(300,309504959495711181206230114310),(302,68726255165481),(303,37783433332437439970910249),(309,824258248953725061),(311,7084401006900703100973),(316,1026919682631073957),(319,9335016377732713341080),(323,121510330343571),(324,1324114368627269666),(326,1139516821147615385),(328,1711436584387452957),(329,100616656707686),(331,100616522457190),(332,100617059360870),(333,208915598368813),(334,131407277744230),(338,15975497387372452298788),(339,118790096313830843708096548),(341,824251651548455014),(348,463926290916220973),(355,3578907060873059311624),(358,1116981778567078037),(359,74959378268336154930716808),(360,95668317429913),(361,8449590678241492107427),(365,1121522215592034341),(368,4095460943027895402502),(372,117112149655684),(374,95668317397088),(376,34564086254850300066267488124841107589),(377,136353602519124),(378,71636086715060426458071173),(380,66498779238551853317988485),(381,1661864000788758560),(382,71333486338787194642399372),(384,1135012122008674428),(386,4612172441275964211226),(387,77075773301490041740353689),(388,6752323574879495544935),(395,102266461061291),(397,1441240395807178800),(398,869298094457856160),(399,7010609527556194762855),(400,4058747622506614882349),(401,1148524020469555381),(402,4612122915425703387156),(403,1144051207502790681),(405,1121526064957063381),(406,6752323570481449033864),(408,1441187618846269481),(411,10920675176161690656776),(416,9187437903399185711240),(418,1121513417821560985),(426,105564995944616),(428,1148518522441425049),(429,1657393387718156329),(445,729663412841750553),(449,119860458881048),(452,10330613559580208341014),(462,57732960187655974944956552),(465,846806301795236029971512860742),(467,435577547887050109217807182445045920972806),(468,315820090035538133399380426651949542580260),(473,11585104749883287748634),(475,1441205211434917913),(477,7969961814379738693785),(478,131403519107230),(482,968380035307593881),(492,1139527816263868512),(511,563000536325267497),(514,106115422855321),(528,968374535937269896),(529,1585320401322639377),(530,13134644785965663854597),(531,1144019321196298385),(533,1441205211434917917),(539,61146678568815932634318381345419665412),(547,614083548785542711164722544740),(548,63140865363456567636623088149843804166),(550,7010587004609315938448),(551,109412279795844),(552,116009349562500),(553,124805442584708),(557,1459212463857246212),(558,1459221259950268420),(559,66497819985342022083092628),(560,1117018613012013202),(565,125908712857797),(566,118761215754336),(567,1044961021390069893),(569,1026937276964839556),(571,1044959371652808806),(572,1648378493627318318),(573,118207768846438),(574,128107467563177),(578,128107534762134),(589,1927609366770057252),(590,140200551866512),(592,120407396073604),(593,815242252061605928),(594,1878170376182603821),(597,968380035039043737),(598,32946327948270095409659908),(599,93096475620316570425139221),(603,70126110225840184721735812),(611,262472608100405034160608231430),(612,15385147554159988547604),(613,139104865452128),(614,18444864046566870888793636277804122116),(615,114912656490593),(616,756693807639068712),(617,3984960646212179370025),(621,100616455266451),(622,14027432032),(623,6641571046246063448210),(624,14026940512),(625,139100369035427),(626,1071984269830963302),(628,15638241382),(631,32039744327097051387052036),(632,16712015974),(635,15637749862),(638,136904835899494),(640,15235047526),(643,140203772993638),(645,584377824689863788102519529492),(647,131407277252710),(648,17047691288),(649,125908511146086),(655,125908376911974),(656,106114550341785),(658,12618104419007823659030),(659,846786653761938947593807863830),(660,16711868518),(662,139103590522982),(663,7121267469050499432550),(665,119311441764448),(666,16711491686),(667,16711852134),(668,8707894651364685750405),(669,14564384864),(670,16711868512),(671,119311441272928),(674,9150440845104250912870),(675,14564368480),(676,136903762026592),(677,119311307055200),(681,16711884896),(682,14563876960),(683,136903761535072),(687,16711630906),(689,855784545454309478),(691,17114341479),(692,124259512238235),(698,118761685434470),(699,104465886896230),(705,7121267459704650645606),(708,4612235516959917588512),(710,855784545856962662),(712,963853891127795736),(713,121510733455456),(714,139103053766752),(715,121510732996704),(719,121510330736736),(720,136353804116071),(721,121510330343520),(722,139103053652064),(724,139103053258848),(728,9408663734190483832934),(729,8154442781860312612961),(732,1139532208202743836),(734,2150175607069896720337866078683142),(735,1441205211434917905),(736,29319919496391667547873300),(738,120960776274016),(739,4612235516962333802532),(740,120960775880800),(741,120960239009888),(742,120960574496901),(743,990910679237263456),(744,74961370777921388704637030),(747,30529029805961730265759748),(748,16644784332),(749,2150187987981889525463080228667396),(750,100616253915238),(752,855784546461098086),(753,16711876710),(755,16711360614),(758,4612172453919945162781),(762,140200551833744),(763,12819243169),(764,881483433638613631562624548900),(767,163421989087109479419942584324),(771,106114751766686),(772,3345258796717459895782673628447339088464445444),(773,2040037),(778,97867407704196),(779,1148524019999678624),(781,17114341520),(783,106114751733918),(784,8449581672142420123801),(785,139104865493020),(786,567043036882735793081651765394),(787,108312969625746),(789,824254399589310608),(790,55314776475501594624000133),(791,22970623698441270076710916),(793,37782916814591226429079572),(797,1878068671827189796),(799,7785395294450169946265),(800,15495746963707577983021),(802,1783485382601162818),(808,107606942186586264648130580),(815,7969885232292466262085),(816,7932924206095032066081),(821,1031424932129742981),(822,125908175700070),(823,139103523274797),(826,1139536063003795501),(828,140199074471961),(829,983017481616946023962196983814),(830,90673421260580225223573545),(833,119860459012136),(835,1711436584387780667),(837,911156513453286639428283121680),(839,869299193499590809),(840,140200283398310),(841,59485042142226101870602203358249926660),(842,7969862727489610219665),(849,20771662138204466030724841440358580244),(854,9408663734191557648521),(855,3763342978062366261264),(859,1148520721598849171),(861,119860996178004),(870,1144052850595635241),(874,1148520721599053990),(878,1144039658066714665),(879,1139536613564973213),(883,140203706032315),(885,25390246427773483714920452),(886,559605119375428575655932231843),(887,14499438098204019703812),(888,14647012050793696116740),(889,263423613822098648064228874757448870350895880211578884),(890,93096586296262576963551285),(891,1783450743219552262),(892,7010586999660775391376),(893,1841997538375368710),(894,139102516387898),(895,2039910),(896,3481897),(897,11400650838089163898900),(898,4612140914428902522921),(899,16711360608),(900,16040583271),(901,3252489),(902,3318025),(904,3219725),(906,120960775757920),(907,1751925545827958790),(908,1765436344710070278),(909,129660319644891343849947155),(910,129757741752422),(911,16711852128),(913,15532708014095745040434),(914,1044949476048150661),(915,3136320309993406652420),(916,118761685459091),(917,118760208998496),(918,864785696656367660),(919,3449113),(920,100065759371329),(921,208915598884965),(923,7969885260330617077856),(924,1139516820879220900),(925,74960411403111617073807462),(926,3416349),(928,3514653),(929,3547421),(930,1117009266021408789),(931,237698391407338813264566026246),(932,2398315445104255696916),(933,121510330073116),(934,2324550987356571828230),(935,1783483732595408962),(937,9297888682611179692156),(941,3449129),(942,842273747243344016),(943,102816619552937),(944,3186987),(945,3219755),(946,1751958535203815490),(947,3416365),(949,3481901),(950,3547437),(952,2398315446753187594260),(953,2080921),(956,3547445),(957,3383611),(959,1116992224263086229),(960,3547451),(961,262472305979671137239836409884),(963,262470491963644309505084358662),(964,139648849559684),(970,3547457),(971,3187055),(973,215421515808933400127878594564),(974,3252549),(975,968378385771700377),(976,188180789725234124029280960516),(977,51176616607988650182734148460234194948),(978,119997251088368065889673222),(979,15053020599040051159106),(980,980545228758551464768329465862),(981,14610114065644726231046),(982,3481969),(983,15089873537195483340806),(984,2804112281281264459785),(985,262470491963644302907209203716),(986,16711983200),(988,2039904),(989,3449173),(991,4612172455021604216857),(993,3383639),(997,32039855012065095621033988),(999,1026909785281298532),(1000,124258908299445),(1002,3514721),(1003,729668911339962396),(1004,15237560108916392214578),(1006,1031444725688344672),(1007,3449189),(1008,968374535467090016),(1011,3383655),(1014,17114292368),(1016,17047691304),(1018,846776247359053957),(1019,2080937),(1023,1144031415488454780),(1024,100066430959748),(1026,37783433399989785114329138),(1027,136350314676356),(1028,729666712316706840),(1029,1134996176338190460),(1030,4612172439626294001684),(1031,140200551833703),(1033,990909029164671124),(1034,42373057343647619604741866519881072780),(1035,1148521271623344298),(1036,1026913082406707240),(1047,14647012061241271173124),(1054,176479871082532),(1058,12544222867120810532893),(1064,12581210943505996488742),(1082,9408663734191557648528),(1095,140200283398294),(1097,415961757322706005379592093700),(1098,119860458913820),(1113,103366375415972),(1138,1031427131153162388),(1141,1603338098971090985),(1145,1441187617906696224),(1167,1603350193733672996),(1169,4612235510914549817373),(1175,208915598630941),(1176,1523770),(1180,1657384041869320233),(1186,1387137825308483604),(1193,13134568225872583958569),(1201,1860053724232704050),(1203,1531277205727518740),(1205,1441205211435089945),(1211,138553096503420),(1221,463042169349179571497212215443),(1228,9335047913376606036052),(1242,175926223028269),(1244,12986944727088997072925),(1246,3416373),(1247,208915598770235),(1248,3449141),(1252,3416405),(1254,1535763211222384672),(1255,169328750534692),(1256,3481957),(1258,139104865657020),(1259,25942680000359466078481550488527759928556655788036),(1261,2398292924906760044552),(1263,1026915284316102803),(1264,16711852185),(1265,3416445),(1269,169328750534676),(1270,3514709),(1274,1387137825644060713),(1277,139103053717600),(1278,855787295844049043),(1279,1387141124380270633),(1280,1711436586065502237),(1282,2793781),(1284,17114341559),(1285,4612122915425703338013),(1288,118761685950662),(1290,175928370536465),(1291,1441187617638162457),(1294,195720251220004),(1296,12986944728738130567197),(1297,6973684494961540956184),(1300,196267188027424),(1301,12581116354168382291997),(1303,136904768659609),(1305,4612172457769041264672),(1308,2089023),(1311,125908175700131),(1318,16644579511),(1319,14563876950),(1320,139102986444981),(1321,16711983320),(1323,14563876948),(1324,16712007833),(1325,16711876777),(1326,1139536614571606189),(1327,959350843336974472),(1328,2629941),(1331,103366240968851),(1332,16711491737),(1334,16711983257),(1335,1531271707766587412),(1336,17114341563),(1337,125906699329699),(1339,3416421),(1340,9335169494620203024412),(1342,37783433354926297895436300),(1343,4501446951832549498916),(1344,100616656674966),(1345,824256599149428880),(1347,208915598639149),(1349,869295345141883030),(1354,6752301060730723270792),(1356,3800484171886946000916),(1357,1044961022799683748),(1362,4612235508165301149716),(1363,208915598639163),(1364,1711436583582261277),(1365,65289041676625739242455173),(1366,88521357598816),(1368,7969961814379738636420),(1369,16980222149),(1370,1387164214527172649),(1375,2031809),(1376,140200283398255),(1377,7969961814379671527572),(1380,1535756613347213332),(1381,13134644787066249257001),(1383,15385147560757058314260),(1384,886396201104507665721719832580),(1390,6085460710890110692861538700902412),(1391,1711436584656273453),(1392,139654957015228),(1393,139102986395805),(1396,208915598516253),(1399,1535759912083423252),(1401,1387141124380196884),(1402,2039977),(1409,208915598639155),(1410,9150409318807816732700),(1411,1117018063993380901),(1412,196266382737444),(1413,554002134572900388),(1415,12618104422856248696854),(1417,1441187619047579689),(1419,1657384043010195473),(1420,1657384043010334737),(1422,1603340847884836900),(1425,117112082473093),(1426,990912329042010308),(1430,1139531116543770772),(1432,106115422920868),(1433,869299193029795985),(1434,1387155418031357977),(1436,37783433354953237272592409),(1439,968374537145335961),(1445,1044961022799282309),(1446,3514649),(1447,119859250946199),(1449,1031441426414936227),(1450,104465886945443),(1452,968378385771675801),(1453,1387164214124453908),(1454,16711868569),(1455,15385039467768126275589),(1456,1603338098971156525),(1458,1117009816449163413),(1459,7969961829224420925593),(1464,2039961),(1468,959370086871089305),(1471,1031430429688086701),(1472,4612235516962333802564),(1476,563009333223882800),(1478,4612068869479650795540),(1482,1441205211434975257),(1483,1144053408338255930),(1484,4612172462718655553572),(1486,139652809531549),(1488,4612235510914080219156),(1489,93096659790488945385873428),(1491,1031423831544315944),(1492,10920927384338698674184),(1495,1711436584387567645),(1499,70126110225840184721973384),(1500,1711436585126076501),(1501,139103590375597),(1502,208915598581837),(1503,208915598680141),(1504,11807064755925338685472),(1505,17114292407),(1508,62870636635070971071570060),(1510,1117018613817319570),(1513,4612172462718655569965),(1515,7822230225905956069522),(1518,12544673261168878067794),(1526,1139547061073166509),(1527,1531274456545533971),(1531,972895730301067417),(1532,12751929368),(1533,4612235508165166907412),(1534,1116996065170882584),(1535,7010586994713040208025),(1536,106115154411564),(1539,8449410519962276364451),(1540,139103590588621),(1541,11363649259700249575429),(1544,13208400242012121243686),(1548,103366241132707),(1549,1441187619047546912),(1552,175926223028265),(1554,1445684620799877161),(1556,9297983254902872915992),(1559,1139531116745236628),(1560,911234489611508778457467584558),(1563,202324166148144),(1565,99516809420947),(1567,12544222866021097381913),(1568,2040023),(1570,1139541012483850413),(1578,1441187618846138393),(1580,12986944727638082101280),(1581,1144013822027309205),(1583,103366375415956),(1584,153933775577095),(1585,139104060399829),(1594,1441292072853545001),(1597,1148524020133937302),(1598,10920927381589449711621),(1601,1148524020469522592),(1605,1139532212296941592),(1606,1585320400853245984),(1610,1441187617638129681),(1614,12148170884),(1617,1603340297994346537),(1618,1715922041267961924),(1619,124259512262803),(1621,100617461989524),(1622,125905893924997),(1627,169882935853115),(1629,4612235516959112183844),(1631,563017030543646756),(1632,4612235514213554298921),(1634,25502392427),(1638,1139511323186798761),(1639,100617462005910),(1645,11544125607),(1646,6936791004621004177448),(1650,176480005865580),(1653,972861642083934217),(1654,139102919295133),(1657,626466878999102131233380147348),(1658,990910679572963476),(1659,16711983273),(1660,846776247090577452),(1662,176478999117872),(1667,13134568225872584024105),(1668,869298093518225553),(1671,11806353092076257017881),(1672,3579060210200035606557),(1673,16980222140),(1674,139103523274924),(1676,1657385142790258733),(1677,29319587364910404303454237),(1679,11068816619138860818468),(1680,990910679707459780),(1681,66498963701488990584733843),(1684,16711852201),(1685,10920927384338698674214),(1686,7969885260331690893448),(1687,1711436585126092892),(1688,563003285439946777),(1690,2040021),(1692,13135468948546837192740),(1693,4612140911130032021512),(1699,208915598762029),(1700,102816350904452),(1702,13134568224770857803817),(1704,13135468944696331903012),(1708,972864940955304072),(1709,7969817686545936883848),(1711,959367336212717704),(1716,120960977117331),(1718,1139547061073256666),(1719,1441256888481456169),(1720,954846687443263509),(1721,1116992224464355368),(1722,563017031013466160),(1724,972865490711134341),(1727,37782732347150491481047060),(1728,954868685662224433),(1730,139102516519069),(1731,208915598630997),(1735,9150431836807632273561),(1737,9335169491871423954988),(1738,64684283659445092863901845),(1739,1044930232648343685),(1740,1148518522240229545),(1742,1116992225001382034),(1751,139104060088493),(1752,37783433354947741056475161),(1753,139103053717686),(1756,13135149190224514818089),(1758,732940294132111786719471337476),(1761,136351724232836),(1765,1031443076219551892),(1766,1139536064278995076),(1771,130307430383661),(1773,139102986395821),(1775,103366643851412),(1776,37783433323401100503883788),(1778,2398315446753187569689),(1779,2494998853856923758228501835128836),(1780,139104060137645),(1781,139104060186811),(1783,7969952794534355280005),(1785,139103053717532),(1787,623983442027241532192927752316),(1791,1031445275444158612),(1792,138555109965933),(1793,1121522216062328980),(1797,1441292072853569568),(1802,169330495365139),(1804,990910679573217413),(1807,139654956810397),(1810,7859128216003466666008),(1811,8449563617055335612444),(1812,1139527264494059564),(1823,3726535061606871859208),(1824,124258908332215),(1825,1391679362986172466),(1827,119997251088368065889640454),(1828,139104865722525),(1831,1391648022005620768),(1833,139102516641888),(1834,9150409312211687325828),(1835,1387155418031357981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c44c88325135d 0x4044c2420994ae 0x2841cb8440855f 0x2860ad81f7056a) (w 0x148434a862b02cd 0x59e6ad861e82b7 0x28443a840d1665 0x59c22040a19362)) (q (w 0x28653480a082cf 0x7de038855502d5 0x1132158cc7b1361 0x4cc15842b39b86) (w 0x1b544d842b186ea 0x8a61b880a10452 0x59e106855502cd 0x14840b242b780e2))) (q (q (w 0x27445b042ef9516 0xadc17fc8450f7a 0x12ac4c8802d130a 0x268c14f8d7311f6) (w 0x237420088a108c2 0xac4114880704d2 0x1d7c0ad42b78142 0x201c15b803f0a9e)) (q (w 0x8a615880a10452 0x18fc2048b230565 0x153c0af815b0d2a 0x96c54c88dc82b7) (w 0x13fc0ad80db055e 0xd7c23089a3005a 0x2841588d7311f6 0x10340b3415b853e)))) (q (q (q (w 0x1ddc4f689b1108a 0x56c4c280f915e6 0x8e445082291262 0x23ec255899100e2) (w 0xa7c05082b11ae6 0x59e20689b082b7 0xbbc09b861f0d1e 0xb32114c15b00e2)) (q (w 0x59c0ad822916aa 0x15640298bb682b7 0x12ac31b8d2914da 0xb6050802d00e2) (w 0x56a050c57d1afd 0x152c0b6402d805a 0x28244c4415b841a 0x8a61af8a9882cf))) (q (q (w 0x9aa12dc3471529 0xc5c603426b821e 0x32b406080688563 0xade1ce86e48567) (w 0xbbe08780810099 0x2e02181ca691321 0xc5e2e9864f0d82 0xc963f38ac11821)) (q (w 0x21625f808505f9 0xbf60068d5f08e5 0xe14328824313ad 0x1de43a189c914ee) (w 0x1aa42a1852a865f 0xcee181813b16b2 0x2aac10583971505 0x14fc19d813b1af2))))) (q (q (q (q (w 0x82c0b543478606 0x2a0c0fb434980d6 0x14fc1a38ab10692 0x5aa1a3c3030276) (w 0x1c6181813b00e2 0x4ec1cb8aab1561 0xcba1a5c33b0606 0x1fac3f4835f0452)) (q (w 0x223c2bf86131262 0x22844d185d30012 0x23ec4ae88571362 0x11d431b8cad05e6) (w 0xfc15f8bf7090a 0x75c1a3801f021e 0x36c140833b0bee 0x7f40518ac302c2))) (q (q (w 0xa4c038813b1506 0x1c6181834b167e 0x4ec5408729089d 0x11420b0c0710606) (w 0x1c40b08b67026a 0x150c181813b1502 0x1a6c1d840718606 0x1a5c1d741358756)) (q (w 0x329434341618d3e 0x1f5462c87b285e7 0x209401780e50b6a 0x1a1c1798ba11246) (w 0xbe2bf84e703ce 0xbce0bb81710f0d 0x1ba2181ca6911f5 0x164c008432f8bea)))) (q (q (q (w 0x1384061433b8b3e 0x201c1a3c34f0102 0x4cc04a80f50d6a 0x18aa1a5c5550692) (w 0x17d435383a501d2 0xa4c038851d10ea 0x9a4383880681d3 0x4dc01e80f504b6)) (q (w 0x5f44d843538266 0xd2c1a9816b0aae 0x17d426d878882fb 0xa3c07a83530df2) (w 0x2ab401e825b04d2 0x1dca07ac17d0416 0x11d41d1417d86b2 0xd2e04987d0851f))) (q (q (w 0x21d21a9c6630031 0x5c1b9828b03f2 0xabc515884486af 0x79c177804d0606) (w 0x2f241a384d5090e 0x251c1a780811b2e 0xd1e0388065005a 0x1d0c024816f03a9)) (q (w 0x211407c81e70f82 0x356c18180f514ae 0x17d401e8369026e 0x26c4038834710ea) (w 0x9a412d802d128e 0x122c6cb41d580ca 0x21c316816d009a 0x96c0ea88a1059a)))))) (q (q (q (q (q (w 0x136403806504d2 0x26c41b986ad06ad 0xafc2468bc883ab 0x2bcc0cf823900e6) (w 0x15fc3e087790e86 0xc0c07a884503ce 0x228406d80ff055e 0xd3c167816502d6)) (q (w 0x1adc43a893100d6 0x1c402683750266 0x75401689471362 0xbf41568084809b) (w 0x1ac24784950c42 0x136c1498053069e 0x1e1a042c0710a3a 0x183c3618c8d0cee))) (q (q (w 0x1f643e985b70b6a 0x1edc3dd85c10fce 0x139c1af884501f2 0x20141b2825681eb) (w 0x82436080f7197e 0x174c07a8d93135e 0x257415f86351346 0x3140eb82e310ae)) (q (w 0x16841a780a30502 0x24c428e84db0526 0x26142bf807109ce 0x2284105806b14be) (w 0x214099814105a2 0xdd443a804d017e 0xb44a389b10d6e 0x3e457740859186)))) (q (q (q (w 0x8e41338303108a 0x1c452f8985010a 0x82c03586b71262 0x50416888a110ea) (w 0x13409989b106ea 0x11bc26740859186 0x18d415980690aaa 0x14c03289a3088e)) (q (w 0x75440382690556 0x2142034c0710a3a 0xcbc42282810ce2 0xda409b8303074a) (w 0x1c443a85f5007a 0x1edc19289308283 0x215c4ae884501ea 0x174c28e85a11362))) (q (q (w 0x115418b893081eb 0x1fd417789af07a2 0xa0407a88fb199a 0x26c40a080a303f2) (w 0x22840eb802d128e 0x134032825b05a2 0x201c13482ab0b42 0x1a4038851d03aa)) (q (w 0x20401e4069930a 0x4042338d59008a 0x96c17680690a9e 0x214403806504d2) (w 0x13646181d5009a 0x153c2338d2d1bdd 0x3d413588fa80d3 0x2f445082b50502))))) (q (q (q (q (w 0x19403881d703fa 0x206051802d128e 0x148c28185bb0d19 0x49c3e189ed0ffa) (w 0x5943ed87e30fbe 0x139c22a80410bd2 0x11405a82b6810b 0x20403289b102ca)) (q (w 0xc0c17f88a081eb 0x21407a810f059a 0x174c03489850102 0xcf415989a30ca6) (w 0x1684032800f11ba 0x1c428e82ab00a6 0xbaa007c02d128e 0x1db43fe86c5086e))) (q (q (w 0x1f7c33980f90fb2 0x174c27387db0fca 0xc8412982290ca6 0x24c44d1898516c2) (w 0xdc40c18b230606 0x1a9c1ae86a906d2 0x26c44ae800f10ea 0x23740168947067a)) (q (w 0x147415585a1003e 0x804450400f80e2 0x8a406d80f90346 0x2c8c1818931130a) (w 0x111c354836906e2 0x147402980650aaa 0x5b2040c00d00e2 0x82c39b80418082)))) (q (q (q (w 0x3c2aa808110ea 0x1c428e82ab00a6 0x13403288dd1362 0x357c403400f9186) (w 0x370c43a806b0516 0x1bb2042c9851362 0x8a418140f58a02 0x57c223816901b6)) (q (w 0x201c49880f514ae 0x136c348847d017a 0x261404282bb056a 0x366446e80710a3a) (w 0x26c46e1887500d6 0x115c2598502810b 0x3ec07c86c50c12 0x25741af82290fb2))) (q (q (w 0x27b43ed85d30146 0x1f943b682eb0fc6 0x2f6329825316c2 0x26c435b8e550da9) (w 0x30ec40341019b86 0xc5c6e689ae8283 0xe440ac848f08aa 0x50454083070182)) (q (w 0xcf42f280bd11f6 0x26c46e1887500d6 0x24c404284e709fe 0x237401689470202) (w 0x1c428e80530b42 0xa2c15883068183 0x268c0808dc31362 0x139c5c641698182))))))) (q (q (q (q (q (q (w 0x1b642ca8d6c8307 0x273442241d58db6 0x60c4d781d503ce 0xfdc45083f101f2) (w 0x4cc18183a1059e 0x268c0b488070282 0x1ac19e80710182 0x2144d88dc310ea)) (q (w 0xb44a381011262 0x3d4403408591ba 0x404042829309b6 0x26c40078dc31b32) (w 0x2112007c04d1186 0x3e40d18385140a 0xfc44ea898517ae 0x24c41af82391142))) (q (q (w 0x1a242938430810b 0x27043e187ad0f1e 0x17c2060c76f0eea 0x29dc0b0860908ae) (w 0x1f243e287810eda 0x2d3c07d828f0ab6 0x57c0d6898502de 0x172c060838501b6)) (q (w 0x257404281951c92 0x240518239067a 0x268c329893106be 0x2a0409383f711ba) (w 0xaf405a818d0176 0x13dc23b847500d6 0xc0c037867116aa 0x1c428e887508c2)))) (q (q (q (w 0xb44a389b10516 0x64c4504085845e 0xc1453e80db032e 0x26bc1f986c1101a) (w 0xaf40c680b5010a 0x25411c833d09ee 0xc0c1af887500d6 0x11844d186531262)) (q (w 0x2d541fb828b11ba 0x21601689471362 0xcf452b84e70179 0xc6c0b640b58012) (w 0x1f9406d8795016a 0xfdc0428b1d0452 0x8e419e807116aa 0x26c443a806b1262))) (q (q (w 0x194c01689470606 0x21646e84611346 0x8a407c80691309 0x1a60fe88a100a6) (w 0x1784060c4f70319 0x1c428e80690526 0x3d64d8887500d6 0x39c16282c90bfd)) (q (w 0x10c41c282e703be 0x1f243ca87790eda 0x295c05d8491051e 0x1c442b895d09ee) (w 0x21d403580a3067a 0x2401689471362 0xfdc149865306be 0x5b405a81a30bc2))))) (q (q (q (q (w 0x189c00f803f01ea 0xc0c4d18085100e 0x8e40388d7308c2 0x13446e8931001e) (w 0x251c4d8887500d6 0x1eca042c8c3005a 0x8cc4dc867300ee 0x29dc3ea8c1105d6)) (q (w 0x1e4c3f382270ece 0x82c218878b0f1a 0x9f43bf816503ae 0x215c4ae85e50ca6) (w 0x3446e8239067a 0x228426d8281018a 0x168400b8133059e 0x644679400d8a3a))) (q (q (w 0xabc4d784f501b2 0x278c4228291130a 0x79c218878d1392 0x2d64508017067a) (w 0x36c0c181d5135d 0xd242a58165130a 0xc0c1f880b50416 0x228400689a304da)) (q (w 0xe84167829307ee 0x21400b813309b6 0x1c443a809500d6 0x251c498800f1362) (w 0x13446e88c3005a 0xfc10581a2801b 0xfec0e340179b86 0x1e842de81df02f6)))) (q (q (q (w 0xb1416584d70436 0xb9c17588450d12 0x1f1c3b689c90f5a 0x11d429287c90f8a) (w 0x1bc27b86710442 0x215c4ae84e7017a 0x2419e80710a3a 0xb44a380a30ca6)) (q (w 0x1ac591898480d7 0x1aa435381270736 0xda41818dc3003e 0x1634034816480d7) (w 0xc0c038851d00d6 0x1ae6e1806506d2 0xe640b280690181 0x147400b806b072e))) (q (q (w 0xda4181823900e2 0x268c6e1803f00ca 0x1f6200bc37508c2 0x13bc4c28a211bce) (w 0x1a3426b8b230b7a 0xcf442b895d1632 0x1f6c3298009003e 0x19043fe87e30faa)) (q (w 0x2042e98b610fbe 0xb9c17582c50592 0x3a45b087e50eda 0x11844d18653002e) (w 0xda41ba8dc30606 0x24c4006835d0d52 0x251c19e89b100e2 0x13446e88c3005a)))))) (q (q (q (q (q (w 0x1c92006c00f0472 0x194c3ef87fd186e 0xc0c4d1805316c2 0x35cc2308293055a) (w 0xdc435b86d50202 0x147419e800f001a 0xb44a389b100e2 0x3602688dd1186)) (q (w 0x3e42280f91591 0x29344a380251361 0x176200bc00d1102 0x178a016c5950b4a) (w 0x1664592403f8aa6 0x156435a88dc809b 0x10aa032c8dd10ce 0x232a034c9c10f1e))) (q (q (w 0x34d446e406b9802 0x1ac0a2872d11a6 0x1554127406580ca 0xd8c01884ac80d7) (w 0xdfc6a88d3906c2 0x1be2998d208063 0x1e8a038c3110e99 0x33143a74081992a)) (q (w 0x216574892f0f4a 0x10ea05ac373147d 0x13c21040bb8396 0xc653b8030817b) (w 0x108a060c1130a35 0x151c3ee40c583da 0x2e0c3800a81b3 0x17ca074c9670f65)))) (q (q (q (w 0x5c48b40f584a6 0x5060b3890c8203 0x57e36d86df1331 0x21a20b0c33f162d) (w 0x7b438c41658342 0x3ac5ad416783be 0x5ee6f986da82d3 0x60e2e984570d25)) (q (w 0x28ca0c3c3e500c9 0x10641df418d83ce 0x124c05f80408323 0xe7a020c495096e) (w 0x1b8447f41938bea 0x6362c2818c832f 0x190c3298de900c9 0x23fc0d881968343))) (q (q (w 0xf2c03241978bc6 0x23c42a681968347 0x238a0d6c8e7003a 0x65a0d6c1ad1412) (w 0x23fc0d688690ab2 0x284423f85c4832f 0x17220d6c9fb1a42 0x16a444a41b193f6)) (q (w 0x169404741c792ee 0x2dc4437408f838e 0x72e0128864838f 0x18ba0eac35f1a21) (w 0xb941738021096a 0x2b746a3844883db 0x1dd44e0876b1042 0xc0118021070e))))) (q (q (q (q (w 0x1122001c047000a 0x273c360835f1c86 0x1e8456e40058012 0x1c643b180070932) (w 0x351c002874c800f 0x10b421a81df008e 0x1dd44e7874c800b 0x77c0238245085a)) (q (w 0x862df8335086a 0x164e088210009 0xc003882f06fe 0x1c6437b876b0ec6) (w 0x10b40a582450042 0xcd421a81df0b7e 0x1dac0f64003808e 0xd044384007848a))) (q (q (w 0x15f43d9894d12ba 0xd8458185710b02 0xdfc06d802306c6 0x208c3ba8d47128a) (w 0x52c122830d000e 0x75c5ca85bf085a 0x15c0238335086a 0xc00289ce800f)) (q (w 0x16fc1228335000e 0x1628084528007 0x273a003c01d10f9 0x98c0324021996e) (w 0x7b632b8cba8047 0x2a649880a91bbd 0x18520fcc597011d 0xeec23d80670bba)))) (q (q (q (w 0x264452784210276 0x86e0cb88fa8413 0x21f2110c54d1361 0x1614369864f14a6) (w 0xd0c52d8864844f 0x89c4138795086a 0x1812113c86f03ce 0x9cc472863117ba)) (q (w 0x28040cb89310d32 0x2c0c4e48d1b1552 0x1942c286d30c86 0x10d43c689e30522) (w 0x1534113422f83ce 0x21bc1a1822f10ee 0x192113ccf710ca 0x13a45a5422f94ba))) (q (q (w 0x9cc032424f84ee 0x16542d2838284af 0x1c5419481aa84b7 0x96c37286e10b92) (w 0x6ae44088850aa6 0x24e212dca091109 0x3ec5af42638ca6 0x9a619c8d1884cf)) (q (w 0x221429a880f17f1 0xfac032426b9102 0x2ad4475886904db 0x200c3fd877914ee) (w 0x21a40ea886284e7 0x7560d583eb07de 0x148c1f6812700a9 0x135c3e185bd10d2)))))))) (q (q (q (q (q (q (q (w 0x19dc33984d31632 0x9a432982630fb6 0x9cc0ea806511d6 0x21c409f8bc310da) (w 0x9ac43281ab1056 0x21e443b84e70b22 0x218c6b8822880ab 0xf9c436886900ca)) (q (w 0x21bc13f83e107ca 0x365404e405580aa 0x21a41b4838d071e 0x1b64436864309a6) (w 0x96c437813f1786 0x21942a0854d00aa 0x15644086b504d6 0x15443e860b1101))) (q (q (w 0x756329802680ab 0x15644080550dfd 0x96e5288d130b65 0xa7410986e1084d) (w 0x110c65381cd0132 0x9c417b88090876 0x15409686d90356 0x294204cc4e30d66)) (q (w 0x2cc40a412d9916 0x1b9427180990c2e 0x186c096825b1a2a 0xf8444283230356) (w 0x2642b384fc8133 0x21aa04cc6b3110a 0x278c04240b380aa 0x4b61698064810b)))) (q (q (q (w 0x5b20e6c03911e1 0x192066c16b019a 0x2c146416b880a 0x84e16c80648017) (w 0xcda12dc401063d 0xf74032426b80b6 0x9de1f4806484e7 0x19213ec3d700c9)) (q (w 0xd44032427f87c6 0x9d613a80648517 0x192138c27100c9 0xf44032426184c2) (w 0xa3e3328064851b 0x9e2149c2e307e9 0x19a4032427985c6 0xaae3338064853b))) (q (q (w 0xb72156c2e305bd 0xb8c13d42b185c6 0xace1a6806484f7 0x19215ac3ef00c9) (w 0xb8c0454087810e 0xade16b80648117 0x192041c08300c9 0x181c03242bb8eba)) (q (w 0xafe17a8064857b 0x192166cb7f00c9 0xc7403242cf8c2e 0xb5e1718cda85a7) (w 0x19216cc2e306a9 0xbc403242dd96a6 0x2e605c806485bf 0x192177cd8500c9))))) (q (q (q (q (w 0x262c03242f188be 0xbde6ce806485eb 0x19217ecbbb00c9 0xb8c06a42ff8c4a) (w 0x6de0db806481ab 0x192181cbed00c9 0x5fc03241a7834e 0xc1617189de82ff)) (q (w 0x19217cc2f900c9 0x306403243079bb6 0xc6e1718d80862f 0x19212ac25500c9) (w 0x348c032431d87b2 0xc8629c8064863f 0x192192cdaf00c9 0xcc032432f988a))) (q (q (w 0x196171813c8067 0x344c36c85b30292 0xc1461d413d8db6 0x18e031831e8293) (w 0x250a171c26d1ca5 0x9c41744007800e 0xcde1bd8808863f 0xcda098c3430261)) (q (w 0xe4a00cc0190022 0x420bfc17f063e 0x8d44d3431f8b32 0xd06139838c867f) (w 0x9b413b80011291 0x462f89028003 0x34d43dc81c7127a 0x71e67e84328003)))) (q (q (q (w 0x33e44328a6719b9 0x60e22c8182868f 0x179c18484a31955 0x21921a4ca691156) (w 0x741a4886b034e 0xbc43c41a78002 0x247c50e823f0a52 0x218c41087df0c9e)) (q (w 0x288c11c86870d82 0x317c655888304ee 0x20ac438886b00aa 0x69c5b8801d0f72) (w 0x18ec3c6402f8002 0x69e1a183b71672 0xbe69a802f0071 0x22fa1a4cd350071))) (q (q (w 0xd360178a6d14d2 0x89e441822710c5 0x9b413b834d000e 0x1ee41a4801d068e) (w 0xe21a3c02f0002 0x32ac0008d350e62 0x1e00389808003 0x34d400382570001)) (q (w 0x95e5368001805e 0x9843e783090bcd 0xa7c4898cab04e2 0x40178257068e) (w 0x9c464e838e8003 0x60008273072a 0xbe1b5828d0719 0x95e00e8b7110f9)))))) (q (q (q (q (q (w 0x4c45b88af510c9 0xd1e0f3857d003a 0xd1c12b8a6d044d 0xe400e8001022a) (w 0x89e36387b91a6a 0x139c01781d117f5 0x2d743eb889904c2 0x36c431810f01fe)) (q (w 0x1ee42be801d0002 0x4541138d350072 0xbe69a80390002 0x14d44328343038d) (w 0x28e43388329028e 0x79c32186e50dc2 0x4fc4318883064a 0xe400e8001022a))) (q (q (w 0x2dc401787b91a6a 0xbc0a7894a805f 0x13c404e891a805f 0x13c204ec1450d66) (w 0x404e86b30ace 0x2bd40178273062e 0x3fc3e7409d9882 0xd04166827110fa)) (q (w 0xbc13983170002 0xb3c3c440ff813a 0x9cc18b810f02c6 0x3fc35a800106de) (w 0x18c443e40ff805e 0x3fe04e86b301fe 0x1b045d08c4110f1 0x2cc449880991106)))) (q (q (q (w 0xe406d87b904e2 0x4017809d1a6a 0x13c40508882821f 0xe406d86b30132) (w 0x34d43dc800101fe 0x20241b783410472 0xbc1398317021e 0xb3c62d4099813a)) (q (w 0x2640178273062e 0x58c35a402f8002 0x60008099005e 0xbe27580e50a09) (w 0x261a00cc01b0031 0x2b3a04cc883003a 0xe9c4e7409d81d6 0x209c07387950ef2))) (q (q (w 0x3962be86870422 0x17c207fc2831155 0x196c22b85871a5e 0x23e2ca808e821f) (w 0x27ac12280331269 0x2e8c3c44115870e 0x45c08c810511fe 0x8c096410581b6)) (q (w 0x92432e805e822f 0x4b632785c680bf 0x51e3278249034d 0x1e34018c9bd0061) (w 0x93400e83b702c7 0x71e4de84a4834f 0x375a0e8c32905d9 0x53c45242279a26))))) (q (q (q (q (w 0x23e363808e829f 0x317c3e880d301c1 0x17ba069c0930e72 0xde34b86c5006e) (w 0x2ef4662867b0e9d 0x228212bce151b0e 0xdec712414f829e 0x41e08981070236)) (q (w 0x2363a3808d0ded 0x8f41988c550101 0xf02040c9cf0496 0x2ad4498411b8346) (w 0xa0e65f84f084e3 0x1acc19382490d82 0x269c00084290152 0x231c0a783df0112))) (q (q (w 0xc9a054c9b10fee 0x28427842cf8d8e 0x36c35982cf1366 0x92405481191312) (w 0x53c1ef8089134e 0x26c400087f7118e 0x1f7c56584f08113 0x1acc19382911042)) (q (w 0x26c400087f7118e 0x182c4d340898112 0xb52044c9b10112 0x1c5c06e857303b2) (w 0x1e6437587cb0ec2 0x116c18982230c7a 0x48c13482e700ea 0x194c63e82330be6)))) (q (q (q (w 0x1d9c39e801d0492 0x1e3c3ad878d14ee 0xce40a587910f5a 0x259442f833f0143) (w 0x51409f89b10002 0x2244a587f7118e 0x269c0a387fe8153 0x4fc054814f046a)) (q (w 0x1fdc46380891296 0x2260a289b10002 0x144404487b91361 0x81c0a740899362) (w 0xe3c18b81068153 0xce4122807881bb 0x7664f0888480f3 0x1b1c5b883271109))) (q (q (w 0x252c3b9813e8447 0x88e57089b10446 0x212167c1e70e91 0x182c4d84085937a) (w 0x162c07c863285ab 0x26cc16a86dc862f 0x88e04488ff0446 0xb56044825d11fd)) (q (w 0x3e407581d91311 0x7664d8808911fe 0x1e9434283150f55 0xc961a18c21086a) (w 0x8444a281a30abd 0x1eb40ec83251296 0x209c41187950ef2 0x23fc4b2885f0da6))))))) (q (q (q (q (q (q (w 0xc964d882230112 0x29c1fe80910f09 0x66c0ce830d0372 0x8f40b983b3075e) (w 0x1de43a18af30496 0x206c41381d90ef6 0x157c1af86c1154e 0x259442f894b0346)) (q (w 0x195c04488ff0446 0x2464d886470caa 0x1e3450b8a6d1109 0x217c1928091010a) (w 0x269c04488ff12ca 0x2622048c9b105aa 0x2442c2858b0e3e 0x1ad44d840919362))) (q (q (w 0x1dcc110813e8347 0x3c4ca413f8346 0x155c2a88b5d1312 0x9141af8327110a) (w 0xf3c0c386b50abe 0x2444d9813f1296 0x22447f89b10446 0x252c1f38e1e8123)) (q (w 0x1de416d89ce827f 0x2a9c108882701b6 0x34c44c4825d134e 0xcaa0d1c08911fe) (w 0xcc2af81a30ada 0x9744d386430cae 0x22447f8d311312 0x1de425781148067)))) (q (q (q (w 0x262401989bf104e 0x23fc12e89a71a62 0xce048814f0112 0xcc2af83cd04b5) (w 0x2440a7829f002a 0x221412e89a71236 0x2dc43dc808911fe 0x2440a7813f1366)) (q (w 0x1b3200ac9b11296 0xadc603403385de 0x278c12b4115852a 0xad42d7822e827f) (w 0x745ce89888347 0x33145df81ee83b3 0x1e344de89e31c8e 0x26fa0f7c343172a))) (q (q (w 0x152412a8935043e 0x208461083f71362 0x7bc0ec89c10f1e 0x744c481a31366) (w 0x217c4b2808911fe 0x26c42a48dfe843f 0x26cc0f781d9020a 0x23fc00e89890346)) (q (w 0x41642f89650112 0x53c082821f029d 0x41401989a6820b 0x262404488ff029e) (w 0x9c5cb4033803a 0x259436686530b5e 0xd0c00e8989029e 0x2443b988850066))))) (q (q (q (q (w 0x22447f80151236 0x68e0f5871e820b 0x76600e8e031311 0x76406d81a30e91) (w 0x744c485af1362 0x68e04488ff110a 0x7661af86c103d9 0xbac36984b30f05)) (q (w 0x1afc35e876b1042 0xdfc0f687751382 0xc3404641ed8cae 0x23cc64a867d03ba) (w 0x1e543bc876d136a 0x7b434d86cb104e 0x68c4d9865703de 0xcc1228105134e))) (q (q (w 0x1dcc442801d0686 0x217c048814f002a 0x246c04488ff12ca 0xce2d1814e802b) (w 0x564d880150fe1 0x53a044c0870089 0xbbc0a7408d8172 0x41613f814e8123)) (q (w 0x146c086c10d029d 0x110a0d1c56d0b0a 0x53a0eec2b3030e 0x3e45ad41ed8402) (w 0xf414a81928403 0x87e5b888648327 0xf84110c8af003a 0x310445d42239186)))) (q (q (q (w 0x2dc4432811f045f 0x20843dd83df029e 0x432b857d0da6 0x9564618223118a) (w 0x209c3ca81e71781 0xcf446286570da6 0x230c45780150002 0x42c65588aa84af)) (q (w 0x247c11c8257029e 0x18c434288bf0ce2 0xcf44328a590bce 0x1eb412a88af003a) (w 0x1b4c41088230fbe 0x88c46286570afa 0x219212ac8c30002 0x230c00e82578e0e))) (q (q (w 0x1eec08f825684b7 0x162c36086d11042 0x14f40a789311176 0x96c45783df0792) (w 0x88c462865704aa 0x22e208fc8c30002 0x47e461811f1a6a 0x190c32b86d91189)) (q (w 0x81c64188aa8447 0x22ec4328db1029e 0x1b0435a853d0aae 0xc8c4988d351172) (w 0x47c0008223002a 0x2e9c14188be840f 0xe541c7823906de 0x2e841174223823e)))))) (q (q (q (q (q (w 0x1acc103822301b6 0x24c43608d351172 0x81e08f80150646 0x1a0a111c5950d05) (w 0x2944111813d19da 0x5410388c51a26 0x88469a8001023e 0x18a09ecd351172)) (q (w 0x4640a74063850e 0x540fe87ec8233 0x88672789f4840f 0x52111c6e30029) (w 0xee403f422f8dca 0x54372849d076a 0x7e203fc109040e 0xdc440041f9832a))) (q (q (w 0x1fe1bc837700fe 0x88421a869b19c9 0x6f64de81bc840f 0x886457801d1171) (w 0x9564fd854b04a1 0xeb41d782c505e5 0x175432585ea84b7 0xa0e1d0891684ff)) (q (w 0xa1e07680eb11e1 0x10f2078c59301e1 0x2644a442958792 0x137412886ba856f) (w 0xa6427242518b8a 0xb6e283801485ab 0x53a0fcc1f9029d 0x3e426442ef8b3a)))) (q (q (q (w 0x3441c584de85e7 0x14ba068c22d16ca 0x5a410d43239b86 0x177c1328a9a864b) (w 0xc9e1c4888084cb 0x632195ca731b1d 0x1e743b281b30c9a 0x16dc253845d0f32)) (q (w 0x28842e189b901ee 0x1eec3ea85030a0a 0x79c1488821104a 0x1c8a07bc57d09ce) (w 0x6ce00486c106be 0xa7c655830905ed 0x82c0b64309801a 0x6d40a7433f80da))) (q (q (w 0xcfe2aa833e836b 0xc241b480150b62 0x209c3ca8c1a8613 0xfdc18481e7175e) (w 0x251c49881330742 0x32ac139828d05ee 0x26bc0068b0518be 0xa361be83691b26)) (q (w 0x8c417bc4170029 0x2b4422b85088463 0x2cfc021828113ae 0x1f9c3a187bb0fbe) (w 0x209c41080a31322 0x1a1c0c98ba11036 0x251c00a817d03ce 0x87406d885712ba))))) (q (q (q (q (w 0x53c08989850b16 0x1dfc11889310d82 0x364c4d7828d0216 0xc26006837d06d2) (w 0x103415e81550871 0x9cc1b4835918f6 0xa341848155802a 0x4ec5d089908613)) (q (w 0x261406d83090bba 0x1b04146877f0226 0x364c4d782311262 0x1332184c37d06d2) (w 0x19441b3817702e2 0x1f7c1d681350086 0x206c410877b0f76 0xb041a187331aea))) (q (q (w 0x15dc11b83f71c02 0x215c4ae8501052e 0x162c10e80db001a 0x4d62f289af0d82) (w 0x139c0b8c65f0a11 0x2644029815702b2 0x36c1b48b3f199e 0x5c20abc113130a)) (q (w 0x1b405e8ad100a6 0x10c0ab82810aaa 0x20843f387bb0fbe 0x261406d88571036) (w 0x42c0a7821d0226 0x1dfc0c9820b012e 0x4d4554800d06d2 0x540be81930146)))) (q (q (q (w 0x44c4c2858b128e 0x42c3bf8261029e 0x26bc1188931051a 0xc241be83691b26) (w 0x264205ec28d02aa 0x19842184135954a 0x1e5409a879f07ee 0x36c1a18a01104e)) (q (w 0x53c08989850b16 0x8c449886c10216 0x4541be8d93135e 0xb344a3817d04c2) (w 0x1dfc00680bd1346 0x1452006c369051a 0x2f6279854b0b26 0x45628a8cf502fd))) (q (q (w 0x10b2006c00d122d 0x4d619a80ef0f1a 0x520aac34303a9 0x29c400a41578dce) (w 0x5c6075894482b3 0x5de4df84b10f05 0x24360835f12c5 0xdf4143838682ff)) (q (w 0x27043c78e0a8327 0x38a40a781e10326 0xd0c126825d130e 0x19e400081970396) (w 0x260400a8145130a 0x75637080148397 0x21da097c12f0f0d 0x72e4c281cb16e2))))))))) (q (q (q (q (q (q (q (q (w 0x21da0c8c2130321 0x3520f0c67914d2 0x544238877034e 0x3565b881cb1302) (w 0x24c2105c985039a 0x53c01385b915c6 0x2614105803e8427 0x72c11289868417)) (q (w 0x64c109421d9302 0x1c1c52d88771172 0xc6c4a68553043a 0x1de412984290ca6) (w 0x82c4c08b610fca 0x261406a81cb130a 0x78400a40d5839a 0x72e53688768327))) (q (q (w 0x211c4a681ef0399 0x22e406a8a6d10ee 0xb2c01441e18326 0xcc40b387870e22) (w 0xa621a81df0b7e 0xd7c6128c750029 0x53c0af83db1262 0x7840e6898701aa)) (q (w 0x57c6f281ca82bf 0x10a418d80d5048a 0x33dc45c415f839a 0x1e320afc0d502be) (w 0x29b406a4085810a 0x15b406286f282cf 0x1b5c498824b047a 0x3794075873d0faa)))) (q (q (q (w 0x1e343c9828f05fa 0x7bc1db89871c4e 0x3544a6884703d6 0xd0c0af800111e2) (w 0x21da062c1931172 0x352062c0c502ce 0x3164c280c50f6a 0x53a06ac3d3029d)) (q (w 0x2f0c00a415f84fa 0x1e9c324802882cf 0x1bec0a5856f0af6 0x285419e842d07f2) (w 0xfec21940298136 0xb4417a419383be 0x9f44fe8413082a 0xb9432c87a08397))) (q (q (w 0xac41e341cd85ce 0x13fc15780d083c3 0x282400a40d1845a 0x31c05d83a08417) (w 0x1dc0b940bb86d2 0x66a0cfc19b033e 0x18a053c19d014e 0x12f4022406386f2)) (q (w 0x1846fb84b905be 0xaec1788817082e 0x202c043807f002a 0x53c05c87530396) (w 0xf40c8801480c3 0xa742d586d680ff 0x31f411d41918032 0x32543808343076e))))) (q (q (q (q (w 0x1dd44e0878f033b 0x9427f8ab5049a 0x1f3a0e5c643002a 0x30bc70c811d1ad2) (w 0x1b6c4d182b50a9a 0x1664279837d0396 0x2ce14780b30322 0x166405983071261)) (q (w 0x2ce0c88c630322 0x2ca08ec59f0031 0x2ce00e80c5028a 0x646352850d0c05) (w 0x88a0bbc177154d 0x8d406241cb8ce2 0x1c7a109c9af003a 0x216c10989a5034e))) (q (q (w 0x9400e80c5135e 0x34d406241a7802a 0x21450b4213803a 0x24c2042c015004a) (w 0x245c4f58945036e 0x6de0a28015004a 0x91417584a9015d 0x5da057c65706b6)) (q (w 0x2e408b89310ab6 0x308421a8cc5015e 0x1dac3d6878f1042 0x6dc3ba89c10e02) (w 0x53c2d18b6500de 0x215c4d181ef010a 0x9741a1821312ba 0x54012801d018a)))) (q (q (q (w 0x15c044406f81b6 0x2e4031815306f6 0x274397814f04fa 0x1dc43c6878f0472) (w 0x740628343076e 0x54012874900de 0x472031c93103d6 0x10a42a4851b01e2)) (q (w 0x151c28d4089802a 0x53c057c5a3013b 0x2244ae8857010a 0x74062814500c6) (w 0x2bc062406380de 0x3ac0a7806f003a 0x195c103408980c6 0x7ac00a8025066a))) (q (q (w 0x3c62628018815f 0xfdc4b5883d0b11 0x3c432182bf077e 0x2dc05f80450472) (w 0x21c17c809f0432 0x51421484f305d2 0x53c13e80b903d6 0x2bc498881301d6)) (q (w 0x22400e80c500de 0x74062851900c6 0x16b400c404580de 0x74062859b028a) (w 0x18c075814f008a 0x541db8024808b 0x1cbc63081ee80c7 0x943c5878f02fe)))))) (q (q (q (q (q (w 0x11403181eb002a 0x49c1fb828280c7 0x15742b08523075e 0x26fc258858f09da) (w 0x1dec3e18821154e 0x1bec3b789c10f9a 0x257442b89910102 0x146c40985490a66)) (q (w 0x314004814f0b46 0x1b041af806f003a 0xcc462a8c9500c6 0x2060228015004a) (w 0x3ac108856d0139 0x114037801d018a 0x64428c408780c6 0x26fc11c8b070c86))) (q (q (w 0x26f44f18549139e 0x2042d1878d0a36 0x3141be8087029e 0x1bc00a8025003a) (w 0x245a022c063008a 0x15ac0c284a1016a 0x11c42d1846b09e6 0x97404289a3029e)) (q (w 0x74062895d10ae 0x1c7c0228015004a 0x18e0d3801d018a 0x54012825d034d) (w 0x214c4ac81ee80df 0x69c00a802500de 0x1194062406380c6 0x18c0d38045003a)))) (q (q (q (w 0x53c07582ce808b 0x5401280450166 0x2b8c4e7893080c7 0x7406280630b5e) (w 0x23cc3c689bd048a 0x5402280b3004a 0x1c7c062406383d6 0x1c6a037c063003a)) (q (w 0x13bc34f879b02ea 0x264418587cb0dd6 0x353413f85eb047e 0x9ac151867d0466) (w 0x27442a381ad18fa 0x1ddc3ba87010ed6 0xcd412280eb02e2 0x574059895d0c86))) (q (q (w 0x18c022801d018a 0x9403789a310ae 0x9c37e4081802a 0x25744d18081029e) (w 0x94059833500de 0x314031815d0c86 0x9600a8045003a 0x9460480d90031)) (q (w 0x74062804500c6 0x1e342154019828a 0x9e4de813e804b 0x24f2022c54b0181) (w 0x40064063818a 0x1be0df8014801b 0x1f2a040c093049d 0xf840694085888a))))) (q (q (q (q (w 0x22627a82fe810f 0x176a04ec35f0e09 0x1b4020409f8896 0x2be04d87a88083) (w 0x52059c40d0029 0x107c00a40b5880e 0x2e620e8014816f 0x5205fc40f0029)) (q (w 0x106c00a40c18822 0x5620c8014818b 0x53a069c181029d 0x40c0a740d98216) (w 0x40e1ef814e81e3 0x53a085c3e7029d 0xf340a7411787da 0x4fe1ed814e823b))) (q (q (w 0x53a0a9c1ff029d 0x80c0a7417583fa 0x426084814e82ef 0x53a0c0c1a9029d) (w 0x7cc0a740838106 0x6460f8814e830b 0x53a0d3c205029d 0xad40a741a983ea)) (q (w 0x53e13b814e835b 0x22a0c7c195031d 0x654092408b832a 0x6de0ca85b2824b) (w 0xa4a0dfc195042d 0x65413741ef832a 0x7c633881d4832b 0x8ba0f9c0b90079)))) (q (q (q (w 0x1bfc0fac1d50e12 0x1374231849683fb 0xa9c09585d683ff 0x27440098d070bd6) (w 0x1ddc3ba87c313da 0x3cc12680090ede 0x3ce0d686d88027 0x426033810902d9)) (q (w 0x57c095c0d70781 0x4ac35542038d56 0x7c60f8860c8257 0x19c4102c2f70445) (w 0x434019851a840f 0x9345848d4c8423 0x7f60fe89468427 0x152c08680330a29))) (q (q (w 0x86c1f08bfc842f 0x30405f803c8433 0x8763ef8d38817f 0x89641388210ef2) (w 0x110210ec9c10439 0x16ac18f422d8166 0x8d600c821a8463 0xdbc19b84671025)) (q (w 0x740318107028a 0x41e11a836d0852 0x10a400e823100c5 0x5141b6836f066e) (w 0x2462118c235020e 0x41c2b683690286 0x18c19d8231046a 0xdbc19b8429003a))))))) (q (q (q (q (q (q (w 0x8d4083814506da 0x50e0008916820f 0x41e11a8369020e 0x4e2118c5b5161d) (w 0x34c1e041398a7e 0x33a062c0c502be 0x5b413d804f0172 0xa6402740d38212)) (q (w 0xe7a11dc4db065a 0x42211ec3bf05ae 0x2de42a785cd0302 0x5ee08b817a8303) (w 0x268a125c2f70741 0x34d44d1424f96e2 0x1e214824f000e 0x2fa127c20f1a11))) (q (q (w 0xaf40d742618516 0x6be169818502ee 0x250a05dc0b30175 0x1e48980070416) (w 0x8ba137c1591261 0xcc2e44277817e 0x98421e427d8a92 0x54e0a982618886)) (q (w 0x2a1a0d7c105035d 0x47421e42838afa 0x9da146c0a9016a 0xb6c17642778e56) (w 0x1c1c12e88c28527 0xc4c0554299800e 0x48c15486850372 0x1e343ac87fb086a)))) (q (q (q (w 0x92432e80ef026a 0x251c46180ab866a 0xa6410d800d0e0e 0x172214cc145000e) (w 0xa640f6855503f2 0xa6608b86da83f3 0x4157c25d0435 0x13fc00e82b71102)) (q (w 0x151c08a42b183fa 0x18c0198119029e 0x220a08ac0070562 0x45410d801904ba) (w 0x8d208ac1fd000e 0xa6604781ab0532 0x4560fc81fd022a 0x220a0a7c14f01b9))) (q (q (w 0x7405542b58356 0x2ac00342bb800e 0x24c46b783be8157 0x1d9c360822b0f1a) (w 0xec1758a7d06f6 0x6d41c98073060a 0x1c32e83350492 0x1e540ce403b820e)) (q (w 0x9244df88271046 0x347c1df419d8cba 0xf43c680150ece 0x75c0d481a7086a) (w 0x67449880d50076 0x1c32e83350492 0x2ac08381190066 0x86c08a82bb00c6))))) (q (q (q (q (w 0x5600381fd04ba 0x5404c871f135d 0x560fc81fd0532 0x464083811f071d) (w 0x219400c88a90442 0x5600a88af03f2 0x7542e481d1045d 0x26638389908077)) (q (w 0xdc053812f0e35 0x66453f81730d8a 0x3fc14281a11262 0x246401f85d31a0e) (w 0x10c3288509088a 0x1ddc4f6874101f2 0x274450e883909ce 0x1dd438083430546))) (q (q (w 0x1b5a01bc24d1cae 0x15b448c803f1b72 0x395c3ba89d1006e 0x86c04c8917049a) (w 0xb6c05b803c806f 0xfe0ea822f00d6 0x174c02980510bf1 0xd0c5d48057007e)) (q (w 0x1c044e880370e0e 0x1c1268e570eea 0xde0fe80150436 0xfe3aa870d00b9) (w 0x395a01bc555006d 0xabc01b4043849a 0x1a01bc063000e 0x1ac448b4057855e)))) (q (q (q (w 0xf423681390906 0x754117832905da 0x7c202ec06b0a7e 0x2fdc2ba84750ba6) (w 0x1f9c02e853f0276 0x86c00480430ede 0x18c01b8015000e 0xa8c119868a806f)) (q (w 0x1d643fd876d0fbe 0x7940ed88271042 0x162c0988a8700be 0x17632e83350492) (w 0x7f400a8007001a 0x85201bc03700c6 0xb6c176803d005a 0xb401d406b8aaa))) (q (q (w 0xdc38389af0aaa 0x6ac02e82b0806f 0x18c01b801d056a 0xde0fe8015000e) (w 0xee21a8ceb0551 0x924077878d0eb2 0x97410d8113001a 0x7f4003854b0686)) (q (w 0x38c065405d806e 0x29e4f089ae8133 0xd7c02684550425 0xc7414e893104aa) (w 0x1360ae86430a96 0x146c055cab304a9 0x185205bc9fb0a96 0x2d841408005046e)))))) (q (q (q (q (q (w 0x1dd438089d10546 0x36c0888d4916b6 0x19f413c82c1016e 0x1da4026819500ca) (w 0x6940ae8643043a 0x86c12680a71ca6 0x1c01b805d002a 0x112002c1fd0686)) (q (w 0x26bc05e89fb0156 0x17400287070226 0x8d415a4005806e 0x72c1344045855e) (w 0x81c498404d87ee 0x278c3d689bf0d0a 0x245c50b878d0f22 0x193c38f83431102))) (q (q (w 0x7f401b8007000a 0x9b44d74015802a 0x26ba02ec00101ba 0x942053c00105c6) (w 0x1944fd84ff0a8e 0x29c38f89af02ba 0x5401b8007008a 0x95a002c1fd000a)) (q (w 0x22bc09e81970032 0x1600288c3000a 0x245a00ac1d303ed 0x31403f403794d2) (w 0x1c1c00b404582be 0x18a01bc037053e 0x2c400b40658e62 0x7f401b8065053e)))) (q (q (q (w 0x2ab400a4037800a 0x1c1c11781d500d6 0xa7c38f8100802b 0x2202002c037000a) (w 0x9da006c001001a 0x6bc48c40378a76 0x2a4082826080cb 0xae4278406b800a)) (q (w 0x154c14686b91262 0x86c0358005000e 0x144029804080ff 0x4cc18c8545007a) (w 0x370c1d0839f026e 0x8b401b85550212 0x10600280b30152 0x43c53784590025))) (q (q (w 0x27b44e888211322 0x1ddc3ba89c1006e 0x1044408745166a 0x26bc4c289170cba) (w 0x1fc461895d10ae 0x14003821b04a6 0x2ec0a6401380d6 0x4c020c37d0206)) (q (w 0x2a413e8013800a 0x12240ad4051800a 0x152c08682110b9e 0x84a029c0330152) (w 0x1c4c3ce882f08b6 0x16417584b300f6 0x87469d876900b6 0x1974129833917a6))))) (q (q (q (q (w 0x215c4d780531102 0x86c02888c312ba 0x13fc0358005000e 0x1c7c48b40518026) (w 0x14408180bb00a7 0xc5a009c0050026 0x22aa028c24d0c9e 0x14410d406b8416)) (q (w 0xa52028c8c3000e 0x1dfc19f407f816a 0xda4063852f052e 0x115c12d83f7122e) (w 0x1f7c03a827f0be6 0x209c410877b0eda 0x1b04368825f1036 0x8345cc807f1262))) (q (q (w 0x3444082490cba 0x215c4ae8005000e 0xdc4c8407f8b16 0x380436089851b62) (w 0x1fc00281591262 0x230c4d7898500a2 0x4e38f80130f72 0x4e0098abf0009)) (q (w 0x96a01bc2730175 0x1da41d680790596 0x92410e8b0b0efa 0x2c408040518ca6) (w 0xef2009c013053e 0x1fe21e843b03f6 0x4a053c2271bd5 0x66402840a98cde)))) (q (q (q (w 0x230c4ae88570436 0xa2a055c0071262 0x2fc10784430152 0x1fc11140a9800a) (w 0x2a600280a900ff 0x61c1f087b90155 0x4c05483cf0216 0x2fc05180b307ee)) (q (w 0x1fa054c22f000a 0x5203fc24f017e 0x6c200ac0f90452 0x86400a89850a96) (w 0x8340ee8707053e 0x2c03f810b1262 0x1c00280a90356 0x14d448b400b8026))) (q (q (w 0x24c40c3821b0452 0xf840858287079e 0x82c005800700fe 0x2e00280130152) (w 0x14005820b00a5 0x22ac12e8918800b 0x2e48b8197000e 0x1db418887b105d5)) (q (w 0x77c26b81230552 0x6341ff8759104e 0x3bc09a8adf0262 0x4e12486530afa) (w 0xcf40098b71056d 0x56031813d0002 0x4e1a180130019 0x240c00a8063135e)))))))) (q (q (q (q (q (q (w 0x1c002800b1156 0x20bc2da86448017 0x99c587837f1a72 0x1d643e189bd14ee) (w 0x49c1408d2b0eae 0x1bc125839f1326 0x934004830106e2 0x30a200ac96110b6)) (q (w 0xe9415381270462 0x26c14083f70e32 0xa8c6108a150662 0x1f0c38089d10f1e) (w 0x1bd43b787751382 0x26bc1a180150abe 0x97415b885b12c2 0x140038009049a))) (q (q (w 0x14e00581fd00c6 0x52c06c80d31955 0x179c47587e50f2a 0xadc4d7817d0ab2) (w 0x86c00683350026 0x18c002800700a6 0x1342029c00b03fa 0x4cc5058109011a)) (q (w 0xdc4037824b1176 0x1be2ac813d032e 0x70c4498333015d 0x273c04d8c0b0486) (w 0x285441888b106be 0x424268407f9c2a 0x4cc1008b61052e 0xdc4125806f073e)))) (q (q (q (w 0x1f7c03f88ad05ee 0x209c41087950ef2 0x65c40c85590da6 0x23142be8007027a) (w 0x14c4328017000a 0x2e00581fd00c6 0x30a029c67104d1 0x722037c03d009e)) (q (w 0x86a04dc3350cba 0x1404d825d001a 0x2c0eb800700c6 0x11204dc9191206) (w 0x4c157404582ea 0x298437a401380c6 0x86c1a18015086a 0x23aa00ac005000e))) (q (q (w 0x26bc19a85e71452 0x4c15b8015001a 0x75c0318005000e 0x4e04d81fd0016) (w 0xdc40e28a210089 0xcf419988ad0e9a 0x28cc03f8a15085e 0x1e542be883103ae)) (q (w 0x20943ea88270ef2 0x1c10d88191772 0x5a00ac8c5000a 0x21944558015027a) (w 0x18c0058013115e 0x3541a289168017 0x4e19a865d031a 0x1b0448b8cc10bcd))))) (q (q (q (q (w 0x1c00680131262 0x20841484013800a 0x7f4009800a802b 0x63a009c86b00ae) (w 0x8141e380df0ad2 0x1f7c17389530582 0x2b7c41388210eda 0xbdc06a839f0b0a)) (q (w 0x11632e833506d2 0x1fe22d81291ae9 0x1fa04dc54f01a5 0xb1411985f30056) (w 0x1db43ef82e70596 0x33046f088271042 0x11449886c1137e 0x3419a865d0292))) (q (q (w 0x5f4002800709fe 0x32ac11c81fd18be 0x15c009800b0226 0x1f7c00a81648027) (w 0x14dc66089530d82 0x13fc00688810cba 0x1c02b801306fa 0x182009c00b000a)) (q (w 0x1e3c01d401582be 0x1bd43ba89c10e02 0x1544126810d002a 0x564d78343000e) (w 0x93442d81630295 0x77c170402b8686 0x16fc610843504d2 0x55410e878f0ffa)))) (q (q (q (w 0xd0c01580150ca6 0x220c4b0885b09fe 0x1448c88fd049a 0x7cc0674015800e) (w 0x60404d827b02ea 0x5f40898cab06d2 0x25c0f0402b9232 0x5b427981bf031e)) (q (w 0x9ec31380350a2e 0xac0f78301019e 0x24641b4817d1956 0x26bc1a285510292) (w 0x540898005001a 0x4c441800b03fa 0x2c4f088c28027 0x53a005c01310ca))) (q (q (w 0x6410d8013820e 0x1c0a3801d00c6 0x5600581fd000a 0x16140f58131000d) (w 0x2c0fe8015000a 0x51400982b6802b 0x4e4a4801911fa 0x1e543fe804d1a1d)) (q (w 0xae19a87e50fbe 0x153422a874b0a35 0xd401585f2806b 0x194c00c88fd0232) (w 0x1c00989af0492 0x25240028145056e 0x26ba009c0150016 0x252400c88fd0002)))))) (q (q (q (q (w 0x4c05080150016 0x544a4885b12c2 0x60058005000e 0x22a4009c13d1185) (w 0x400ac8af0032 0xbbc19740018016 0x2e0d686d90db6 0x1b6c1778b710605)) (q (w 0x2c02a81ad0db2 0x1a4021400b8002 0x14003821b0016 0xc2005c00d03fa) (w 0x10ac4ed878d008e 0xae12681e70686 0x24400280070436 0x4005806303fa))) (q (q (w 0x71c3ac400b801a 0x135c18a87b11752 0x98c13482eb03be 0x1ff43b48b13086a) (w 0xcd4329821d0f1e 0x2c002821b0492 0xb3a018c1fd000e 0x86c015803581f2)) (q (w 0x2c0188005000e 0x45c337402b83fa 0xae000802b0016 0x9a2018c5430ba1) (w 0x8bc33883f705f6 0xac0f3833503aa 0x14005800703fa 0x41c363805c8017)))) (w 0x6410d801d00c6 0xae005800103fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138553767493800),(1,792319407653467446512659537929),(2,1867872),(3,1867876),(4,974901),(5,1026926279431364632),(6,12147064856),(7,29319661241958691688972317),(8,14631403653),(9,12148080680),(10,105564390883353),(11,16644497448),(12,4362510361),(13,14631403683),(14,5704785945),(16,563000534916046884),(17,125905155678252),(18,1873550775662485533),(19,126035128763685774618337286),(20,435611277676267181671981431926452451090438),(21,1026926279431389225),(22,139104865722464),(23,1531274456545337363),(24,9150553435097284157542),(25,121510329843740),(26,29319587364910403967852573),(27,106115154485292),(28,14228562004),(30,11678236816),(31,1328575085287645188),(32,12953493532),(36,85837312243812533516058644),(39,95668116070537),(40,137485043624679853166306025953582033010694),(41,1657456061290225705),(47,15385147562958698946601),(49,14228652116),(50,1135013217291304988),(53,12953387048),(55,62870636657588969544032396),(56,2324550983508281131014),(58,90673421170501635002310673),(60,11068393250537116868637),(62,14056981990751726837801),(64,125906229174374),(65,79724055724060),(66,3911115113777477492740),(67,9335083931726855446630),(68,69219120713224584116248620),(69,918811848412078109),(70,102815276302364),(71,139103052759068),(73,15369789542),(76,1022563257384606274704002695187),(78,563005482718371881),(79,262474119626695481120495026180),(80,2048763550286114379647491600752646),(82,4612172457768638652436),(83,9335079428127563669549),(86,2068993960362527685788170719436804),(87,119695462494940364351602694),(89,12953575607),(90,12953575611),(92,12819292335),(95,12953575568),(96,12953575583),(99,104465887043750),(100,387334858533429264),(102,972865490711109768),(104,1117009817590079637),(106,103916399665180),(107,117661972979867),(108,99516071190556),(112,1031440325292630162),(114,20771155038340621079033867414555312134),(116,462801633251024664778421683349437343121412),(119,1878069770868596777),(120,99515802738716),(121,139104058966044),(122,13134568224770857803821),(123,20771215915286340575348537400167211014),(126,106115087376412),(128,2031656),(129,106115557138460),(130,106115556016156),(133,139101174472732),(140,117110136283164),(141,7121298999197371154476),(142,106115557187612),(144,76171514163677233965932569),(145,1333121018059104294),(146,7822230217109191819293),(149,68312204969557683284172978),(150,563017030409404452),(159,139100906020892),(160,14228660308),(161,12215296044),(165,1441205211434975261),(168,1387164214527172653),(169,869298092443533340),(171,15973490875),(172,1581243),(176,1657384043010170897),(179,1532087),(180,11363649242107526488089),(181,106115422691372),(184,11363433064927097757721),(185,2150123604822501335320604474130436),(186,88520954880028),(187,106113677795356),(188,139104060285024),(189,139102516584476),(190,100617461948569),(191,1860055370077528117),(193,7261357684283904065708369117462534),(194,106113677910044),(195,139101174472748),(196,9150427322761369313412),(200,88521357598748),(201,11806353092076055691295),(202,7084401006900702191645),(204,102266795630643),(207,3166850113202586542088909032765238270226497542),(209,65289853454955023696666717),(215,106115153362972),(217,15532721513898436943925),(219,8154442781860312129565),(222,126035128763685774618370054),(230,408346816606203134717848882137094495977476),(231,1121493075581239449),(234,238),(236,562982392571469860),(244,118210252169363),(246,88520954478620),(247,9298023808194400591901),(250,103),(254,1572928),(255,8560262140429813719136),(257,559613583110616540913584144412),(260,9150409307262945116246),(261,1581239),(262,106113677860960),(267,959382179619274780),(269,1474612),(270,1896074823529308196),(271,136900472274968),(273,1949886),(274,1715930838434488356),(279,190),(281,107605466447052119063502884),(285,55315034689386779667226726),(286,7010609527556194844717),(287,1603340847750127651),(288,824258248752439443),(291,1333090231464960005),(293,102816619577494),(300,309504959495711181206230114310),(306,1044961021927006371),(308,1657385142790234153),(309,10920675176161690722321),(311,1581114),(312,1387210946589925417),(314,125905155432492),(321,1711436584387780653),(324,1324114368627269666),(325,106114751537196),(327,139104127590444),(328,1711436584387452957),(329,1076448831896076384),(331,100616522457190),(333,208915598368813),(338,15975497387372452298788),(341,130307497500716),(342,102266259726381),(345,106114751733804),(348,463926290916220973),(350,106114751643692),(355,3578907060873059311624),(358,1031430429688086572),(362,8781695138456392818790),(363,11476983853),(364,105564995911725),(365,16040452198),(366,1031441426414854188),(372,117112149655684),(374,95668317397088),(375,139103053766684),(377,1878069769794920477),(379,12819325111),(400,8707894651364685422636),(401,74960522083562314831790182),(402,11364005052866367823897),(403,84633957642685075398303766),(405,9150616488240846618777),(406,6752323570481449033864),(407,1139541012483850284),(408,1441187618846269481),(421,1031439775671165030),(425,1139541013222342803),(429,1657393387718156329),(468,315820090035538133399380426651949542580260),(482,968380035307593881),(530,13134644785965663854597),(552,116009349562500),(557,1459212463857246212),(572,1648378493627318318),(589,1927609366770057252),(592,120407396073604),(611,262472608100405034160608231430),(613,139104865452128),(624,14026940512),(628,15638241382),(632,16712015974),(645,584377824689863788102519529492),(647,131407277252710),(649,125908511146086),(655,125908376911974),(660,16711868518),(662,139103590522982),(663,7121267469050499432550),(666,16711491686),(667,16711852134),(674,9150440845104250912870),(677,119311307055200),(682,14563876960),(689,855784545454309478),(705,7121267459704650645606),(714,139103053766752),(735,1441205211434917905),(740,120960775880800),(748,16644784332),(755,16711360614),(758,4612172453919945162781),(785,139104865493020),(821,1031424932129742981),(822,125908175700070),(823,139103523274797),(826,1139536063003795501),(830,90673421260580225223573545),(849,20771662138204466030724841440358580244),(855,3763342978062366261264),(887,14499438098204019703812),(888,14647012050793696116740),(895,2039910),(896,3481897),(897,11400650838089163898900),(901,3252489),(910,129757741752422),(915,3136320309993406652420),(925,74960411403111617073807462),(928,3514653),(929,3547421),(930,1117009266021408789),(931,237698391407338813264566026246),(934,2324550987356571828230),(949,3481901),(950,3547437),(956,3547445),(971,3187055),(974,3252549),(982,3481969),(983,15089873537195483340806),(989,3449173),(991,4612172455021604216857),(1007,3449189),(1008,968374535467090016),(1011,3383655),(1030,4612172439626294001684),(1058,12544222867120810532893),(1113,103366375415972),(1145,1441187617906696224),(1176,1523770),(1201,1860053724232704050),(1248,3449141),(1256,3481957),(1264,16711852185),(1270,3514709),(1274,1387137825644060713),(1279,1387141124380270633),(1285,4612122915425703338013),(1290,175928370536465),(1294,195720251220004),(1303,136904768659609),(1331,103366240968851),(1332,16711491737),(1339,3416421),(1340,9335169494620203024412),(1342,37783433354926297895436300),(1375,2031809),(1402,2039977),(1409,208915598639155),(1413,554002134572900388),(1430,1139531116543770772),(1446,3514649),(1464,2039961),(1476,563009333223882800),(1492,10920927384338698674184),(1500,1711436585126076501),(1510,1117018613817319570),(1513,4612172462718655569965),(1527,1531274456545533971),(1535,7010586994713040208025),(1552,175926223028265),(1560,911234489611508778457467584558),(1567,12544222866021097381913),(1583,103366375415956),(1617,1603340297994346537),(1619,124259512262803),(1621,100617461989524),(1684,16711852201),(1690,2040021),(1718,1139547061073256666),(1753,139103053717686),(1758,732940294132111786719471337476),(1761,136351724232836),(1765,1031443076219551892),(1776,37783433323401100503883788),(1823,3726535061606871859208),(1824,124258908332215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x18c00c817b0435 0x17ca01dc1fd003a 0x11c53b80a1088a 0xec0a58e3f0f1a) (w 0xd0c01582490ca6 0x140f58001000e 0x230a000c00b03fa 0x400a8001043e)) (q (w 0xa7c0e781008003 0x5d40c8803c8017 0xae57a8100802b 0x19d4000c001053e) (w 0x82c5b889168077 0xae449840438002 0x1c000821b02b2 0x3b401780e8808b))) (q (q (w 0x19d4022402f8afe 0x5dc05f40478002 0x4a026c43b0886 0x10402240138056) (w 0x1f4148402b8002 0x4842a680388083 0x220c4d786b30d6a 0x11c009802b0082)) (q (w 0x1c0028043008a 0x4085866e8027 0x1061e780a68057 0x10e080853500d5) (w 0x274022c0130002 0x86c01589af000e 0x4c2f3800104de 0x9ac16280ac808f)))) (q (q (q (w 0xb9c1198123048e 0x1c044e8823f05d6 0x54410e87750ed2 0xce432982531106) (w 0x1140158047013a 0x9bc00380130436 0x104000402b8002 0x2ea401f82888083)) (q (w 0xb143ba87010246 0x10449882710592 0x1d417582e700ee 0xac129821d0ed2) (w 0x4c19c86530436 0xfe0a28045000e 0x24c40428573033d 0x328c34e8041187e))) (q (q (w 0x91c11f85eb01ea 0x27b438089d100f2 0x1ddc3ba873f0ed2 0x78c0758325043a) (w 0x14329803f1102 0xac022800704a6 0xfe42b895d0436 0x1614003865d17a5)) (q (w 0x86c01f89af000a 0x264377403f8056 0x1abc14481c10ea2 0x12c34e805102e6) (w 0x1c044e881230bd6 0xb143b7877512c6 0x9c41af82c90596 0xb9c03b80411262))))) (q (q (q (q (w 0x1da403c807505d6 0x194c19c821d1616 0x1c12980090026 0x2610d802b008a) (w 0xba020c0130bcd 0x27444c3823f1946 0x1ddc3ba853713da 0x1e4175816900ee)) (q (w 0x1da442d89611106 0x94c112821d0522 0x2402083390ca6 0x86c022802b007e) (w 0x260098005000e 0x143c111402b8076 0x1acc48c80b3018e 0x4c000802b135e))) (q (q (w 0x1e5c387402b8012 0x1094162807b08f2 0x17543b687df05ce 0x4b46f088271042) (w 0x55c49886c10536 0x584134805309ae 0x15f402f87fb06b6 0x2400980010072)) (q (w 0x11419c86530492 0xbe002802b000e 0x40c08c8c5f01f9 0x260048001005e) (w 0x1c2c22d8c3f1b79 0x1a7423c87f30f3a 0x28742f9830f00ee 0x9a417382eb0bd6)))) (q (q (q (w 0x135c4f6876d0fbe 0x20843ac87fb09b2 0x3bc5c4849b104e 0xac00485850522) (w 0x194c1248013000a 0x260228339000e 0x1b6c17781af065d 0x2400081050db2)) (q (w 0x4e004800100ca 0x243a015c1f50085 0x2d40cc800f0a52 0x9340028917045e) (w 0x82c00081f5000e 0x86c01581410002 0x36ca009c0010026 0x40c386db0416))) (q (q (w 0x34d44d7402b8012 0x50a009c0130056 0x4004802b806e 0xacc43240138026) (w 0x40828153009a 0x8e4005402f8012 0xacc07c864f101a 0x1a8c0c185e88017)) (q (w 0x230c41885e70ba6 0x1f9c0bf87df0016 0x203440d88210486 0x1b041af864f1772) (w 0x161400380090002 0x2e07c8013000a 0x4005816b1261 0x150443c400b8012)))))) (q (q (q (q (q (w 0x220431b86b91416 0x4c002800b10ca 0xde53481008017 0xdc46189e11171) (w 0x34a444040378016 0x2c01b887710ca 0x9ba005c02f0436 0x1c0098001013a)) (q (w 0x132005c21b0016 0xbe08280c1057a 0x10f40c282bd0875 0x240008105005e) (w 0xd7405a811a805f 0x5bc05283811262 0x209c3bc87430336 0x78c2c2864f0da6))) (q (q (w 0x14003802f01d6 0x2c00980090002 0x4004802b0436 0x19c03683228003) (w 0x179400040058bce 0x262798e40800f 0x2005c4650001 0x17ec00040138bfa)) (q (w 0xbe33180008057 0x201bc2ab0001 0x1804000403988d2 0xfe6b680008077) (w 0x2020c2dd0001 0x2240004043979a 0x11e0708000808b 0x2025c3a90001)))) (q (q (q (w 0x147c000404d8a26 0x14e274800080a3 0x202ac0930001 0x19ac00040578a5a) (w 0x17e285800080bb 0x2030c71d0001 0xd4c00040638cda 0x1a6040800080cb)) (q (w 0x2035cdcb0001 0x8c000406d859a 0x1d619080008047 0x203bc28f0001) (w 0x1c04f407984ea 0x1f6043800080f7 0x3da03fc2650001 0xcac0004007800e))) (q (q (w 0xba41a580008103 0x86c029807f00d2 0x112000c6ff122e 0xce2a582170066) (w 0x664408019128d 0x13cc59680d100c5 0x2c0308051007e 0xba4020801a808b)) (q (w 0x82c00c401b89e6 0x1bfc00089170083 0xba4025806a80c3 0x68c11c802300f2) (w 0x2c2a7805300a2 0x1cea005c00100c2 0xdc00840239b86 0x24355801b00ea))))) (q (q (q (q (w 0x26ba004c05506e2 0xcc030400b8016 0x5c12c89308023 0x4442b895d135e) (w 0x400481fd0016 0x245a004cabf122e 0x9140ec400b82ce 0x2c4d780171262)) (q (w 0x11448b80090002 0x42788a2e8003 0x1e401d400180c2 0x2e2b281b68013) (w 0x4627c808d08a1 0x6e047810b0db5 0x192017c02f02f1 0xa4c0ea4033994e))) (q (q (w 0xb5201bc5950b92 0x8f2022c05505b6 0x12e0598371023a 0x14614b82ad046d) (w 0x4cc533824b03dd 0x1dc079406186d2 0xefc16b804c80cb 0xdc417b813f0256)) (q (w 0x4aa026c00100aa 0xdc41e28401079e 0x160a035c00100aa 0xcc02340758276) (w 0x22009c0130076 0x10410d40098072 0x2cc0114039922e 0x44101403b922e)))) (q (q (q (w 0xfdc0ef80e51262 0x9c3c68c21086a 0x26144ae88570686 0x5c6e186ab0002) (w 0x2401d8947122e 0x4610d805500a6 0x251c00882f30049 0x261402a80090076)) (q (w 0x86c48b80170002 0x4601c89af00a6 0x1384092808300dd 0x33404b80950516) (w 0x14297820d02da 0x245c6e185550002 0x402a8202800b 0x1d1c1988930804b))) (q (q (w 0x245c00b8857004a 0x1eec4108b02804b 0x162c38185090702 0x125c22a802501f2) (w 0x13c01e80a309c2 0x10d41fb81b917fe 0xd0c013878d1842 0x144a3804505da)) (q (w 0x246e186ab01ae 0x5c4ae885700aa 0x51402989af0436 0x1f844c884e70aaa) (w 0x261448b80390022 0x158c0c440058002 0x2648b813717fe 0x245c4c880750411))))))) (q (q (q (q (q (w 0xb2c03d81b28023 0x12c49840258592 0x1eec1738bef004a 0x209c41085ed0eda) (w 0x7c14186570672 0x4427380b30046 0x245c00b824510ae 0x44c2857d0436)) (q (w 0x77c03882a0803f 0x10b42df88f30006 0x840de878d0eb2 0x15f400f8947066a) (w 0x44c2895d10ae 0x86c48b8017048a 0x1a6c4e089f48007 0x1cc1738a7d0ed2))) (q (q (w 0x13843a6806f061a 0xcd4122803d0146 0x7fc2ec401f85da 0x2ffc004818b00ce) (w 0x23cc17b81b9003e 0x195c3c68931085a 0xb6417681bd03b2 0x2afc4a38045066a)) (q (w 0x1412280030aaa 0x257442b80530072 0x245c00b829f130a 0xe4d780010436) (w 0x14c02f400580ca 0x3e4001807700aa 0x2614002857f0436 0xb436b40058002)))) (q (q (q (w 0x160018077000a 0x322004c6230005 0xb9c0dd87270586 0xc9c0248c3f108a) (w 0x1d044f6876b0c86 0x17c02d8059169a 0xb1c02987770eea 0x240b8857f03c6)) (q (w 0x261402a88810e8a 0xce410d82450002 0x7e0028917002e 0xd7c004800f0021) (w 0x261400f806b1262 0x1412280030002 0x2610d8917002e 0x3ec37882c90399))) (q (q (w 0x131c618400f81ce 0xfc33e855b0596 0x1dac001895d0c86 0xcd40c987750f5a) (w 0x215c47987af0ff2 0x27fc4e0878f0662 0x244a3821b000a 0xa402f8917002e)) (q (w 0x2bc0c98331001e 0x27043b5878f142a 0x13449889ff0eea 0x257442b805500a6) (w 0x9140018001130a 0x244a383350436 0xd40028917002e 0x44c28009128e))))) (q (q (q (q (w 0x1410d8917002e 0x1b5c01b803e8013 0x6c04780190aaa 0x3e00480030436) (w 0x8bc26582f70329 0xc48b800f157e 0x10a001c009000a 0x40c4598c5f01e2)) (q (w 0x195c3df8990800b 0x8c2a2888103d2 0x261403680050166 0x1a448b83690002) (w 0x8ec02140058006 0x245c06c80151956 0x5f44c880070006 0x74440800d0062))) (q (q (w 0x14c0028947008a 0x44c2895d10ae 0x164d789170006 0xcb441382810549) (w 0x8e4021829b0482 0x7b406a8cab1262 0x3419c89af01b2 0xda40408017000a)) (q (w 0x2afc4a3801d1102 0x245c0018001130a 0x7bc17b8544800b 0x174040800500c2) (w 0x251c00e8881001a 0xda40008985157e 0x1282002c9170006 0xfc019802b00a2)))) (q (q (q (w 0x114009800b0dae 0x18c02a805300ae 0xdf453c805d001a 0x22041b4808107aa) (w 0x261403e8947003a 0xc00289170002 0x1741b4873a800f 0x1f44a3801d1102)) (q (w 0xc0008985000a 0x13840374009922e 0xbc04582ed007a 0x2405c800705b2) (w 0x3402e8a7902fa 0x1f44a3801d1102 0xa7c001837d000a 0x448b8985002e))) (w 0x1f50dfe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h27 h28 h30 h44 h52 h56 h58 h60 h63 h64 h92 h100 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1580,(R Z2591 u122 122)⟩,⟨⟨Z285,(R Z3957 u60 60),Z285,Z285⟩,Z917,(R u100 Z1846 100),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z470,(R Z4034 u27 27),Z470,Z470⟩,Z1127,Z2135,Z3335⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2343,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z821 1),Z1600,(R Z2644 u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3977 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z991 u28 28),(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z489,Z4052,Z489,Z489⟩,(R u71 Z1169 71),(R Z2192 u44 44),Z3390⟩,⟨⟨Z679,Z4153,Z679,Z679⟩,(R (R Z1390 u92 92) u123 123),Z2367,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,(R (R Z1657 u92 92) u128 128),Z2722⟩,⟨⟨(R u71 Z370 71),Z3994,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨⟨Z540,Z4072,Z540,Z540⟩,Z1199,(R u100 Z2257 100),Z3456⟩,⟨(R u7 Z722 7),(R Z1496 u125 125),(R (R Z2458 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨Z178,(R Z3938 u63 63),Z178,Z178⟩,Z895,(R u100 Z1750 100),Z2773⟩,⟨⟨Z444,(R Z4016 u63 63),Z444,Z444⟩,(R (R Z1075 u69 69) u117 117),(R u100 Z2055 100),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,(R u57 Z1244 57),(R u37 Z2285 37),Z3517⟩,⟨Z770,Z1539,(R u121 Z2529 121),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z801,Z1584,Z2607⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,(R Z943 u27 27),(R u100 Z1857 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z477,(R Z4039 u27 27),Z477,Z477⟩,(R u7 Z1139 7),(R Z2142 u58 58),Z3352⟩,⟨⟨Z637,(R Z4139 u63 63),Z637,Z637⟩,Z1320,Z2347,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z840 65),Z1606,Z2677⟩,⟨⟨(R u7 Z338 7),Z3981,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z996 u28 28) u52 52),(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z494,Z4057,Z494,Z494⟩,(R u71 Z1175 71),(R (R Z2217 u111 111) u123 123),Z3427⟩,⟨⟨Z694,(R Z4159 u60 60),Z694,Z694⟩,Z1447,Z2371,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z877,(R u37 (R u1 Z1677 1) 37),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1028,(R u37 (R u7 Z1971 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,Z1210,Z2261,Z3475⟩,⟨(R u71 Z733 71),Z1527,(R (R Z2484 u111 111) u128 128),Z3724⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3942,(R u100 Z183 100),(R u100 Z183 100)⟩,Z902,(R u100 Z1754 100),Z2799⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,(R Z1100 u30 30),(R u57 Z2070 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z596 u92 92),Z4114,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3530⟩,⟨Z775,Z1543,(R (R Z2562 u52 52) u58 58),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,Z1589,(R Z2617 u52 52)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z950,(R u100 Z1867 100),(R u57 Z2920 57)⟩,⟨⟨Z481,(R Z4043 u27 27),Z481,Z481⟩,(R u7 Z1146 7),Z2152,Z3373⟩,⟨⟨(R Z649 u69 69),(R Z4144 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1338 u92 92) u122 122),Z2353,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),(R (R Z1630 u30 30) u64 64),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z344 7),Z3985,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1003,(R u37 Z1913 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z519 u27 27),(R Z4062 u60 60),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1187,(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨Z702,(R (R Z4166 u60 60) u63 63),Z702,Z702⟩,(R Z1471 u30 30),Z2375,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z881,(R u101 (R u65 Z1703 65) 101),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z421 65),Z4004,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4087,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1222,Z2265,Z3500⟩,⟨(R u71 Z745 71),Z1531,Z2488,Z3759⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3946,(R u100 Z187 100),(R u100 Z187 100)⟩,Z907,Z1758,Z2806⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,Z1107,(R u121 Z2093 121),Z3321⟩,⟨⟨Z602,(R Z4126 u60 60),Z602,Z602⟩,(R u121 Z1274 121),Z2332,Z3564⟩,⟨Z785,Z1547,(R Z2566 u58 58),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z809,Z1594,Z2627⟩,⟨⟨(R u71 Z327 71),Z3972,(R u71 Z327 71),(R u71 Z327 71)⟩,Z961,(R u37 Z1874 37),(R u57 Z2924 57)⟩,⟨⟨Z485,(R Z4048 u27 27),Z485,Z485⟩,(R u71 Z1161 71),(R Z2168 u122 122),Z3384⟩,⟨⟨Z667,Z4148,Z667,Z667⟩,Z1379,Z2361,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3905 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,Z864,(R Z1653 u92 92),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z366 71),Z3990,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1019,(R u101 Z1933 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,(R u56 Z1195 56),Z2253,Z3449⟩,⟨(R u7 Z713 7),Z1485,Z2435,Z3708⟩⟩,⟨⟨⟨Z155,(R Z3934 u60 60),Z155,Z155⟩,Z887,Z1732,(R u56 Z2769 56)⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,Z1051,(R u56 Z2031 56),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z576,Z4091,Z576,Z576⟩,(R Z1233 u120 120),(R u100 Z2269 100),Z3509⟩,⟨Z759,Z1535,(R u57 Z2503 57),Z3774⟩⟩,⟨⟨⟨Z267,Z3952,Z267,Z267⟩,Z912,(R Z1788 u36 36),(R Z2832 u63 63)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1120,(R u121 Z2106 121),Z3327⟩,⟨⟨Z612,(R Z4130 u63 63),Z612,Z612⟩,(R u121 Z1280 121),Z2339,Z3570⟩,⟨Z791,Z1555,Z2580,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,Z1581,(R Z2592 u122 122)⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,Z921,(R u100 Z1850 100),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z472,(R Z4035 u27 27),Z472,Z472⟩,Z1128,(R (R Z2138 u44 44) u58 58),Z3337⟩,⟨⟨Z631,Z4135,Z631,Z631⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z823 1),Z1603,(R Z2646 u123 123)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R (R Z992 u28 28) u52 52),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,(R u71 Z1171 71),(R Z2193 u44 44),Z3401⟩,⟨⟨Z680,(R Z4155 u60 60),Z680,Z680⟩,(R (R Z1391 u92 92) u123 123),Z2368,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z873,(R (R Z1658 u92 92) u128 128),Z2753⟩,⟨⟨Z386,(R Z3996 u60 60),Z386,Z386⟩,Z1024,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨Z541,Z4073,Z541,Z541⟩,(R u56 Z1200 56),(R u100 Z2258 100),Z3458⟩,⟨(R u7 Z723 7),(R Z1497 u125 125),(R (R Z2461 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,Z897,(R u100 Z1751 100),Z2796⟩,⟨⟨Z446,(R Z4017 u27 27),Z446,Z446⟩,Z1076,(R Z2061 u120 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z585,Z4100,Z585,Z585⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3519⟩,⟨Z771,Z1540,(R Z2537 u117 117),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,Z1585,Z2612⟩,⟨⟨(R Z298 u69 69),Z3962,(R Z298 u69 69),(R Z298 u69 69)⟩,Z945,(R u100 Z1858 100),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z478,(R Z4040 u27 27),Z478,Z478⟩,(R u7 Z1141 7),(R (R Z2143 u44 44) u58 58),Z3353⟩,⟨⟨Z641,Z4140,Z641,Z641⟩,Z1322,Z2348,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z843 65),(R (R Z1627 u28 28) u30 30),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z339 7),(R Z3982 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,Z999,(R u37 Z1910 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1177,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨⟨Z699,Z4160,Z699,Z699⟩,(R Z1468 u30 30),Z2372,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z878,(R u37 (R u1 Z1678 1) 37),Z2760⟩,⟨⟨Z410,(R Z4000 u27 27),Z410,Z410⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z567 u28 28),(R Z4078 u63 63),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1213,Z2262,Z3477⟩,⟨(R u71 Z736 71),Z1528,(R (R Z2485 u111 111) u128 128),Z3746⟩⟩,⟨⟨⟨Z184,(R Z3943 u27 27),Z184,Z184⟩,Z904,Z1755,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z452,Z4021,Z452,Z452⟩,(R Z1102 u30 30),(R u57 Z2074 57),Z3317⟩,⟨⟨(R Z597 u92 92),Z4115,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1268 121),(R (R Z2325 u111 111) u125 125),Z3531⟩,⟨Z777,Z1544,(R (R Z2563 u52 52) u58 58),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1590,(R Z2618 u52 52)⟩,⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,Z952,(R u100 Z1868 100),(R u57 Z2921 57)⟩,⟨⟨Z482,(R Z4044 u27 27),Z482,Z482⟩,(R u7 Z1148 7),(R Z2164 u122 122),Z3375⟩,⟨⟨(R Z651 u69 69),Z4145,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1339 u122 122),Z2356,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z853 65),(R (R Z1631 u28 28) u64 64),Z2688⟩,⟨⟨(R u71 Z362 71),Z3986,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1012,(R u37 Z1914 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u56 Z1191 56),Z2250,Z3439⟩,⟨⟨Z703,(R Z4167 u63 63),Z703,Z703⟩,(R Z1472 u30 30),Z2377,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z882,(R u101 (R u65 Z1704 65) 101),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z422 65),Z4008,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4088,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1225,(R u100 Z2266 100),Z3501⟩,⟨(R u71 Z748 71),Z1532,(R u57 Z2490 57),Z3760⟩⟩,⟨⟨⟨Z247,Z3947,Z247,Z247⟩,Z908,Z1763,(R u56 Z2807 56)⟩,⟨⟨Z456,Z4026,Z456,Z456⟩,Z1109,(R u121 Z2096 121),Z3322⟩,⟨⟨Z605,(R Z4127 u60 60),Z605,Z605⟩,(R u121 Z1276 121),Z2333,Z3566⟩,⟨Z787,Z1548,(R (R Z2567 u52 52) u58 58),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z810,Z1595,Z2632⟩,⟨⟨(R u71 Z328 71),Z3973,(R u71 Z328 71),(R u71 Z328 71)⟩,Z966,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨⟨Z486,(R (R Z4049 u27 27) u63 63),Z486,Z486⟩,(R u71 Z1163 71),(R Z2169 u122 122),Z3385⟩,⟨⟨(R Z675 u30 30),(R Z4150 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1381,Z2362,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3906 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z865,(R (R Z1654 u92 92) u128 128),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),Z3991,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1020 u92 92),(R u101 Z1934 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,Z1196,(R u100 Z2254 100),Z3451⟩,⟨(R u7 Z716 7),Z1487,Z2437,Z3710⟩⟩,⟨⟨⟨Z158,Z3935,Z158,Z158⟩,Z891,(R Z1734 u36 36),Z2770⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1054,(R Z2033 u36 36),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,(R Z1234 u120 120),Z2276,Z3510⟩,⟨Z761,Z1536,Z2511,Z3775⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3953,(R Z269 u5 5),(R Z269 u5 5)⟩,Z913,(R u100 Z1799 100),Z2850⟩,⟨⟨Z460,(R Z4031 u60 60),Z460,Z460⟩,Z1123,(R u121 Z2109 121),Z3328⟩,⟨⟨Z615,(R Z4131 u63 63),Z615,Z615⟩,Z1282,Z2340,Z3589⟩,⟨Z794,Z1556,Z2586,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,Z799,Z1582,(R Z2593 u122 122)⟩,⟨⟨Z289,(R Z3959 u63 63),Z289,Z289⟩,Z924,(R u100 Z1852 100),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z473,(R Z4036 u27 27),Z473,Z473⟩,Z1129,(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨⟨Z632,(R Z4137 u60 60),Z632,Z632⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z830 1),Z1604,Z2675⟩,⟨⟨(R u7 Z335 7),(R Z3979 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z993 u52 52),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,(R u71 Z1172 71),(R Z2194 u44 44),Z3408⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,(R (R Z1392 u92 92) u123 123),Z2369,Z3661⟩⟩,⟨⟨⟨Z87,Z3920,Z87,Z87⟩,Z875,(R u37 (R u1 Z1666 1) 37),(R u56 Z2754 56)⟩,⟨⟨Z387,Z3997,Z387,Z387⟩,Z1025,Z1957,(R u57 Z3124 57)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,(R u56 Z1202 56),Z2259,Z3467⟩,⟨(R u7 Z725 7),(R Z1498 u125 125),(R (R Z2482 u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,Z899,(R u100 Z1752 100),Z2797⟩,⟨⟨Z447,Z4018,Z447,Z447⟩,(R Z1097 u30 30),Z2064,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z593 u92 92),(R Z4101 u63 63),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3524⟩,⟨Z772,Z1541,Z2541,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,Z1586,(R Z2615 u52 52)⟩,⟨⟨(R u7 Z304 7),(R Z3963 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,Z947,(R u100 Z1861 100),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z479,(R Z4041 u27 27),Z479,Z479⟩,(R u7 Z1143 7),Z2145,Z3357⟩,⟨⟨(R Z646 u69 69),Z4141,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1336 u92 92) u122 122),Z2349,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z845 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2682⟩,⟨⟨(R u7 Z340 7),Z3983,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1000,(R u37 Z1911 37),(R u57 Z3013 57)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,Z1182,(R Z2220 u123 123),Z3433⟩,⟨⟨Z700,(R Z4161 u63 63),Z700,Z700⟩,(R Z1469 u30 30),Z2373,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z879,(R u101 (R u65 Z1692 65) 101),Z2762⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1034,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4085,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1219,(R u100 Z2263 100),Z3488⟩,⟨(R u71 Z739 71),Z1529,(R (R Z2486 u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3944,(R u100 Z185 100),(R u100 Z185 100)⟩,Z905,Z1756,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,Z1103,(R u57 Z2076 57),Z3318⟩,⟨⟨(R Z598 u92 92),Z4116,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1270 121),Z2329,Z3534⟩,⟨Z778,Z1545,(R Z2564 u52 52),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,Z1591,Z2621⟩,⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z954,(R u100 Z1869 100),(R u57 Z2922 57)⟩,⟨⟨Z483,(R Z4045 u27 27),Z483,Z483⟩,(R u7 Z1149 7),(R Z2166 u122 122),Z3380⟩,⟨⟨Z652,(R Z4146 u63 63),Z652,Z652⟩,(R (R Z1340 u92 92) u122 122),Z2358,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z856 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z363 71),Z3988,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1017 u92 92),(R u37 Z1915 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z523,(R Z4064 u63 63),Z523,Z523⟩,Z1193,(R u100 Z2251 100),Z3443⟩,⟨Z704,Z1474,Z2383,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z884,Z1712,(R u56 Z2767 56)⟩,⟨⟨(R u65 Z424 65),Z4009,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),Z2011,Z3204⟩,⟨⟨Z573,Z4089,Z573,Z573⟩,(R Z1230 u120 120),(R u100 Z2267 100),Z3505⟩,⟨(R Z754 u111 111),Z1533,(R u57 Z2493 57),Z3762⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,Z909,Z1765,(R u56 Z2810 56)⟩,⟨⟨Z457,Z4027,Z457,Z457⟩,Z1112,(R u121 Z2100 121),Z3324⟩,⟨⟨Z606,Z4128,Z606,Z606⟩,(R u121 Z1277 121),Z2335,Z3568⟩,⟨Z788,Z1550,Z2571,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z811,Z1597,Z2633⟩,⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,Z968,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z487,Z4050,Z487,Z487⟩,(R u71 Z1165 71),Z2170,Z3386⟩,⟨⟨(R Z677 u30 30),Z4151,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1384,Z2365,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,Z866,(R (R Z1655 u92 92) u128 128),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨⟨Z535,Z4070,Z535,Z535⟩,(R u56 Z1197 56),Z2255,Z3452⟩,⟨(R u7 Z719 7),Z1490,Z2444,Z3712⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3936,(R Z163 u36 36),(R Z163 u36 36)⟩,Z892,(R Z1735 u36 36),Z2771⟩,⟨⟨Z441,(R Z4014 u60 60),Z441,Z441⟩,(R (R Z1072 u69 69) u117 117),(R u100 Z2048 100),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z579,(R Z4097 u60 60),Z579,Z579⟩,Z1235,(R u37 Z2278 37),Z3512⟩,⟨Z764,Z1537,(R u121 Z2516 121),Z3776⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,Z915,Z1817,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z467,Z4032,Z467,Z467⟩,Z1125,Z2112,Z3331⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1288,Z2341,Z3593⟩,⟨Z795,(R (R Z1578 u27 27) u63 63),(R Z2588 u122 122),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,Z800,Z1583,Z2594⟩,⟨⟨Z290,Z3960,Z290,Z290⟩,(R Z938 u27 27),(R u100 Z1856 100),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z476,(R Z4037 u27 27),Z476,Z476⟩,(R u7 Z1137 7),(R (R Z2141 u44 44) u58 58),Z3351⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3612⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z833,Z1605,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z336 7),Z3980,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,(R u71 Z1174 71),(R Z2195 u44 44),Z3424⟩,⟨⟨Z690,(R Z4157 u63 63),Z690,Z690⟩,(R Z1393 u123 123),Z2370,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z876,(R u37 (R u1 Z1672 1) 37),(R u56 Z2755 56)⟩,⟨⟨(R u1 Z392 1),(R Z3998 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1027,(R u37 (R u7 Z1962 7) 37),Z3158⟩,⟨⟨Z548,(R Z4076 u60 60),Z548,Z548⟩,Z1209,(R u100 Z2260 100),Z3469⟩,⟨Z728,(R Z1499 u125 125),(R Z2483 u111 111),Z3721⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3941,(R u100 Z182 100),(R u100 Z182 100)⟩,Z901,(R u100 Z1753 100),Z2798⟩,⟨⟨Z450,Z4019,Z450,Z450⟩,(R Z1098 u30 30),(R u57 Z2067 57),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z595 u92 92),(R Z4102 u63 63),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3528⟩,⟨Z774,Z1542,Z2560,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3853,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1588,(R Z2616 u52 52)⟩,⟨⟨(R u7 Z305 7),Z3964,(R u7 Z305 7),(R u7 Z305 7)⟩,Z948,(R u100 Z1866 100),(R u57 Z2919 57)⟩,⟨⟨Z480,(R Z4042 u27 27),Z480,Z480⟩,(R u7 Z1145 7),Z2147,Z3372⟩,⟨⟨(R Z647 u69 69),Z4142,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1337 u92 92) u122 122),Z2351,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z847 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1002,(R u37 Z1912 37),(R (R (R Z3024 u27 27) u60 60) u63 63)⟩,⟨⟨Z506,Z4060,Z506,Z506⟩,Z1184,(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨⟨Z701,(R Z4165 u60 60),Z701,Z701⟩,(R Z1470 u30 30),Z2374,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z880,(R u101 (R u65 Z1698 65) 101),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1038,(R u101 (R u71 Z1988 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4086,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1220,(R u100 Z2264 100),Z3495⟩,⟨(R u71 Z742 71),Z1530,(R Z2487 u128 128),Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3945,(R u100 Z186 100),(R u100 Z186 100)⟩,Z906,Z1757,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z454,Z4024,Z454,Z454⟩,Z1105,(R u57 Z2080 57),Z3319⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R u121 Z1271 121),Z2330,Z3563⟩,⟨Z780,Z1546,(R (R Z2565 u52 52) u58 58),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,Z1592,Z2626⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R u100 Z1870 100),(R u57 Z2923 57)⟩,⟨⟨Z484,(R (R Z4047 u27 27) u60 60),Z484,Z484⟩,(R u71 Z1158 71),(R Z2167 u122 122),Z3382⟩,⟨⟨Z657,Z4147,Z657,Z657⟩,Z1378,Z2359,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,Z859,Z1640,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1018 u92 92),(R u101 Z1932 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,Z1194,Z2252,Z3446⟩,⟨(R u7 Z707 7),Z1476,Z2389,Z3707⟩⟩,⟨⟨⟨Z141,(R Z3933 u60 60),Z141,Z141⟩,Z885,Z1729,(R u56 Z2768 56)⟩,⟨⟨(R u65 Z431 65),Z4010,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1050,(R u56 Z2025 56),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,(R Z1231 u120 120),Z2268,Z3508⟩,⟨Z758,Z1534,(R u57 Z2497 57),Z3763⟩⟩,⟨⟨⟨Z264,Z3951,Z264,Z264⟩,Z910,(R Z1787 u36 36),(R u56 Z2813 56)⟩,⟨⟨Z458,Z4028,Z458,Z458⟩,Z1115,(R u121 Z2102 121),Z3325⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R u121 Z1279 121),Z2336,Z3569⟩,⟨Z790,Z1553,Z2577,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u1 Z817 1),Z1598,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,Z970,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z488,Z4051,Z488,Z488⟩,(R u71 Z1167 71),(R Z2191 u44 44),Z3388⟩,⟨⟨(R Z678 u30 30),(R Z4152 u63 63),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1389 u92 92) u123 123),Z2366,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,Z868,(R Z1656 u128 128),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z369 71),Z3993,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1022 u92 92),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨Z538,Z4071,Z538,Z538⟩,(R u56 Z1198 56),Z2256,Z3454⟩,⟨(R u7 Z720 7),(R Z1495 u125 125),Z2450,Z3713⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3937 u63 63),(R Z164 u36 36),(R Z164 u36 36)⟩,Z894,(R u100 Z1749 100),Z2772⟩,⟨⟨Z443,Z4015,Z443,Z443⟩,(R (R Z1073 u69 69) u117 117),Z2052,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z581,(R Z4098 u60 60),Z581,Z581⟩,(R u57 Z1242 57),(R u37 Z2284 37),Z3515⟩,⟨Z768,Z1538,(R u121 Z2523 121),Z3778⟩⟩,⟨⟨⟨Z284,Z3955,Z284,Z284⟩,Z916,(R u100 Z1845 100),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z469,(R Z4033 u63 63),Z469,Z469⟩,Z1126,Z2117,Z3333⟩,⟨⟨(R Z625 u5 5),Z4133,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2342,Z3594⟩,⟨Z796,(R (R Z1579 u27 27) u63 63),(R Z2589 u122 122),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
