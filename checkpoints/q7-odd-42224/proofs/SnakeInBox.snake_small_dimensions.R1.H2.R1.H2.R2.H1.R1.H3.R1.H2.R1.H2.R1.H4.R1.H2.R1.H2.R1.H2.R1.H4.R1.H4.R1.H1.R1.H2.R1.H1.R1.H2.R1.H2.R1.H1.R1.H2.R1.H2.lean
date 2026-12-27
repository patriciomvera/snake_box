import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359011) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 17047224446) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 1925347)) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929636) (lf 909391) (lf 16980484269)) (node (node (lf 86321931657349) (lf 11543830572) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 2056439)) (node (node (lf 51131384569877) (lf 12886278184) (lf 51131384569877) (lf 51131384569877)) (lf 12953493657) (lf 123709890928845) (lf 115457138711704186634616894))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 17047249022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12027736546106338197510) (lf 108203214782563847118798918)) (node (node (lf 2214731785) (lf 3359079) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 15101206673) (lf 132507192058031)) (node (node (lf 2080579607) (lf 15033491552) (lf 2080579607) (lf 2080579607)) (lf 132503030833297) (lf 14564384921) (lf 974951)) (node (node (lf 990879889489084556) (lf 13087637548) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911211163) (lf 69825498701915) (lf 70926889525345))) (node (node (node (lf 581639) (lf 3211583) (lf 581639) (lf 581639)) (node (lf 12148088997) (lf 17047347326) (lf 12148088997) (lf 12148088997)) (lf 1679555) (lf 7315742763)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 90673421184014633310388236) (lf 8043744303020015894674) (lf 62129856913489)) (node (node (lf 10330320810210796666888) (lf 12886147096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 417827) (lf 14967087323) (lf 8523833451)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 140202699612319) (lf 3547567))) (node (node (node (lf 11342585993) (lf 3244363) (lf 11342585993) (lf 11342585993)) (node (lf 96218610196643) (lf 16644833376) (lf 96218610196643) (lf 96218610196643)) (lf 6241755149) (lf 68727060930605)) (node (node (lf 29139004465171) (lf 3506557) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 990909030104334484) (lf 132507124990128)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 68725718605853) (lf 14020102025499227553884)) (node (node (lf 10625756950164884652048) (lf 126456320278586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200686117023) (lf 106390194929469984315408416) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 14362894422) (lf 2617548835) (lf 2617548835)) (lf 1459208065340948484) (lf 15772442787)) (node (node (lf 1433745) (lf 3244383) (lf 1433745) (lf 1433745)) (lf 11342766245) (lf 1958095) (lf 1957999)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 1777753) (lf 2056419)) (node (node (lf 88521223397525) (lf 13892911144) (lf 88521223397525) (lf 88521223397525)) (lf 12953395353) (lf 123709890863261) (lf 140204578824415))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 14362992726) (lf 29140078338083) (lf 29140078338083)) (lf 14564335815) (lf 108203214782563297027211302)) (node (node (lf 5436088337) (lf 3539303) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 1728595) (lf 140203773485231)) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607889) (lf 123709622493337) (lf 16712130775)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (lf 1126004372998078634) (lf 69825364451415) (lf 3195139))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 131955623329876) (lf 11611185285) (lf 11611185285)) (lf 1925327) (lf 16040960235)) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 12544182333624451366932) (lf 62129722499121)) (node (node (lf 10330573015638421438472) (lf 13892780056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12148170915) (lf 14967070931) (lf 8255135803)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 9371950412022486253726) (lf 3162383))) (node (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (node (lf 783718705347707014) (lf 16644882534) (lf 783718705347707014) (lf 783718705347707014)) (lf 15906513101) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 48934106488855) (lf 132506990543024)) (node (node (lf 120407194837147) (lf 13892812828) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 68725987057741) (lf 14020102025498287898684)) (node (node (lf 106113677910169) (lf 139650460008506) (lf 106113677910169) (lf 106113677910169)) (lf 1144019871287591070) (lf 123709890961617) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 15436636262) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14295801989) (lf 15168209060)) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 12396644407632502292496) (lf 62129856897071)) (node (node (lf 117110136283269) (lf 1695751) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849709) (lf 53332287332377) (lf 1859763)) (node (node (lf 121506572230805) (lf 126455112319016) (lf 121506572230805) (lf 121506572230805)) (lf 105565197238424) (lf 139103053717661) (lf 1148555360443678910))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 15436734566) (lf 29140078338053) (lf 29140078338053)) (lf 118761216065732) (lf 1108012517094375590)) (node (node (lf 14026940557) (lf 3211631) (lf 14026940557) (lf 14026940557)) (lf 1053944579064422562) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 118208171532435) (lf 16912539772) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497287824) (lf 16711950553) (lf 1144050661371723990)) (node (node (lf 4228112407) (lf 138550008840236) (lf 4228112407) (lf 4228112407)) (lf 9224227823600260169882) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782947) (lf 123159664394326) (lf 2751782947) (lf 2751782947)) (lf 1053962173398220994) (lf 16846282987)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 130304007577765) (lf 119311307530389) (lf 111225898279995991998988336)) (node (node (lf 10268876937) (lf 126454038577176) (lf 10268876937) (lf 10268876937)) (lf 837768498751226002) (lf 16846119067) (lf 16980598971)) (node (node (lf 18144022470681) (lf 12886425658) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705583) (lf 70925010329633) (lf 3293455))) (node (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 103367511432038939215151126) (lf 974899)) (node (node (lf 102815008776339) (lf 126454307012636) (lf 102815008776339) (lf 102815008776339)) (lf 4228177943) (lf 68725718556701) (lf 139105000063196)) (node (node (lf 106113677893785) (lf 1695936) (lf 106113677893785) (lf 106113677893785)) (lf 12953460897) (lf 1013431976714698912) (lf 3375389)))) (node (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 2031811) (lf 11476983971) (lf 11476983971)) (lf 13758931077) (lf 57731273482311)) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 14027432081) (lf 110621361578709332567638062)) (node (node (lf 7822230218758660702340) (lf 14228185172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 119311441764505) (lf 8523800679)) (node (node (lf 121506572181645) (lf 139649252048936) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 2031823) (lf 11611185315) (lf 11611185315)) (lf 118761216049288) (lf 197919610052710)) (node (node (lf 11879587985) (lf 3375473) (lf 11879587985) (lf 11879587985)) (lf 59927477723179) (lf 14295916691) (lf 62129856946281)) (node (node (lf 963857191810515078) (lf 92369177608216) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959857203) (lf 1794139) (lf 8523849851)) (node (node (lf 10805829787) (lf 12080144436) (lf 10805829787) (lf 10805829787)) (lf 33539064438813) (lf 140202833862871) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 6912548903) (lf 138552827412566) (lf 6912548903) (lf 6912548903)) (lf 5436448781) (lf 68727060930667)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 1062946280693907596) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 68725987057755) (lf 16846250171)) (node (node (lf 53328528777241) (lf 13893058618) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405487) (lf 106389051217826615441096736) (lf 3277079))) (node (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241161) (lf 139654889193596) (lf 57727112241161) (lf 57727112241161)) (lf 1695823) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 10469212167) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 122610110882003) (lf 811091)) (node (node (lf 981886983952621714) (lf 139648446742556) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396180759832051734) (lf 123709890977949) (lf 69827243532351)) (node (node (lf 123708011454621) (lf 15436611686) (lf 123708011454621) (lf 123708011454621)) (lf 680003) (lf 7181492323) (lf 3522847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162407) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 1695811) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1859779) (lf 1859747)) (node (node (lf 9961593105864873607174) (lf 3539287) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920940888539839889416) (lf 1712335) (lf 15906480301)) (node (node (lf 99516339658901) (lf 12080021511) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 9076770979996205891734) (lf 2023651)) (node (node (lf 85837127537679366701088780) (lf 11274838056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16711688373) (lf 139103322218709) (lf 115457138711704186097745982))) (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 14227767375) (lf 1351717) (lf 1351717)) (lf 15503909063) (lf 108203214782563847118798886)) (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 16174948497) (lf 140203907735727)) (node (node (lf 5838675991) (lf 15435874311) (lf 5838675991) (lf 5838675991)) (lf 106114751733905) (lf 136903762043033) (lf 974935)) (node (node (lf 990878240020267148) (lf 13892943916) (lf 990878240020267148) (lf 990878240020267148)) (lf 102816351084699) (lf 69825498701911) (lf 1729453183866896480))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 11342749829) (lf 117661971955796) (lf 11342749829) (lf 11342749829)) (lf 1794253) (lf 7449960547)) (node (node (lf 1812111379) (lf 3539313) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 1744981) (lf 70926084202545)) (node (node (lf 10330573015638421454868) (lf 10201096216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 417811) (lf 14832853203) (lf 8523833435)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 11342651529) (lf 3260747) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 7315496973) (lf 62129722466349)) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (lf 4228243499) (lf 990910679573102740) (lf 1085498367919390896)) (node (node (lf 10404369013426501148690) (lf 12886179868) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674136010772) (lf 53332555767885) (lf 14020102025499227553852)) (node (node (lf 88521357631641) (lf 131953878499386) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 123710025212121) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 15033172035) (lf 2885984291) (lf 2885984291)) (lf 14295867589) (lf 15906660517)) (node (node (lf 1695889) (lf 3277151) (lf 1695889) (lf 1695889)) (lf 11879653513) (lf 1712209) (lf 62129856929895)) (node (node (lf 99516339626117) (lf 1572871) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 53332287348821) (lf 2056403)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 16711688361) (lf 139103322218653) (lf 140204578824383))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 15033172047) (lf 29140078370853) (lf 29140078370853)) (lf 14564253833) (lf 1108016365720846534)) (node (node (lf 5436219409) (lf 3178857) (lf 5436219409) (lf 5436219409)) (lf 129205167055019) (lf 5839167571) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 2031623) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 16711885013) (lf 17114783975)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (lf 1126004372998078618) (lf 69825364418591) (lf 3227907))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 16644735060) (lf 12148056197) (lf 12148056197)) (lf 1794243) (lf 15906726115)) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 130303739125925) (lf 12544200348022960848916) (lf 111225898279995991999184976)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 16846151899) (lf 17114833147)) (node (node (lf 14966841503) (lf 16644472884) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 1843297) (lf 3211535))) (node (node (node (lf 24740957888517) (lf 3342673) (lf 24740957888517) (lf 24740957888517)) (node (lf 1035920284480454790) (lf 138553901154406) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 29138736029701) (lf 3441023) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122169894) (lf 52232641470487) (lf 1007735)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (lf 12148056213) (lf 53332555702301) (lf 139105000063196)) (node (node (lf 123705863954585) (lf 1572931) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 1013431976714764496) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 16107044931) (lf 11208532131) (lf 11208532131)) (lf 1613957) (lf 129757540286628)) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (lf 58827026571307) (lf 12396716465226540220432) (lf 69826572574767)) (node (node (lf 6641530511650192507012) (lf 1105999) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783081) (lf 123709622509781) (lf 1728691)) (node (node (lf 121506572230797) (lf 131952670539816) (lf 121506572230797) (lf 121506572230797)) (lf 136351522816152) (lf 139103053652125) (lf 1148555360443547838))) (node (node (node (lf 11074183301) (lf 3506487) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552483) (lf 16107044943) (lf 95119098552483) (lf 95119098552483)) (lf 114362498449544) (lf 1108016365720617126)) (node (node (lf 10805715081) (lf 3260783) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 5839151123) (lf 9372026984762097385646)) (node (node (lf 711652314142883974) (lf 17046683655) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827363070096) (lf 15101272217) (lf 16712130777)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 123710025195735) (lf 3293443))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 1679437) (lf 16040943787)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 130303739076749) (lf 117112149942421) (lf 111225898279995991730552880)) (node (node (lf 14563877013) (lf 131951596797976) (lf 14563877013) (lf 14563877013)) (lf 1482805) (lf 9224371956933029675162) (lf 17114816747)) (node (node (lf 53328528793629) (lf 12482797626) (lf 53328528793629) (lf 53328528793629)) (lf 8523341871) (lf 53332555735073) (lf 3326223))) (node (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (lf 14832738445) (lf 16980517101)) (node (node (lf 46732801187861) (lf 3211649) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 103367511405016791359471638) (lf 1007715)) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (lf 7986470951) (lf 68725718491165) (lf 16980476124)) (node (node (lf 123705863938201) (lf 14228652116) (lf 123705863938201) (lf 123705863938201)) (lf 106115624206496) (lf 1013431976446263456) (lf 3440925)))) (node (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 16912449603) (lf 12013854883) (lf 12013854883)) (lf 14295801989) (lf 61029942616135)) (node (node (lf 1140957193) (lf 3228003) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 123709085556881) (lf 132507192090855)) (node (node (lf 7822230220957885309060) (lf 14362001415) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030833321) (lf 15101272279) (lf 8523800663)) (node (node (lf 720662262378037388) (lf 98967589650476) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178115550791936065562) (lf 9298154428528259072156) (lf 70927023841393))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 16912449615) (lf 12148056227) (lf 12148056227)) (lf 876621) (lf 197919610052648)) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (lf 59927477755949) (lf 14698602707) (lf 70926084202605)) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 6376104027) (lf 8389615723)) (node (node (lf 10805829783) (lf 13087703092) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 123710025162911) (lf 3482023))) (node (node (node (lf 10268778629) (lf 3342663) (lf 10268778629) (lf 10268778629)) (node (lf 6912532515) (lf 139652339056726) (lf 6912532515) (lf 6912532515)) (lf 6241755205) (lf 62129722712109)) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (lf 1062944631225090188) (lf 990910679573217476) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 92369446043676) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 53332555816989) (lf 16846119099)) (node (node (lf 53328528777233) (lf 116560715481146) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405471) (lf 106390194929471084095537184) (lf 3326231))) (node (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 663631) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 10470088732) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 122609976533143) (lf 811059)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (lf 1396180759026647062) (lf 139103053766869) (lf 69826438225983)) (node (node (lf 106113677861009) (lf 16107700336) (lf 106113677861009) (lf 106113677861009)) (lf 811075) (lf 6913024035) (lf 3178785))))) (node (node (node (node (node (lf 1106053) (lf 3375401) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 14227767363) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1613893) (lf 15772475619)) (node (node (lf 1187975) (lf 3162463) (lf 1187975) (lf 1187975)) (lf 10920940892388331929608) (lf 1695943) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 12080701492) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 9076798002144061472918) (lf 2023635)) (node (node (lf 85837127663781805736280084) (lf 13087604776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711590057) (lf 123709890928797) (lf 115457138711701987074490430))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391523) (lf 14228774996) (lf 24741763391523) (lf 24741763391523)) (lf 8486466157489704943750) (lf 108203214755541699262988326)) (node (node (lf 5435957257) (lf 3424615) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 132506252353681) (lf 140203773485287)) (node (node (lf 5838659603) (lf 15436144742) (lf 5838659603) (lf 5838659603)) (lf 132504104607913) (lf 15101272277) (lf 17114800375)) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (lf 138001260044443) (lf 53332690001951) (lf 3162371))) (node (node (node (lf 1237127) (lf 3326271) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (lf 1925325) (lf 7449960491)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 12544200349672429731908) (lf 62129856716849)) (node (node (lf 10330573011789929414664) (lf 13087473688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840803) (lf 16846135515) (lf 8523833403)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (lf 68723570745373) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 6198790635083801870468) (lf 3293515) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 14027432133) (lf 68726792233005)) (node (node (lf 15944596496389) (lf 3359103) (lf 15944596496389) (lf 15944596496389)) (lf 7449468971) (lf 1761367) (lf 1085498367919390896)) (node (node (lf 87421711769747) (lf 10469531676) (lf 87421711769747) (lf 87421711769747)) (lf 12148170917) (lf 68725987057749) (lf 14020102025499227422780)) (node (node (lf 106113677910173) (lf 16644522042) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866527) (lf 123710025212113) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 15033983072) (lf 6644097059) (lf 6644097059)) (lf 1679557) (lf 15839543492)) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 792726454291169416) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 117108525670533) (lf 1572999) (lf 117108525670533) (lf 117108525670533)) (lf 11216124826914795126800) (lf 48934106603545) (lf 2056371)) (node (node (lf 121506840682651) (lf 117659019165736) (lf 121506840682651) (lf 121506840682651)) (lf 16711688345) (lf 139103053717709) (lf 140203773386943))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 24741763391493) (lf 15034081376) (lf 24741763391493) (lf 24741763391493)) (lf 14564335813) (lf 1108016365720846502)) (node (node (lf 9731940489) (lf 3211625) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 6107603027) (lf 9372026984762366017742)) (node (node (lf 118207768879251) (lf 2031751) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320616) (lf 14564368537) (lf 17114783959)) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 3195205) (lf 22541129293829) (lf 22541129293829)) (node (lf 6641602578041397330052) (lf 138552693194836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925315) (lf 16846266603)) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (lf 130303739125901) (lf 12544200349672429617172) (lf 111225898279995991999184944)) (node (node (lf 10268893321) (lf 117657945423896) (lf 10268893321) (lf 10268893321)) (lf 12550824099) (lf 14967070875) (lf 16980599019)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583082487942) (lf 139653412798566) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15906480325) (lf 16980484331)) (node (node (lf 46730922074117) (lf 3473791) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 52232641372183) (lf 974947)) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (lf 99517749035156) (lf 68725987057693) (lf 16980590828)) (node (node (lf 123708011454623) (lf 1597632) (lf 123708011454623) (lf 123708011454623)) (lf 12953575601) (lf 8302034753247350751392) (lf 3277083)))) (node (node (node (node (lf 1597603) (lf 3375405) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 16107724912) (lf 11476967587) (lf 11476967587)) (lf 14295867589) (lf 15839297700)) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 15101206733) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 1695879) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849705) (lf 14564384981) (lf 1126035161941164210)) (node (node (lf 88521223348365) (lf 16644374568) (lf 88521223348365) (lf 88521223348365)) (lf 1531963) (lf 9298167940976811344076) (lf 1148555359906676926))) (node (node (node (lf 13221666949) (lf 3522871) (lf 13221666949) (lf 13221666949)) (node (lf 11342749859) (lf 16107823216) (lf 11342749859) (lf 11342749859)) (lf 118760544960648) (lf 9076870067985174806694)) (node (node (lf 11879456905) (lf 3285391) (lf 11879456905) (lf 11879456905)) (lf 59926672416811) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (lf 1466419) (lf 136904298930329) (lf 16712122584)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452519) (lf 131955757547606) (lf 3154452519) (lf 3154452519)) (lf 5436448837) (lf 9224444023324234498218)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (lf 792728653582860428) (lf 121510599237829) (lf 111225898279994892218925104)) (node (node (lf 10805780617) (lf 16644243480) (lf 10805780617) (lf 10805780617)) (lf 33538661834789) (lf 1810525) (lf 17114816731)) (node (node (lf 53328528793625) (lf 13087752250) (lf 53328528793625) (lf 53328528793625)) (lf 8523341855) (lf 70925010313249) (lf 3358995))) (node (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 16913465468) (lf 57727112241189) (lf 57727112241189)) (lf 15906480269) (lf 16175177933)) (node (node (lf 46732801122309) (lf 10200743943) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 103367511432038939215052822) (lf 1007699)) (node (node (lf 120409073868947) (lf 16644276252) (lf 120409073868947) (lf 120409073868947)) (lf 1396149972701069334) (lf 123709890978005) (lf 2089087)) (node (node (lf 106113677893777) (lf 14362869846) (lf 106113677893777) (lf 106113677893777)) (lf 565315) (lf 1013430876934635680) (lf 3490077)))) (node (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 16913031292) (lf 15235080355) (lf 15235080355)) (lf 1630279) (lf 57731273252903)) (node (node (lf 2214731789) (lf 3309923) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 132505178579089) (lf 140203907735787)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 136904298930391) (lf 1040503)) (node (node (lf 8117288054694580748428) (lf 102266124582956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124557991190806554) (lf 1826911) (lf 70927023841377))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 95119098552453) (lf 16913129596) (lf 95119098552453) (lf 95119098552453)) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 3441009) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90671650296583557193433100) (lf 14430134419) (lf 62129856946257)) (node (node (lf 18143619768341) (lf 98966247473176) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 6241869851) (lf 8389615707)) (node (node (lf 12819112095) (lf 12080242740) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 140202833862815) (lf 3514795))) (node (node (node (lf 11342520453) (lf 3162443) (lf 11342520453) (lf 11342520453)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (lf 7315497029) (lf 68726792478765)) (node (node (lf 29138736029715) (lf 3441021) (lf 29138736029715) (lf 29138736029715)) (lf 1062946280693858444) (lf 990910679573217428) (lf 132507057660081)) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 68725718605909) (lf 2072701)) (node (node (lf 53328528744465) (lf 117660227125306) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117051) (lf 106390194929471084095471648) (lf 3375385))) (node (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727112224777) (lf 647239) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 11274616839) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 9076798002144061571270) (lf 679987)) (node (node (lf 51129505521691) (lf 98967321215016) (lf 51129505521691) (lf 51129505521691)) (lf 1396180759831953430) (lf 121510733455517) (lf 115457138711704186634747998)) (node (node (lf 123705863905425) (lf 2031808) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 13060772241828601151522) (lf 3211553))))) (node (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 14228676692) (lf 1335331) (lf 1335331)) (lf 46734412128261) (lf 15504007331)) (node (node (lf 1302673) (lf 3211615) (lf 1302673) (lf 1302673)) (lf 10920940892388331913224) (lf 1827023) (lf 9298240007368015970476)) (node (node (lf 117108257235077) (lf 12482723847) (lf 117108257235077) (lf 117108257235077)) (lf 26941055115281) (lf 9076798001593970114710) (lf 2023603)) (node (node (lf 85837127663781805736230924) (lf 11274936360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16711590041) (lf 139103322218701) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 14362001487) (lf 29139809902627) (lf 29139809902627)) (lf 14564253893) (lf 108203214782563847118569510)) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 5838725143) (lf 16107044871) (lf 5838725143) (lf 5838725143)) (lf 132503030800529) (lf 136904298930389) (lf 16712130791)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 126458065109076) (lf 12148121765) (lf 12148121765)) (lf 1794255) (lf 7181459499)) (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292621) (lf 12544200349672429731860) (lf 62129722695761)) (node (node (lf 10330573015638421454856) (lf 10201194520) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550840499) (lf 14832853147) (lf 8255266875)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 9371954918371161129118) (lf 3326221))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 14832771277) (lf 16175177963)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 52232775720983) (lf 132507124760752)) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (lf 12148170901) (lf 53332555767837) (lf 14020088513050138345532)) (node (node (lf 123705863954589) (lf 138550948364346) (lf 123705863954589) (lf 123705863954589)) (lf 864796144299262110) (lf 123710025212065) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 15435874371) (lf 6644129827) (lf 6644129827)) (lf 1745093) (lf 15839543460)) (node (node (lf 1433735) (lf 3375457) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 62128917192721) (lf 69826572574823)) (node (node (lf 117110136348821) (lf 1597575) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 53332287348761) (lf 1859795)) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (lf 16711491737) (lf 121510330736797) (lf 1148555360443678942))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 15435874383) (lf 29139809902597) (lf 29139809902597)) (lf 14027366537) (lf 1071983720075411622)) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 5704933395) (lf 8855513644349823500462)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 136903762026649) (lf 16577781975)) (node (node (lf 6375596059) (lf 16644407340) (lf 6375596059) (lf 6375596059)) (lf 1126002723126591642) (lf 105785658228184424664121374) (lf 3260675))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 22541666164741) (lf 22541666164741)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 1925339) (lf 15906726059)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 97318390243469) (lf 119311307530437) (lf 111225344864161882050265136)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 14698569883) (lf 16980599003)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 53332689952801) (lf 3260687))) (node (node (node (lf 9887797121270329483268) (lf 3391829) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1035923583015338118) (lf 16644964464) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13758931085) (lf 15906726061)) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 103367511432038939215151174) (lf 974931)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 68725718556749) (lf 16980590812)) (node (node (lf 88521223381137) (lf 1572943) (lf 88521223381137) (lf 88521223381137)) (lf 12953575585) (lf 1013431976714764448) (lf 3326235)))) (node (node (node (node (lf 873787397950718084) (lf 3457325) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 2031683) (lf 12013838499) (lf 12013838499)) (lf 117111747289221) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 58826892337187) (lf 16174948557) (lf 110620845065368920025317422)) (node (node (lf 7822230220957885309074) (lf 14227767303) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607919) (lf 136903762043093) (lf 2023543)) (node (node (lf 121506840682645) (lf 138549740404776) (lf 121506840682645) (lf 121506840682645)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 1148553160883421374))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 2031695) (lf 99517413499043) (lf 99517413499043)) (lf 118761216065672) (lf 62129454243881)) (node (node (lf 14026940553) (lf 3309935) (lf 14026940553) (lf 14026940553)) (lf 59926403964965) (lf 14698586323) (lf 1974385)) (node (node (lf 963857191877664902) (lf 85772107743256) (lf 963857191877664902) (lf 963857191877664902)) (lf 434227) (lf 16711884953) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 12886376500) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3227975) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628003282983) (lf 16644751446) (lf 56628003282983) (lf 56628003282983)) (lf 7315529805) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062946280693907620) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 7969714099905612644488) (lf 138548666662936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 53332555817045) (lf 17114816699)) (node (node (lf 18143888220177) (lf 12482895930) (lf 18143888220177) (lf 18143888220177)) (lf 11732696719070832476190) (lf 106390194929471084095537232) (lf 3227927))) (node (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128487) (lf 17047683198) (lf 57727649128487) (lf 57727649128487)) (lf 8707854109071898083468) (lf 16175177901)) (node (node (lf 86321931657363) (lf 10201653272) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 103367511432038389123694614) (lf 1007667)) (node (node (lf 981871590655615122) (lf 138548935098396) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396180759832051750) (lf 139103322218715) (lf 69827243663423)) (node (node (lf 123705863938193) (lf 15033958496) (lf 123705863938193) (lf 123705863938193)) (lf 581699) (lf 1859683) (lf 3522845)))) (node (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 17046683715) (lf 15235113123) (lf 15235113123)) (lf 12027664488512300269574) (lf 61029808365639)) (node (node (lf 5435957261) (lf 3342691) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 16175079633) (lf 140203907735783)) (node (node (lf 1677910035) (lf 15033171975) (lf 1677910035) (lf 1677910035)) (lf 132504104607917) (lf 16711885015) (lf 7986798679)) (node (node (lf 990879889489084564) (lf 12886310956) (lf 990879889489084564) (lf 990879889489084564)) (lf 105015911276699) (lf 53332690034775) (lf 70927023743073))) (node (node (node (lf 319495) (lf 3195197) (lf 319495) (lf 319495)) (node (lf 11611218085) (lf 17046683727) (lf 11611218085) (lf 11611218085)) (lf 1695949) (lf 7315742819)) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 90673421238059478307651620) (lf 14698569875) (lf 62129856946225)) (node (node (lf 18143619768329) (lf 102264782405656) (lf 18143619768329) (lf 18143619768329)) (lf 483379) (lf 6376087579) (lf 8389615675)) (node (node (lf 14966595743) (lf 13893009460) (lf 14966595743) (lf 14966595743)) (lf 33538661785629) (lf 140202699612375) (lf 3522821))) (node (node (node (lf 10268844169) (lf 3195211) (lf 10268844169) (lf 10268844169)) (node (lf 88859811084653856798556166) (lf 131956428636256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 46730922074131) (lf 3473789) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 972894631594852500) (lf 132507124990160)) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 51133398294557) (lf 68727731888189)) (node (node (lf 10625473221738958618640) (lf 123157785346106) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117039) (lf 106390194929471083827036192) (lf 3408153))) (node (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920688686960707141640) (lf 778319) (lf 16980484301)) (node (node (lf 117110136283283) (lf 11275395112) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 8191327264458147414166) (lf 13651140118577370775602)) (node (node (lf 33537319477269) (lf 102265856147496) (lf 33537319477269) (lf 33537319477269)) (lf 12953493673) (lf 139103053766813) (lf 115457138711704186634747966)) (node (node (lf 123708011454617) (lf 16913006716) (lf 123708011454617) (lf 123708011454617)) (lf 1630403) (lf 1892579) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdea610c70509b5307e280842b0a0d307660988710ec9306e1db8b5c9833137c389836c982f018c21a4c158bf217ec5484c138aca131a608c6f5098d303e19b8bd2981b048408f8a9898170cdc1af4aa3876e2a8a604c35f168f1bf4263480b968e202a603c767180b21c42634c038a3e14025bfc1230e460de23f2c31d061e025a3f0c8d10fc11f063e087e48f971f2c0414a958e9629fc5278a2114822dfc205874b1442290453f8a4f14ee1d3454a870b0a56136a600c38b14012ffe4ac8a01071a29da197c32f07e52ff60e2817897f701ec16d47bb8f76202a5fcc38314ed2026468880897ef091c1b64bef8706280253fc74b14fe29da430c861087929fe3a58a7f14012b4e569886e94ff0e0c5f78a7e97d317340a14a7f8e9628043a5874d0ea227a45108a4116fe273c53b8be906721c0453f897901e60d74413889710ea0e344ac87730aaa161c5328511098e12ac52d8bf58a3e1cd253fca7f0ee52fce20284cc97e314c439a4bef8e962884520867f16fd2fb607784c897d710343064be9948228841da83b312f226cc53f86850ee5218e11682868f6310f43d8886297cf01ec16e4be584aa0f2c1bb47e3912e1f8a5f1c4130c212f7e1d98bde97c30a9c16d4bdf86722ad25eec5ff0e5e108c3184ba58e4e2e925edc72104b20dda5ecc03d007e0dea5ebc6890d1e18b44b84b7d96fa1db42358b7e979b15ec5e64bd581de0d8a43cc8e710f12f4e1e0835a97a311c4327845090871f3c45a8842979f02e404b4bcd896e13825e5c5ff16a52f26121841b0c212f1e33486de978b1a6c302862a978712ec27e4acd959a20da5e0c4b709b5239647288e7103d2efe54d88d6862b0c5404b4bbd8cce2eee300860c9773041c26f4bb78e121e425dac329062e025a5d9c4a3012d217605c82f3012d1e9e3d3885d08792ec634785a30f052ebe39c8762975b0ce41db836117572a9c3b14ba991a223725d3c6490d620bfc17c83a896fb1dcc3b786690cf22df25d2c42316be1c3c3184785895613c23c1c7850dd61e0a5d1c745072d2d6e37886f70f0107ce0f881f313ed21c646e87bd91a221c23dcc823104e1ee43de88dd10ea2d6a5d0c71d079e0de25cfc6f70ec92e76207860c97371a3c3654b998846141a5cbc6030c1d2e5642f843c8feb1ef43fa4b9387c60f9404b4b918ce627ea5c7c5b90e5a1e4a5c6c70b0a012e2e15183ae971304142c884b509b92d361ec8b4c970f168c3c04b8583722db61d583af037a2db25c1c52d020a055a5c0c74b0edd2dfe3a68b7d8e9e11425bdc3df07c2025a5bcc7a10aca17825bbcacb09912dd6392873496e70a8c16b4b7195960d825b7c34f069a005a5b6c2f7012d2dae2ff860c96d308dc1b64b67848e2d96340860e840717ac2fa81bf04052d8e236846b0ed52d863a5876a96bf108c397850296bb1cfc3b24b5b89961bd43b24b598e4e1ca42124b578e06183a5aac70107552d0e1618b430ec52d4e207861096a3005c1fe83ff08692d3e16a82d708ea01f25a6c3db012d2d2e44b88e096930bc40de8096968f1eec4124b458906121421b47f78f821fda5a1c8df102f230440b43138626025a5a0c3dd07552cfe33d876c967b12dc26e4b3b8f72224a58dc70f0c062c6c26f4b398956132259bc49f0dd12cd61e185710ecd1fa646a87e8963303fc58c4afd95fa21ba599c38b12a92cc65988319063627ea598c99f064a26b2597c939165b0e344ca4b2b8d021db2594c347075d281e5038016964f127c21b4b25871e2c8e1c489fc9643103c306870f09b52c7e48c8a25012d2c7629b852d14952c6e07c8016963312e406b49d593aa242400b4b178a6e148452b4b15864a1b9a589c7270e692c463be8af7111d2c3e2358772961b2a6c4024b0b838a05da584c3cf0f0120ae41588e70fb92c1e348868b160b020c21e87cb11aa217a267c70f099e1842581c5910edd2c063a5876c912b225c44a4aff8bb6236646c8afd91b6224257dca9f11752be657b88b8914b234445248358f8220d257bc8e711c92bd64528af391a223aa578c7510e292bbe2ff862c95db0704068813295d7168c2ed4ae9896a1402573c5910ee12b96475882f91a220ba571c8eb15c3234443e4adf896e1c5256ec1c30aa51b3e32b848b0d9d2b6e12c862295b319dc19082dd01621ba2414c7c110512b5e25a84fc8c3b0dec30e84f295ab0514410c82115a7236c3ef4ad18cae1d8a567c73f118b1bfc3b288c5159b239c46b4acb954a209a564c0f909721372563c5710ec92b1646286fe9587020c02a87c911a61f0a560c10f06d92afe39086230df60dea55ec123067e0dea55dc07505b91f4e42d87b781061edc3e94ab98ada176a55bc15903992ad6115835a956708641374ab18cae1d9a557c40509912ab633b82470c1d2aae33b860e95530ce43b3835d154f2a3446e4aa58f7a21d2551c33906b92a8616e82d9042a0ac254fc8db11b12a7625f87149143239c4504a9b91ce20aa54cc00301061ea446a87ca8f5b000c3d5c7ad0f552a5e19b835c952b15ec2c684509527236c4374a91800610f43d588cf10c12a3e227859a951b1ee44114a8b8e7e1d8a544c16f075d2a1e46d8820950b0e8416c4a8383f20fca226c44d002d2a0639181230a1e13ca53fc57f0b26114253ec25d0d22188a2b5c48d0ad6178253dc40f09b5) (ReplayFast.packedGroup 6 0x112c482890f869e0eba317c62f0e0618ca482c1750895240600988cc91ff1c4c1a688fb87fa138247bc03100f9239e33b82d891b727c4153800b13e20a8c15388d5802622ca469c73f175923460468b84919f1c8c66440179252005a463c921118d230649888c0917f23dc45f48b5925a22d2459c90d116522be48288ae919b246450348a7923a229a44fc925113d227647d889c913724d444d488d91fe2232423c901108d114648a845087ff01241ff48cb890a2d62464c047156510962428424884311f4210441f88fa107a210c3f70841107e1fb841e88a3243c2284015802a1142005c00b08a1004e0098450802f285400b48c7941a005a460ca1d002d22fe4a28016916b286400b48b393da005a457c9bb002d229e5048016913f284400b489d92ce005a44dca21002d22364c28016908f268400b444b8896005a1ffc3ff002d100620080168883110400b43fd87fa005a201c403002d1ed642387b4908b211c42247ff908e1ffa3f7c8470fdd1f6e42387da8f8f211c3e3443d911a10f2041c88d0105000e446800290b3223442c47af916a1eba44bc8b511651f3646787cc910b233c45747d7919e1f5a42bc8cf10ad220646a8b948f5323543d4484d91aa213241fc8d5107d1efe46987be9007234c40147e791a61f9a429c8d3110921264698852836f21240db40239092008a407c849101d206642488188fab23443ea47d191b61f4241cc8db1071219644b888085d72304175481b918222fa400c8c1114d08464738210818f239c06346ff91961bfa3fcc8cd0dfd1f5646486fe8fa3231c37f45fd913a17f23e6c89b0bf91f2644f85fc887b219421e42eb90360baa108c801042106de3fc81b6818f1f5406340838fa2020a3dfc7c901051ece3e6808280471efc01140038f66000a3d7c7af00051ed63da800296df112c5b74c5d99a2327a5a5cb4b18b9303601e8c0c90bf120442f4c1587f630525bec3fd16f92e9e2448ba6970b024c5c24b1b88062c6a561c03b158533262868cc897631e7c5d84a7d8e4229f2668c31f18fd2e9628f8ba497c319c45f04ba1867e2e8212fc03f04bd17f61fd85fc8d33120434c449388f6124a204c3f508111a5e24086968b6311fc2d845ad88fe16b22d7c47f0b5d015601d805480a700ec02944218082108220fc041083d124623d8490825300f40944c4b8912312a42ec48910b92d661ff8b5880cb010c03244a78906129a09cc045027104ce0228132826f011409b4ab385ea2aca136c04704d91abe24486ae84d3011c134426f808e09ba2e3c4870b8d130620084c08d5b122435646b189121ac2359c4890d65172624385c88b8b121c2e2442587fe109235ac4890d6909ae023826a826b011409a4c4985f231220a7c043029d2bb60228aec999f30443b24ccd8b7217ba665c72f084618aa664c4ab024613c260bc423182d1f3e3e78082992f15c464b4cc7867a0cec11787ac998b048c4ee47a98f52000a661c8dd0ec520f6424883c906f239c41b4b4981722d22660c603044132fe46e8766958b239c5624cbd86420c4404b4cbb800617f43da8847113d32e615183a8996f1d641d44cb5854a0882458c0f50f57058400187ab0fd5217e21e869710be23544584cb387420b52658c5450a821e4a5a3cb4706b932be238847305b132b6602876499571d6415383a88dcb119c23886e4995319dc30a4ca58eb219243278ca50f21327e64f8c7e994f086c38a496187860edc4b04ca58e0e0ea2651c3dd0f2932862d585a91609327e3ab83dd062e2ed40b383a707561c1c1a68c490f21327664e808283bf020c0ef8c9d8f92234c3fd4c9b8cee08fc30a4c998d4a1e4264bc3c301e6313a64ac487090617ca282c2590d1e189a27fc4ff0e0a1412649c7390ec9324639784230a092ede182830b10870f5c42180828f9f22d43e743ad8d3e2edc61b43a7875a1c341d34c8f8cae1d82646c33717b52dbe2a38c8b033601dc5b74c8b8a8a151c1d54c8993be27a42d189dc990f01d40cd4c858e72320e19b8c4e98d31ce43c04c5d98ba31a2640c3c907e531fe1ee83f298fb1a7c373459b82f6166a63dcb7b012e0c3c1f94c79809610da63bc42309f931d61af8c7390160a02638c3c9075131be096850098db195c30a4c6b8956131a631c41d18c5208e39c882298d31b9c37484710c921142633c5430a8213f2632c46b08ce10c2631c405086131862448487131228c43ca83c917b5317e19b8ab498bb0ff41ff843086270c8c189479781b20d723cac7970e021e52547c445151d2d2e24484830dcd21d643a8b4b0ed1316e37784c698b312ac2794c57889e165262ac04b0505314e2ff862a98a31bc43778c30989f208c1ae4ba98bfe30da411c82317521d92626c11d0b3a1402579c59d10462bcc3be4c4b8bfe180435a4c498ca60aba623c2430c1d311611982a305a9310e1518220988305ac0cf4c3f86720edc1b04c3d8962167c2774c3b8e721e743c047a591a61e94001484f919e213a61cc0ef01e6077a437c8db080a21bc2624c378e561a7c3154c35824607642788b3b8bb621f659d887c97a31c2c200876f0eda150c5e84c338cf21daa0a7c0b3004e053c0324c3186ba30be56584c6985b1cfc615c56d0ec9219e433843c98530d744108140984b14440778c24984f0d1c1b64c25829220841ae4c23866e)) (q (ReplayFast.packedGroup 6 0x2fa63d9885708412e164f3872512ae2934077833f170a2fa452c872302460dec127825914d617341af8223162617fc30884270c61173609184ab0a22207c41388790fc62a942e64be98e4a2fd25c2c51101de20b44198a930fc621945fa8a590956048c2e6c8cf17d2131a1cec33f0eea1c741e78b8514c60e7453885cd0e8a20b44178a8711d62f7c3bf89b119d71a2418f8bd78cee1b825c2c3cf0e8a1c7419f85310bde16743c088f1106a2f6c5898a6a873b29e451d8a1b125e2e14416839d175b2a1c5ef4b85879e1c7419f85cd96fe2f6c5d0837714b22eb4535439d81de0cfc1e787451a2a144438e882d10662a6c4178a8710722a4c3f18b8511d60d7c66687810efe089c11785a70b421a3444b839d0b9a33f21acc35913a227944ed893f19e2335c4ce833701de08ac1af881f104e209454d87e310362f5c675871d19f133be0058cee99f30f243b9876f07e6195c3848701060634041bd824f04b227846868cf913c61b643164d0d8a121cd2680c12317ea277267cc37b028a093c12c827913c21b34344862c97af33c44ce822b066e03bc1af881f153633ac5ed89e10e3a33e21acc359149634446718bd714de33ee51c87730cd219e4670874f0edd33d633d877297af25545eb8a610e8a1c7451c833f0ede1dcc3a6874f19c211a42f885f50b3a1e0428d88eb14ae20bc5bf4ce180163382676ca1506bd0e7604187cf10261fb414d81610739337e2d085a71609333602881dd02912f5e19f87450e3a2f5c478883516fe2f6c1bb8c5b94ae29a41278bdc97af1c743c0877f0b461a243478a5714d217fc6654b858ace076468a85110e3a1f74436888f18b615ac2ed85e1105e1684475877f0d1a169c2478b04912f05240a1805118190d6667a8cdf19f60d62108c2950bf608421acc35919c51a5e28e8ccc86b30cfc38e8697112e26941158359105a2dfc5ed8ba11232290c5d68a4686b3225c4d283b3144a0d4c543883906b23434073896a912f28946808cec8d2f1d1438e833f1a42348c40f8827153620dc57b87e3154a22545bf8bdb174224643c0877f023a093c5c28d250e3a246412a8ba10242047c19f8bdb16fe1d143ba83b317460e6414c8697112e14fc44587ed0b5a316c0b04b859a421d1438e833f1a46207c57b878108fe2a6c48c824f1742048408e8bdb16fe327c3bf8bd9104a205c4138895154a1f8c41b87750ee61dbc32b87091a4a0ecc115830907320b0c0ac806703422f5c0348b8518b714442e581d918b534964d38ba51355348e5ef89a30ee61dbc3a6874f0cfe33fe0058cfe9a431a043b94cfd895e131a66fccdf19f70f3c671ca950edd337e67d8383138233ac1c1833f0e8a337c4e28cfd16fe32ac6718d1f8a3a1cd268ec9bf0ee61dbc33486791a39337e1c187450e3a0cfc66f8b7f17b62e841bb8ce3175a271a66fc71d105e23ac3c085a319be338a68ec74f1a370054009800b115d33ee4f98ceb19f627dc19f874519fa2dfc68d4cfd8e3a20bc47587810b3a14c42f74cfb93e633ac4f8833f0e3a1d1467d89fb1a3a2f6c1bb8cab13f2093c3b9876f0cd219e4384874f001633f268ec71d105e23ac3c085a31a3727d466fc51f19bd33ee3a2871d067e33ea68cc0150026002c4594cfb9a3220bc47587810efe16742d186890d1e27d464f89f90a3e108c67d4d1996fe2f6c5d0837713ea345e5d689f891ab1dbc3a787730d0a19c44f88d01002a235268ac71d04aa1a4c1bb8d1395ca1dfa67ac9410706252c67a8d11879e33aa67ac93d19ea24ec1d9833f156a207c54d8af717b62544393876f0e121cdc54a871d0efe2464687c689049e18b2686c7730ede1cdc3a6874f073205640cf81a1005a11d4009811899eb252467a4d0b821603ec45a4cf193b233c2684c0ef06b933c66808cf099eb340467a4d07891a2c12682c59d083a13fa681c6450007000c409829a9a031dbc3b9874d0e9e1a140054cff802600544234cfd8cf218c4009801507fd33ee315870f09f933e65bf837706f22eb44ee4cf78cae1b5267ac76f0ee61d343a7868519e7005400988be99e31dbc3b9874d0e9e1a14677c0150026275244ec0150026227262dc0e90292050c027805119de159c2f084cd08f60fd466d8c5b06ed33be5058a2b14ca336c5ca4ced8ede1dcc3a6874f0d0a240600a890099b7095466d4b85879e1c741dc833f153620dc57b8b8507321e043e7815f111616b2675ca7f0edd33a6392879299cf2dfc46783c90b3a1e4a672c3cb1709338e4fa83831385338600a80131169337e655873499bb0a4454c4cdb84a2303266cc38312c5335e4e88cd5870626d2669c9ff07062732668c83310ca13ca5f7cbef139d33261c189f699571c043b74c9f8e4e1ca45294bad823a093c5d24b958e3a0dda5c2c33f04aa0a441bb86eb072d2d6639586a50c5507060e080d102712d5603a82d496831c2c26e4ab3854632dc00a4a21869e32ac0094a1d863a128405e4a19866e24741ae8a15950e20b2508c75b0aa52836300871494130d3c1a6844a86770cec19e87ac940f27b465782d908de13824f6c47108da1382482c75b120a0eaa4ddc757075126863ab8b40930b0c3c18e894492cf1c1c5aa4945969a025c0b383a6922b151c3ad891512630d341d749298e16137a490c71309c1247619b837892330cdc1bb49158eb6) (ReplayFast.packedGroup 6 0xcdc07785cd1a1133c63da885099df1c9c5cdc52b0e692676678899c93af0f7c357411b8f3e2e6a08bc117000e046a483c9071c5a2782483c9d313ba241c71549d38e522fd2483c38d127e0e0c4da8cef1c5e0c344ed80ef04b21c8419b89df024617341bd835f105a08ac549899d1b7a1554690430d84b21c8419b89df1212241c4e989d70a561cd43928729119627a464489dd0a1e048c1bd88311066200443284f10df212cc6f886230d2a0c340258e37881e10d2186c33706f620cc3f188310f7638d4141814701d608ac0ea81dd061938d61bd882b028938ce2b384ab098e13bc718ca9310f538be71689e113b20e2c4bf86371c32278a716cb13071a0e0c49f89b51c5a03bc29589da9c5b0e2c4bf8383136a38b419b838d127e2c4c67789df06be1c9c5fa852b13ba17344ed4e2d844608ac6888681133938ae1c5897e9c530cdc63ac25918e9389e43288269957160c6554e25954a20ca711c0ef1431388620d80330c2937c631b82590d1e0dec6f886229c3f180c11d8b529c3b0e2c4e84e1b83b2050a70cc6730eda2df4384860c9c2f11ac30a4e1195ca0e72677c9d91c2e1d3c3a68e1119de161c3b94e178ede1db42bb8e109c2b24fc1c689d09c2708e4124844c9c232764336867f19dd383e5df837a9c1b17fc3184e0b8a5a137a3ecc37b06ee1ebc0d887d902513826288833701de304c565835c980b03a42b88c05158d381e394851715ad381637784ab095e18943d48e0390aa107a193c2f5064d2dde00d801d16ed32e61a68cb89c030d3c0b583aa9bff2dfc6e288ce864f08641574315864e0c526fec38b13fd2dde5bb835e9bf70cdc63a4df9883e215c43047d38c46188412b87d2989b1f8c44a8143189a176a3e9c7d3083d37de37c8d269beb06ec0994df3893e10e26f8c801106137be02780e5029137b637b877e896312c42598a909bd70d041a187a89bd3103c3088de78e1e137a59dc5111676233a354c6a90f2137965d78afb95f61b326f1c7e11125378618f83f29bbf1c6c2d1877c9bbb1d8c6edcaa706b5376638d887915ee13bc696877c9baf0edc6b48dd5954e306a6e9c7270c6218ac6e8c2fd04d1347e3948d1e9b9f13246e6cad30289372e1238ca89b93127c29885f49b8f0e6406287ef872e0e6432081610fde219a6e2c86510652c4658885d6827b12ac28685650ec2235c46e88e110f21ef444a84c7027a03bc4e74b398a1a2ce26e1c72517e1370607d836c9b6714442b28db30ec136fe1a58349116936f62868c6a96f3144424781dd16f12c1e3218ac48dab1b54366848f091a2c1a09ec56509561c6c2d18c1309e204f42ed4dbb879e0cfc6918ae516fd36e62888c129a030cfc1e78bdb15ca34026dbc3cd07961eca6dac4bf06961c526d9c8dd0f7a13326d8c42314a136be07d81a49b5b17fc5564dab863a2aea50ec075143936a602781449b4f06a41bc4da5821603ec4664ac78e7e0ef45634be5867e2f926bcc33f024235e26bec69d0ea61e3a6a1c8811ace350c582481d844e1ea2186c7cb01061ea440e830d1af9368e1db89b69b430f3c3bf4d9f903a0c326cec933143e2c126cdc1d50242051a6ccc68d0efd365e0d683989b2b25bc07d810b118d364e2b78d918cbe1d826c7c47b08fe175a6c6c3f907ea13126c5c149099a013c2044d8989761c525ccc72f1731361e6c287ad10c7013c4314d85844a09441404cdb86ee336c1bc4d838c06100a6c0c6030c251d2637a87470e92116c4334d7f80ee00e26bec28704120a126bdc07b08ed35e61e683789aef28f400a800b00262302480ca25120133ce3a7874d1292002c6794d758ce61daa6b9c74d0e9e34626b8c307050d35be68c867913f5075e02881d7029135b6339867f002f28d400a800b0026005a6b5c74d0e9e346a46ac8d5133d35a619c8d089acf0f541e987ca99e725243a6874f19e535960ed85e090a71b54429848f0f95358e11b8be700293586140801b0509357e19f8d449abb155c2ed4d5b88f612043694d598802100c38a4d5788f611fc2ef4d5588ba13326a9c45b1101354624685630bad116e263845b0991353e1fc83f509912e1e3978b869a9b1a043b84d4b8f7e1f2c42587a9095e131c264845b081135260d481ab0f01327664e81e09a8f120423f877c9a8b0fe41fd8ac490a71b54366848d10a5350e349877e9a7f262469f4d418b3a300a69fc00b002a004c4464d3d8d1e1c643be4d3b8196046269cc4ad0aae131a69bc71b14ad34d6048808706612be657c86cc9a671d3433687709203002c4804d3194ba34c45294d1993e23462698c4ab1a4d2276005889c9a5f00f401d81449a5b1074344862a9a5719fc3368d1b937e346a694c8790fb9349e28880e90ace131a692c309133d348e3a286969a2317fc3074d0d8022002408a4d018e8a0e72669c62b0c620bf43584b87884617fc5ee862b05fa1ac413486490426183a5c2c77d14772b8c27748538d1a220234bc71b170d0e7638c868f0efd0d661ac8a4d125e28ec4ff895713ce29d419f8cd301de0e7453c8b8514c61a5c52c87230a1a12ac0918cf91a120ed429d837b04b229ac2988b128a77048c255850d105a20cc54987e310ca131c0a28143119e14ec02881ab03c216bc42987fa99f3048c391833f103e209c54d88790fc62dfc1bd84f3028a0f341e5825900a2))) (q (q (ReplayFast.packedGroup 6 0x21dc54d88790f822dfc1bd88cf028609740da8f1381422b0a75bcf110e4a3bcc52780ef066e088c3948a5b02461c9c53687170e0609641bd882d0c222a4c75b4f118e4a3c02787c5410b913bce779870508363c2c0198f0d8a56137a785c70316a53bee15383ae9de71c94779893511963bec295840f086210d4784c0b700c93c1e338876c9e0b1e843b44f038246143c70d4f019df2256240ec35d06b603c440e4eff8dea2a0277ec6570ed1300660089989df71c9477cc38d14013bde3828ef5881e137a779c72518013bc652080150026226a23bca4b096a295a165c073000e00dc01482c505960eac05e8477031a05da777c3d9075e08541574eb18b4637fa482c175069e0044003844f120a3ac41d74eed92ce0ebc1ec82ae9dd71a0416e4ee9821a22d26fcc5a30b4237e25ddc40f17753b9e3a68ee58cda1db2557c5f70df22abc3084ee3880a195c6d94ee18b261dca76fc76f0eda3b762bf8d2a9db705ac0d14ed98e721e743be4ea98dd23aa43734ed78f4227da37fc4f310ca1bfa76ac4ab0ae203a46034ed389821c52768c07103353b3e3c8878f1d9b072c2e24ecb801a001400788b29d9308fc4cf4ec7977e1d82544c2af15113b1602e841308653b0e32b860c9d830ecc4d84ebf876e0eec4cd4ebd809610ca75dc50b0aca168c39c88dd112623ac3b085d70d7a377a61ac4ab1869348e1e78d2290eb03a42b88875098d3ae6074857119593ade2028b389d271d447494eb58aaa1dba718c5110b462bfc71887849d67137426d80ff07f93ac617b82ae9d5f0f7c35187908d8b1e8439c85a31d5e377c36286bf1cad3abe47488ef153e22543b086c90bad3ab634086149d571224243878e9d53192435a4ea781b236ca61ac56718693a963938c9f0a1e2972751cea31d4a29142878a429d4b14442868a509d47252c4a7850b12992df63398b7d0eda1c243094ea1820a14b42714e9f8c0a1a6c31a4e9d904e2a3455288dd199d3a6e2b88dbc9d3303cc073894a9d2f15b446c4e95878627fa615c73918553a4e1a383aa9d232a1c54f835b12d31bdc3b3489d92d22272725ce4b0bad3a3e37a877c9d1b28e4336867f19c12f3e0dc8bce9d1728e433c866919c13a2617b82fb04413a1e3408b009b131d543968d889d0b0ee41cc4e83802a004c005845106a2356260cc41118313226644837a9d0330443b0455b8ab616842ed4e618d1e188a170c72b05c115862b08e6085c31aac1ef879081570b842f085db015606d43d940e181c20d7273fc593186538560fa8e149cf71a6c3028cca9c4b1a6c302862c9c3b0c6c5f34e1583ca025a66bc19f033611cc03f4cd58bfe2f746e88cca976731f456a8bb293af150465889d70f1d2b5634f872b0f1e072c3c845df814a02842ef49e5861a27924bfcbdb04b21bec311430d861a38744bf4a99896a145c26e49e78e7619743b149e38a1a048c19b80ef15aa342230dc1230f8220d40a381a916fd0c364e88cd5061a278430d8cef13b5241e12a82511531186e70a89e30c360c344f08727120e279c66b8bf113bd335e077850d0956048c3918c130992173443b835f0f823226139814497eb072409949e393ba0c344f089098e4e2fd230dce7b13a10c364e88e15120e279c3908259061a1424298852b0a3e277c4ed89dd19aa1326091833715fe38941bd430d84b21c844e88e1504e204ec48389e712120c3431b89e30e6a274c39288cb13ba0e0c4f48633024626d439c89df19120cdc287879d06f620cc417886511d613d430d877c861b335c4e9833704b21c8430b8e1512122774212812306f620b4549830d13b612ac077850d099238d4590c405009610d2186c33704b23854390837b105a2a7c73f89e3120e279c39a830d0e0a1c944f4879b164225842c28a7a9cff0cdc12c87210c2e3854138813b120e279c48489d313ba1094091863306f6277c416850f15262bfc18689da9cfb2a6c450837b0c4a047420e85029cf70cdc66a4e798e4a0eb273bc5b909fa13fc38584bd0266071c3c949d586920d2c4ea4e759c6236f2739c4ab150139c628885650bb539be6f587ca9cd70964735839c8c6714c424f8431086e00ac03280b3016a37242f9854116950eb634f83ad186e18cc30382fb04d139b637e84f29cd72b941be4af995f21dfa734c1451ccf037c07687a89ccb37ac1bd4d138e3a18c4315824f0d12344c48c4e638e0a137a730c73d0ec9117e3b2876308be15644304e5f8ec22a7c43d487d90fa175a72ec5a50b3e2c12617c0ef185e238c46e88290f7a2d1a617c0ef173e1d9468486f5185d396e3cd8bae96431ce43b28baf0aaa195c5904e598cb21cec3b1468d8d261a345824cc786c6331c1ae4c1d8956159460e4aff895603bc60948d995fe1d92158c8d90ec908f611e807705ba0b5432782b09573076455c4af595ea189a72bc76111b2175a43ec87d09dd39563b88e538e12183a483c90713a1394628184fd0392393e06481329c5f20cc417886511d638ba57ecafd0bb5393628f84249c972bf42624e458e823912724c4ab09dd391e25a84da9c8b1d0c5824e438c0a1c52720c57b09b938fe3a1877c977310445dc4d07891e341a71ec1230a1e2dfc37e84f09c7718342328e398dd21b7c17986b498971ba436f82f3189538be27886f50d2d38b620e84f49c571bf43778cda9a43) (ReplayFast.packedGroup 6 0x28e24d1c72d1ced0cae0ff8c94812b37f41388657146a121422384491ada19dc78f89a3012a290439c8f9d13e226fc11583c1066e0d6c54688dd0ec61e7479e8a2c812b02540458483090e12243ca86e707da0caa7cec38313e11156242809509121c9c31584550c0e09a27cdc0c106f537f66fe898898a71214244872718a537f66fe8a349f331dd41f44f97871a25226fec48309122c544f84ca3870626fa56fc4870912328a498c343023e0dea359c83910591a9e2c9857f002913e63538dfd09f20e2c4f844f987161acc27c8a008d671d4449886b31cea2b7a359c7750ea20d3435b8609055a0ea4359866d0ca939d62c9867f0ee124c61c2834d0e061c143928e7507163e6411a89311d1219fc33683e91f36346273ac72917de1d447cb843f0892111c4df89f1145a28a42d18f790ede24042aa838d129203bc73a88ce9f37072c2bf8a109f331d441a68967075205bc1568f67002924c630189309f2f162c3b746b385fe1aca56fcab30ea20e141a68009002200540b7857f075e3d9410f8adf071e046227cc7511f2e2fbc1a680111ed23de43b6876f0afe005430486490e2a1e3c26084f90e693e5e5f78489090e1e3c5204bd18a4e3812498c2350c1d1a9e35b86070e4e098c22a862d071627fc3938607069a003c00487510e2a1a9c7b486a50ede2f4448a80148d4f1d441a68ba70c0e0d3438587710a86164c00a82ad1262195435383a902ce0fa27cac1b102853e4e7c089fa9f230bbc1364f8f953632321bec5e30f1d0dd61be86f106e92e2e16a822105de0cc2559c2a31566003c0048b8b1eed3e361c68a6e9f171c9c3164f8981de1594288876111c6237441487bd18113e1e41081429f0b0e3408c4f838e36270a7c0c79b14013df629b83909ef71bec37683768f871d643ab86b08f4b1d443b6405380a61e943e14f7181de25527b5c0d903352ace0078009171601ec7b88ab28467098c1194a0785463dec65c800f00122e2c559870b1ed63e047be8a069f033dac15183a7031227f415183a702ce003c3f283f29eff09c41c94f7d930a27f27bdcf71001e00245c582a31eed3de63a88b029ed70d34151800f00122e2c2958f6b0e160ea47b88f7784723db416d4f758e721a5a7b6c66f1ed93dce19b8b7e9ee30a8c007800917160d3403d8075002a2d345c9860912621d640e183e91d120bfc16986549edf1a1433880149edb1a0c00a4f6b801e00245c5840f0c0608e426d86130b1e19bc00a4f698e963d9e3b684710edd3d960cf81a3015e01fa5cac3cf1729315e2228c56973f2a1c54f8b9f06b903c6078833a9ec720841b14f618d021d3c3b84b8b82de1d6c5048b8a98f7068403a8c7a9ebf14ac53d4f5d81de131a67ec0df19f91af63a185a10efa1af42eb49bb87ba26ea7adce1503123d661ec83a69eaf1c945cd4f558aca375a7a9c41b12413d463ab8eae9e9f1b9c23486e09bb7376c5d74f4d855a24c27a5c16f03413d262b284cc9e8f08ec1b64f458f020ba43be4f4383ba01440a34f418eb20aae1ec82ab07513cfe1c6838b0c653cf61c686329e772fbc5cd4f3995262a7c7404f3795263022498c75912613cd6333860e9e6713643064c3f8e7e30fc55387669e630a8416a4f2f8eb63cb60b783aa996f193c65b4f2b83ea01c40d24f298e9e3c9e2bf876e9e4b19a43b64c6f897a31ba791c22f044e1eb2790c72b0c5e18ac384860705c209a278fc6750cce35da621cb5b17b508ce1a686070466310a78ec6a30dc13c6e0b781a29e330a9c335869b0ca93bb62b380f30956142c6184e6f8eb2193c1d84a1182de284271dc70f0c1938165f787349bcf379c3064d9d973a103c2968de69ab715ec3b54d438e3a350a6abc3f91aad352e33a8e3a9a0f1c046834c358e4630d24ebc75513ad0fde1fb8d9c920b232c39a4869801a241222ac485091218ba199c5650f3a1ce43b288d715ee377c285887909561c6c2d184ef11ba1ef426288e1112a1a5c17487850362120401e85db0bae02a43d98857084211543df88690d1e124a196c32d01120cca6a3cd4f1a95350e6a38d4290a71e7c42946d59ab61b526abc6f91c0902ae6ab80aa8993143c2644e5d807639ba683c7071dd930d62888c3493af113c4eb468d89021a3223dc47b1a0d38f623f8e5c920f00fc4834e2b87f238aa6fcc7231c7925fe390897e9be31c746f84b7781ea2dda650c47f194137963cd8de4970b1c6c5c24cdf88fe337a6cec47f1bf130762858c1c875b1cac1d6423d801208f2258c3f9096128fe51f8d9c95670d345594c2d877a30b270ec67d1c392bfe2888afe943b080450e4211868a084247fc34f11fd24163ad89049b830d2c6e04f178bfe2faa78ac67517d5234604388d09e2319cc5b54da5821e3692726c66d1ad92d663028b5899ff268c67f4ce1947233824eac34713a923de0248e4c88df11bc47b48cb8092232a212c04908493bce0d2819f00ee05ac44d4ef19482002c7784bf38e021c0c6ba86730aaa2fcc3064bef8e4a28045f78eb7871626625f7c72514022fbc7798a4f0e52296c78881230e4e29b438b825919da0e0c4e74e6f80a2013c7374ced866e03bc676837a8ff32dfc41a87f897df1c945f78f110e4a3bcc52782230e52296c3938a6d147e1c5c3818eb71e2a10143084f1581de0cdc28681230956373c5f6801b10da)) (q (ReplayFast.packedGroup 6 0x39da7e0c0451f7f1c8c52b4fbd8ede3d9c2bd8ce09f7719cc3b64fb98d3e1b7a4d1c423134537766a6899e989f10442714a3989861bac378840f1bba29a438f8a5708ee145451c84df0aaa03646274ddd8dd61bc42ff8bcb173a088c32b8ddc9adf27ec3348d6e9f6714547d98fb78e4229a27dac04513f93ece2ff8b9d1d1a12dc2bd8a7a9f4b011438e8a7695bf15943d08ade9f47059c2e24f9d94ca162c4bc4f778a821e3a518c5ff047e1842022cfa30a12011437786f11f4a03bc6848827154a3ddc6098a309eef3ddc7d14a319f4a03bc7d185090de201143778c310aaa28c44e98b811f393dde28f85311eed3e967d287231f63274c5214faf842609a27d6c82915693eae5c089fe9f531d2c3c74fa78d3e18b27d2c52b1f471c5c39a4f9f8b1a34627cbc9f50e3e27e27bbc72314a13dbe3a58b029edb15542ee4ec98cae19847648d109eb70d3c4634bf597ea13f279ec40f1c763d7a518c71d1462299438b8bf094633cf438e8a95008a1bbc3788a31149e03bc2888eb5186128c638e87210e4629b45188a5a9e7b1c743918a5b1a3e1c7453c872314b61c8453680450dde29947048a31149d1a9e25a8a388117022c3534ab381162aca189c08b06253a0e0458f6e9c63022c7b64c7b811631ea711c08b1eed281e0458a06979f022c5e74b7d81162df270cc08b1d052ece0458bb29c2b022c70a4e118116386218ac08b0629358e0458d628017022c00540138116004a510c08b14411f9604587e4930b022c4c249458116251200ac08b00292d260458b489727022c5c94b7b81162dea62ec08b18b932f60458cbc976b022c5da4b6d81162db25a6c08b1699025e04580969bfb17fc33b8b9c9b4727946d189fe808b01141c589d315052e9639089f895071c8c4fa49358afe3462473c71d1401011671180451f460f04718404793660f0453c40459c4601144f283b71f45011638e80450eae37f2022c13b06a60e4438e8f3d126a388c7088fa3078601147cf8721121225c2022c13b06a60e4465c8e0111ce011400280470e421c8c44f8ba5114d239e0458e010e2e1e4c3c88cb9088a3e5c47382a11c2a317463f86af05920b1468848e7811601ec22186eb074e261416a82d911ce32bc7d08f5b02ce2a0c11186571c2a171435584e50e42299c52e8a030f423e227d1cf9d0e4224245354fa180f60b546578033034924d609d83530722388c38e89351e7b0f746fe49358e2e32e449a87931e7a15342df8cb10b820e9c1d582a1069e3e741e18f9f1f42001439188a69f43022c70a8c7a9f3f1c8c4b64f9d8e46296279ec08b0e2e1e4465c8a211e7a0f0c7cf8f9d000a114439086a5113d3e7e44e87210d4a25c27cec08b14421c5c3c98cb91f2e002c03b82a7194a261416c4f9781161c84391889f114e0b842e18e150fca31fa79ecd770e421a945354935811632e438e8a79126a0f0c4bc8e01113601dc79e8ef102de0e9c1d582a10e2238540cd8033006a184279ec08b0e3a32e4700889b00ee24d415389851e33092416a4eef93fe0f044cf4eab8d06106273bc10d082e138a20cc24908321852717ce9512c5388e7178e2313ca0ecc718c7210e4626ac48489a69c471c7409d835307222a543b68f670ede38441ee808b0e2e329465880151c4538be38e8a951655388e009800b08a2100c04587171962002c390889f07fe374a708c71d1bfb1c843918d6594da242452d4d438116322c009800b08a23562651c963076a2792630c4db006a1372629c57b0b1a33825a2c0350062068a56fc0931b7129062a587149047208c1ad4a3d8c0a1d6478c4a398a2a29ea51ac74d0e9e3382518c517162528b6565835e945310147614a2594ea298c28e8a589407294c54c8a4693e31d443b849d994d22f7452b4989881e138a4a4ca4b12ea164453a49118b4638ba438c48f1ac920fe07a87a88a7b0efc54b44ff8f6a216a045c08b1471122632c8d42811727c41c5808a890f159461744858246388a045c08b1311120e32f87688117022c51c447980ee068a22ac65f0ae61da2224c90706f5111e330876283033bbc1d5417f830205fc2ed40f181e20d8a21fce1119190f1e37a8d3c84333c8c43040958476092c25c8400811727c40458ca2812721c43b0408b93e23e5c0498489011602542988a2c812b0f3c38e8095122211e43cf821900a2359c41f851f0a5628a451281230b4603bc61a85cd1a4238c4605822b078d086638e8271087e086409183370a1214ac12c8a2501de38d221fc51f1451022e09d8271090a022c241843100562d1210cc4551461050610c8268812727c42428093090e0504394838d087e13fc27e443f8a3e05060a08949071a27c2195cae5176105065148141145a12242d18095066e2dfc6ff882f144a23ac6778bb11461050651489f1088e11242418487087e0cac4a4833716fe048c41987e30a6217cc0e781f9113a039c0a0804b1689122604a8a4117de3aac3a58a3d09121e846e18a2c891327c45208adf13b22fbc755874b147a0edc19b8737090e12243ca83c904e20254501891108f2314c630882d150e20e454f8a9706b60e643b187651cb2007c06182270cbe14f454844ff89fe12f40994095812a28d424184890dbd0cae29a832a805700ac0324d6d84560d8a64ac247184d2e5612c8374937f0cfc5ca4095812a) (ReplayFast.packedGroup 6 0x23ac6a887830f021d0c3464129895612bc0945057838605da631c5d7098a40242458c62a0ab1d144df8ae50f012a761a78a9c9ad71dbc7b3876d0afe19a44804d1d9ad6347268dce7f0ede1db42bf86691a35414e1a7816b1df6004a3f5c7eb19192f863a88d4d0afe164c03b824917c2002a3f5c68f105e23ac3c141bd85ee06f20c1c4af1861027e2b380f31812131c3f587b3095e076c0b185e1013e060a828c259137d413e6f6837696e708dc5b9504d86da412e11d824b116911e608084789aff016c6bf504988461cbc2ff8b87207e404a820c0f720813f7e2bd8fde96cf17fc5b35047870e26da604c0f31812131c2578f22a08b03cc54b5043807a00fc1ba50198bb640642eb4c51820231425e7cab3121a4104459824900ee0b6c16e81a503460a845e75041869e04b47e044ff89fe10820dec1bd07d135ae2c98d6a80030004094501182de404281fc6310c56084c6e8503d868e2bc281dc53713f934fe3b78f670eda15fc3348d3ea0731a043d2503782d6380438580d698872a6c57b8c42a06b021c1f4500fa01e0db27e0c4bd1f8135fe20982491afd40ce2858a4aa063228457b86230de634f21e3c3c709e140be08388b2a05b018c71b4f6d820e22d2364c6570d923db44f8502b954a23ba814c4a3086d390e72184dd1f3f15ec7cf5027836213c280bc54f098103c60b3901681c303c419e80e0a04b2e446ce5023881e10c2810c7d51075407e25980c109e538ce0798e329f93040407b88c691f7100447d41e383c63f2280ec0f31dda1bdc60e501b8cee32f416e4b47950e2a4c5a350198152077a80bc1e3033540562c98ef09dd3010c7744c87801a05ac6438096a02719cc30750118afe067a807c23b049622ca806c5a314b1402e2b380f318d503c679180f0a013168c7244be988fa2fa2803c03d0082316448d40f181e20d6a802c59300f20692801cf4510be1df274bc7391d2d3ffe25b8a109b8f2b2c1b14d979b2e371a721c74d1c853f4e07f81111ab134de69b8a769f0701147c189ce9f8305ac06b4fb7a0061e4a64cc00b002a3f4a63ec7530eaa00525e1c10100ae07bc0ab49dd8cde184a022cfc1008a3eda119c4a318f901167e0804512aa1c8c58b8fc113ba1c7453b823307c201144aa872314ae1c5c2ff892d08463ffc6658b59200e1e345e18ce084671c5c7e0871d14ee326402289550e46295c1198ce1200a0534803c423081a10d2119c7550465401638b8fc10e3a29dc64c804512aa1c8c59285ff14ae185c4ec8b5f19aa084c25d8611081a338264cc7531931400e2e180968cc7198c03682c2a0030ca43744fff8bfe2f74665805f05fa025a7fec3c312e93fee1db89e49ff31d5c7004fed883607ee124861283d307ec0f480969f8327741c680451fda0e3448480451f8127764ee89fc9fef19d47fac66719c13fce3aa85bf0f1d3fae7f589749aff04046bf4ff1848608d445a4b65847e2d925c4c6830cde338228cc51917113fbe20686109fdb1c844a84fd3802622fa7e4c1ef012d3f06391894c9f7f2dbc50849dd93ba2a0c38b8fb58a461cd27d6c74b0f213e9608080f7116931ee2728565149611dc28c8c7a9dd3017c04b4da395f61d8a63dc5550ada1374082897498a303dc45949dd808a25024d1cfad11c508ce2df8792808b01147db82330e3a011453b813b1f7e146c4d146f18aea2d2a377c0fd1dd11bae1a98da2893329641db89dc847b29341db89da846701147db80451f4a3f0452580ef14c214447e4823318a215542b2876f14e908ce7da80451f4a3f0452580ef14c214447e4892d0dd61bbc378823d14ea3f4c6dc83b7078225d443b89e5135e20a41ee82331c020c641af88b5044601dc16a82a11c2a31fa11ec0450e2e1bac7d28fc1149603bc53085111f923ed43918a5702760b84496835308462d6424c879307c20f745bd831313ca0ed41d98975135e38547f5823d00ea31ec69d81a4893324b42e185bf012e33840308499086611b45874d05823a34127f5c57f0b2633827f4c66d0c253f060228fc11f6d3f9652b871f14d13f067f28fc09fcf15f46704fe58e2e04ec25a85150846103c72884de9fc71d4c5064fe189ba109c2704fdf8b1a3f427eec16f1fa13f6e20a86109fb316342bd8ef09fa71bbc3788fd28dd71bac7d2804502761c8c52b87210a36268c5344fd7876a25da7eac00b002600544534fd38ae20f0c6184fd18026002c00a88c69f9f002c1264fcb877e2cac4d244938926175a20ac41b082a1144009801507f928e600980150016227a375c0450e3a29dc5308a3901de14443758fc98dde1bc43a5875714ea27942b283b718611bae7da851101de1c740228a770dde1bc438b8fcb14ea15946dc8c3110ee1ef41e0882911ba26bc1af82230dd60f0c1db87a112ea279453783dd1ea232e47e446eb8e3a011453b86eb0de2375c64b89e512ea0f7465c8e010ec222d432b8fcd882618527e5cfcb1d6a31427e5c76f16022cac74689af0afe0efc4ba4a39808a298451c8fc09f9338046f088b5000a38527d9c6030e293c8620a86830c2928e60228a4b096a1c7453b8fb50a2a3ecc51c8a6f1f6e108c34f8f209f8f3c546704fc58652128c5a54a39808a29d43d08a39081e0f0c1db83c109be25d44f289af021a03f450388b49f6701147d94fc38afa163c6704e778b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x17840d8801b091e0f4c56146c591da1d441df899f1d5a1a045b28cb908d62d5c36244f98ea2088c486822b133e1a046a68c390c2a0d3c2068d1685db1d444fb879f0d6e0f2470082ed09f22602176c90d04560bb44cf893515662f824f8c6851a31046e1ab89f7128227cc08d89fd0d923fa208dcf33079227dc4f98a890ace258c4fe811b15ea260208dc9f313ee2a242b389630aaa3ccc5fd8d3313ee1e7c1e48357128203bc3a889f11a9a19fc68c816f07560e9c38883350e260d34624835f142216742e683d507a6046c4fa8ccb13f12a264fb879f1e660d5c4f989410a2203bc4fe8a8917aa209c55284c71b7a12a44fa87291cee260479b83c915eb0f3c27c89d0951327dc3cf89f3128227f4077851118aa22443ef8b9113022a244b181d90286176c08e85a313ea1ca46a0882718152a261e489fd09f227441d9899f047e40641ac44f98eba1d4470084f911662bd4121893515121dc25fdc3cf13a12e461a9827107212d164fe89fb04462e445ab86150c1e1cd42168c4a86b31a0472a42ed84461d74138822b133e35343408d331ec21d4468c835917f62f9c17680b906612a263a8866d1a9a19fc68c816f10d222cc5448711168a1842544c66d0cfe34640b787511a9a0ebc54482f70755406647689349e6f3cdc4b149358b2624d2651c68f0c6e1e7c436887711422bdc3e08bb1073a1e0c66686f30b4e1f4a364c6c90ea21d3c3a68ca31ade3b8468c46c993f61dbc59f876d133e1b246b74fe99a4239fa7c5c7510edd3cde0ec851f18993cce1ab894113ee27cc4fe83371d6239fe4e989f498ef14446de89f50e5231da544c7511a6619fc5448d188d1b1dfc346878098ef131c6de84a90dea27d43c0839d0a3e167463b89f89cef09c41ab8e4386a60e426a0c895154a14442638dbd0bb612a46a089f49c83032408c45df8bbe051a6c1c24f00960a326bac04f029135ae3a88d6a9a8712b425781609a5b21dc4148c0a97c32f842264d179916165a642c563091a1782346c5a70d1931be2c9857f1931318e73f876f0eda15fc6314c6d8c02183a631c669193131565438f36988f006c0778051044e351a0c1c33d0305310e19d835a87eb0fe41fa8a0517da250a1abc357140130e630a860f0826360a604c405044631b204ac40f1796025426f4bcf820e2c6a5bec6011fd12bd6300866d188d2bc625b8e4095970e3c4fe4a3b956622ca1abc9fd071e0d5a476c6010cda183a12fc20904bd214e56584cc8307038c0c14557890211fc3c1435793ee27f4823855706ae27f481d89a31dea27fc3ce810510a615b44b1485381b204147178c848d732a9c54b45579476417c4fe8357207623b41e789d10aae1c9c35c885301f240ba429c72709ba390c2bd858d10a634622abd03b06ae27f482f8a3b11da0f3c4e889f5130227e4212825915e203e408388b30ea2180c2ab8af513f62e447998d7495eb27e42d1879f0c6e24742078f0b100a10d41118c5495e340ec1ab8a3b1de923b64c08b1311d9214e429834f177222ca476c9f513f21094476902502a238da51dc9fd2076268a503ccef13f1268e382873490a718242ab47fb940e1c4c38584b7097210041d48e77054e002a3f5c3a920ae0eba35cc6070aaf0d34578435786ae1e7c3ce89fb083338444ff435793fa411c4f9855713fe159439c87eb07a60f5448589ef13fa04ec19b8c9706ae27d42d1850b09564064447887915ee2b148048ed90bee187c4fc87271bb10d5e19b89f30aae27fc39c8c9712c61fac1e789d11302159435c835713f60f244fe9041156622cc08087290cee092420c8bcf0c1e315c38486c58e22350a35cc9ff133e3bbc4d1876486af155c4ff87eb13e627f409d90470aca1ce41e983d51302242c4f589ef066e325c4e989f50b46142c25583331d761b1451d901910121ef45708af71122131c3c28ed9153e0d5c1b887610d720a022abc55712fd1b262bf83bf12c5155e4f9905f13ea27f43f583cf13a20e1c4db898107a60f5481d813b0aae2c4c4fc45578a16168c3a8890b13d627bc12c8637123a22e451d85550aae1dc46a686571a4a214a08dc751121627ac4f782590d1e18dc48e881f111e22e457a811b0da6195c692830b19721ecc3df87fb16fa30e43644b7d921627ac60582231e4602fc7e688b295eb1a3c247848d0f66391442b8d3d083e2bd251dc88f10da207c2eb9019091e30243d9491d8d1e40c23f5c9f320761fac4ff879d0aca24744fa85a30a1612ac7ba88e911de2a4c4328a3a923b27cc3f589fd2076411c39489ff0aca1e744c0891d0b3a31bc58989ff0e720cdc64b896313f232344168a9f19263bbc3758ab31afe22ca48ec79d18d223c441a891d191a345c48c4a3b912a318a3f5c7eb0f3e25fe70889fa8fd727f43f5904691db1a3c5d8863711e223b441a880112fd1fae4fe903b20c628ec4f980f3130227f481d87eb13f62c4c4fc8c43103e302c1118b7c8fd727f482e87eb13e928ee4fe8963208e27f44c0903b20c6417c4fa87eb162627e412c905513a21d443b7876d0afe35ba3f5c9f313021fac4fc85ff0e4e12ac2858a3b049e2464419882f10ca23ac8048d2d0f0528ee3938f8b0c621a2420e8a3b0f05417e81d905f13f941764c087eb20b9418e2d1906193ea417e3948734a0bb41244fc505b8d1a39143bf5059912a) (ReplayFast.packedGroup 6 0x2bc0cf506b8446302a803c4bb0b7e1402766c54b0b913a6e2a485c89cdb41ac7814d538fbe2a4c5b0c0e91d35202e21486e888c7061c231876687cf1a746be8ecd0f2105a63968f8b16c219e43348e191c3a12ec2df85530d461e4c0b483e68ff31c8c73645c18b821e4a2d7c80b04fd06be391873f0a1a12ac2728123067e0de46ff87f9105a20cc23f83fb10722a4c43283970732401c0d7420f8cea1b7a0d7c53f035e191c10785af110e399c6a9507b867230c283ccb630cfe2daa83bc5551701339e69f881f10f22a6c19b8bef19cd19e633c859316c1419632982f90d5d13062289064843b004410e87150a921302769c21d00223b4a83ac4ad098d41960098fc0842308941298210a037159c0c2449d838a15342e24321893a0c8480d4d2f88fe4192694c50d09ca401c6948d2e9f2b06a47ca420d9cce37ac10687d0a0e703bc69f850d20e3048c7c3506f903e41b643c88cea0d72b4c6de5069971226ba832c47d1c92289a18ac31520c92c2e2a68b0a8ddb042c125836c843f1d5c7978e010f220ea42608c49043e1c52106c6ed041a0dea833c59d119d120e2b78482972f1cf45cb4345868a0a545d1506580c202f2130c2610441415e3ac90569df71d6477d4f6181f63d82827cab3113d08c6118836284531eb419d822917a533ce206904e84bb33cc3b9425b86ee0de412e825b18192bae2878aeaa0c7138430186eea0bf03fc8254fcd968a412c7e688b49587048c28785a31585417629580b6a0b726ac5598be1113d02de2078435086202dc0328029004e37a2799cc2b01ce31da101c49f1e66080a6f6cded11ad37e61c28d1a958724445bf8ac31bf1415e32783aea0ab19b448050538f6a40ea827c6750c292b061a38ac0a08f044407f88b4a083204414d503b8cca197443350378eb22832656c55d095a32b2818c0d91b9d40be33a860ca0571d6c20a4e6d824639b25b2c71d16c939b654d88791cd94096022811a9b4b2acc6d28c94a033406426e501d821a069280dc67d0dd13ace07e810d118d39b67368b7e98c33184759501989b6318407e83fc9e6b180479a4f6d81f23db280bc40f179f2d4c5e78de89593402c56488b4a017106c08384e2a01300dc1fe4ff3882a136a7c1c5230a6a3e0c1ab4cf38cf233ca7f4c58f0afa2f825aac16b074204640198b549bdb1c7454d8af71bda2dfa7efc0d5202d3f0600580151ab1352e7d28d4a8d272bdc54d869304aa413a5adcaf7153606bc0d68b5b06f13eb6434904a8597110c1654e978f3a3a5a7bac71d1f5938ce0228e329b1f142c8054c478a163dd2176cd8f05d9155e2ab905a807700ec62342cb810e0b2a3fcc7230ff139ae38c8e6a9d2f0f0c74b4d1587a6345248ec71912393eb61e790549ef30f0c80e4e338a1638ca779cab31de5132639184c89433011450c4a11800a28426b5cf791ad530ae3ce8c2a9eeb1c6c8044f61869e40da60bc521182d1216391848499db01146764c3f876e30fa75dc79b1d752fa62ff8610808301045f44f378a5a2ee2799c06120513c7e3a883aa9d5b15fc7b04e778f3a3dd248cc045123139562c18fde9c3b1cb47f94de58e4a3eb26eec6731e3d0bd6298890482830bd40a0449181c60cf619e835c88af1b343698457092135d66f583789a97069403b88b49a83185461c840d17c134fe19b8d0899ff19fc67f419d82de067268ec4451a95346e29889050c65345e32b8bae9a1f09146134d0b82d62fec0cf4ca38eb6380263bcaa706c530be37c862297f715e42c48be1a0a61d640094b978aba1d925c8c6610d1e37925b2ca9b15ee26fc687877e968b08ec5cb4b31867e2792045c1990afe022c74182a505b52bd6685897491db26bc476897495872b8c5ad4abb97ee1c445564a8981da35d2508c2492035267633b86e891db2acc68546e5995e11cc37282f91541236e62c86c59a52051235ec9931a7e256a346c347075113e63b787511339124e17c86b48433347468d41cb8eb605bc50483aa82370d5c4a089f713e6046c24981cb079214444ff879d0aca30bc11186eb1c5e0d4c4fe89f3121a27dc4a082190cae183c3848e011871086639c879d027a39fa0e5c51113fe1e742b28c2f044638bc3758eef078203bc10c89fb09f226045988e1d1566243433b8ca90c1e0b5c16e8abb0d1a1c3c38882a111b601dc04b81c703960e8450883fd0332035a27cc2231dde19dc6888ca913f210142668f8f10d9086611185650e721e7428880ef13fa13e432b86590cbe08644c08ec90c2a27e4202839d2056133210cc2230a2203bc48589eb13de34444fc8ca31a7233f410c44f98aca1ce43ce85110ec23ce446e88e90f7a31da249c35713ee250428889ff0f3a15946178e2f0dd63bbc1e0873901de3e2462a865711d239dc4c0849313f62cc427c83c90d1b08fc3078e1d0e121c443008f2d1a3113e632b87390f3a1e0434b859d13ea2acc486823f0c1e387416b82dd15761c3c38886011a320a8403b80971422112c09881991f81124e1ab894101de27dc28889ff0aca315447488910e721e747c4890b13d627bc32c865f16f21af434688811acd0bb63db8cdf10d6124a08dc11b168a046c799835713fa2fec4fb83c9128227cc176896309f226042b381d90ea2088c1e4851101de23b45a383bf0d8a3772476c79f13de1f7c44881430292)) (q (ReplayFast.packedGroup 6 0x2c4c4e987351c0a25044fb8a8313ea1094392820300ca02d605a808909463aa2101c1230b4603644fd84350406043c26c89632156076478189ff0fc21e742b6889315d5080e287841913e505464fd811b040625040a886790e4a232c59390a08cf3046c39a420393a619e41019025122a3c2c5cd42038cf204ec1a9811b02a627ec486849f0f0a080c08c8117019a032c50c882117f617d42f581f703ce3b345b64a1993ea080c4f989fb093e046c5f888cb086e012c4f1420393f6127c4fa813b06a6046c0a980d91476080c17a8113086e16140258123066e17d40e78c288f0b19e450089f501b227443c28123079e28623c2c6c90dd5080e24f80fd05ea346c21884d9040519e65ba811b82a60364284852b0a6e14c428f89f3128227d43c289b70232045c06780cb0cf2167408d8169a0da21b208dc9b7204a27cc25589f715fe3d744ff8555023605a233cd0250e4a27cc25589f713f635f461b8aff1eba27fc2aa811b0cf2154c68c4c378e4a21b443b8a9b105230dc4e88aa31ad21b244ff4c378eae1e4c1e48f728f0b14ac4f9851f13ea12ac29889f70a6e250428489fb01b224345418123186e27e420c85a314020e144c0836b04b2384467389ff1826354c43688770f7a258c54d87c111ba03ec1bd814318721bdc2e88c8e883312ac3c2887b1526304c20c4c378a5627cc28f89f5095614c44fb850913f6036439385ff06d61844809842713fe30dc6098a0110da168c3ce87391bb1339e2aa85651f552e061c789409477054c36486eb1c5e208407e8a3a90431b24777415382a627dc01a802713f614c46f9415381b2054c1c38111021625044f989630ace274c73689f482a7172c4db804502a643244ff89b70b96208408690cf204a35bc2bf8b8082d31dd44ff89b70d9227ec0b48ce713e9054e1ab815316e920864db86c901b243344108a96a19f043408d876ca19b250406c89631e0639fa864c0d90eba43244f98111021a26dc4b18e2f152e2a3446e8c2b1e7543268648387021625048628962a1930364864875d006a00cc4db8eef219a159430a8657071e250454b8e09197f2a3437a8cbea19b172c26189b7204a1dd470281530721432e28f89f4a19327ec01980351951431e43b8829208940968128a00a18b39fc6a9cd5321292da61a48b68a187032c1d550c1880a36ca59dc5650e3a1ce42d184ab1586048c59d88cf07aa0f4c0ee888310f61f2c41a8a931b720836076820c9d2f076474b50a1870e4282815c759205542fe1c28387187d42f633083c50ed1333e5498a9f199d42ee3ab83a920ca1e4285cc4a30dcd42de2d184f498e708ac19b825918e62f4a47fc10f034923ee559807b00ea01dc5a688fb11fe3cbc51050af969a32da856c2a7130a0b6284fce1505423d62760c3b71d81121e28884868237011454a874b023542560748f02a11f0ab41d44fa79dde425c4db8347212a40da61fc52b120a41721e8cd1d1a310b961e8839705ca1dfa5e8c72b1f4d24565e889fb06d626dc01980d90446245411f8235133e22cc06580f901fa25044b183bf06c6207c5468a9b11ba27f479d8e1113fe30ac4fb85271a3e1cd44fa81231ee62e841e4896713a124565e889fb1c2242bc1b589b701b2088c1b18a8d11ba2f444fd89fd1c2227fc8578915187e14ac68d8f5f16ea27dc2aa8a010f3a324a61fc40f0e1e12dc71d8f150cce346248ac40f17a227ec1b589b700660364111890d01f214b458d88b31e2a2e7410a86570ce6199c4ff8d19096e29ec2aa8915187e27425e8d08f046a085c10a860300222e7432b909f215a0dac4db80d9044627fc4fe8f5f17a21c2c25b88d313a21fac0828390a13f423c3018b9d0cae0dac4db80d90446155485689ff215e0d8c54688dd0ed22f444fe508fa16e267c1b589b700660364111824d1166033c07e8963077e0d8c41489fd0a563d7c847909ea16f0dac019823f047222cc07c8390a16b1a0c3378012a13f27fc2c1909f16ea2802847c0d906d626dc1118363151a2374019823f046a2f444cf88b30cc203f45d7876912c628042b6908f13ed42b6856876f0eda3d9c2bd866d1a313a0e3b9876f0e9e3a0a5e8ced70f362f42859c0cb019a3bea84fc591213e258a858cbef0e4e1ca44fc89f50246429a857c36b136e00cc7178eef01fa08e445950ad8e9a1d3c68c858d0cfe1dca723c5171c8d42ae3b9876f0e9e35ba854c4f109de049c02050a791422a6c347863704b22afa852c0e90ae21c7439c879b0a1a048c5b0886d10ee1ef443c8af70f8223743c281d71b261d842d585a90911428e19b8c96a13f27dc3ba90a31282076444c879f0aaa2bac84f50a3821242861ab8045136d427e4fa872909af135c39a445f93ce117a84ec4ab0a1a0cdc0779073090a278c61881a9014215c40f050818eae38040b59080a1371cac81f5099849608ec200509793fe267c1dd89d0a12b12e48075093979608ec12583fe9e3715f478d4c6d8cde31b2848c73f13c9423e3ba8bd09f0f3e1c54b508d847e103c654502f882a40ba845cc1b154e2a8a844c4671695421e7928fbca10b11c434350838e42220c43f883510020dec37d86288677218439e845e84530cec1ae80dd04510d4610b8350a1030f8c15783aea0e341c454b507f821603ec44d41bd82d638040de83aea0fb38c430941a38346) (ReplayFast.packedGroup 6 0x19cc7708b3b0ed9117e22f8c7994d231461c689f888bf27e45fd8a6884630ce41cd422988be08a40758230985330a45344c3781b2041c1b18b1b151a183446e8efc979f103c2968bce985327e45e289c713a6294c19b8eed148e2ff61c68bfb871630fa5e4c1391785072e4d5892500ee01d403d905b1726072a5e2cbc513f12f1e1e4837896330d2c58c4bc5870629a2431c30910c51a4e1e98692977f00a405e4b098e8a2c22223c3bb088d2e963b9867f1675074609081d102852e3e39b8739164e2e3c5364b9b8f3e2b0a59dc74f0e9a28e2593c73f0e7227841ee8a6c959b172c5298d3115a64252410c72d0f21134e25b84d310412aae1cc8acd0ec528ee53583c107860edc4fc89ab12e227840fc85851566286444f80fd1a15286603b901c93e32fbc3c9497fa13e06824b4c75b0eb228e220dcd3308362f34005490d820a0692473ce311b01208638784b920fa10023f0c9ff0236198450087390f360f043b188e310521e161158c0e8e670084204440b8b1e102c750433d81ba0cf2378c6eb1dde2acc6288ab3034a067c03b816b11651b2608d89fc8d5315345fe4671824603bc19b804510da21dc54d88290f823dcc1bd835f028a050c7ca82e71912006c7894645808a0ce43a28ac489b3096431b8624825b12f4096850285cb15b43d090bc841733ec843874d18a508263a283991746056c0ae8cdc818732345df8c1a803f0b9400f8ba307321dfc322820b0186000a060c2e5003e0f3c5d089bf17461dfc06082091a0504d606481348297052c0648df489930cdc1ad44518e261302224c7530d5110be1c4899487d3405c8168bc9046a0ffa1e3c3c712c23f5a1e3c9cd077a257a1d6c12b133d0df622880150016004c1fe840109b509ce57884dd0e0a130212fc27304bd0c6e38d887915ee0f1a185c69104ae189a17ac30b05090a2e145870f0c023e7c7af428b881e2e745a9866d122a3e7c271421f8e8a36820a9c6830cde34620a8c22b0501046e0a8898102a626dc1c3811b1281080e39f8ac482a70d4c0a9815193f60e1459289b71282054439989d317e214ac4fa89f713e603bc69085cd08921b24605831b13fe088c1018d83099106f60738f02825719c44f8411b93f609c44f789eb025606f4284851f0a5614c44fc89f5150627cc4fb87270956048c17a837d085e220c5498a9f0f8220d484a8f4312c611244db811b051627fc2b28c13066633f40768a01075a0fa473c89d10852087c7dc83c90cae25a45bf428b93f60a2c5e2869b08522f1a08dc9fb0256147c4fa852b13e614c44fb842f089226dc4b1837d152612ac0de89f90a12046c26c46798f3a2cea26cc5ff1c223c544ff90970aca0d1c262900f080a21a40b58b6b20ae3462224c8211a4110be138813b13f606f44fc8dad1c8626da1f4c33f1af211221d6c12313de27ac19a834716fe0dec4e883cd120d0df60de89f904e204ac28489fb10f60df447382f521950df60de89f910f609c409589fb1cf2107473990ca85eb048c62c88cf083a168c1d68a008517258c49a90aa837b0df40de828b136e096430b8ba5070e25040958509023627ec48589ef13d614ac298851f13e627dc4fa812309560bd41f3896307a227fc199856514022fbc1f4882d10662a4c54f88651826131467e88cf01da10142cf8dcb133e10bc26c873f13a20d1c1b6900f0476420226cca9f0ece1f443328c14885f1bdc1a090530ecd0fa61bd8375066a0cfc1e489d10f263cbc7d183aa87cf12ac84a87df1526349a1e8c9350edd0bd630b89fb07a227fc3a58d730e9e35bc17a43d18e120ccc50087551e2a34621bec25902560df43a687530eb227fc50089d1079e26fc41788eb0a62147c4fb8e7713e90df64fd8f25037a04ac4ff873313a6113c4fd89f50a5614c44f989f706660f9c50041bd851626dc30b81bc85eb125c71c41bd8256046c4fd8e11157627fc4cf9097078a0d1c4b1900f0dda1ccc008816b037a022404381a305ea0fa470083a70eb20aba17ad09710d200444ff899f078a258c8408757088a1a747d3837d0b2906f6434816b0236243466b81bd0eae2db20dec9fb037a1c243ac83d0851709c41a981539efa04ae4fd815102a62dd458982f50e6a1c0c68e812b093e10dc37481550cce17cc2fa85411a3104ae0a989fb093e0c0c4bf89ff0e6a1c143838703162627e40a989fb05ea05441c78981070e26dc08d890d0516267c5558cbd047209240f588b30be604ac0e280d68517096419b822b17a620943dd8c7904fd054e0a88b752141054608d89fb02a2127c0a98b9b05ea346c382843709ba0a2c378415393e625040a9850d1cfd054e4fd81511bf226dc4f9894101de127c17a8d1f086e10c44fa804b080a048c2558dce82a3250448589ef13d627dc0a88153136e0e1458989d31c0a2a0c4c089f913ea10942d182590246143c21a8405217e27cc467888310f61f0441a8a931e860dec5ca8d670682399c59c41538236054c20ccef71735054e5ba902482a32c4c4fd815116ea02d20a8c15313ee05444db8941023627ec032828b13a61cd47028b7513ea1c142d190250a1e137c26e842f16962bc42be89ff1d2e258a101c51101de048c6e68afe82a7054402e839082a3046c4fd838516261cd43838725016a0194014836c823727ec0a9811b02a226dc1c38df9070a))) (q (q (ReplayFast.packedGroup 6 0x9be30b826e8c6b18d40dc462f8c5e06e2316c62d037118c631881b88c5718ac0dc46ad8c2e1ab234fc69f0371181630281b88bff17fc0dc44258c2e109235ac6170d6909ae30b826a8e63185c3984971801e00140068971116520861ee8757104125c61c6892c92a3003c002800d11660e2c4964925868e268244fc6670dbd1ff61da90448d5306341d345df848e18044ee41dd83ba177a114c3c10451032e06586a8837327e467381b88a4f1d5c3c887930a4e31241d4876b874e0d3c585452780220d3458583aa86230c4478e41b9837229a2223c73f088d09ce17f86b483970f0c2b88b46837306e43b58990837309cc53581b914ba2f144e38925039628ec1e183b7078227e44b889e1135607e4501818f0b1215e451c905b054e26141f982d5169a00a450e418f834a063c4bf41cb913e27e42938bc5138e09cc53581b914ba2a5c54688dd1246291c0e58a671e7e372421281f907e22e3c4b88b370ae22ac20e5c923148e2f144e3827314d6149c54b8a8d11ba25440dc8a5d145e283c0e58a6d0e721e6c6c98b971cb222043fe8bf1213a327a491c271187d227e0dc8a5d113e16145238951178a271c69f81b914ba227c2c28a470aaa149c59d8950913f09c444f8c3f148d227e44f8a6712e209cc535895103722974507892317e2327c8528bee913f09c40dc8d1b14b9149e4a88bc5138e03bc52380d90372297407389710b0a149c4d184dc84e727e40dc8a5d04e6291c65582730372297452385270e69164e1c5905c84e7294c1c5899112a22f144e380ef145e248c28684ab0ce236f42aa8f8b113e278467c8a96839706e46e18a5c803f0d6c3a2801e837331440dc81cb14ce2f144e385930f421e7c53489f914d629b45f78a9513ae09cc5808f6914723c1c32489ab1bca0ecc1ee89e084e7072c53385930f4229ac53481b904e615545668a47164e2cee4138aa51b7a294a593ca47178a34fc4e34acd8b26072c533879f1e7629a254cc711141200d40fd459394d22a640dc8bc5138e2b344b885930b22163c2be8a6b13f228e41db83c113c226ac3378d308b27164c5358cad14a7274c5294593959a25c42c981b8959b2a645e289c707860efc1da8a6b135640e44f04a99959a29ac5348bc5138e121c54c8a46959b06e41398acd14d109ce5e289c701ce03bc1394acd83722b344b885938afe164c59d8ee514712b360ec8bc5138e0cdc0dc855518522a645238511159a34fc6188729104e12a46264a9993f20e2c27cc13b187d09ce523859112e106e653489f91b0609cc5358bc5138e13e45348c7912a2072c53387a10372121c5238a99084a09c482e41b98396299c1398a6b0f4231e44a88b2714d213e45e289c7124a27e41e183b7078225c44f089ab1566280c76d897f034a06e40e781f51c2a1f945a682a114220b5432b838b201209ac18086490d5a1dd44dd875713e224842ce8a471ce203bc2b28f391121280e55989251a1509ce1398a69140614ac5234a03913e31e44a88bc5138e03bc7c589e11ad217345348d0304e51dae1c589f884e729a463c8951178a271c1398a47113e34846d0427394d213e42e584c315322bc42718b4109ba280c38987051b9a29b47678b6304e61daa6e6cc7912a2072c533879f1f1636ec4f042738c9209ca659ce9d152d2d762b28b5c964f2c9c628cc7912a12c9e53484f90a22143c50149698a5a40b227cca6909f22c9c53544f989f2291c628895113f22f1408b81cb14ce271c49287a1090e0edc1e089e11356063c4bf807500ee01ec5a689690231063e08b8d6f0196059c0c781190fca00cc65983f29adf062484f4cad978a271c5238511145e19c457f489f978a271c3b78f8b0ee62cec4f08685076626aa1abc38d06ad145e39e8cac89f329a462884f90a1229a42e589511d4a1cd227cc4f913c229a444f81cb14ce35bc3d0879f13f229ac536838d1ede25444b881d91b9a145c7024dcd92a203645e289c720e2294a44fcbc5138e0ed41db83b312e229ac4d5810d01fa3a0c44f4d6f94d235bc52985171b43327c39a4d83871626426b7c9f914d213e44f080d9178a271c67389511ade29ac39f8aa3151a23743b186571e7935be5e289c71b7629b47b78971174b07648384b27974a1dba27ccbc5138e13e44d58f8b14d60f040e58a670cc21e8406c8a971ade29a454689f912e2237408680fd1cb61d8c44f8a6d17de2c9c1a690ba9adf0efc35c82e489f329a46b78bc509f2360c089852f113e249411c84d314f513e66b7897105660e5406c8107006a254427c81d9178a271c1e18a691c8e294c2878bc520e2271a6c1c9f91ade25c4065834f05660e5406c89a114da360c27cc4f914d5360e5e289c7078635f635c8c2a9adf043407e904e9a632acc4928fe90b1e15f444f8a3900ee42b268ec339076e0d6a66ec3c31e6530a65e289c70a3e14ac5299073148d117e3968b7b1f6d072e22f8bc5138e072c535867319ba1e944b883b513c1072e4fc8bc5138e24941e183c1076e25c44d589e11566072c6148d0b80ea01dc03d8b4d113e25a64b48e00985324944fc8677063e42b416c84930dc1284670a909f0542062c16c41cb93562acc18f8c7f07ba3fe40e581e51422227a22fcbc5138e30a44b8845f148e33745358c7912a2121c3ce8a691c0a3484681c51f14a5339e1c68a6899bb) (ReplayFast.packedGroup 6 0x37e6530861d93ee18744d44523948a03cc53181cb10f620b41ab894f14c227dc4d485230c3b0c7c33b899114d610b43744523808a274c52883370c390d5e53183c3208a03cc022857114c20d5c4138aa50a462dd26faceaf08bd17063aa85c091a306fc4688df38e0e1e4a460c72f0846394233ec9a91422314433e866b1fb9030619c83b70e7e011460d908b1046235c54d883715ee03020d1c1a31182067a4d4c9a91bcb27146c3ccc914c1301e6c3828500a21eca293cf51180e149a31ac6890c69080e19f8202959b244c5664d0385de3eba603cb6d12e1283e156844c935326a45078d0314c11a6617486988c3b12ac091861c88d711ac233843892d3103c0318c0712d208d41218425169212d407c84de9a0727dc1c68d029bb303cc2b88c309a07340c4a7833714c60f04515891f131e08ac62f88270fc62a9461f8a4501de274c5288ea3024612ac4f18f9519da2ddc02882e704a2351a6e9cce714c137361c68ed69b87180c2014dad8d46387422486a31e9e3f425e5c5ff1795283e4fb8dc3066e2464530824f1b5a263c5ed8a0e9b930cdc5ed8919049e283e39385ff0c620e344a78f73141d133e2078de9099e13826e1ca6313520f0419b882d150e2ad44c78db193ee36b61c58a609b2b17fc38a4b5592de22fc03a8ab303ea06944bf8d951f923acc5aa4da1930a1f94163816712fd31ae1e185710ed12a2e1db8a8a8a4714242918c6b14a12be639c86370cc20c24347879b15f1024e2b8809316c1360e25c8c61099d2f465e880ff0129298e4fb8a6114c60e0c4e2412d884604b26b7c69f0f1d35b628a89a294c7298c53045c1950a170404b4d599caa3fca6a4c66d17750fa629683e89a8304cc0e381bb07e534c645f83aa9a232a143c9415186120542685c223155d33be1a68f5a97fb14dc4c84a6393ee0e344e98a6317fa33bc532894f148a28ac5288ea301de19c483b8dbc99df27dc5228d0b0aaa34444f287510f4a40e47b3866d13523f442bf896f19de0efc07990451a37209c5528dbd1a27274c5284d11948a27dc68883b3076a26a44b7868116563b84756874d1fa1342e685876e9a23274c1c68a51129e0f3c2424d0b8e121d3c3a68fd10cfe2faa5fecbfd13ed340e1c589f699df0e344a74ce7871a27da66ac0330225334e1c589fa99970f0c6154261869a0aa41304cbd801200441c18f848fd700441518ab30fd532b62d18e969957168c561812307a60f5427a81dd0081327e25a872f0e29063e1c68952800b00140c74a99800a2a62648c0051add117e002845e942300145084c37800a30da5e7c005179d134e00284d292ff00144bf4c79800a42b2630c0052131317600290ae98a3001484f48fb800a23ea0f1c00503c530e6002900887d300141f44c29800a3f0260bc00520310c560028314980f001480b4bf5800a35025dac00518c11fee00287fa812b001404a4b93800a30e25bdc0051f7d07a600281e896df00147e94313800a0c4a566c00515992db60028e1496a300147094b4d800a3562504c00514111f9600287e487fb00141fe4403800a100a225c00508952d260028b50889b00142264401800a10024c2c005130911060028440928b00144a24b1f800a2d2258dc00517252a160028b7a92e3001462e4951800a2dba496c00519792176002885c922700145da48c1800a2db245fc005169922be0028b1a812f001404b420987720822453c3bf1ad90b2e002846708e201dc0b3818d0fca3e8416e8a8505420e941d182cb012d22362d38d490bb5211e28a84fc86b3039c70d422981ce023e1e18a96811b2fd428140498e7208a2021c6a307be1e52007cc110ecd003637b86fd180d00160068005001e24b4021838b1165010e021892d009225c482e4043925a003c002800d008622fc042c38d1165010e0068005001e24b402189d3114d010e007800d000a0214047808d163e22cc02188c70a222234496891309560e0c457833701de19c42e68c131eba0d7c4608555044608ac1ac8846808724b429889510085185e1848c7280870014007800d125a010c765838d117e023c04680850092244c4e9905d114e2c7c21a83830a1a12ac20288af0ce22fb2139c61704e5124e30b8492816b185c05a4be98c2e41920dcd09b03712f7630b90ba97a3424c0dc4bcb97a206e25e2d07903712d965b281b8812b02540dc4bb397d206e25d4d03f03712d9e5b381b8973341240dc4b8f8c2e3e5a5c3c6171fc92bbe57781b896d73b240dc4233846606e2518ca3103712d8e60b81b896bf185c7c84b59992206e25a0cdfd037128f651e81b896772e640dc4b379c1a06e2593ce9f03710b8617081b8962736b40dc4b018c2e38e24ebc61713ad23de30b88f695ab344c0dc4acd976606e2558cccb037129b666981b894d72dac0dc4a6999aa06e2533ce7b0371297671281b894a733bc0dc4a479e2206e251dcad5037128e65d481b8945f37640dc4a1d9ba606e2507cdb10371280e78b81b893f334440dc49e196b206e24eecb870371242648481b8938f2f2c0dc49ab97ba06e24d1cb5f0371264658981b884cf099c0dc426584ca06e2131c2630371108e21181b88d431a840dc46ab8d5606e2352c6a503711a6e34d81b88c0f181c0dc472b8e5606e2397c72f03711c9e39381b89193185c464426d8c2e09b2357c6170d5d)) (q (ReplayFast.packedGroup 6 0x29060ca81e703ee025c14f8b8a8a9315245204551952636e22a7c54f0aa21c5205cc19505ba02e416d4a63a162046a530c6b70d91294632b80fb021622cc11b8b92866332d415282ef05b601d4198408b81163a0a05ccd350172294252fc38513f9294614f8096948b12841008038946f108c28d8430946716042fa4a2b92262d2a513c5410a92136a511c52517a2103c4e38095086a10c4120824b02123c224f7c5ff1739211e21188468ee7161c3b949bd893e1ba223ec9ef08fa26f41c18a368c6718cc2c1876e9417025c48986a10dcd27de29981ff0be9096e390825a93e31c8c85449df8e7e2aaa0d4c1a903bd27161e18dd88d271c7434949bb8e3a2e6a4d4c443205d26863918ac2931f1c745ad491196d6046a38dc71b1221149e1ee852692d314b44b449878e322be2486c1f112190c2e31b830a92e31c6c85b4315810e0c52096c5210259087e38e821e90431c74584420f892e083a319c5250c6517ce2be8ffe878f0e541e345cb8a5a402a102c5cb040916662e585988b2f172c2cb45958b961652253c5cb094d171e2e585c68b8b172c2e240398be600e22f6c5ed007117c62f880388bdf17bc01c45eb8bd600e22fac5f5007107f60fe80388403080401c41e783ce00e20f5c1eb007107b60f680388b6716cc01c45798af200e22bbc577007115d62ba803883ff07fc01c45138a2600e228dc51b007114ce29980388bd317a401c449b893600e2252c4a5007112862508038893f127c01c45e78bce00e22f2c5e5007116ee2dd80388b7b16f401c45b78b6e00e22dac5b5007116e62dc80388b03160401c45898b1200e22c3c5870071125624a80388b0b161401c41f783ee00e22c5c58b0071178e2f180388a5314a401c45838b0600e229ac5350071147628e803883f307e401c45258a4a00e224ec091010e2512021c97103f22db402187571d5e1c1c0fa8d310d46208424e498588e2385a4b7c66d1739251e33f8a02923f0c941f946338e161d343a78d588a631cbc211863088fb11f451b4481847e27e223ec47d0e4e294c5118909090213665f88038890326144a3851101de0cdc4b78987008a289c69781230b9a220c1af87c1106a322223fc531007111f64c789ef09b218cc01c8a37008a251c23e850f123d11f64c3894704b2247c23f848108fa048c84184f48c670e2c51b44d9946e01144f783371a3e0e2c4a38a270246109423f848108fa261c12c908306f613dc41886330df2200426c8a32931f28dc4c2c38d13dd25be1c589ee929f3e2c4f2491f93a6289a468cb030e163d7a463c3c1175521ae1ab8b9c8ff72dd44d747f3866a0ce438a875b13c919f63158a6d0c9229aa291cab30ff6305a22fc3cf16c90d5e207852d115d06e62ff81b88593155464741cb8222343a08bcb51130a0b5a01cc9f7007236c4530838d187d02ce8598b5118d900e601c89f6815f331c79180f5188500e66f289a906ae277c0e58a650eae0f7465c8039118e33bc4d081710fca05644dd82a114c62914164896f0ae20f0c0798c7f039e07a40c2894f0fe62a3469f403985920d5c4ef81cb14ca0f743ab800700720e9c58589f114c100e66c382c908be0d5c4ef89a90542072c53283dd18fe07a408b8523040a02cc0578249082600e2291c75711a1117e1ab89df13520a8418e8d87138a0d5c4ef81cb14ca1d5c22f8a61148a29442558a63059225bc1e1838d066e3a8c6ec42c986ae277c0e58a650eae26a41ee8cb91ff2231c03b85230c3a19f415082c91b56025c0b389a103361c4401a861285930d5c4ef89a9039629943ab83dd19723fe446380770a4619f430e82c918fd19f64c282d48c3b07945b687e51e61148e1ab89df039629943ab89a907ba32e47fc8249118d115e16289848397298466489c5148a072c52f89f7071a253c0778a630f361ce4851896f06ae277c4d4861d1b42155468d861d135229140e58a5f13ee298c3cd8a611992271439c90a312de0d5c4ef8985058a1f940b381a705920fb41818523071a253c07783371b62263c68a8a2b1416247c605822f044e27e431b825908ae01441428805214e247408e859d0399115e34786370f6e303443590a71172115a30ec52314c233244e28a450396297c4fb838d129e03bc531879b0e72428c4b78337008a0d5c4ef89a91b62263c5158a0b07e60f2445f8b550132155430e8c0b044608bc6d58cdb0cae3b1a30ec9f70792298466489c51b62263c40f8a9b1b91148e4d4835713be072c52f8a630f36298466489c50e722914851896f156627dc1f88b6d18a20a840b5818b1e32231a1abc35713a629821abca631b0e27145228357129e03bc1db8d691b62263c515891f14a23a8c2558cf886af298c0e58a5f06ae3734530435786ae374c4a7435794c629146c389c50396297c1db8a2b1416375c6b4856f0aba2a3446e8e5910ce29843ff909d1a25072e5308ce714c218744d481cb148a253c4fb831f12de298c3ae8a6119922714077835713be19f463f83f316aa315c1398bd686af33244e283371b62263c12c804513520c7c5318aa3103e2a6c64689bf06f60f245328bef024637845288dad16d9072e6f28a4506ae29840e589d31d4502363948423143a004404641cb9bf2148c52280f314c6072c45183c3135227dc18f80451b62263c33b86e1066e09643448c2f1bb1) (q (ReplayFast.packedGroup 6 0x283c73b8d359c222932507c3c9079e276c7978e010752283c4804d1f8cf60e2c1c6899d08fe1cd44658cdb893e00ae2188437016a00aa33dc9910cf611fa28ec51d0e6919ee4ce8a4f19b61d141ca872719920cdc1c5898b0cf6293411e879d1a3e26941158bd3103e34be2ff845e9a3f1e741e78745066e245c50282b3018215b42ac85691a3e207c5468a9b106e23745d08b091515347e19b835b044619dc4fc467b9a3e269418f8b3f0cf633d43a6874f0dd2119c4804d1f933a293c66d83cf0716262c1c6894b199224245218f73175b2eb44164cdb871a252c66489db1a2626442848cdb149a1d4459f8d6b134a25ac1df8e9903b241c468dc9091485336e4c88d1313b61c9c1c6894b071633241a9899d149e1e7434d85ff19b625ac78a89d31202290c0b789a107923cbc1d3834d14120504209862d0c1a19dc6244d138e4e1362677c1f907e5336e284853712963a5c2d1851f148531fe3ce8c7e933b33241c5898b19b60f7454289db065233bc251899d1349343e5428cf9865242e266dccdb0ea61d544808ce78e123c5266dc3370716262c1c68cdb008a1c9426c8eaf193a339c4b5882d16da2a1c6f08c5f134933be19c804517be207c54d8ce7871a252c4e98a4302460dec12782591795336e3928cdb0e962cfc4d285270766276a66dca4d047a0f0c021896a99930e0c4e04aa98e7e2aa2663c1f90af217c2662c72d0b721e4a65ac061051932767d8894b03b23a642878c8f149a08dc7e59070991f0f0c8384c7f878615b441141a38eb605bc0d14c578aee161c68c4c438eb21d6c480469b8bfe1a6c79a8bbd0cce1d6432a8a3d127e085461c4a378bfe103c60689c714462d0478a8bbd025502e6299849f14ce1cbc2118a37135629a421b840d04ce00547748c6703d602e2617c54d0b8d282e10081ed1415305679a8fda981b12dc2ba8a7a980f17346054bf197de1c5244fc69b113d2f5e100832907e52ede3958d6e9737021c0dd8cd6971708dc6998e7500252dae207896f179a004a423c72f096a211a037c84f10c1006600c845900dd217642e89f30a560a2a587c7ad0f6521764db829f0d02267c08d885d161e25045928bfd130218dc12c8d25045637ea587c9b707a2274c4fa829f0d02267c1df885d0cfe19b468c8d3f0b9a15dc58743d1853e19b411b83d096cb011419c835d103e2a6c6bc85cd16fe41cc4f183cb160702845814b0f903e21e44e989f5119e1734839859d08fe073c2f7485d853e19b411b80f307a30f444b145ed8c1a183c20282231b8e133214fc76d046f1c243a6874f053e24b411b838b1a322c3c30643318706260211bc2370bda08dc42e8239053e0cc411b485d846e1d3c3a6885d025511f61c6893c867711f419d4b5f88fa301a024c47d009119e623e86788ce311f433841a988fa06a2104c47d04112d6e23e903a952311f4548425b88fa096a01dc47d00752d5623e8e4483bf11f40ef409f88fa027a58fc47d1cb9241e23e8906961711f47154b0988fa365a258c47d09611fbe23e87ee908711f442147d388fa1f4a3a4c47d0e912c1623e8db6960711f464e4af988fa336a561c47d1a8d299623e8d6694bf11f4582443d88fa10f23d3c47d0f4d1ec623e87b0910311f4440486788fa219a3dbc47d0f6d1f3e23e87ce8f9711f43e5408388fa020a3dfc47d0f7d218623e88608f6711f43d9489788fa225a528c47d176d290623e8c14946b11f46064a259ee2292a49fc00700220932496ca3510bb0a7c3848bea8c13353c255845b194117b611d829f06631d3c3a687090c1a30e45878012853f1d343a782370cfe004c005801511660a7c695838320950a7e11b874f0e9a19fc009800b002a22cc3408353049a0e2c74642378e9e1d343848e530cfe004c00a800b032f0ff43084195937e0dec662893e831308ec07f8440822705ec089417995ee348a095c0151f9d00160028de1020701d445f40b98b6e17b2045c99f14be03ec08588b31566274411b8103128203645288189011627fc39f8a6113f602e43d08db3080a239a05cc0fb021622cc11b80b9031229844fe83490256054c3018179054a0cc416b4179956600546b1807b1a6a05e40d0412b898606642c48d19054a182416d82d5044219343248b5f0e4e2ac476940b98312294407d810b116608dc0818941032a298428881cf13022acc4e880d913f602e409589ff0e7e15943d08adf13fa1d8425484ab11ae23844fa851f216231320cac1950312260407d810b11662acc4e88349046e079c0fb8097053e0b6c16a812b125a2c7c42e89ff14821c0c38486070f2227ec5008f931a01062652880fb021622cc1a48237020629944fa84bb144a065c0ca8189158616cc0f381f70aa6025c384829f148224b416a4ac3832e25047418ab313a203645614a2594ca294407d810b11662acc4e882370206250406c8a2501162b0e4ff873f13fa046c3d08db3080a2aae3018610944b260453080fb021622cc30189fb13ea16cc2bc80fb021622cc1a48d8915563e047418a250bdd2aae07d810b11660d246c48a0113f612ec55989d1020627f428e8d0111812996528898101f6042c4598ab313a20d2411b81031282036425586031d5a2e4c4ff86770e7e27ec56f8579148229942a485ef08fe27f2532ca651f021c944fe4a6593a227f45f78d010e4d) (ReplayFast.packedGroup 6 0x263e71e89f0836f04844c785a7036d368e8088101141136863528798865f2a141974c2f838a30ba6cbc603069a1c526cacc6106d93556395862a99ff1a841804c9d8e761cf44304c0986863e6a5bcc56f1aa929b648983f2936308dc3b749af846e365249dc4b50a2a24ea070c455078615840708e5910c126b64ed85f0934f17f456249a58c062d4a4cfc49f0a4a288c21290229277108c4d1893b15ad141631b850481bb0374483499b8bfe18ac5368ba90c9227e24bdc565103e21b446b8c0b1e923024740493b8392171a3fdcccd1bc62de227cc51112f500ee4d7803b13a6269a01dc7fb1362267c4d78383133600ec49d850f09f226944bdc67115fd13e64cf89af071613e449d495d84b2308a3fdc99f135e0e2c4d78d97127626bc3fd895d007604ec0738c3f193a274c2888567134e19c46de47fb846e1db43b7857f0ff500ee4d7847f007626c44bd8701135a33243fd49ad80761db44d8497b8e6a26ba3fdc66d19fd00ee4d7847f135e267c1c1899b066e01141c5897b0ff624ec09d89ad04b2274c61f8e05134e269439c879b024614340778e6b1a2a33b471a867107aa00ea4d6c991135d1fee4d787fb134e1476394851c8ff726bc4cf87fb071625ea3fdc4e5135a26bc49d813b04e211fc24f89910ff610940154d978706266a6bac73b0d16368a5e0c57b178124ee6ba893a9b0f2a9c7824d75935e0e344cf4d6f8956142c2d18a2e841301ac034833f0411358e1bf899499ef10e428a8424862b128c18a4ccf8b66154a656c50f19592dc66c780f316e119fe33f866d0025328e0af815b14bd324637d86f3073132262198615091633da104c3450411321e2d1891c989b3db45254c1f8ae2333a601ca770f3629d25faca6f0f3e29da5f3c58114f507f63f4816283d707f40f5809696f712e42004b598942025a583c5870aee005a581c1fd094200e21f2c75701ee380458d83e307ca07bc64342638c0e098c2984af98a622d64127811d1845041e083805b02ad2b7e49e83b712ad2b0e50585f082e705cc1d344b38966049427847778152077c2ed464395ee1d045838dde8c3f2bdc30f84211bbe21543a088808c3f1ddc562861f0c8629ce210885710c105fe2b2886d111e304c05485db02fe077a52dc52d14f5287e0cf802d034127a606690c29367090c5f140a98152176a499c24f06e238b4317461f95ee21e42d186f909de1bcc30f8dde815302a42eb489b81fe0444220410382862c0c0a240478eba0edc1e1804713d2040c4bc461d845e03ac60543559bd635d41bb811f04a21ea20b8c34f1a6205c404b413d917e0fca081cab3020611142278be1113601dc3378c788207040c6d0813d19220d54778875b02de25fc03a807708af28246984355956601ec0d0816b02ce226c0198fa1004e0b741508469017a025a09ec10315663bcc628818b02d61874124889a820726cc628835508e23bc42a18541027a2dec081819a827b0d542388ef10af2195c4998a4f1b0e29e4559907f1ac6256453b867714e63adc3d0813c86ab26cc62884571b5622fc1aa83a7058e066c50f8ef10eb62a647964a1f88862fd222bc9b318a22acc1118457143e0f246b788bf07b629dc03a819b01b241fc01989cf113603dc06780c912b2302c40f8a9b1ee6296c5618ef10b12119c2e38c1f01792b0e2a08c02936705bc4d98ef0943f115c50883f293672acc0b582cb113524ce2c7857d1de10d565598be705ba0b5c03b82a71136328c778413d939e2a544d98f5513d2121c1e18979156614442b280ef008a2fbc50f89331e7220b445187df199a28b41118227045e0d5457c8adf027a1d846d984a9095e296c46e88e1080a1ed428f8c4d0f7a2ecc42d81d51586107c1854af981de1bcc608822f044e09c40778045143e24cc57c867119123e5452d8a3514d21a4431b87d2945b14442b280ef1f121bdc5168c10952b0f04243492394f22a5475b813b0ede15546cb89b31246293c1c189cf01de08ac6058db1904e2a946de8dad93a6296a491c9231d6d365e53c8d97149e29e453f8b2a9b2f2a547838fd90edd308e0228c2299c706d458f42f580a20bd2334cce30cd22a543b64d89893e07cc29985f499c7338c6c3c57f202935be5f78a768d971b4c15d86ca9ad7127c5a54d6782d638040c083af01ae0f6c3298ab1026d358e08080f71135013602682869ab33e5442141f783ee025a232c60d08ca1b7a5dbc8bf07512b362da8bb685c30b845664d4f83da16ec01c4d478132096a69ac5ef08ce00e268fc24713f1319e397842318cd33ae28d85ea933b26744f94cc98aee1dba507ca9b11422afa4edc1ed0402025a4cec383149524b64968fba8cf73324022838d0716252c4c583370cf609644ce881f15360dec0918fb0933b0e2c4c5867b04b2332419b838d129601144ce8d1f141e142428f8a4302460dec41987e306b225ac6a3835b19d626941d983c113b635ac5264ceb933a293c66480450716262c33d8d1f141e147c52185a3066e09641c6894b02460dec41788eb19d63b6469a4d47844608ac4d28c6d195219dc2168b00941f347c39a838b0cf60e344ce8703119600ac2518a0f086a01940148610941f104c33d838d12960e2c4c5872914862674465802b092e048c2878cc9066e0964022837b10661f8c1ac896b105e23ac3808707149e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16860a3814503b203644ba8fe113da3f9a27ac24f04b22f2c53789d90a1e27f41bc836f0246285c39585ff0c5a1a243ba827904ee09d41288255007e220c43d887f10521f0430d8a9f1036051c0a28f430f96210c0ec8e6712ea292c7b789ef16a629d432b87a11a3a1b444e585d3048e1684782437986f2093c12c89d902461c8c50b872b0bfe18b43528631083a09e41288255007e16743c485cf0a1e1fe427a87dd1106366c0a28f43106a1f2c06c8f7316fe399c4e58335149602546c187148b9f167427285ff0e5616d467085cf110620d47b98b7f13960cd419f8a230e2a27947ef89248b9f048c39188cf09ea13dc525850909522f9a1bcc25904ee09e4395824f0bfe18b4318841d179629bc4ec85cf02461c8c50b86ab0d4a1e4c39b87570e961d544f28a7519c20cfc2298a0308d211c43418379007620b441983bb10721f8c4328397053226b42e8c1230e4609e412a803f0a1e366c61e8f4314bd173e09187230d121cac3c6878b07ba279419f8379106220cc40d87e310ca28ec28784f5028e31642e885cf14961b4432b89ee94772b5c284852518b2292a170ca3b05c227f25c8c12301de2e0e28688da9657274c52a4afd955a00ea56dc72913e928a60de80e71ec527863908e7c939b26841e983d50246168c347850b119e0c6c57087dd111e23ac6a881dd16aa24324e1cafd1b1d26e619c83b51dd926d61848b9092fb08dc595423f847e00ea4afc387128124f6220844b0b2921d61e288749277169481341eb83d600e230fc5a315ee21e46ef81f70f061bdc37a861f09dd240e01589ca8fdb15a46c847af867e0f3c5d142538bf6094c73041fb83f600ea38fc745079e414457287868cfb17fc33e447d8e4e266a158c5650ec1075638e83d514ca241c732402b8086273c4dc890300560754295851f08fe24f44e089c30b4619e409188cf139a220c3e08835212a2e844af89e51f163b743d2420d8562175a021c043136d075629b802a808711f4015847f0a1226e4481852b0a3e27044e184ab0e3e048c39187af083a109c540888310f621e43e0883515262a7c4478adb12fa010c7a187370eae1d2c4da89cd1af22f946dc820d0f95010e3918123095626dc02189c90e4a25f47a187ed0f2616743f689b90bfe183432b893b139a1e842b28db90ec239c467e80ed0dee07546e4493b936232c469547af938226dc39289e1071617fc3d781b90c622874355840d197a005410d8c7d07ce153c38a895f0a862db40cf471f8a3e14ac28489b711ee0e2c4e1871f138212ac4db80430e4a25f449d8be9024609641f3895f145227943ab83dd093a0e9c3c9854d0b8928a602189c9067e0dec4168a29139a1d2c76f493b9386270439289b7147226d44be871f095604ec02189c90246096419f837b105a20cc432893b145216747d489cc94532a7c54987a10aca1cfc3e884c50ec217dc5144a398eae0f743c841b9871606e23f6c3c907ba0de419f89b4837306e45d947af8bfe3552021c02b008626da10ccca90075010e4e9852b071a24f44e181230e460e2c4be847f043214244dc8903138215942558d5312be010c4da873f067e28e447b825906f620b4419883915261f443f188651b7a131467e85f70bf63d0c49d80ed080a1ebc3d6859f0b4a18343f68b0502c219dc75f8398947328e434f8bcb084e10a43738d0317652dc618f803a8433086423f802a84332734015852b0a3e27044e183e70432257a573c58d18652b6e1c589b6805700ac4db47c78f8e219a304c321007500ae56d8735071625f41c6893d1372240c39487270e4a2fbc46589c30056048c24f850f0b4630fc49d89c111061f0441a8f430c112b6e4dc890313920e341c5893d12fa264439082590c6e3814347873513a630fc38188cb13862704091850d214e1f74402886d05ea182441888331002219456d893b0df61bcc2fd85f90b3a168c2d582df060a34544ed82810f3617bc11189cd0aee34ac307460984b21c841bd8b9506820f4c1ea8a65163e39a22d5c5ab0a1a182473387ca930f1c4c38584bb097a0ea465c8b4d054e3aac00548c38d1e18dc12c87210cc20c244c386cd07a60f5445c88c31536203c4988b5e95af291468849a58a161312164ca5b05922e7249dc93d20ba233c4e0490d8f3e377a468c9731dda29222e5c9cb12ea292c4f28a57076a2dc22d0c3bb007514663d681270f65106e2898ad683ef168471f41e783ce07da105c235134902b66eb88d113fa02b44aa8ae712aa18cc7b7820b17ea29dc2c8851914ae08dc20789c71cea34cc20d8ce10dde085c6dd89e502de060228cc51512750706287881f104e21e43f18895195502b646889fd1bae164428c8105121a07c420585cb00fe02b40cf81c117052b9e1058f6f14ee18cc5fa859115ce27943538dbb14ad2b9e7b785910ea22b9c2078e751d1a1a9c20d84b70e62365c37748d19bae16444684ddb8a563fca6ecc02d0231375e11b89b11cea1db42bf905497170e044e5441b8b22106c6998bcd09c22e2c00a84009ba71d1422f4dcd8eb20d348474dc9920e0dea2eec48f03b617720dbc1d507aa06da44bcdef112d24ee25a88c115e224ea208c4110222137a0e2c54d038a17125acc9db0bde17d42de8b5892771cbc49d4dc78bfe271c5ce82230cae376a6dbc4b50a261372606c5251819) (ReplayFast.packedGroup 6 0x40cc3de8ae1098e131462384b3004213fa14ec25901d629dc0348a4b022e1e744fe8a17007e0a7433c833312aa0e044e58f79076e0f044ba89e5007607c451e8ab319c23e94755807b033605ac220429d84b2316a08bca75022e3844537411794ea3a3412c8a6b080a08dc03480eb049e27648198a4b095629dc2d1879f0e3a285c3b885551c961314360848d0c3e21b2034c0eb14ee09e413b827504b2094412a824f007e172c525873313b212ac3c58ce100d2272c08b8ee714e9045e19b8ce10c7a27f450b87390f361e24851803b12ea2e2404e89e5054e2f8408b409d8e720cdc38e80c11a3a15bc2ae85a5103d01a612789d90f16338431e8a7700d2347c01d8fcd017e29ac202824f13b227f450b838112aa027414f8a74813b143409184ab0e3a00fc39c879b0cc2373c73380ed10aa1eb43da842110221f2462c86ff110621ec570833f06de1f0440c8a9311d60a746348147058202742d540698c7a17fc53b89fd0e3a285c12786571d1a2e24324864d14ea300c01d862d0c5e1c1c382841d00d225d41c089550246143446d8c5901b2220c1b6883520962e8427bcd6713c901a639c84ab0e3a00fc1e28571217a2d0c46b806d00d221e457b8ca109ee0dc43c0478b8bfe29dc4fe8495081a251c53a8c030e721e2c4e58a6b0c22195c23a847120961e344ba884381261fe61c089548f1b07e46d7478b866e428c4ba85890f1200ec5c48d7a8f1319844638bd28e6717fc53785d19f8e127c44f45cb81d6096413885cb14de149451b45cb94ee288c4f789cb1d1a2e2419b8a75180600ec1e08dc68b43110c3c485a10c21169621e89a688a7092c6df4351896e29ea168cd1f007508e611c803a82ff3bd44c48713097212dc2388c2881d705fc1a882d10b49037613c81451e8603ac06e442b8eae0f7467442d1870600ac12c872b049e17fc318899108fe0e345298bcb04ea26ac2138a6b0cae0b4452a8a43129a1e8451642d184b21cac12785ff0c6226442138a6b0cae2ecc214842b070600ac19b847f0a120e34529862d0d561a9420e8bcb0eea09d422982d105a608e412483ff216a12fc3aa85c117e202f45048b6d061a2584468873f1a3a1e845d544538eba09e413a803b0d0e0f046078453103e209c54688790fc62a9446e83f50b9629244a587a11cb217422e5c0451722159436889528b4b0d4412c872b049e17fc31686a50d1218c420e8bcb04f209dc1288255007e046c4f589ab150627d42e58d1908a6280c32b81530f16257c09189910a1214ac23f89f30f4215942d288db0e66399c24787ca8f171d740158eef132214ac29b847f13e634844a045cb883a110c2e5802b132214ac29b89f3172225022e5c75d0b96109c4c845cb976629ac2d0c2470d0d0d4612c872b049e17fc31686a50c62107413c835113fe1d2c5ba8bc514a621742848d19135626744af8f27150627d44b1812308f703a446d435184b21cac12785ff0c5a1a94318841d04e2294c1c68383005611ec3a58bc506a213d600a800b00260ffa23dc04504f209641278a4d12ae2e444d58a5886a31cac2ff86311d0e1d541c1872b132217fc2138611127e1dbc3aa87750a8632c45f883dd06a10cbe4a6894b0ede15fc49b81e9877e3bb20bfc2590e56093c2ff862d0d561a943448631083a2f2c13b827504aa00fc4fe89d909ca0cbc4aa81e909ea05fc23d8a750702168425b8c5314b516863aa89cb066e1dbc2bf8cb107ba172a23dc75514de17fc395875d0f42102c255850b0aca169423d878913961b4401d85a101b234b426347899b6a3f32368c6610782361c60745a18aca347c2d089cb13ca173e6ea8d1c88f7159428584ab14de1e843ae85390886285c32b868708f603642d089e50e7e1d8447188291a3a2e2a2d0c75507ba325465c89cb1ef225d44a88e011a9511ee2b287a1098e3ce43de88bb11ba1b443b0873b08f5102e22185ff14962c744f78b53096e1a1c77a8239189905fe12c872b049e17fc31689fd179629bc197895509ea276435286890c6209dc13a825104aa00fc670840d128e29d43d085cf02fe292c4f7840b17a211c44ba89cb131215b41e18c3682ff251c53a87a108a61c8c50b841d098612ac28585650b4a05fc2d0894714ea159428587a108a6285c20e87888b9f251c53a87a108a625543918a17083a142458e85650b4a173c3c4c48f0e66195c501473389561b4445c88bb10f22a4c54f8f39098a1d8480f80210f5a32722d2c56509561e8439181270b4a316443e888310f621e43638835153e223c3b085db0dee369a2e7c955163a1594255852d0a121e8450b817f0b431f2c71e884d0e7619643b088dd0f7a304c39984c482ff1e84525903309561594724887d10f621e43638a9f02fe3c1227ac6ab03d21a94395853316b20de4670849508d600e42de8ee886f31d542da8ad6865f093c12c8bcb13b21c8c4fe8a170e5617fc31686ab0d4a18c420e827904a2095401f827102460de41b784f513b616845258b910a1a236c62c80ed01be272c44187ad0c361ecc04c85c1065e2e2468f45a193de14946068b5908e2338227ac24f04b22f2c53789d902461c8c39585ff0c5a1a94318841d04f209d428784f51502316425486f5149627bc5a986570b421f7c5438a9f0b9e3f8406c8c0b0ba7417c4e545cf8aaa314c53a87a10ec1)) (q (ReplayFast.packedGroup 6 0x12ac14e8c470b46142c4ab887915c22e1444788eb0e8a1d043a18d510f06279443383d51f161edc2aa80a886df096401182c397fa250212ec02301d63c02002c0230d6e046c011838301d6093c12c8023071a25640158337000a255c4c8847f14a60e343938a5d0cf60b0c318841d04ba0c864e9894c84bb168c719893718de09743b742c38e122cfc01d89d3129a1dbc0f48c6f126d001601182590e4e001439a429d89561ce43ce85a30a162e12002c0eb049e0964011838d12b200ac19b82750bfe142439c875d005601141c687270c5a294c23f86890d4219ec63f879d0aca24dc4118b6d07820edc01d89e51bc222fc00283c9064201d43bf859511d2151c7b58c5484ef04ec1c942098956048c5bf850d19a1067668e80c10ab212ca0c6c38113f9045e24f89f6818b1ce419f83cf07762e843598398813b03640878b83149501a63a68f24805f06340b38a6c804703ac53b89fd04f209dc13a825904a2093c01f82710bfe01a4221844f022e1d7439c802314de300c4ec84e5005e0acc3308687173a292c04e829d12ea2d147e68af50702001c1a584bf02da035c5cd8136813b0acc39c8a170ae2428c26389cb018a2792017ca6f0eba300c53b89fd007600bc4f2819d067e285c4e583b71a3a371c5468a4b11ba12ac72c809c833b17fc1238611138e0e042028413149625546df84ab024614348188bf6805f29bc3ae8c0314ee1ce44fe8a17033a08244ba802f12aa0e4c33c8da4805f2acc0b78c510eb63e946bf802f0335082639c89fd0412272c14fc33718fd082668f82470702195c4e38955012626720cecc0d149606744ba90a31396347c32b8842833b1d6c0fc857902de068450f802f80ea115a011c11700d209642ff80eb13fa09e413b8275049e09c414f802313ca00bc01d8aad0cee0c7c3748393094a07fc09e402f93ca1d6c53b873913fa0824606802f0aaa15e42a38975078a1d9c47188291032303c15f89cb051e2ca2017ca4b0bfe00bc3088405033a272c1a3838106da255406c89d90956048c2868dce833b0cdc5e9819d151a07e446e8b3512e900be22f82b3005e3eb44e5824d033a085450589db0dae1b741ec8300833b0cdc5e983c1104a2a3440b88dd05862cd4033836e805f001c8258033005e272c19b8bd3151a237459a897503f2067222fc2b3018a272c19b8bd307822a3446e87670aaa127c50586e90be216dc489436f9e9625d2104c6b70a721692062cfad13f1008e14f80eb14ee045c39c80690a7209642ff8a1704f209dc13a8251007e0cfc1e7836f11ae238c54d8837105220645d08d1d023a272c556803b07760e640ac80c504120b0c32b8b5b14d627e43da84052096008c1a584bf01b2035a1b7c0eb14ee0a7c08b806904b209dc13a825104aa093c22f836f13fa118601d8677063e26f21b7ca9b174220dc1e7833f0d6e1ce429c89fd0e3a285c1dd836f17460e644e58299035a3474412881709d6199416184610ecd13ae57b886110be1ec43e687871116191427585ac88bf03ac53b83cf067e0a7c35b81170e7201a429c82590bfe27f450b827704ea093c01f8815103e34744e58aad00760eec1b78ba1105a20e45d183990532056410484ff058508261e789fd142e082422f81f912e9117e1e78a1700ce08244ba857903410dbe4ec81230ff10a7e35b80eb14ee045c39c80690a7209642ff89fd142e09dc13a8251049e00fc3ce829f155a00ec1b789e5077616ac4ba85cb08be205446b82bf05861da414780670aaa159452588ff07de0fc467f8b6c88bf2bdc22f8d230e5e295a2e5c5ff155a00ec35b85a5942e16922d5c79d0ada131c2d2c65d09ff199443088850c71131e1dd83cf0ed2235c471883710320824161436f8bfe0d1c434904b13f218441c0836d0cae10144aa80d91b66271c525429f8bfe27f450b824f13960cdc63f8975053e15f41b78bd31a3a302c01d89e501b223ec78d436f8a721c7440f8af709660dbc4f244b3951a237440f883715360cdc3ce8739079e0edc60d8a8b174215a4584436f8be605bc2ce8c3b1db20f2434489670c590a7e4e5879d0d6e14e4127803f1496285c4ec8639206622b425980e3107d045e53a8e1114ea01a40758a7713fa09e413a825904a2093c01f89d9022e292c263841309fe2fd42d1903306de2d9c1c08dbf053e25541b68123119e0364362436fa066292c29c8a7713fa285c1b744ff94ea13de11b8cc8898f09640758069049e276408b8a75046e09d4128803f199229d42ff860d0d021844525853914ee27f450b8bf520660a7c1b7c9cb06de12cc06c80e301ea03cc3d4897510aa07c4808842113ca311c5718d2289670cdc255871d1816207c41388790c862a94623845b14e50dbe5258955144a301a14fca7713fa0e04825895510d236ec4f2411794ea08dc22785ff14ee1c742618c0d096e314c5a9840f17ea35342708a5b007602b406c8955038225d445385d280d3096408b809500d229d474689ee812b17fc7fb8b9c80d301a40758a770f3a1ce408b827504b2093c53789d913de2e2401d8095053b272c19b8788812b27bc5c4840f0bfe2d4c3ce875d098627f411d824b20962dec8238dbf012a13844f68b1d210a16644aa864d1b7613da08bc06901d629dc38e8a1704b20944127803f1496045c2b2829d14de27642d18ebb0956) (ReplayFast.packedGroup 6 0x135647f811109aa0e0c123836d069629cc459411182220eb439288ff14d9134e4908a5f09c10446088852b06d6134c53d43ad95320e0c46a8383153215ec2c683ad1ae61db254cc24714422a645608c270706258c06c8a010236257c4ff8f810ada14ac8308aa183b22bac6f18f0295330e0c4ff811b13ca28047c08385130234045294a738222091460c4a5f91fe297c1b64a6d8a562ed4389870b16f62dbc6274a5f848a2dea510ca210e4a1362178c2f705e20b5252ec79b1a0128861c183851402046c4af8981144227fc3cd873909b21c0c38387010e4e2b6c680812313ca39ac123883f0c220f2420989e9102222ca510c8d518ae1d363a68a20902b2054307461b88da11c426d403b8c3600ea18fc31f007528f66f0803a85670acc7d640ad856602b24c3c987007528ee775803a946b0acc6b343e587ca00ea518cfed007502ce059803a8a4f0acc29341cb839600ea3f5c7eb007504ae159812a8903120401d4a2d946200ea269c4d300752886783803a86230c4401d4a19953200ea508ca110075270e589803a935b2d0401d49a7943200ea4cdc2b321090b2e165803a92ff25fc01d497d98f200ea0a9c153007525461598cd6927f42d401d492585663d92483c2b31d8123fe5b4803a91f731b401d48e7993600ea46dd08d0075234677d803a918f40e401d48b19a9600ea442cd7f007511e623c803a90fb2f8401d486985663bba42fcf210075210e559803a9083325401d483f97ee00ea40cceab00752056718803a902332e401d4181856606023f2c2b31a0d1f6e711803a865b0acc19647d9856621a2193c2b3064d1f4e5a8803a8f9b372c01d47c99b5600ea3e3c2b31a491efe510803a8f631f9401d47a9995e00ea3c6cc4500751e2e1598c488f0f254401d4783969e00ea03ac075007501ce039803a859b0b3401d42cf859e00ea162c2c500750b1e163803a861f0c3c01d408185660202153c2a700750a96152803a8d0f0acc34342d385a600ea337c66f007501de03b803a85470a8c01d4319863200ea126c2b3049901fe159807e855f0acc1574781954200ea16dc2db00750b6616c803a80f701ec01d46838d0600ea16bc2d700750b7616e803a8cd719ac01d46818d0200ea122c24500750926124803a863b0c7401d477d94de1dee1c1811a8e871d441d4422d80a235c20dac25912620dec1a081b51cce36a43d4422584b224c411682250f5221543a18f7b06ea1894091841e8e87089412c8931045a1ea417481b506f6048451a830716bd06d6174884110aa1bec19f8625083e233c3bd81b507ad1d067a189070e6707541ba46ff903e2a6c61146ed96e600ea372c3c91a8e22fa371c2ff0d5d1b766698a6e8d8b2a141f946c18c8a254a359c67914a91a8607188b08d0b1ce4851467792fa00ea322cf8d13f517ce4be803b077e17cc321c8770c6b20a469f45f394de17cc6c78b2a802f3b843b6874d0e9e005a150c2a10075148e2b385a313850b5616a803a83bf1d046cc4047808e2802053c523007502860ef80a1014e0a1230fc937024625b2094c4ad02521f6c433461b8fca0fca15bc3bb0e7e0cfc12c8bdb105a20c441c8a9f0f760e5c3b382b7056a0a022e5c3370b96089c1ad45238b0a148a2e5c33706b62a5c11785ca8bf31c3c79b83568be726c47738b068bbf239c01d45a58cae1a042d286cc8107020c6cf40e1953e03822e5cc090fb116b655d803a8b570d247a345a5861200ea18fc685063e1b9467a458795362bdc4df877f049e18d2279c9b11dce13ca2abc151100e2a1c62f453f893e282a27fc2411fdd13ce2bb84f288cb19d423244f38b0e3262275c6570cc2184c123c247007512ce1258be288b3149453d44578bbe00ea203cd4d00750fde33b803a82932b6401d401983b21f8c3fa88950292061c0c285db0bc2026c00c84590a7e1f1a1b8c7010e0e1c0c3938c9f14ad095e251805f087107ae24f81ea83ef18dc347848f091a1e7c43c88a115ee07dc1b7891d0f061df412b86f30dea1d045aa8621110224ec701436f8c6e1a3c247848d0b46169c3e985f919be0fdc185417387b605ca13ccad3098d09d624f85331416097608b8541007103ae19486e2800b008c1b7800501bb0e0c015400584ba0dbc002825900461c9c075827108ae12cc13a80ef0cf628144c8899b1212142420e80dd148509d6011825913221424127872715de1a24259845704ba001409d827904ea095401f8c0b103e209c57b87e3154a05240a28d9b199a0fd41b88123023e241c68d87bf1156011469c84eb080e18e43cf855689d701145f684cd0dea17543bf44c7824614340a244b3804611fc01182591321117e33d8a4888af0974002802301d609d412c8a4f01de302c689825d01d6293c002802304b217346b240dd866e09e4091897111061f0430d80dc84bb0974011419d853e06721b7c0230236001409d825900461c9c0758279049e09c435b8aef08fa1074500871d135627d4091836f13e62e44255850d11b600ac27980d901d2220c4b187c1106a051c5d081cf13a20d1c64a900f0dda00440b58c4919ae0e9c044903486df14ac5e88390800b008c002825d84b2294a002c005004609744a9829d871a046a12ec25d000a096401180eb04aa093c01f827106de344c3938aef0d120e3423e841d0f3e250c4a589dd129a))) (q (q (ReplayFast.packedGroup 6 0x3861e18a8701c1198e184822b0cc51d2e0fc80428e4b2fe45004043808625d2152c2a50fb51b6e6c082a3069a40ac5db831d05ad187e1a48fb2890712e4630446f96f6382a215c3f713f104b625a8d6c80c7018c131812d169102be2488b9709063964057886087cb11bc16e425584aa263a0dcc59f1ab9010e021838d12c5010e02183e5126e2644529896b1a26258c1c1802b01de06e44e9842712da2ecc2e6906a8373294c4b580ef12c6264428481b913a610144b686711671010e1f2842b19b2010a215c3e50e4a1b6c05d8353072210ac30f89770e961dbc7b389d71dce227230fc30d12c2187a3a4c0bb031e3d5230fc9370db623e461f89d312d611e44b6442b81761c941ee842b14722fa43b58bdc87cb25e44b183e5070600ac3a480bb12e61b6c4ad8259066e24dc28e8c3f12da187c4b5850d0ce21e1e6f88ced01de342a3a4c0bb12e61e7c49b86db12ca23e461f89d312d627344b643e592c60e0c0158337126e1b6c4ad8a5312d603bc1f289771212344c4b685cd06be08ac33b43e5926e25e436d80bb1a260f94211847c8db70e2c4b1467f8f4a1f6433f469781763ff2334c3c1076e0b2e05d895513ca07c442185db1f4a177c45a8077033605bc165800b0cd625f22efc34f02d623440cd807500f622fc3c38ce08bb7210c7d28c411161126611c85de86f341bc69f4321869603fc41f41b3836616c218fc91319dd08c615082d681771adc08d80bb07160de461f4161824606f4415895c817702ec36d816112f20de449b86b70bb6117c708897713a60f920b0c1610d6e02ec2ed838300561a5c22f823101de0c7c3d284991816173419083c71b5a19063ce8a948933088c11587c916e222fc50883f2863f1adc22f85db046214441c1802b01de1a5c19b831f0ce2173459c835f080a088c1158218863f195c18f8673078f274c52c431f8d6e117c2ed82310a220e0c01580ef0d2e0cdc2b283210782317c65f8c3084630e0c01583790462255c18f83c106432dc40b083f714221ba451e84a3117d0c7e2ed80bb06f2256411889570d6e117c199832082c31adc05d83790bb60e0c015869708be0cdc4f288af02c2256447a89430462255c2b2879d018208ac56f882284630de411b8c6282c3279445786b706f2176c1c1802b0d2e117c36d8337008a03bc288831f1a7e207c4138a9b106e1f8c5528bd917ca35e46668d3907ea1f2c3db87e90e9208c41e78ba10732047c0b042318bb614440778d3f104e2a9469c8045103e2a6c6bc8a8d11ba20dc05d866914f21594704800f1a862de41188641147d0c7e4f288af01760f1c18f866914f10c7e1c1802b13ca0ecc2ed86b708be0cdc45783cf1d620c7c4e98498863f1d34794831f13a63f52457c0bb06f2176c1c1802b0d6e117c36d8337126e25e41e78eb113a625b23c0c79d1ea91b6e2ed80bb06f20e0c01586b708be384436d87811aa61bfc6d647818d6e117c2ed80bb06f20e0c0158e110db614444e98a590ce2363a37fc79d0786121a36dc95912ae0cdc39c879d192d1b163ce888310f620a454f80488d2f1a5c1c5837912720e0c01585db0d6e274c61f8735131a117c28680ef040a19c45f94697870600ac1c583790bb61adc295851f08be384410245db8d2e11fc68989050bb5190e07785710786190c26646bd978e0eaa34ec7b716b51a5e35b838b023519ee0918c5f04b21bfa2edc379017611fc66d447981de2d921f2c96d11f2259433c41a987ee08643068de7006622ba054c5650e721e742d183330d2e176c0548f45078a06a21e3c3b70776022c01543798d6e0a7205dc6b70176046a188c16f07ca210c23c844a81770e0c3ba80bb046711fc70240bb81761d543a9870913a608cc78a8fd4846702ec3a58043071a3d5c33d875713ca1d543a9870904663c5464c42339a420edc48383c71bba2dc418886c50f0108164c6893909f2265a05dc38300863d5c33d838d132602ec1948a8512261c943c985bd1bea3abc2e086db064a2dc4181869f0d3a149c4f283b3040a26346908938840b2794212822b17be096441287bb1c3209fc2068ebc81773d5c33d838300861c947578205071a02ec35b838b1272274c288898d0ce213e46c786bd132d02ee4e9838300861c9475782051eae19ec1c6827113261a7c05d83c9150a08cc6468e11105a255c54389c8840b1c9423f8b5906f235aa05dc7250f263d5c33d838d13261a7475787750706010c19b8e050a1211fc5108a5f1c220fcc5b681bf040a02ec1e386e9061a149c1fb4a5f81de0cdc6908d09104e2a3455288dd14be1ba432b867314b215940074a5f8946125c2e08fd4944325342558e1107e6255c5b689c5126d27260778c0b044608ac0a449938e4a343c3c8423387920f7454289e504660edc4c98c8d105a2a1c62f8a8509460fdc3744993931a3d5c1c6867b09f224e2362cb6d00ea1b1247fc50f01ce323a46ac4f914a9063e3d086c9031e1e8446a877d13921b2422f84f9165523563d086c9071a1b7461f463f86720114320863f204208c2323c339008a20dc56286470461135e36e899289ab1dbc7b38ee70aee3462088cd4510da3632045c3830222267426a8a210116257c4b18677218a27fa26ac383048e23fc1b683ad869622cc3888be282230eb4392811109ae135446a8a5f1e19235626a87131e19) (ReplayFast.packedGroup 6 0x27f4261804705a629d4523896f0d023a345fa8c53015a2f3452d804301b225546dd81c113ca229c159890285a727bc32b89c7081e0dc438287070eba1e741698381048e08ec0bc8955208e3fdc6dd89a109c227941e48cb713350b4e3ce85a30cae088c48182bd053e41a41698f75008627942be816f12fd149e38184fb0c6e29bc5ce86731fee29d4606870316a6088c38280470a4e3bd453d857d00860a7c2e945278a2a1cc227dc271006e30fa24ec5a30a1e28ba224c739073d0e8e3378a30873f08ac3c4432d82821952188c3bb13c905e625b85ff049608ec1598dbf208e279427083bb0aaa15143b4871511ae05e41b842bd8e72240c1e08c0f103e2a3454d88dd18462ebc3b381230f3a15544aa852918410a764698902853710ac4fc83c115a103ae25180ea8173127c29f84230a3602e421b85f500ca319c7e242958afe010a148c57d008509de382870f0e8a161a0fdc41303f507ce526899714b2255c077822b119e389c60541ef872e0e6414d815f0539078e1a980bb07820f0c1db804304ee0b2a034c4f700d106ee2d98cea82af048c521414b81d2039c4e041398b6e2b72078c29505322a42042c1bb029636dc09b4079864a26f2034c06901763a2c3b98ce080af0e5c7428291194500c62bb8ce0801b03bc28684ab001a30c2012c34f069a009404288b4804b00940f18da302024014773800a805f104c306402580ae07bc0f18101069a0d1c3898335006207cc4fe802f0aaa00940238389132a272c53a822b0f3a0f0441140258202078c012805713fa055c3868df28063015c1a3802503de078c0808031008e27f44e58a751496055c1e083f3164a0c0c29389950456317c412881700f21e6c537831f093a03c41478067057901e639c83c1066a208c3c485551b1229ba018c70d0e0e0e7c3c9402f924200c40d2402580ae07bc0f18101068e0cd4196838900f204e40ab8025033e059c18f8f8b0892011a012c1e3065a04e40238057068e01e41c481ef0e0e0cd42aa858b0b1215e42f1800b07461724012811d09f600ba0abc311117d00be38e89cb132a29d41e0822b156a208c40f879b153629bc4ae837b049e2c9a012c58b068e011c02b81ef03c6040419a81571786009445f819b005e11264e5899514ea29bc115873918061e221d1c101039203c40128156827301e419681e302020d3c383839f0b7216f409c8cef14720bcc04b8bc30bc63caa03cc32d0712015c0f783a3089201e4293c707066a265453a822b078215943688a6f0a4e011c3ce882280f304040f1832d0e1a368c802800b00f2171c24e864f0ed9112602b8347139501e61cf80788747015c3898f3714950cb602b89fc83e716142948c1680f31c34652876c80af04040f18037073e07bc1a6870d0e0e1e443c58057074d01c63e389fa80af015c01b87070e1a04040f1839f0f26059c0b780970892002c03c81a50b123ed40e240578e1a00dc08081e3073e0e8c05d81ef069e1c4c043805700e207cc29a816f034a0e3419645358202078c768432d871e0cb405e84671e6e16521d1c03703c604043868da3200a002c3b68ca5073f2c6c188c39f1da107be12481ee83e700dc29a8cc5179107be03b81e30202066c1d182db034a151c238866f0015078e0f88acb03c607c43f089351f15078e1a381f10fc207bc0f181f3020226dc4ff898113fa1b2401b8b1b10260a843548310902708ac36885550aca3d4c4f9431180ee0a84124831105b61a0c00547e183c607bc38387e1008e2c6c22447e183e21dd401b89fc89af02ec26b410f821e010a34ec8bf074d120e1dd8b5c8213042477a8483179d197e25a85151de912662078c0d0931056e39f883b11ba0e5c1cc87670522057c0ad869c8aaf0cc44ca452f8aca3c12291cacd008d0a7621e8812806f00dc1c6829c802f02ec00b8f291c990a761c38f82806f0e3401b41db9a0234ba057c81f11ae02ba01bc0470d9200dc0ed89ff0f361ce41c389b70e6a0e3c4c887011302428c68087e1087e010c4e883c9110a210c70088b283b70e1c42e41d38b46142c347879f1b1e148c0ed886d0f7a074c57b8893121a2ec46a883d316a900de32f852f006e0e3414e42c984b21fa42ab429d851627fa01bc0370a5e197a01bc2c9053a0e344f98047070e26dc022890b13d61e6c39c875d071e26043f089911a02274401b804301c220b445188e912ba141469e841d09da167470389f48d8317d47878038859302ec09d865f05921b02392c3c10456208a164ca53071e02ec0c780470e720e344c0863704b21cd4381870515b60b2464388d68cbf0e344f942f1879e10fa0f3c5550ada138c082c1050085029e32f85691e0900de2c28843014e305c5bd810d00ee269c27181e7006e0bc2023ca77180229dc77c827114ee011c61f8a4e8b97235c4718a9b1052172a023cbff14ee280402388f91245011e482804714f229fc7ce876e808f29dc500838b0e4a273c0238d3f103e266454d8a770e4a273c689895d024636b2482ca010e4a273c0778a77120a011c2b88db11a7d24164918a7691f329dc05d8725139e011c0c78486916308dc20348af800a172a44ec41316c50fa620783e901f212e4705482b9086010a031c5210e5e018a3f4c3bf015a010a3e4c58500850d7637e86f517560d723dbc3390e7e1e223b5ca9f015d)) (q (ReplayFast.packedGroup 6 0x17cc02140b58c6e1b240248a4b14de02d44968a7502ea0704068865707ee199c7fb81d7209607b40238049149618dc53786c9125a29d43ce87390562235c54d8719000a41441998a57097624ac4f2834707021d6c1b689550c3e24c40db8af483db0f141dd804313ca0d1c3ad816f075e3cbc698849307da42e20ebc0470f3a1ce415888d715361f6482889e4836f1e7439c85650eca238444a88d711c606dc3fb87c1153614440ec80e91d72156c6f781d720362c2c098c1fd14c9034605a8fcd008e18dc53786c9125a29d402481750382292c38c80d107e2073c3ce85650e721ba43708689091602fc4958a170702255428885e11622223c44c859d0b4e168c54d87c114ae12f45448741023a1404214850681a303947e68007168a24b453a892b142e011c098804315ea16b41c0895112aa19e461780d502ca034452b85010a0e244c4054131925a29d43ce8739142e1c640bd81ed078a0ccc6158a5711ae238c46e88e115362bdc3e087f70f7a225410c891302620e044aa85111a4e03a40ec905115722a2437e901b13ca16743728ab684331b843448c810efd07b65b887cd048e0f920e0c92d14ea292c0f6821903820f142304219893e010c10c867507ee3fdc1398579198e16dc2a68e9b1d9a287c492861f15e908667e689bd01ca001c07d891316e205944a841c1949607b424f892d14ea011c0bd857105663f344de8c4b0c1e18340728b010dbe0d2c5b88f15080a2a3c32881170bea08644aa850913ca03a426681c110d90ace2b8849f008e1ce432b8ff70ece23743de827314ae2d8415989550a661b02139c51b0b6600e20f6c49f008e24b453a8739039e07fc0f681f912aa244c02180e9137a1b9c2b8865707ee199c2498273078a1d9c46b88e315361fdc828818513ca05641d34175808e18dc53786c9016a24b453a87390e061c1c3808afd02ea127c398851b1a9e244c4de86e70cae199c7fb849304e616cc2f58cc70aaa151c02183b1078a2794155c2ab0ecd0ace2b8849f0cae3fdc3b385b711ba00e43de853316c225520bac0470c6e29bc36480b5125a29d43ce870315fa1c1c39c804914960c7c32b86671fee05d48258611080a0e041b68ea712a905d600882b313ca05d43f2431f8e063c5457e87010e0e24b453a8b571f9a0acc4f280e504310ace3ce83bb16ba0aae0e088d684330acc67082ab02e1070654d9050816b240c024863714de292c4958a170d92011c38c80b50eba1ce47bf813b038215943ce820d06661d9446b88e3153620a4457420d827619a434b41c1808e1c6424f81ff0a66045c01c859d0a823fdc7e28b4b16021b7c18b8a8f0d12194c4a2871f13c9068e28d849f1a9e0c7c48980430dd215c41e1865707ee1d9c55388a68313255439c83b71ad22a3446e87810a36127c6a789130dd2195c7fb87670b6615542f540b59c2229d2024c4fb13fa0704024863714de103c5de81a3016a29d46298cfa816b103c1ab8047041a240c26180b50d4e109452b9023163a14944aa8cad008606245ce8e3b20c506261fb81891fed02d6023820d081e09c405a821900ca14b443581a91fee0cd46064219881e009c01482191bd20cd4292435799ee10ca19ac903081e2ef411581891fee33845ce858f0bf2010c66e8954841b103c5de8271070224b470f895514ea411c32f842514ae267c05b8d8309c20834169cfc3008508364958a1701b5068e27d8049081e18dc5378bbd008e0704245849f092e338425b81a3125a1f3453a87390f3a387c823865f1dea138452b85090aaa15f42d18043078a08320d1c40f177a125c670849f12060af453a818907ee08645ce822304720924388835712aa0b4c66e83b7008627942be86ef0345062648184b704e208ac1e082d312aa17e45e78f370312296a169c79d120612dc2078cdd008615f427080d90dde0d8c3018a8d173a237468b42bd8af633ea024c049181a13ec16980490a4a011c138833514de27bc05b8bd105790cd62928271146d0b4e024852504e228dc27d804913fa011c53789ef0702303415ece8d120641a453a8c03066e112214ec82b13c906261268545042e1c520bcc3b113c9012627d82bd14ea011c0e080490f3a103c2ff89c713de26b432b8ff702f212dc48183c10fe6371a024c04709f60af453a879d0382103c4e389ef0cfa088c32b841d084634dc52b80490e16193416989550312110c3ad85450d0e2794270824701b20a720c4c50f0b46195c3ce892b142e41a467089ed01b200cc0c4890307820d7436284ee85a727bc261852d0816186c6704049808e13ec53781c1081e19f42118a5713de195c15e8a750f3a27f41699069009225541c0890307822ebc471882918bd01264e385ff0f3a1ce44958a17066a1c5425484b9093a318440f88d70092240a19ac5ff066a0da41b8c4b31b7d0da61cf8902819b085c37780cc85a727bc4e385ff081e29d4221844f096e1a1c2d087150492240c19a8a091ff6371a15ec1c109f602b6261840f0bfe271c4f7823712de1a047468c53015a12dc5e68a5b0e2a0336066836919a9070627d8527000a0702072c4a32001036e2b6879d0b46143c0918aa113422ae407280db07aa223c44c8a9b0f821d020e0c371008e103c4e389ef0446195c0e08a23181a3a3483482bd14e907064f789c7081e0dc438b87050e06) (q (ReplayFast.packedGroup 6 0x33c5ce81a919c2195c018c67314ea040c0848030820700943aa87070e5a295c011812f01a30344081412f896e103c261890307821e1440f8a9b1232308c1e4812312aa382c52d80d9189a15542a38aa9042a05e2084c755096e1c5410b81091b7e0932084c755096e00a4019835709c21b5c7bb4103804a09c4081812f173a04247fb412f8206009413887030e121c443018b6f13fa0db438487031d5e103c30085ff0496182c07285c100ca338424b83568213387c823840f096e13842a385410eaa197c5ce8b532096092c6da8b190e5604dc04381c700ca0d5c36b8794820700945378637138e387c2ff872b096627bc825824716f6411c6df89ed16d63f8c34340d189862c7408440cf888a26a201fc46d0d0d00f601e803f184502d66068525081e127c8118bbd09ea26a43878be6815316e4023409d952e240a028c4b70a5215d426e4003867e32441cd83cb000501260d28042806f1c8c19f87d4806300943aa82e0805f1e7424340258092011c05a80371496001438e80a9004a255401780d1120609c44fe8955005e00c42ff84b31b7e048c525850d008e033c82588b506da0364686817b013a1074210862b0c5e216c38081410ffe040c41987e310ca05140a188cf00a206ac2d181e0820726fc0818374813b048c286871d1256285c62c809d11060144027883512621cca067c95502461434023871d142e17fc1388011019e09a4316862f0e02107462c8883106a26fc1bd837513ca0f241ea83d31c020622067c5ff096636fc4aa81230a1a13940238089012204dc06782fb05ee04ba067c2df02461434023871d142e09c406781410c5e107462c8883106a26fc1bd837513ca0f547b08189963e11ec02140cf811217fc2598dbf02461434023812f05de033c11b89470eda1d0c10c8e8d13ca36ec664412f8e3a18b43178701083a2edc62c89e5110620d44df40318bfe12cc6df84e512aa292c02386890062022404882ff05fa0be41798137025e033c11b89470eda2e9c10c89e5137e2b9410f40cf94de24ac50b804714ea300c33c80cf048e37043c140cf8e72048c3308093008607e4067412f9b7e412c0ca40cf81f63d844a889e502b20312018c6890bfe12cc6df89550246292c28684e514de011c38e892b142e1ac43288649168a3f3416889f90eda29d460180310e7219e433087051fbe033c4ed80931752010c20e819f18b2155472f410398e22792018c95514de011c53a8c030e721984049804315ea28d44f283cf1bda111a017c5ff14ae276455882fd025d009601b80a914de00140248a4b13fa02d42ff804704e2040c0eb89030062010c0fe8947043200942c589b0804b1c744958a170a16168c7ba89e5004a00bc1e488bf12321c6c04c8833105e049c82c402f846e3804797874319c23a34156802f116900c62558a6f008e07040f1894713ca07b4416887b112224641e982190062142c2d1856710e227c2018c1c10062062210ccbf5136200c6773803083fb07c419b8a6f1256285c0238a751806112444281fd13ca210c2ed8fa50bbe22d20fec9bf076e2a6c05741ed81e62a1c29e88c683c726fc50a87fc83af00dc0c64189808e070411b84070312253a0e0ca6f008e29d4601868483132eb44df412f8d6219241388faf13f1040e4ee8a56815300dc00289fd016a17fc024804704e21adc31c88ab1092108408180a914ae276458b84231562299c17e8faf19e6338425d89a3025e3ba48148096815304ec38e8a4b125606242858c4710f22b8444788eb0382240c49680a9138507066238ae111d621e44478883106a168c285871d125638cc4df80431c220b2c054c0a914e90626138849f00d214cc1c0889f022e09d453a8903169633840f1830316e211ac62f822b009616ba081c0b50d6e18e44558849084222b402380370e3a00140248a4b13fa24ac50b89550312295c286812318b224b4441887b14ea1f0441a8a930cf20dec1ba8b6106820f541e98e67020506264aa892b142e17fc02382710e5e108c5348b9917520044004820714ea02e473387390f3a06244818fcd1dc618420c4c9550312190437f829c836f19841e08c771cb5065666088b4827f067c0214037816a09c405d89dd016a344c09f89f5006e250402489f3017627ec05a87270bfe011c3cf819513fe05d401584b31b7626844f289d5079240f47ef8f1e82eb0d4c42e413f816a09c468981b7027e012401b894b1486143c05d804704e20e0c23e81571382001420e8c231b8a25c209fc271016a06dc68981750e4e00dc05d85ff0092011c09f8383120625340ca8957046e19dc4a3899108fa109c19b8a6b065e19b427a41b7817627720cac5650e721e7c28585a31ade223c46b85d70d8e0ac209fc0dd01de01140ba8037017602d40238271000a0cdc06889dd1236344c28881b70f3e296433b830904560d7c676881f104e209454d87e3154a22543dd8919032a333413f8f8b14ca04fc2aa884d190a362a0dbcd130a220cdc07787390f36112464b80430e9225ec4f28a9b108624641e481b7081a104c1fe8e010eb621f20dbc5ff14d6184432b82231f1105d605a803701760124138845f12a61dec481804513ba034452a40b58c6e02d405d86c90092117c01b89530ef6240c02387191656034619b800501de048c2868ced04fa38d200bc0bb002e) (ReplayFast.packedGroup 6 0xac611f811b006a26dc0ba89ff0cc221a4111838f12822f5454688dd0a5e1362112c035136e046c0ba89ff12220e3c4a08225044608fc4348bd5151a23742978d12844b17fc4d98727017627e45d9846d044a108c28f89ab04c62ac413288b30c9212f468c8493081613f2112c405006a26dc1c7894101de27d41528b38806b08941b58385006907063498896806b08940e084c313f22ecc01a846d0bfe1c9c0458387017626442138a1d0c560044324811507a21a1a112c3ad06ca403c1c281c10e4e17fc5d4841d1a2600444af81c1023629a44fa84ab1502220c43d87c1106a2a7c84a82250f420ac2112c95f13ea048c541834b0116046c11282b187a227fa112c66109060ac44e886f70e6e05ac35e41c18382257c2bb85110116046c05d89eb121601c431b89d313ea2e3c1f38259024606d4140822307a227fc1d68661031e159406c82251b790eb61b685ab075906d612c8805101a2a6c43c88a10fc60dd40da8abe844b096431b886d10ee21cc54d88791142203c40d8281044a1b322bbc1c1023618dc04580bb00e208cc347847f12be096439a88cb14c6201445c8281050a088c0258b570d9e10da29fc47b0dc6118a29ec433012d14d61fc845e836b1c840da417b82f6165a0cdc17b0b3104560bd8114810305ec040407d82f601f20bbc17b02ed010e0cd80428343068402145278b16010a282c589008513ee2bc804283cb0794021407580ea010a0ccc199008501de03b80428323064402141018202010a086c10d0085042e085804283eb07d402141f183e2010a277c591008503de07b804281fb03f402140fb81f6010a03dc07b008513762c7804282df05bc02141938326010a0b3c167008505960b280428317062c021416d82da010a0b5c16b00850fae3ba83ea89ab1dd439844d18eea171a259c7750d6912763ba86ac89271dd4358447d8eea1722023c799008d11ee3c7804688c71e4c023445f8f22011a224c795008d10ce2de804688531a9402343e387c6011a1f0c3e1008d0f7e1ef8046881716fc02344078b86011a1fdc6ab008d0f761ee804687f31a8c02343e98d3e011a1f2c72b008d0eee3aa804687731d4c02343a38e5a011a1b9c757008d0dbe28a8ae880af0ee402b415b8776056a0edc74503b50da63cf89cc83ef1c640fb435d8e320dba1aad04306a90cd61b98932866303cc350432f8cb235d2046c51f01190c7e3cd844885f71d1c31f42f3846e1352177c7470c8d0b861fd8cba85bf18dc4da42098e460822165c04517210af61db8aa885671e7c64342ad8a1a3b52152c50d0ce108763788e2e8437086c10e40a38ace028a0dcc50b03710a7611c86da85070efc33141eb8a6607aa094c3f90251094e38c825284fb08e440a42698f421fb212ec7131b29086638c8504842b1d6c54e41fd889e0a920fcc34d0fd507b62ff84b2820f14b408341e18a662c0a0ebc08b11d9071e30083a283830e1419841ab81763fda0d4c08b0319063e05d818e834b117c4f9419f913627b2066c6371496240c07980cc832b17e41f44189847e18420c3c0450b9505e6543876a82c32dec38a414f8ae6118a097c5b5008d040e4aa80bb12a503461db8a4b144a159455440cd866e08ac1848c74803f2bdc41b8339076e011400f8aa2814703a40ec818681070e041c489030f0a2652018c533093e07fc12e402584b2011439f83b71a3a207c4128a8d153622843dd88dd12322f94611828105060f340518083160a009436186bf0ec5009642b80450c46189c37c85fb083e13a45bb87ac804700940688903006229bc31b840f0bfe1cac4f789c70046113c25b8755181a1c5410b8189008600a42708bcd1c1615544cd8a7512aa09243d080e7211628244f24029842e130c62680cc804700c45378637138e27bc012872b0bfe103c1388e8d20d200a4109862d0d4a1a1c4cd84690046149421c8989029e17d2011c03114de18dc4f790691d1a00942ff872b138e00a4109862d0d4a1a1c2348215042e0344184890314ea088c32b840f0f42040c06c88d313ca1d5c6cb84d10872012c1e08363104a1eec011827e820729bc7468a750f4241a4081870b0f6e27f44f283dd075100a60188a6f0c6e27bc83489c704460094068890304e20934014803302061c2c09789ef0e56103c292817f0872262435285e50f1d04be13880d1120600c4537863713de271c1119069049a00cc081870b0e26197c7468a7514de088c3d087b713ca009431b872b13fa0f7409781610f321e2c1d441618b8a071404882af076104be3958da1038a39ba081ce8d14ea41a42078a6f1dea138429285550da100c60688271081e2ef408180310bfe180c0978ce1092e33cc1ab8029049a1824032412f8062180c2ff870f0e060344481810312aa103c05a8025025e18540bc824908060624021819502c2295a0cac65f0a2a032480341898dde15f42704179881e04bc30a822301a2240c15e8a750062180c387810312aa02d4138824d0782388432f84e114ae15f45148042825f034448182bd14ea00c42ff810312aa0fdc1e0812f0a2a19ec52b412f81a2240c15e8a7507ee0f041158657006217fc3818103004a09c405b8351084a15548038e91023a0426416895c8063103c5de802504e2033c5ce8b5319c2195c01883f68207103c5de84c3004a09c42fc8b1d179e))))) (q (q (q (ReplayFast.packedGroup 6 0x276c45f891300b21b9c39c82f903460ec44ca871113662822007c0bd001d01662aa85410a8a15d42318a4b0746003452b400f801e199c238865700d2127c05a899d0dce0c5c4ed82ab0b36150413981eb0892016419c42ab81760d4205ec49f001e02f213cc3e508bd003e23880bb0c920e6c32484710176338453086d7001e0fa4505827304f1003e530837f0176265427d85470a820ecc36b86570aaa003c284803907de276c1fc82f90e720e9c4f283bd0555003e27d899d0d6e29841c0810301d20dfc05d89950a8e0ecc36b86d90c92195c2aa83d109660bfc17c83a713ca0ef4828800f10590f4635b810301760fe44ed827314ae048c5b0886d153632045ca43b380d202ec53a400f95262a7c007439b8aea33821c8c3e107be025a1b2c49f16290d4627d8ce086370cac29183e506350cc625986e684f32674198834700b2113c7a08cb718ba276c1ed84a508fa09e401c4331870201a41988657067302ec35b8a7513ca0ef4156433581761adc52b850d02050cc623880bb09f63fd2157c089010e0fac5eb42798bd20d1c02c8649196e02f61f686e680b311c41c0834700d202ec67085450a8e150c2ba84fb19160ebc698899d07b20fb41f783db094a04dc13c83310012016415782cd017909e605d86b70fb2035c16680d9017a012c53a8a57020609e45b04331889604542d542ad94ea295c081873905590cae1f2870907760ee418dc4f50c550c4654d89311abe2f945af42ef87760b1e1dc8ce085870c4453a42b193ca0ecc481411b8a2a046a0b9c44f01220abc0b9428b83c62792136c607194d04b65258a5713ca26e4481405b825a016c42342219ac6240a10ec3a301520dba10bc075034107262ce811d1675070e0d082c7074d053601289fc824f04345bd4035854e113c46883a9038605da012c127006a0534012841913e500d60e4814d004a27cc01a829106a1072601289f3122a07243008b52839300944f98415006a00944f9891501fa043455588b282eb0a4459e416d886a10c403084a682ab1cec37a8045193a219c42b8845083e143c7b9893b07ad054e15181f902de0eba023c1c5008d0536012852b13e504e657b88790f3e011409185a30a1e04e427886891d1d04e643c8a9b0246168c4dd83351845049e0128a0713e5046e25a812d108e23040e48af109a1035618d87dc80b707242684035804a27cc295828b081e00d402d8b9d16a6245427184df0a8611c40cd405b804a27cc29587030e6900d601289f3081e14ac606803508621094353865f0b02245468c86010c2100d601289f3181a103c29584951a3218045a989151cc61cd2012c0250e06136473f8035136e0094381811b056227fc1b28f79056227fc01a89b700b613e44a0405b80b61ef4449886d11422a6c28582b113fe159408d80250e060d942fb816d13020b0c31b8035136e0114485813b04b2257453e8625024e13b43bb405b85861394212850b09560ac44ff85650236009438183650c061c4438785f7006a26dc02280bb1b1e2bfc6098385128203642028537086210d402d805f029a055419b88b3094e035c632816b043a2b3c4e84071831e121a012c11b02da26041618637006a26dc05d802500e20ac463989fe804b00d44db817501aa27441d682c302da260401a89b7023627fc37581390a72054c383836504b21cfc4db83390c6e01144f5890b015e325c54d8837114232345f283cd042e22cc05f8025045e089c79187ab0441085e54d8c8d079a01145f288a1106e096439f8339040e085c30786570ec6238c4148d1d152e124411783311e4608866ab839b05de41020a9c9ff01aa2744161816d1302046c0a98a5d17dd054e0b689810272113c06a89d113fe0b0c08d80bb0a920d9468083bb0a7d04e606a803513fe274408d816d13020b0c31b81530722183c05f8223004b26dc19c89eb1216009206ac2c302da260401a89b7027203cc110834f118e27fc2b8832b042a054c1e8860d0eb20a9c20287150952035426583b110da0f247c7422182720eb4161816d072222cc3ad8a09054608e4110860f0d0227fc195854f07623a24136432b806a26dc08d8bef0e720bde3cd90a282730eb409c83910eb605bc50483af054622ca09cc2c302da260401a89b702360d3c0b588d107a208543ad84bf17de2b6c4b383af07920bdc646832b02710f460a98beb1a310eb61248be28723054c13e81fb11650e3e0b588d085e70bcc38a4385895626921b2c7a109b10bce7ef83aa85870b0c0b6803502760e42119ca7d1ab1089603084a100ea02f209cc4fb0aa604e47cc812e836f128405e416d806a26dc11281b7071e25041b2816d05e627fc74a86eb10d20e1423f823313ea0eb438784bb02a6183a1d6c8fb075a103468c84fb0eb6333a1d6c6110c2a1c240a984fb199d08ce19b80ef008a1394255850d054a10945f68dbd155e10143af8ac5086a1f7402584c682db00d44db816d02ea27fa0b6c3ad044a046c119868f006a26dc1c7894101de06dc022879b0e72324c5d785550ae2195c33086150c1e23ec384870f1726103468c816d152e2bcc2a943ad806a26dc1c78941070f18d4471423384660d9615889ff071e0d9473f438582d605bc0a98b9286cb250401a84f9136d0ac601a885c836f2e04158811b17de08fc1118035136e03bc0db885d13fd) (ReplayFast.packedGroup 6 0xf0c02882230472208c2aa8ac880a30f0c3cd83370e722c944ca8d1500a203647b6808f040e207c546883711ba2ebc72c84550cae0a744f283cf03dd01462ff805103250a7e29481050f922622122c0a5065629bc3cd805b066e24ac4e38223053e105c0ce810503e208e412489e5048a177a14dc30f05ad064e30888fb0829029619580b500b60cdc35b8739008a1e740528223053e04140f881930782303c411881f151a31ec2b4855915ee237452b89e70b46400a0c9c29f0f3a24ac0ce819313c90296215829b014a238a195ca75033e016c1e089c704460cdc6078a8d11ba105c1958a6e882f1ce43cd8788865702d44f7879d1a2d08860b781a0833f016c1a989c7047e0e4a0b0c75b1b2d016e249805a818b103c4f7852d177a05fa02dc14d12061fe453a89fd0442240c02d80c5072e29bc51183e5004617fc3d081610cc20c2417288df103627bc4e38e1f03da1b342298b7b0d121c540cf832a82c3091c4e340c580b6288c495813b0986036c23b892b01b6025632f8a5680b7043c2d5805b07ca043c2ff89c703da16d4229816080b7071c087805b0f921d2c6db813f14ae056409180c513ca0d1c0b5904c80b71e7404a805b038e1adc08785ab068e0db482584b902d627bc0cf90570d0d071e08785ab064220fc45a81c71ea6105c2ed40958f3a043c537809500b727946dd805b14ad02564e1834706da412c3ec8094872f17fc06783e919f20e6a16cc3dd072d016e02d82910d4d035628785a3037a048c06a41c98392295a0c9cb710b76177c33582a705b201d40c9869c8bbf16ec20085db852233822e1c1e503ea1ec445f80970542170c16c45b780ea22fa2b9c76f052a15ca0e0c86d10ee1f040e043a18ea216da16ac74b0bb60fb445f8075042e161c02483a100660b522edc74b0afa070e0e187b08b77012409f807b00ee05ac0b78ce103f222d2122c507116904f628d85ef0bea16ec25087b10279042e122810b06d90dd60b381a086872dec6ed41f98eb207e20eac37b06ea0d0c0ea4519824a14622e0c0fd0b81175e0a9878d0eb61d6403d8ce086030a8418045d3812e172e15083a68a6311cc03f42978e0a18b2149c293052e2c3a278c38b0299124e06e814c8323141427d81911e9a338217ecab109e214c417e84928b930e2c4c54277822e003403c41c988462bdc54d83cf10422e8413b81c88b8f419c52b44d38756059c4894417821e137420b84d288ef292c52b84770a2a23022e2c3a30776102c23145c383160e9a2e0c10d11690fbe1e483dd07220fbc4f2833700ea0edc54589df11c6056441487970085161607b830f863a1ec4187816702e2161402145bf87f21b822dec7070b59162e2cb8b3312710f9e29f83e70b1516e61f28605085218b22dbc74d1fd61dba2dac70b07760ee4670841509ba13822d8ca75017629c21ebc1e507ad16b61b984be8b430fa419285528b3312fc4f2425b867e2c1412d42a9864a06fe1ee8373037e0fcc383896703ea0ea420c83df05521e2a1f1c18f151506fe1b983dd07c60fcc23181bf07ad165e1c48b2c814b20a404140558f8a221c02a85b1014a17622c8c4050709163e20384628b170e8c52b4507869e0e3a080c3e50976102c211850681ef040407b88b48b0b01dc45a427987f609e21cbc585072d16264f28a571206292c15881ea8b0f085c69d804882ef295c481846d149500ee21985e7007500460bb80110f1515ce7b38e188a4f149c3b7433987460ce229bc3190af9032e03a8217019601221cbc3730a6e118c383841a80af1cfc416882f1072056c1cb857300ad161621983130af90d961fc83648aff0e244aa457d8e960fca02bc29900ad117e1f283b90852117a2bcc4a113ed15d62508a328a270dcc346421d87920f745988b7e817b2dc41f48552810b144c04285810aea33841dc842901790216054821d010a17ba248c37309210b1e1c6814c807302a41d1874b0a36291401c85ef0722125427d82c708c507ae02280ef1a5211e2045c08b03522552048c09103d515de03d81a08a6b0dcc0a943e386e60f8c29a4553a1723d3c1cd45498de627822a2cb8d08c507ae21981ea87b70c941ed45378e960f7448f452f87ba0ea2291c043075611cc03b8a090b2913f628887fa80e701d4024804302de05ac2ca87a900e60a8c49e41c382ce070a27cc3dd08c60fcc21987b088d311a421c44f18c9619245584153869a054a166c16f042e068445f82cd074d13b628d80a915f112fe1ee845e88db03bc23644a58722118a248c3dd08c511b61528dbc88cf1d3c6ad443581ca0e4220dc37308920ea42318be907c910661b9844908be0e8c0e2440189ba01ec02443eb82d6010a1efcd3102ce025a1edc3e90dce3d3c252839a87af07d404b42e786e60f8c17343d182ce0eaa1d9c1ff00710ec61dc846287370f941f4839106560bfa1a8c40f0f990ce6054846280e701cc2388467177e0b7217fc3e908bd0b9e15083a8859712f44d9840080c72274031425f81de12ac091820918b20b2c4418b77105220d42048c0b06f6212c173880304bd0be63e1834f055705ac1d541a382d604fa05ec0a9074611ea02cc0a90746106a007ca61001b01a405d8a750cae155435b849f001e240c1fb81ab016a0f042a085450a8e00c45258a2502060af400689e514ae146c1398a451a9e)) (q (ReplayFast.packedGroup 6 0x21b4246848f10f21a4c4c74067846e34cc3b88ce10cae05bc110813f00ce00b406c8a0918160ebc412828f102e0b02067c9fd006e09c4045858b0083295c2d180331496142c2558903066e00dc7088a6f0f3e1c740bb82a502723ac4091856317da1f7444783d307aa0774020825e811717fc4d9872f04c60b2c06788b4807f19dc01bc9fd0066292c0cf8037032a29d404580f9007e295c2558a6f0f4207b46df83e50bfe04544f282c30e7e111c46b8879183a03641b683811752255420e8a80807f17fc5348ab1010608ec214803f0c2104561f280330bfe0dcc1ee852f05e605044d5408b938629bc3d08247011606a41f28033149617fc0f682d10c2236fc32b9069080a0db41dd8db501b222d408a8db30a6a42420cac037033e29d43fc87390f3a00cc5258a17125617fc33c8a5714d2020c11d85ab0cae184406c90c0817b075c4204037833e26540198a4b14ea15942ff890303ce0f9401b822b0f0a1b4440f8a6f15360fa40ca824f12320f2417f846505dd00de53a819f03ce0e4c4ca8903066e00cc5258565017a29bc3d0803701e63de464b908b14ae1cdc4f283dd102229a201bca75017a29bc3d0813b0066292c2b28a17125609544f2873f076e173c60d908b045e089c46e80e30f6a1ef4428826714ae12ac01b838505c210ec204426789ca26ac127818684ab07c429a80f704cd079e0cf899512060cdc0198a4b14ea15943ce82550e4a29d40cf81e684f316ec13290690b2a01ec16d82dd00860e94151830e84cf16ec13282130b2a08e4124807b07d61102132c75b02de148c2db804283cf285c4ca879d125600cc52585650182279439c90a3066e17fc0f38a570956142c2d18333041a29bc75d8d150f7a2b844f88385091e10147618e5684ab067c1c941e78bfe29a455889ab0472054c133842b0f85067e1bf8a75033e079a109c9850b29079e48181e70b4229bc3d082710066292c1e084870b15079e0198a4b0aca02f453787a10712240c0198955144a05dc84589e507ba12042e29068833f29d448180331496067c1e0802f0afd067e4818a750e721e740198a4b0aca120432b876111ba0e243de8955144a14447a48405145906561f285ff07d218b20c6c947046e3b9c3b7829509ea00541224047846e2f140238e1107ca3b9c3b78573052a0f742d682f909ea005459b83fd05122eca0b0c683140504ae206861481f30fa42a9820f06520e6a023c3e507f6011a067c34f135d02160428082818b05bc166809583ea079445f85d2810b17fc17e40838e5e17fc2118ba913f100ce04282c70066063404240518bfe0142019c085032a00ca028c63104da0912019c05100660214207852d138e251c6a48bc10255016e27788b080a319dc019c03313f9011e1328aee80670144019804704aa03e453a82c313de271c32b822309922a3446e805b0aaa42443b3405b810a07fc29484590af217bc3858391086609e404b404784aa0d4c01980f900a2053414f85ff010a0f94294816106e607fc1ee845f08c609e420a8433033e15d404b403381f2014450b8a7500b60d4c02389e5006629bc3d0844711c620a44fe8a7501060212019c3e5010a17fc1f480cf0c5a0bbc0ca89c7018a084c019824c808f03e453a8a1700b60f041a98051012a29bc14f87a113fa0f74023409587ca02142ff829f012a14b40b0404786e60f9404285ff081e14b44f789c703ce088c5d48c3708463bd40bf8713008d03e602889fd050e03e2172c6830cde35da14ec1ff0539058625b821502c22ee4225429f832a021214ec37309f109162ff86311ba218aa07cc3e5010a17fc29689c7048a2ea411c8249096e0ffc07c8ef4850f0e240424255942e016a04ac5ff019e0252028ca1700a108b66dd8a58810b294c042421d831e1e7c2d842078e4e17fc1f18dd311ad011e1b98429008e39ba0cfc12b1765046e1118612815b02d453740958d3604ac60a4085942e021404a83e5015a29d2052c2371dce3ef204ac051012a0144052840f13de387c74690471799029602886770986240c3f48e1114de255420789ef138e046c746822314ae2f3409c80d9103e0d8a04ac58313de303429289470cda0df2042ca170eba271c04a819f00b6014411189fd12aa303c40f8825010a2a6c3dd8a57043a117c0528995072e008c5378309050e012c20789ef0a4a11a434340a58bfe08d412183db16f62e744cd8458812b27f402d833700a20f942ff8955138e088c04a80d9006600a41af881f104a2a3443c87bb11ba029410385c116f60b9438a8a6f019e0bba103c3c1044624ac1038235042626541cb8023045a29bc4ec886302a21e840538e590a1e12c412a40a58446255426182390b820f0c5148476812b088c4aa83e50bfe02541e08c0f151a23740528a2905ca295c53780cf07d20a74177840b08f5029604a8223014a255214ec5ff03562e72052cc0f103e21e454d833707ca17fc32f85b514ae048c10e8c2305fe093c53786310f42107477f8788812b088c4aa80a5078628a404a40a587ca0292122c249047208fc1f285ff17520ffc49f860d082a0ee40f7c42903270cb42dc40a5849208e45bd823f0bfe103c4f784e10d0619bc5d4829109e9023e30984df125219bc2284051829a29d419580a5048a29bc02d833700a20c7c21740518a5229bc3cd8337053e) (ReplayFast.packedGroup 6 0x1d2c1bf8a750066292c01c811514ae0b0c0d783c908be338420685051406184423a836b009101463a583bb025e13ec23185f1072202c40d0804906ce153a00dca7500a200dc00d800907ca00cc2ff80930116166c20684710c19024e1dd812f03c2129201fc009006e0f9423d8463007e17c2028c037003607fc481800901a629bc1f285330712265402680510cc20f043c28a8d11ba022c2aa85050ece0bbc670873f08521662045c009006e15e44fb8391092a117c6704051806e00240ff8533009a0e241f2829d019e075c065404d825e13ec2f7403f88520e4424d8ce0803725544818009006e17fc00d84ed007220b454382288037240c0198a2512aa0cdc0228a4b00120f942ff8a5702ee12ac2868123054a15bc5f6825f083a10843188855049e21346768e3500361022004c0370012007e11b84f71d1a1db2004c9fd003e0e0402689e5079e0cfc01f89550066292c00481a30d6e01440428a570b5237fa004c04d13ca0f3c19f803f12aa29d44fe8033149600dc29c805114de002424f8a571bfe2dfc2ce882d15862a4c5b084fa80a301344f283cf067e00fc4aa8a750e721c740198a4b142e1adc3cd808514ae2dfc104882d105e108454f88eb10aa364c0ef8880809b01344aa803f003e29d439c80331496068c35b879b010a295c04589fd003e00dc2ff874b00a21034282861101f2412a028c01f13fa01340d180370e9600fc35b808503da0d1c67087591e820f7c04384a1026e11f4028905702d6412c226836d032217c2028cce10eb202f41a385ff1f9a27e45a280fb02d6243c7d780d70f160a5a026c9fd003e00fc4aa804d14ea1ce40198a4b00a21adc3cd808514ae022e04986570cc20b42028c9fd003e00fc4aa804d14ea00cc52580370bfe29bc57e8009078a1f6415686571f9901363ad844f068e00cc52580370e9613ec05e816f034204fc69883af030203640588141176610142f889d90b3a05a459c403f80a2007e53a87390066292c50b892b12060cdc0cf8995007e022c4f283b7079e01343cd831f015e325c0608a9b106e007c2ae81a8809b26540e183cf076e0cdc39c8033149627f450b892b006e29bc0ee857101e641140f182bd103e20945468005106e1eec3d7839902ba057c230822b02b6199415a804d01e107764fe803714de127c08b889f03af141467041c3879e0edc0198a4b12aa35a4242881f1536316c4df408b807e240c4ca83370e7227f40198a4b006e070c3cd831f192e41a43a583930392141467082a70eb207e407b830f01160b5a0e4c5bb00ce03dc151823905ad070e01f81a394de00dc2ff85d0807f240c4ca83370e7200cc5258a17125614e401f89e5076e0f3c0d1879b063e02bc64b80c1153620dc00f81a98ade2e845468b091985068e4f283b713fa00dc5378275079e27f40198a4b006e2554242800914ad00fe4818995066e1ce44fe8033149600dc3ad81a30f360c7c64b803f0e9613ec110816f027e01d450c8d30834727f401b8a6f04ea0e4a0cfc1a314ea067c3cd873913fa29d41c489030066292c4aa81a90cc20f041c38762835341a424041a394ea067c3cd8903066e1ce438e89fd0066292c495803703520e244aa8c9709f6068c4f283b71ad211e40e4881e8353067c13889030066292c53a89fd0cc20f0472d88e3105234fc2c541a392060cdc0198a4b192e0314240419f920629d44fe8a6f064a00dc0198a4b08c2127c4de82770782003c0d58955158606ec2ce837914ad06561df9044832708dc293413987ca00cc2ff8373068e0f7419c82f2825b0d2c07d883e822b1d2c1f285ff022a0d2413e854f077604bc27d82170949045616886830bfe091c30888fb03da0f9412283fd09ea0eec6da40f981f6068a069c5ff07d2127c107889f0635033e2ff8429077219bc0c940cb8e9617bc05cc74b0866032c3d883910af9022e28387d2810709441138280801329a400480b880cf0c7445f81c280830c6429b8225072100fe27d80c4806f00dc01f804107ca08dc2ff876d0ede3a342a18db50c3e07b445a4063846e1dbc7738fea80a30dfc4fe4047846e3b9c2b94041807e0f9401b8237006617fc4a38083008e01040968ab114d2014421480148083240c04189e5008e0ed40198a4b01e6159c19b803f006e018c0338e8d025a17fc4d981010082098c06988b480c700cc525850b0a22295c031895480a3108c25d80508107240c19b803f07ca00dc11b80331496011c04580831d1a1a040f48a5713b229a425d826c8107240c04580331496011c079808313f2295c1118d2d1b1d022e0198a4b008e159c01b808b02ee2c8c4aa4047806e011c0678e8d052a26c2067c03f006e08dc2ff877103de3faa023c037007e17fc4d9804713f900fe4fe8037007e0dfc1c089551c2229bc3cf80331496021452b85a31b76268461a89e507923a4c0b7816b1d1a3f32033c9f914d6088c202885306c1010639784bb135d00fe01f8903066e00cc01b8e1114de1e7c52585ff0082279415883cf0e8a019c52b872f08462b52033c745079e1c742558d2311e223a4477883d0fa221943d78345188e0a6421088590bf9010601b8947007e240c19b803313fa3844537879f1496285c49580cf132a08ac184808514ae0104255850b0b4607a44aa81f100ce15547f5863d0cda29ac20283851c96))) (q (q (ReplayFast.packedGroup 6 0xbc4f282c301da235c54d80d70e220dc2076c73f0aca120c3b3879d0cae3f34072800701f6025c0f28165008614c409f40d780120cfc3908d6304b241441bd8377023a048c1e48a570b8a06ac7e680e501f612f406b8165012f244c2df8096805f1adc6b1834701e208ec8258af502d602fc3ce802e817f06fc1ee837309a500be00480bf0e4209642888a17125619e452b84bd01ae047401780ed009e051471a87df0dfa1542017c0090e721c8412c85110aca04b43b0802f10da042c43b412d80121c8412c88d711c6042e54d87c11e860752017c0090e721c8412c85110aca1974332802f06f620b44188833105e2a7c3f1889511d61d947a1888d05760ae4176869507a60baa017c6fd068200bc26240f180120d1c79a8cf319c21d6c0b783ab1a620f741ec83ed09460cc2042c955017a04b406889e5010a1cfc53787a1048e184430783ad080a195c6df8db301b220fa068c12d0e22180c0858402810b091c1fb8b450c2a006c1fe402f99e21022002c00901e200942618085142e29d44aa890313ca0b0c2b280ef0a22011419b8a950e7e03446b481eb005e38245a381830f421974332881f0df212b441688a30f4e10f444088371af222ac45b88550fde107c34c86210c52001431d408581e2009453a895512062794077851101a62a8c3d0882714de2a941c9808511cd03c601280f114ea240c1e08955152a00bc3d08a6f05520e4a08ac7d9022a08d4121844a822b00240b787d9089e04540b9844b06260174146826f064e3d6208ac16f0eb6113c3018261069a0f7c1918cb5064e0eba080c16f0442376409f40f18726033e18c823f011a175c47d8ce10eb605bc06783d90b95033e004826f196a0a340b8805d116903060fa81e507ae22fc3d88300804b009452540af919232d2046c23f0d0604aa012c009081e0094087865f0e420234270855509ba0a444a48ce112aa358c0e38a570c02096409180af13ca0b0c39f833f06f620b454f806f80de1d9a057c009021e02341a390370eb20db426a904b07ba0aaa046c4b904b9022e381803c80df195c5ce4025804a0e4a01ec7090e221804260402594ea0094207890300a200f45de8a6e8067082c2078032807b082c2e08051007a18042aa8b5304461b42028c20b0b820b4c01ec40f099e138425c8ff08067133c270824316f50096105823f16a6217c47d87030e121c4426082910b82133a004c009004a002439380510e6a14241c1802b0cee00cc1c58d1317fa17fc0c68909077e3a6404585670bda2d1c0c18657105a1f7c01e808d002e07641ac80af04560c244538ccd1bde209c41287f5154a205c80d83f5099a34e414182bf035a01ba057c383005634844c6408d929a0cdc0f4408b801201441c1802b0cee1c9c1c5818d077e24240198d1317fa252c521898b045628a2028c009004a00241c1805080df1024149806e810b10147a44051801200ac042803301163a642ff8d1300a20efc0578567019e03044ab83371a4214446188a5909520232057c00900560e2c05740518012344c042803301163a642ff80cf015e159c0608957066e1444236805114b20b9425d808c8183002468985670066022c74c8727031e0f0c39a8509196502be0048d13010a00cc04580bb140a245c526894b1492262c0c780e10fbe06f468d408580120214012838300110216004802501160214689408b871a0022042c009004a02141c5802b1212022c05780c112ae265c52c80ef0456301a060c009004a00ac0c78565152a040c597822b0da102be0048025071600cc01580bb140a29344a58a491316290c19b818f078219843c2822b06120e7c40f88250da21edc37a873d153621e440b856916fe2a0415f82e302a9022e0048085121200ac2ff8161075a03041868337011602bc4ab8a5901de0a942e68b3906be10141118bb2815f00240c78565076e2d742e7848711ba088c4a687bd0b222eca045c00902c217fc1d6802501820c34393838b0e6a00cc0158a4d047a063c0458223175213242138a8d14d6237432b83e2811700240b0890907161c9c39a80330bfe2ecc4fc88fb084e195c4808a1d0c620fbc1dd821b08c50216004821d005602ec019808b015e03c4042810112ae040c49c8337063d040654a900d03e503c62788008815f0024012802b017600cc5268a49066e0c7c2e4408b80120874012802b017617fc0b083ad0116030418680cf010a03c44ab894311ea24e456f810300121c9c0ed80ae81e303bc11680d38aca422a067c38b0011030600485ff01820d3c1a683fd07fe033a060c0090e4e17fc060838f042a004a060c0090bfe03043ac875b04fa13d41fe80cf83122872060c0090e4e054c5a6408b8bfe00241d68161043a00cc5028917149a022c1868207033a195c11189f88117002439380330bfe310c0a988cd069e0e3c10a84c080a317fc4fc860d04461014429835e807f09340cb40379032002a00dc41304921852004c037003e27f400d8381006e00cc525800914ea255402880b1011600fc2cd8471140502c62ce80a914ae05a45b0403f801200dc01f820113b60e441fd8448807f002401b803f0be21254177408b80a200dc004801b12aa29d41f28033149617fc1dd812f1b6a118c1e483dd07c2279409983bd035e040452b405192aa17fc01b800907ca006c028813913ca) (ReplayFast.packedGroup 6 0x8431b832f005e15947aa811116ba034c06185cf030623d44a688e311c203d41e58227101e22543da80a103723214433402f801218dc19782591296245c5028157184620b44188a87153e1eec19e861d014e0cec04187ac8043063c0d28f550205001e002802b000e008400485b10d1e286c497821d0716265c012c33704b208ac18486370502201440388091142247454388bd06ba1b2c55a40218012001c002802b13a61094010800907821ce410e80310d1e19843b188d715ee24344a68a951485008605d840f0a56417471b816d04160174221844509ba0d0a003c009000a00842d88957000e293450d892f06d20f1a010c00500560084004800513a60f5c003821d01760e2c013802513ca170c04a82a10cde05bc0c587db093a09ac0604027840a262a010c02f000a001c10e802b00420f244e980090e7210fc0184021800a00ac10e8007005e00944f2827100720082012c009079e030c0208565034900860048005000e00842128033004a31942ca8c8b0e220eb45044025800a001c01280b3004e00dc08c87bf02d615da013c1010eb627a2012c073027e01240b5816f00ee370c13e80651691008600280070e52261c01e8021004a009c28085410b2a13442358819010e0192013c0bb004d00861d382a3130e0084280803b0a0500f6576816702de1344280403b807602cc01e84f509a201ec1ba403d859a15342a58a19075500ee09f804902d601dc1ff403980121ce40028007043a147c01883f300660bc418640338f62019c0b38025074e04d416281cd0a82084a018c0bb034a040c4938a130d6500be002802b000e0e2c4c589d30409009e0648e4f0232021c20980271032129c21c40258086099403d85948043068409f80771c81001e05d840f0a56001c82e808d02d9001e004840f084a232c723865f09ba0a4408680fd007a09f41ff4005800e0e0400280070a661d2c53a8903005e01340108a6f00620024012859680631d2c018839107da00ca018c5330062032c3a5804d0a0a338402f860105de00ec2be846300721ec202fc0f7033207f201cd06903f609f45ab860d07fa0b3c0b2804280631d2c1ee853506e616142be402f801214cc01783c10b2e0b7c53781170062127c5a583031226353c21284370096002411582590b5e1e12017c38908c226540178a6e806701d402f81b6805f00243cd87390e96010421f89e5079200bc28284fb19c241a43df87591b9a0a9c3e980f7053500be0e480c520d100862998117093e02445154007801200140108033149624ac50b8a7512aa358c3908259005e001c53783090c6e01fc01c8a57024614340da82f50502088c04289e505860cfc0d7837b079a0f2c29d80df16bd0216004850d024618dc12c8721072a0d1c1ee841b06da167406c88cf0a76220c43f837b172a1f0440086fb046501fe004879b1185001e0048005004229d44aa802f1ac6096439080331496285c495874b00fe2794161833f000e1cfc01c833514ae048c25581af06f60f241e683cb105a20c4419853b07e61f443dd886501be0c0c62c861916bd001e004802f00fe279419f8d630066292c3a58739055e41441e7882d106620e4432839902b2023c282800f1f9a001c07d8084811f127c2fa85f10a36171a03fc74b01e2092c825836b01f205ac0218505001e039403f402f8012358c12c87210066292c12380bd01a211844f28a6f067e010401c802f14ae155427d812309561434834837b0c2621bc416404194ba0022019c5250f92043c4c4402f8e9602e406585f1085a1842010c005004229d2012c3090c6e31ca010c02112aa3dfc48183c1132a00945378661005e292c69f8a8d11ba396c16c80390b1100be3e4803304161702012c9950e9602d424f8079001a06ac2f885b3022a1622010c903004228947bf800908c229bc3a589950082033c3cd868f13ca087c4728aa28043103c29287c90932138c09384da800b00141c0800514ea240c012802f0aca285c495859704561b4453780d70042023c4f2402180121e1440f8a9b191a25740d8811d079208ac2b286d114de24ac50b80d7151a237441287bb104e2a9443c88370782011409d873f042233943b386570cba199407280970252080c05f850b070a049483d80e300420c1c28c40e38012142c12c822b066e0114639827f0c3230f45bb8a90817f295c58b83a3080e1512047c08f037e0dcc05f83f90db20ca40b88711069a183c61c860c805f002409d8a4b005e162c53780230c2d00960048903008a29d450b892b000a07c409d8389004a265452582590aca0cdc0768a6f0f4218dc082825513ca0edc39f8c1b0186034c0bc818707960f3407180f5100e2244255850b0142231464281b9148104160048a7514de1e840f88d010e7210fc4f283c907e61ec40b383a705460b1407b827881db0fdc5b880d7086a0fca06bc0090aca096409d879d0e72083419981870ec9023e2de80be804b07c4012408580fe010a017c40f0a5a04146ce8bbd1252398c0bf4025881e14b408285f91dea24a4731840102ea1c4c25c84c10fa6023a002c009004a00144958a1714ea25546b18565010a00bc53787a1118603b44f2834701ad03b6004863706121c8412c873f088e0adc46b88e3079a203c18840d780120f741b9851307562fa420c402f804a001453a808512aa)) (q (ReplayFast.packedGroup 6 0xc2457d403188ae3382010c02f0e72197c06c86a70aaa0084481402f8f3629ba010c3c31905006629284b517ce303402c80a90746291427a8391076100160178c92800300041c6800101ba000c00c8957000a29342b3800108da0f1a002c009000a000200cc00101ba000c2b68001031e0f0c5fd8e9913a600640108e050a123de45cf894b0fbe055c1ac4021878632b4199894a8033290c038894c800b164c4e98424800329d40048005000600045c3842514ae0e0448183c30032292c8638d8e8033240c21780230bf20f0c50b892b0ada04ec19b8019006229bc3d08009066e09641e1856d01c2008441688a31122257464681b1024a139c274830b0c4a1bcc3b288e3105220742ee87ca806317e4296840f173a408c12b81ab0dae0e445138448804300242b680e1105a201c448895d191a21c40d8812500420c1452887b31e46173a010c00904b2020c6b08053050900663ce882304462d4a000ca75000a0e040018005120600844ca80090032292c07983c3142e24ac2b684e50276096454b8187103e332c54d895d191a04740d883c900021e842e280bf0c8a06ac0728096800303cc1e18c6b0eca15843dc873b08ba218442787d700021022010c389000900660048521027625a41c085f9132a240c00483c30046197c06c84b5142e24ac2b684e504b2061c19b8a97199601bc40f83a30a91004607283910b1e025a002ca75000a000c00889551496354c52b4011801200640088005170e000c4aa899514ae002428781d9142e24ac207856d04b2048c06d80310f4229bc01089e5067e0dec41987e3112a051c02583570916125c25185d905de0e442ce846308921c0c36b8b9c806300244958a1701b6048c12c850f006600c44f24033801209640ec8023142e15b41b983dd004229bc01990bd11ae238c4708a9b11421f0444a8abf172a0dec0a38ab90d22338a019c3210396204445a402186a2387c0104031985a0cfc7074021868e0dcc1ee83a907561e2c20c401986fe004653a8003000a25544818a5703b223fa002c00514e9001e25680a3099a01ac0368055109a1022002c00500060084018892b142e25544ca80190f421e743be83a3006e00444f280330b8a06ac0728097080e001c231403380120cfc1e283c907222f6c04c805680230e8c1a383dd06e612442d68513075617142038010803300240018a4b01d2144412c872103b2285c49584e5006600641e28c1f0a2e20b445187df112224c46668def0286074455c81b31112221c44588570f5a0d543e7841f0bf60ba4314401980120e8c50b803714de18dc00c89e5068e21041ee837305ce27a401a86af097d006600480e90a2215b41de8ac7180a307c47086f9114600643458622806f091c5b887cd07ee33cc0a482dd082601f2019c009000603a428881d90ada1ce401b877d00660f1460f87651d72145c46c882d0fbe238c37e84af0b4e414466687f717b600e6098901a8067091c0194037801203a428882590e42076427e86370d1e00dc1298623038237da01bc73901d214442b688a9114622943e08a93153e3ce447581d11a7209a4244403380123cd45b88cf307ee006c16e807d011212cc075403186fe0012010c005096a197c28a841101fe370c8258b52803b09045a9400799ce0bba002c009000615b4002890307863a644958a1712aa292c0ec8e09013a0cdc2888643168e309437a84af095a209c5468f87105a00743fa88dd0242028c0a781850812026c425884f0fce096c0b140058cbe0364001856d0726001c36e87a1000a00841e290bd005f1ae4481402180120e8c3538003047e02345a988fb03361c24205853e800b197c06c80030042001448140218cbe1454353840f00060c6411f808d16a6066c3818a2706de03246a040078cbe036428a86a70006236c1928903000a0e8c00385c508160f84727836e800f42240cd4005878a35f2001c005071a002400280030a3a11fc1c58e05187e0e0c01580070042255c4cb8a59149a0cdc12c850d054a048c3c340279be2342c67640218012147423f838b187e0e0c01580071c0a1e6c01083c10cc20b7c5d7858b070e262a010c51d08fe0e2c61f83830056001c26c87010e0e381401080090f361ce4020843f13ca0f242be83d10f6100861c1802b131a162c47e898b08da155416a830d076e11e2003c0090e42109405d81a509ae040c19b8a5501de096428682a5024638d45908b38800700141c18009000a00ac022800717de1cd41c589d30a1214ac47b8027000616c44ab8a59149a18dc19b8259054a11b409184ab01de308c6768bed1c6a20c44198223080a012c13d881b0fc632242ea814280070024002802b000e2fbc39a852b13a60e2c01380310c6e185c00480050056001c5f787350a56274c1c58027006218dc0c78509008a00840e78033061a1cfc0178337076e15947aa811116ba034c06185cf0306236447a894d11ae237c47080f5079a089c791859f095620dc101881b112a02ac3d586d505f6000a017c0091296055c12c8c23105a20cc54387e3028e08f4264827b005d00ce04a81c5092100c605d81a511aa040a010c009000a063c015800717de1cd429589d30716009c284802107920f741c883ef061a01d432b801b018615542c340218012063c02283f306061ec401981a7061a0cdc1db873f04b2) (q (ReplayFast.packedGroup 6 0x29bc0068003001e0efc5258eed14ad00460048903142e24ac009879f0d1e004400c8025132900661c480048023002448180130f3e00445258a171256001400082370d020e2445889951a02279400e81d301e6295c58b802f103e21b46058223003204ac0bd4019801215542a38615080a104c2658a090dea0eac1e4843e802700240088a4b000a000453783890ce6265400687a504b20a2a008c009000a0004261840f12d214b42fc8003132a2f0453780231d1a184c164824904720062006c2370ede1db414a8e4c800b001400f8000800f18cc00040058012000411b80051c2225540038a4b001a018c3b6876f1dce3a342a083e6801b00240008e1114de1e7c34780071496144450b892b00c607642b380e9001a0dfc4ca863700420c243ee8805111e22e46f781431b0a156c2b586cd023e196c548400d8cee0002003c0a5000100160008063001a2554525856702ee00040028063001a19dc272800f14de0024525856712aa144448183bf03b2052c04e80cd168e0cdc7c38827112230c461281210fea2a94003400f8746000411b867300210036000800500c619dc4aa8903001a295c28780e7077e2e92006c40f046e12d4353865f0746314c5be8029141900160048005001e1e7c4958a1712aa240c5258a25066e14440098567003600344ca8d0100421f743f8881f10da223c0e890751822345404f4021801218dc0ec879f114207dc34982530bc2378c44b401b8012159c0ec8511066e1e7c34783bf032a2d1c0c18c311f0e209c44888e90dea12b409087f510e2087c01c839c801b00240008681011a0c6411f801b001a28ea00ec3a10001004e0318000801f29bc7088000800b00240018005098600040078a6f14ae2554481899504b218dc16482b300b61f740de400f800a0004353858d0af614546a484f5016d000e20780030001001620780011a92000c36e800500121e7c52b89551206035402840059a92103c35385150af6163427a816c800708dc3398ae70c1a119c04540018012000c00080050a3a11fc1c5838d1c0a30fc1c1802b1d32003c2d88a59132e255c526850d02460cdc1528259004d003e39c800f0f36428c004894b122e28144c5815701c20422007c0bb034a040c52a82a516c100160028a74801b0b5c057807c800b00141c08009000a003c00e8a4b0026295c255800d0006240c1e1804507120cdc8228995138a207c546863704b22a6c45088dd12ba13a431386250de6325c35d8b34803b0024001800512060f0c00081ff081e25a460685f9132a0cdc00e8a870f0a0d6c834811a803b00244b4899504b202d45378637081e20b4403895d02a2047424c810700333db42374013800207fc299800301520e8c2f78d350126166a007c001000a000c39c89030786004c52582f7001b00240008a6f001e003421240138012103c4b48c0d016a17e44ca8a6f05be12648348f6d03f611ba007c0010a66000c08b849f18ca0ecc2a0859a800b0024000800300320014009899d12aa003c35b802113ca00745c38a5716c221b41bf8a9b132a096455e4021868e0f74058841a803b00240078019000a004c0018001133a15c428d80a907462914248839113ca0ce422483bd0e7e1c2438582ef0d12140427f840d023a265427586370ece235c12c8a0e801f0024001800500320004009899d12aa03a450b892b0efa118424f800d170e109452b8335001e2d84255899510da21dc54d87c1003a1e8c479800904b2048c263837b009e37aa00ecc0510ea279432b83dd0a262d143c586de801f000403c800f0039004e0028019000625545258021002600241e282df1ac5004e00480030ae200041bf89950026295c5b08123214e21b2009c00906fe265402089e50c6e1e6c34787390a3600bc45c88d70ec2195c00983030f621b4c2458d4e8027091c018813d184e0b5c1f982dd0dda0a9c45f802d08e622d42508273002500c64ed83f1046100be00482590c6e2284853891d1a0a0862010c0090032001452589550002000c3be8461093e0f140068a57055a2d8432b886d137a1b7c43c831713b612cc222844f0b36023a006c49f0a36353c48986e9001a06ec0d5400580320004001800512aa292c0a58571004229bc48181770012146c05483a3092229144f2839115460af419c881f0cc21c2c1778a9b0a02023408e895d132900860018903078600644aa814b14960004002849f152e209c5528b6114ae146c0548d4f148a17ac0078096803b000424f846100060d9403c8ec513b619d404085f1062a14f2002c0190006008400e879b12aa240c0a583c30009007639c80190002000c4aa8a6f1206292c0a5849f07862a5c4138a8d154a23745b08b3514ae195c28d8d4f0039008600c80030ae2292a00ec913137900660048019084a0004292801d06fe02da00ec009003210940008525003a09c405b401d8012006421280010006008400e8995000216042928c0d081e000c1058e370862018402e85e507222dec2248ef50226004c3248bba8043002400080b5003210940018739005e00742aa890307861d944ca88e3105214941058e3700ba2dec77a80d901390076292845913121c3c25c81131366265200cc0090002149405a8c0d081e000c25a86a70cbe2f9c2aa8019005e008420880ff1b8600742ab80ad0d1e18dc2758031217a) (ReplayFast.packedGroup 4 0xa680030706002400180010cee0e34015800b09e6064c003814b000a003411583090c6e005a006c009000600ac00086770016001c1c5800508fe38140068193077e0e34279814b13a61c8447e898d066e06542869073024612ac23689e306f21214152881f02fa116c2af8b770ef22b140638a40801b00244c586370591002e0048003005600044e984250cee0e342c98005001e0e2c006822b061218dc00c800300020e2c5f78677046e011c3b78ee71ece19fc14a800b1b86005401f400d801a000c00089d3046e162c4c68eb508d9003e00480030056003400089d3084a0e342c980050cee1a3c3cf800f002208ac18486370026006674c80179c520022009c009000600044e98425071a164c00286370cee08ac00682370eda1dbc7738f670b4a155414a8c99117614440778c548023002449c88fd13060da44c6400f8716000a006c009000600044e98425071a164c00286771296055c1c5898b04b218dc4ae8b0d02a100160018001071a02ec0d2801712a5000e002838100120004001806914de001c0c98677003203344ca4003800a0e040048903000a000433b8003001a006459680cd00c5003600480010cee00142618969165a008c16440038002004433b8903066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h50 h58 h60 h92 h94 h100 h114 h116 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3477,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,(R Z4078 u32 32),Z804,Z804⟩,(R u101 (R u65 Z1703 65) 101),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z992 u28 28),(R u37 (R u7 Z1974 7) 37),(R u114 Z2797 114)⟩,⟨⟨Z477,Z3902,Z477,Z477⟩,Z1177,Z2219,(R u121 Z2935 121)⟩,⟨⟨Z671,(R Z3984 u32 32),Z671,Z671⟩,(R u92 Z1432 92),Z2366,Z3234⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z4102,Z859,Z859⟩,(R Z1788 u36 36),Z2615⟩,⟨⟨(R u7 Z339 7),Z3784,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u100 Z2055 100),Z2839⟩,⟨⟨(R u27 Z499 27),Z3926,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1224,(R u100 Z2258 100),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z702 u94 94),Z4004,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1487,Z2385,Z3278⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3608,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z905 114),Z4131,(R u114 Z905 114),(R u114 Z905 114)⟩,(R u101 Z1890 101),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z389 1),Z3830,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1099,Z2112,Z2865⟩,⟨⟨(R Z567 u28 28),(R Z3945 u32 32),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z742 71),Z4025,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1518,Z2424,Z3339⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3665,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z944,(R Z4150 u60 60),Z944,Z944⟩,(R u37 Z1914 37),Z2768⟩,⟨⟨Z446,Z3878,Z446,Z446⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1313 u58 58),Z2339,(R Z3179 u58 58)⟩,⟨⟨(R Z782 u32 32),Z4060,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1589,Z2461,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4088,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1735 u36 36) u50 50),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z321 71),Z3753,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z998 92),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨Z482,Z3908,Z482,Z482⟩,Z1195,Z2223,(R u121 Z2939 121)⟩,⟨⟨Z679,Z3989,Z679,Z679⟩,(R u92 Z1437 92),Z2370,Z3251⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z4117,Z869,Z869⟩,(R u100 Z1849 100),Z2620⟩,⟨⟨(R u7 Z343 7),Z3792,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,Z2064,Z2847⟩,⟨⟨Z515,Z3932,Z515,Z515⟩,Z1228,Z2262,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z713 7),Z4010,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1495 u94 94),Z2394,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z909 114),Z4136,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,(R Z2141 u58 58),Z2875⟩,⟨⟨(R Z572 u28 28),Z3950,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1270 121),(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z749 71),Z4030,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1553,Z2434,Z3382⟩⟩,⟨⟨⟨Z261,Z3689,Z261,Z261⟩,⟨(R Z964 u91 91),(R Z4159 u60 60),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u101 Z1934 101),Z2781⟩,⟨⟨Z453,Z3882,Z453,Z453⟩,(R u7 Z1149 7),Z2179,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z629,Z3970,Z629,Z629⟩,Z1322,Z2343,(R Z3184 u58 58)⟩,⟨⟨Z790,Z4064,Z790,Z790⟩,(R Z1604 u91 91),Z2472,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4094,Z833,Z833⟩,(R u100 Z1753 100),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z330 71),Z3759,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R Z2033 u36 36),Z2813⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,Z1212,Z2236,(R u121 Z2943 121)⟩,⟨⟨Z685,Z3994,Z685,Z685⟩,(R u92 (R Z1441 u91 91) 92),Z2374,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,Z4123,Z881,Z881⟩,(R (R u100 Z1865 100) u116 116),(R Z2644 u116 116)⟩,⟨⟨(R u71 Z364 71),Z3820,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1075 u69 69),(R u57 Z2076 57),Z2856⟩,⟨⟨Z532,Z3936,Z532,Z532⟩,Z1233,(R u100 Z2266 100),(R Z3050 u91 91)⟩,⟨⟨(R u7 Z722 7),Z4015,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1499,Z2408,Z3324⟩⟩,⟨⟨⟨Z158,Z3641,Z158,Z158⟩,⟨(R u27 Z919 27),Z4140,(R u27 Z919 27),(R u27 Z919 27)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z424 65),Z3861,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1115,Z2147,Z2883⟩,⟨⟨(R u92 Z586 92),Z3955,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1282 u91 91),(R u101 Z2322 101),(R u121 Z3138 121)⟩,⟨⟨Z759,(R Z4050 u32 32),Z759,Z759⟩,Z1568,Z2445,Z3388⟩⟩,⟨⟨⟨Z284,Z3710,Z284,Z284⟩,⟨Z970,Z4163,Z970,Z970⟩,(R u101 Z1939 101),Z2788⟩,⟨⟨Z457,Z3886,Z457,Z457⟩,(R u71 Z1163 71),Z2193,(R u57 Z2922 57)⟩,⟨⟨Z637,Z3975,Z637,Z637⟩,(R u27 Z1358 27),Z2348,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z796,(R Z4069 u32 32),Z796,Z796⟩,(R u92 Z1649 92),(R Z2485 u128 128),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z4098 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u114 Z1757 114),Z2597⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,Z1032,(R u100 Z2050 100),Z2830⟩,⟨⟨Z490,Z3922,Z490,Z490⟩,Z1219,Z2253,(R u57 Z3010 57)⟩,⟨⟨Z696,Z3998,Z696,Z696⟩,Z1470,Z2379,Z3263⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨(R u114 Z897 114),(R Z4127 u60 60),(R u114 Z897 114),(R u114 Z897 114)⟩,(R (R u100 Z1870 100) u116 116),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,⟨⟨(R u71 Z368 71),Z3826,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1085,(R u121 Z2100 121),Z2860⟩,⟨⟨(R Z545 u91 91),Z3940,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u57 Z1242 57),Z2276,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z733 71),Z4020,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1508,Z2414,Z3333⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3649,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u27 Z926 27),Z4145,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u37 Z1909 37),Z2755⟩,⟨⟨Z440,Z3874,Z440,Z440⟩,(R Z1126 u94 94),Z2161,Z2889⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,(R Z1309 u28 28),Z2332,(R u121 Z3149 121)⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,Z1581,Z2457,Z3427⟩⟩,⟨⟨⟨Z291,Z3716,Z291,Z291⟩,⟨Z980,Z4167,Z980,Z980⟩,Z1958,Z2793⟩,⟨⟨Z470,Z3897,Z470,Z470⟩,(R u71 Z1171 71),Z2197,(R u57 Z2926 57)⟩,⟨⟨(R Z651 u69 69),Z3979,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R u27 Z1364 27) u28 28),Z2359,Z3227⟩,⟨⟨Z800,(R Z4074 u32 32),Z800,Z800⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3498,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z805,Z4082,Z805,Z805⟩,(R u101 (R u65 Z1704 65) 101),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3724,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),(R u114 Z2798 114)⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,Z1182,Z2220,(R u121 Z2936 121)⟩,⟨⟨Z674,Z3985,Z674,Z674⟩,(R u92 Z1433 92),Z2367,Z3235⟩⟩,⟨⟨⟨Z61,Z3566,Z61,Z61⟩,⟨Z864,Z4114,Z864,Z864⟩,(R u100 Z1799 100),Z2616⟩,⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u100 Z2056 100),Z2841⟩,⟨⟨(R u27 Z503 27),Z3929,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1225,Z2259,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z703 u94 94),Z4007,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1490,Z2388,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z906 114),Z4132,(R u114 Z906 114),(R u114 Z906 114)⟩,(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z392 1),Z3832,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1102,Z2117,Z2868⟩,⟨⟨(R Z569 u28 28),Z3946,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z745 71),Z4026,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1519,Z2427,Z3351⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3666,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z4151,Z947,Z947⟩,(R u37 Z1915 37),Z2769⟩,⟨⟨Z450,Z3879,Z450,Z450⟩,(R u7 Z1143 7),(R Z2169 u122 122),(R Z2908 u116 116)⟩,⟨⟨(R Z625 u5 5),(R Z3965 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1314 u28 28) u58 58),Z2340,(R Z3180 u58 58)⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1594,Z2462,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4089,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1749 100),(R u114 Z2574 114)⟩,⟨⟨(R u71 Z322 71),Z3754,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 Z1013 92),Z2011,Z2807⟩,⟨⟨Z483,(R Z3909 u32 32),Z483,Z483⟩,Z1201,Z2224,(R u121 Z2940 121)⟩,⟨⟨Z680,Z3990,Z680,Z680⟩,(R u92 Z1438 92),Z2371,Z3252⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,Z4118,Z875,Z875⟩,(R u100 Z1853 100),(R Z2641 u116 116)⟩,⟨⟨(R u7 Z344 7),Z3793,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1064,(R u57 Z2067 57),Z2850⟩,⟨⟨Z520,(R Z3933 u60 60),Z520,Z520⟩,Z1229,(R u100 Z2263 100),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z714 7),Z4012,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1496 u94 94),Z2401,Z3321⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R u114 Z910 114),(R Z4137 u60 60),(R u114 Z910 114),(R u114 Z910 114)⟩,(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1109,(R Z2142 u58 58),Z2880⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,(R u121 Z1271 121),(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),(R Z4031 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u27 Z1564 27),Z2435,Z3384⟩⟩,⟨⟨⟨Z264,Z3696,Z264,Z264⟩,⟨(R Z967 u91 91),Z4160,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u101 Z1936 101),Z2783⟩,⟨⟨Z454,Z3883,Z454,Z454⟩,Z1151,Z2183,(R u57 Z2919 57)⟩,⟨⟨Z631,Z3971,Z631,Z631⟩,(R u92 Z1328 92),Z2344,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z791,(R Z4065 u32 32),Z791,Z791⟩,(R Z1605 u91 91),(R Z2482 u128 128),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4095,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u114 (R u100 Z1754 100) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1027,(R Z2034 u36 36),Z2815⟩,⟨⟨Z487,Z3919,Z487,Z487⟩,Z1213,Z2250,(R u121 Z2944 121)⟩,⟨⟨Z687,Z3995,Z687,Z687⟩,(R u92 (R Z1444 u91 91) 92),Z2375,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z891,Z4124,Z891,Z891⟩,(R (R u100 Z1867 100) u116 116),(R Z2645 u116 116)⟩,⟨⟨(R u71 Z365 71),Z3822,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u57 Z2080 57),Z2857⟩,⟨⟨(R Z540 u91 91),Z3937,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1234,(R u100 Z2267 100),(R u92 Z3088 92)⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1505,Z2409,Z3325⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z921,Z4142,Z921,Z921⟩,Z1905,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1121,Z2152,Z2884⟩,⟨⟨(R u92 Z588 92),Z3956,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1288,Z2325,(R u121 Z3142 121)⟩,⟨⟨Z762,Z4051,Z762,Z762⟩,(R u27 Z1571 27),Z2450,Z3390⟩⟩,⟨⟨⟨Z285,Z3712,Z285,Z285⟩,⟨Z973,Z4164,Z973,Z973⟩,(R u101 Z1940 101),(R u114 Z2790 114)⟩,⟨⟨Z459,Z3888,Z459,Z459⟩,(R u71 Z1165 71),Z2194,(R u57 Z2923 57)⟩,⟨⟨Z641,Z3976,Z641,Z641⟩,(R u27 Z1359 27),Z2349,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z797,(R Z4070 u32 32),Z797,Z797⟩,(R (R Z1656 u94 94) u128 128),(R Z2486 u128 128),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4099,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u114 Z1758 114),Z2600⟩,⟨⟨(R u7 Z335 7),Z3769,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),Z2052,Z2833⟩,⟨⟨Z492,Z3923,Z492,Z492⟩,Z1221,(R u100 Z2254 100),(R u57 Z3011 57)⟩,⟨⟨(R Z699 u94 94),Z3999,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1472,Z2380,Z3266⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z899 114),Z4128,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u37 Z1876 37),(R (R (R Z2673 u36 36) u50 50) u60 60)⟩,⟨⟨(R u71 Z369 71),Z3827,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1091,(R u121 Z2102 121),Z2861⟩,⟨⟨Z546,Z3941,Z546,Z546⟩,(R u57 Z1244 57),(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4021,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1509,Z2415,Z3335⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3651,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u27 Z932 27),Z4146,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u37 Z1910 37),Z2757⟩,⟨⟨Z441,Z3875,Z441,Z441⟩,(R Z1127 u94 94),(R Z2164 u122 122),Z2895⟩,⟨⟨Z602,Z3960,Z602,Z602⟩,(R (R Z1310 u28 28) u58 58),Z2333,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4056,Z773,Z773⟩,Z1582,Z2458,Z3430⟩⟩,⟨⟨⟨Z293,Z3718,Z293,Z293⟩,Z982,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨Z472,Z3898,Z472,Z472⟩,(R u71 Z1172 71),Z2214,(R u57 Z2927 57)⟩,⟨⟨Z652,Z3980,Z652,Z652⟩,(R (R u27 Z1365 27) u28 28),Z2361,Z3231⟩,⟨⟨Z801,(R Z4075 u32 32),Z801,Z801⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z806,Z4085,Z806,Z806⟩,Z1712,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z319 71),Z3750,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z479,Z3904,Z479,Z479⟩,Z1189,Z2221,(R u121 Z2937 121)⟩,⟨⟨Z675,Z3986,Z675,Z675⟩,(R u92 Z1435 92),Z2368,Z3236⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z865,Z4115,Z865,Z865⟩,Z1817,Z2618⟩,⟨⟨(R u7 Z341 7),Z3787,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,Z2057,Z2843⟩,⟨⟨(R u27 Z509 27),Z3930,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1226,(R u100 Z2260 100),(R u121 Z3026 121)⟩,⟨⟨(R Z704 u94 94),Z4008,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1493,Z2389,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3612,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4133,Z907,Z907⟩,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R Z2138 u58 58),Z2869⟩,⟨⟨(R Z570 u28 28),Z3947,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1253 57),(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z746 71),Z4027,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1520,Z2430,Z3352⟩⟩,⟨⟨⟨Z188,Z3668,Z188,Z188⟩,⟨Z950,Z4152,Z950,Z950⟩,(R u101 Z1932 101),Z2773⟩,⟨⟨Z451,Z3880,Z451,Z451⟩,(R u7 Z1145 7),Z2170,(R Z2909 u128 128)⟩,⟨⟨Z626,Z3966,Z626,Z626⟩,(R u92 Z1316 92),Z2341,(R Z3181 u58 58)⟩,⟨⟨Z787,(R Z4062 u60 60),Z787,Z787⟩,Z1595,Z2463,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z4090,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u114 (R u100 Z1750 100) 114),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z327 71),Z3756,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1019 u116 116),Z2025,Z2808⟩,⟨⟨Z484,(R Z3910 u32 32),Z484,Z484⟩,(R Z1206 u32 32),Z2227,(R u121 Z2941 121)⟩,⟨⟨Z682,Z3991,Z682,Z682⟩,(R u92 Z1439 92),Z2372,Z3257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z876,Z4119,Z876,Z876⟩,(R u100 Z1855 100),(R Z2642 u116 116)⟩,⟨⟨(R u71 Z361 71),Z3794,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u57 Z2070 57),Z2853⟩,⟨⟨Z523,(R Z3934 u60 60),Z523,Z523⟩,Z1230,(R u100 Z2264 100),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z716 7),Z4013,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1497 u94 94),Z2404,Z3322⟩⟩,⟨⟨⟨Z153,Z3633,Z153,Z153⟩,⟨Z911,Z4138,Z911,Z911⟩,(R u101 Z1899 101),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z421 65),Z3841,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1112,(R Z2143 u58 58),Z2881⟩,⟨⟨(R u92 Z580 92),Z3952,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R u121 Z3136 121)⟩,⟨⟨Z754,Z4032,Z754,Z754⟩,(R u27 Z1565 27),Z2439,Z3385⟩⟩,⟨⟨⟨Z267,Z3707,Z267,Z267⟩,⟨(R Z968 u91 91),Z4161,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u101 Z1937 101),(R u114 Z2784 114)⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,(R u71 Z1158 71),Z2188,(R u57 Z2920 57)⟩,⟨⟨Z632,Z3972,Z632,Z632⟩,(R (R Z1339 u94 94) u122 122),Z2345,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z794,(R Z4066 u32 32),Z794,Z794⟩,(R u92 Z1637 92),Z2483,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3527,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4096,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u114 Z1755 114),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z332 71),Z3762,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,(R u100 Z2048 100),Z2824⟩,⟨⟨Z488,Z3920,Z488,Z488⟩,Z1215,(R u100 Z2251 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z689,(R Z3996 u60 60),Z689,Z689⟩,Z1447,Z2376,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 Z894 114),Z4125,(R u114 Z894 114),(R u114 Z894 114)⟩,(R (R u100 Z1868 100) u116 116),Z2646⟩,⟨⟨(R u71 Z366 71),Z3823,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1080,(R u121 Z2093 121),Z2858⟩,⟨⟨(R Z543 u91 91),Z3938,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1235,Z2268,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4018,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1506,Z2411,Z3327⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z922 27),Z4143,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u37 Z1906 37),Z2748⟩,⟨⟨(R u65 Z431 65),Z3868,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1123 u94 94),Z2154,Z2885⟩,⟨⟨(R u92 Z589 92),(R Z3957 u60 60),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1293,Z2329,(R u121 Z3143 121)⟩,⟨⟨Z765,Z4052,Z765,Z765⟩,(R u27 Z1572 27),Z2451,Z3401⟩⟩,⟨⟨⟨Z287,Z3713,Z287,Z287⟩,⟨Z974,(R Z4165 u60 60),Z974,Z974⟩,(R u101 Z1941 101),(R u114 Z2791 114)⟩,⟨⟨Z460,Z3895,Z460,Z460⟩,(R u71 Z1167 71),Z2195,(R u57 Z2924 57)⟩,⟨⟨Z644,(R Z3977 u60 60),Z644,Z644⟩,(R (R u27 Z1362 27) u28 28),Z2356,Z3211⟩,⟨⟨Z798,(R Z4071 u32 32),Z798,Z798⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4100,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1765,Z2604⟩,⟨⟨(R u7 Z336 7),Z3773,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),Z2053,Z2834⟩,⟨⟨Z493,Z3924,Z493,Z493⟩,Z1222,Z2255,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z700,Z4001,Z700,Z700⟩,Z1473,Z2382,Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4129,Z902,Z902⟩,(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨Z386,Z3828,Z386,Z386⟩,Z1097,(R u121 Z2106 121),Z2862⟩,⟨⟨Z547,Z3942,Z547,Z547⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z739 71),Z4023,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1510,Z2418,Z3337⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3661,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u27 Z935 27),Z4148,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u37 Z1911 37),Z2762⟩,⟨⟨Z443,Z3876,Z443,Z443⟩,(R Z1128 u94 94),(R Z2166 u122 122),Z2901⟩,⟨⟨Z605,Z3961,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),Z2335,Z3158⟩,⟨⟨Z776,Z4057,Z776,Z776⟩,Z1583,Z2459,Z3432⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,Z986,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨Z473,Z3899,Z473,Z473⟩,(R u71 Z1174 71),Z2217,(R u57 Z2928 57)⟩,⟨⟨Z656,Z3981,Z656,Z656⟩,(R (R u27 Z1366 27) u28 28),Z2362,Z3232⟩,⟨⟨Z802,(R (R Z4076 u32 32) u60 60),Z802,Z802⟩,(R u101 (R u65 Z1692 65) 101),(R Z2511 u50 50),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4086,Z811,Z811⟩,Z1730,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z320 71),Z3752,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),Z2803⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,Z1194,Z2222,(R u121 Z2938 121)⟩,⟨⟨Z678,Z3988,Z678,Z678⟩,(R u92 Z1436 92),Z2369,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,Z4116,Z866,Z866⟩,(R u100 Z1846 100),Z2619⟩,⟨⟨(R u7 Z342 7),Z3789,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,Z2061,Z2845⟩,⟨⟨(R u27 Z512 27),Z3931,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1227,Z2261,(R u121 Z3027 121)⟩,⟨⟨Z705,Z4009,Z705,Z705⟩,(R Z1494 u94 94),Z2392,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z908 114),Z4135,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨Z410,Z3835,Z410,Z410⟩,Z1105,(R Z2140 u58 58),Z2871⟩,⟨⟨(R Z571 u28 28),Z3949,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z748 71),Z4029,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1524 u32 32),Z2432,Z3380⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z956,Z4158,Z956,Z956⟩,(R u101 Z1933 101),(R u114 Z2780 114)⟩,⟨⟨Z452,Z3881,Z452,Z452⟩,(R u7 Z1146 7),Z2177,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z628,Z3967,Z628,Z628⟩,(R u92 Z1317 92),Z2342,(R Z3183 u58 58)⟩,⟨⟨Z788,Z4063,Z788,Z788⟩,(R Z1600 u91 91),Z2465,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),Z4093,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u114 (R u100 Z1752 100) 114),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z328 71),Z3758,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,Z2031,Z2811⟩,⟨⟨Z485,Z3914,Z485,Z485⟩,Z1210,Z2230,(R u121 Z2942 121)⟩,⟨⟨Z683,Z3992,Z683,Z683⟩,(R u92 Z1440 92),Z2373,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z878,Z4122,Z878,Z878⟩,(R u100 Z1857 100),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z362 71),Z3795,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),Z2855⟩,⟨⟨Z526,Z3935,Z526,Z526⟩,Z1231,Z2265,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z720 7),(R Z4014 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1498 u94 94),Z2406,Z3323⟩⟩,⟨⟨⟨Z155,Z3635,Z155,Z155⟩,⟨Z917,Z4139,Z917,Z917⟩,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1114,Z2145,Z2882⟩,⟨⟨Z583,Z3953,Z583,Z583⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u121 Z3137 121)⟩,⟨⟨Z758,Z4033,Z758,Z758⟩,(R u27 Z1566 27),Z2444,Z3386⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3708,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z969 u91 91),(R Z4162 u60 60),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u101 Z1938 101),(R u114 Z2786 114)⟩,⟨⟨Z456,Z3885,Z456,Z456⟩,(R u71 Z1161 71),Z2191,(R u57 Z2921 57)⟩,⟨⟨Z635,Z3973,Z635,Z635⟩,(R u27 Z1352 27),Z2346,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z795,(R Z4068 u32 32),Z795,Z795⟩,(R u92 Z1638 92),(R Z2484 u128 128),Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3531,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),(R Z4097 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1756,Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3763,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1030,(R u100 Z2049 100),Z2829⟩,⟨⟨Z489,Z3921,Z489,Z489⟩,Z1217,Z2252,Z2999⟩,⟨⟨Z691,Z3997,Z691,Z691⟩,Z1469,Z2377,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,(R Z4126 u60 60),Z895,Z895⟩,(R (R u100 Z1869 100) u116 116),Z2654⟩,⟨⟨(R u71 Z367 71),Z3824,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1083,(R u121 Z2096 121),Z2859⟩,⟨⟨(R Z544 u91 91),Z3939,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2269 100),Z3105⟩,⟨⟨Z728,(R Z4019 u32 32),Z728,Z728⟩,Z1507,Z2412,Z3328⟩⟩,⟨⟨⟨Z178,Z3645,Z178,Z178⟩,⟨Z924,(R Z4144 u60 60),Z924,Z924⟩,(R u37 Z1908 37),Z2753⟩,⟨⟨Z436,Z3873,Z436,Z436⟩,(R Z1124 u94 94),Z2156,Z2888⟩,⟨⟨Z594,Z3958,Z594,Z594⟩,Z1305,Z2330,(R u121 Z3144 121)⟩,⟨⟨Z769,Z4054,Z769,Z769⟩,(R Z1577 u32 32),Z2456,Z3425⟩⟩,⟨⟨⟨Z290,Z3715,Z290,Z290⟩,⟨Z977,(R Z4166 u60 60),Z977,Z977⟩,Z1957,(R u114 Z2792 114)⟩,⟨⟨Z467,Z3896,Z467,Z467⟩,(R u71 Z1169 71),Z2196,(R u57 Z2925 57)⟩,⟨⟨(R Z647 u69 69),Z3978,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u27 Z1363 27) u28 28),Z2358,Z3226⟩,⟨⟨Z799,(R Z4072 u32 32),Z799,Z799⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4101,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1787 u36 36),Z2606⟩,⟨⟨(R u7 Z338 7),Z3774,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,(R u100 Z2054 100),Z2837⟩,⟨⟨(R u27 Z496 27),Z3925,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1223,(R u100 Z2257 100),(R u57 Z3013 57)⟩,⟨⟨(R Z701 u94 94),(R Z4002 u32 32),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1485,Z2383,Z3272⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3599,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z903 114),Z4130,(R u114 Z903 114),(R u114 Z903 114)⟩,(R u101 Z1889 101),(R u37 Z2706 37)⟩,⟨⟨Z387,Z3829,Z387,Z387⟩,Z1098,(R u121 Z2109 121),Z2863⟩,⟨⟨Z551,Z3944,Z551,Z551⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z740 71),Z4024,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1517,Z2420,Z3338⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3663,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z940,Z4149,Z940,Z940⟩,(R u37 Z1913 37),Z2767⟩,⟨⟨Z444,Z3877,Z444,Z444⟩,Z1129,(R Z2167 u122 122),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3168⟩,⟨⟨(R Z779 u32 32),Z4058,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1588,Z2460,Z3433⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z991 u28 28),(R u37 (R u7 Z1973 7) 37),(R u114 Z2796 114)⟩,⟨⟨Z476,Z3900,Z476,Z476⟩,(R u71 Z1175 71),Z2218,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z664,Z3983,Z664,Z664⟩,(R u92 Z1431 92),Z2365,Z3233⟩,⟨⟨Z803,(R Z4077 u32 32),Z803,Z803⟩,(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2516 114) 121),Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
