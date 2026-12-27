import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 1187975) (lf 16644522042) (lf 1187975) (lf 1187975)) (lf 59926403964965) (lf 6510288983) (lf 3285391)) (node (lf 118208171548823) (lf 93091568007182266614972436) (lf 6510338141) (lf 3277119)) (node (lf 12819095707) (lf 106115691372719) (lf 7047258153) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 126455112319016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540137507) (lf 1827023) (lf 7852564533)) (node (node (lf 11879456905) (lf 14362894422) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 6376104027) (lf 3244303)) (node (lf 84628054252196339615170568) (lf 93696104730989123407855638) (lf 7181492323) (lf 3260747)) (node (lf 123705863954585) (lf 12953567392) (lf 16040943843) (lf 12483354682))) (node (node (node (lf 1237127) (lf 100067638165556) (lf 1237127) (lf 1237127)) (lf 89464347826477860678582308) (lf 1794259) (lf 17114833147)) (node (node (lf 15944596496403) (lf 2031695) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783085) (lf 12839366271999406604316) (lf 3391779)) (node (lf 32437673631771) (lf 94905178124558541550665770) (lf 128108474425509) (lf 3514795)) (node (lf 12013838499) (lf 6778560517) (lf 139104127639725) (lf 16912539772))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915941000) (lf 1761367) (lf 16980476124)) (node (node (lf 12147957909) (lf 139653010145376) (lf 12147957909) (lf 12147957909)) (lf 3959840787) (lf 1826911) (lf 3375413)) (node (lf 720662262378037388) (lf 68723570860077) (lf 131407277777095) (lf 3375473)) (node (lf 55528357437477) (lf 12101532535098593280008) (lf 140203773452463) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 14027432077) (lf 811059)) (node (node (lf 1433735) (lf 1597632) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 15101272279) (lf 3449251)) (node (lf 118209782210711) (lf 12148162724) (lf 123710025179345) (lf 3195205)) (node (lf 14966841503) (lf 140200686117023) (lf 128108608659625) (lf 3359103))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 663629) (lf 7986798679)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14967087323) (lf 3358995)) (node (lf 119307280507029) (lf 104465887019174) (lf 15369789603) (lf 3408215)) (node (lf 106113677893777) (lf 1597507) (lf 1941613) (lf 1105987))) (node (node (node (lf 22541666164741) (lf 13087703092) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 14832836819) (lf 17114816747)) (node (node (lf 29139004497941) (lf 17046683727) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 14832853149) (lf 3408169)) (node (lf 102814874558611) (lf 138001528610971) (lf 1062977070778040516) (lf 3424613)) (node (lf 15235080355) (lf 15369543813) (lf 139104127393965) (lf 94568200896536))) (node (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 103367511432038939215151126) (lf 140204511707358)) (node (node (lf 6641530511650192507012) (lf 139653278580836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 990879889489035404) (lf 68723570810909) (lf 1071984270166999206) (lf 3482023)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 909361) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 12886278184) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 15906611405) (lf 2056403)) (node (node (lf 1187857) (lf 15033958496) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 123709622509721) (lf 3547567)) (node (lf 7896026205551422750854) (lf 12148048020) (lf 1013431976714764448) (lf 3375433)) (node (lf 53328528793625) (lf 140200551866543) (lf 128108541542568) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 13892943916) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 123709085556881) (lf 2040040)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 14698569883) (lf 3473689)) (node (lf 88520954912905) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3539287)) (node (lf 123708011454609) (lf 811075) (lf 8389501029) (lf 14362402902))) (node (node (node (lf 1677860873) (lf 125356405981236) (lf 1677860873) (lf 1677860873)) (lf 97318121824393) (lf 14832836805) (lf 16846119099)) (node (node (lf 10268876947) (lf 126458199326806) (lf 10268876947) (lf 10268876947)) (lf 3691421747) (lf 15101304989) (lf 3522857)) (node (lf 981886983952621714) (lf 1126004372998078618) (lf 1062977070777794724) (lf 3359079)) (node (lf 24741763391523) (lf 98531217821735768159698950) (lf 1135037413930401964) (lf 12886147096))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498147) (lf 122610110881991) (lf 1040509)) (node (node (lf 30238650343447) (lf 16913465468) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 140202833862871) (lf 3473719)) (node (lf 2080595991) (lf 34638576148527) (lf 1908841) (lf 3424627)) (node (lf 99517145063587) (lf 1794243) (lf 974965) (lf 102265050841116)))) (node (node (node (node (lf 872488965) (lf 13892911144) (lf 872488965) (lf 872488965)) (lf 56627600613411) (lf 778319) (lf 1728691)) (node (node (lf 82209907429036952849055752) (lf 16913006716) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243495) (lf 16711884953) (lf 3178765)) (node (lf 31337759301641) (lf 34638307581975) (lf 1859683) (lf 3490121)) (node (lf 53328528744465) (lf 9371810785588483047582) (lf 16040960235) (lf 11543830572))) (node (node (node (lf 188423) (lf 126455380754476) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 6107619411) (lf 8389615675)) (node (node (lf 14161207443) (lf 15033172047) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 53332555816989) (lf 3522845)) (node (lf 972861642219094152) (lf 31339638497305) (lf 107598382910851810972958756) (lf 3342687)) (node (lf 2886000675) (lf 1859779) (lf 68726792429613) (lf 15436144742))) (node (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 120960776290452) (lf 139105000063196)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 14832738461) (lf 3506477)) (node (lf 85837127663781805736230924) (lf 33539064504365) (lf 108203214755541699262988326) (lf 3506535)) (node (lf 55528357404707) (lf 4765294601) (lf 8523735143) (lf 13892780056))) (node (node (node (lf 647185) (lf 13893058618) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 999917878962176150) (lf 3162371)) (node (lf 47832447049751) (lf 31339638464533) (lf 140202699579551) (lf 3391803)) (node (lf 10805829783) (lf 106115691405495) (lf 860263) (lf 3187075)) (node (lf 125906229436579) (lf 1679437) (lf 958515) (lf 10469629980))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 14027432133) (lf 1007699)) (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651620) (lf 53332287348761) (lf 3326211)) (node (lf 118209782161559) (lf 93091568025196665124454420) (lf 6510338129) (lf 3350935)) (node (lf 14966579355) (lf 106115691372703) (lf 7047258153) (lf 3441021))) (node (node (node (lf 10000343173) (lf 16644374568) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 1958095) (lf 8523800679)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 8255168603) (lf 3260687)) (node (lf 84628054252200188107210760) (lf 93696104703966975552176150) (lf 6913024035) (lf 3342667)) (node (lf 123708011454623) (lf 106115624206496) (lf 16846282987) (lf 1572871))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 89464347790445215167578120) (lf 1728659) (lf 16980599019)) (node (node (lf 29138736029715) (lf 2031823) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 15101305051) (lf 3211559)) (node (lf 32437539397651) (lf 94905178124558541550665754) (lf 130307766132933) (lf 3539297)) (node (lf 15235063971) (lf 11953940561512599404548) (lf 139104127590605) (lf 17046757502))) (node (node (node (lf 756688309476966532) (lf 12214460470) (lf 756688309476966532) (lf 756688309476966532)) (lf 1400875) (lf 65427317907479) (lf 2089087)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 12282405043) (lf 53332690034775) (lf 3391797)) (node (lf 990879889489084564) (lf 68723570860061) (lf 131407277777063) (lf 3408241)) (node (lf 29139809902597) (lf 647245) (lf 1076488969238724782) (lf 16644243480)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 14832738501) (lf 679987)) (node (node (lf 1433759) (lf 1572943) (lf 1433759) (lf 1433759)) (lf 97318390243469) (lf 16711885015) (lf 3482023)) (node (lf 6715326495144419672198) (lf 12148162708) (lf 123710025179297) (lf 3227973)) (node (lf 1318945) (lf 105015911309487) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 794705) (lf 7986798647)) (node (node (lf 82814444134824463330082835) (lf 15436636262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 16846135515) (lf 3522835)) (node (lf 88520954929289) (lf 104465887019158) (lf 15772475619) (lf 3424599)) (node (lf 123708011454621) (lf 565315) (lf 7315742821) (lf 1597575))) (node (node (node (lf 1677795333) (lf 13893009460) (lf 1677795333) (lf 1677795333)) (lf 97318121824421) (lf 14564352197) (lf 17114816731)) (node (node (lf 29138736029701) (lf 17047347326) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 139103053766813) (lf 3424553)) (node (lf 120409073885339) (lf 138001260044443) (lf 1062977070778040484) (lf 3457381)) (node (lf 12013887651) (lf 1026932878448541828) (lf 1135037413930598604) (lf 98966247473176))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831894059) (lf 103367511405016791359471638) (lf 140204511707326)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 105785658223678075989245982) (lf 3522869)) (node (lf 1302559) (lf 68723570745373) (lf 1044962122311188646) (lf 3506545)) (node (lf 55528894341157) (lf 1679555) (lf 892977) (lf 94568469331996)))) (node (node (node (node (lf 1597603) (lf 11274838056) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 14832738445) (lf 2056371)) (node (node (lf 1140957193) (lf 15302393956) (lf 1140957193) (lf 1140957193)) (lf 1062946280693907596) (lf 136903762043033) (lf 3178761)) (node (lf 1253401) (lf 1499191) (lf 1013431976714698912) (lf 3408201)) (node (lf 18143888220177) (lf 140200551866527) (lf 136355080093864) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 117659287601196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 123159329751244) (lf 2040024)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 16846119067) (lf 3490073)) (node (lf 720660063086346376) (lf 31339772813353) (lf 1876069) (lf 3359067)) (node (lf 8264866511433774596240) (lf 1614019) (lf 7315693613) (lf 15033171975))) (node (node (node (lf 2751602697) (lf 126455917625396) (lf 2751602697) (lf 2751602697)) (lf 128104984289447) (lf 14832836757) (lf 2072701)) (node (node (lf 99516339626131) (lf 16644751446) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 139103322218701) (lf 3391789)) (node (lf 1286173) (lf 1126004372998013082) (lf 1892455) (lf 3408231)) (node (lf 29139809902627) (lf 963883583311200390) (lf 1135037413527748780) (lf 10201096216))) (node (node (node (lf 95118293049477) (lf 139650191573046) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 122610110881943) (lf 8523849825)) (node (node (lf 47830836387863) (lf 17047683198) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 140202833862815) (lf 3506487)) (node (lf 4228112407) (lf 34638576148511) (lf 7047274597) (lf 3506547)) (node (lf 125905424130211) (lf 1925315) (lf 1007733) (lf 12886179868)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 909391) (lf 137454121795762)) (node (node (lf 10805715085) (lf 17047224446) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 136904298930329) (lf 3244301)) (node (lf 31337759285257) (lf 65425170161687) (lf 6913040483) (lf 3539273)) (node (lf 10625756950164884652048) (lf 9371806279240076607646) (lf 15906726115) (lf 12080021511))) (node (node (node (lf 319495) (lf 16644407340) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 5839151123) (lf 8523833403)) (node (node (lf 12013756563) (lf 15034081376) (lf 12013756563) (lf 12013756563)) (lf 3288703017) (lf 68725718605853) (lf 3440927)) (node (lf 972865490711134344) (lf 1531963) (lf 107598678058756990325784612) (lf 3375457)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 59930162339885) (lf 2031623))) (node (node (node (lf 92919001325701) (lf 102266795671606) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 118761350267028) (lf 16980590828)) (node (node (lf 10537345173) (lf 126458870415456) (lf 10537345173) (lf 10537345173)) (lf 3691405347) (lf 16980353181) (lf 3522861)) (node (lf 88521223397525) (lf 33539064504349) (lf 108203214782563847118569510) (lf 3539303)) (node (lf 55528894275619) (lf 12101532535098593296452) (lf 7449927727) (lf 117657945423896))) (node (node (node (lf 647199) (lf 117660227125306) (lf 647199) (lf 647199)) (lf 1417261) (lf 972895731106496662) (lf 3195139)) (node (lf 100615582834835) (lf 93089501971846011145191444) (lf 8265145767599913156766) (lf 3440955)) (node (lf 12819112095) (lf 106115691405487) (lf 7047274537) (lf 3219847)) (node (lf 99517413531813) (lf 6241787981) (lf 1007735) (lf 13892812828))))) (node (node (node (node (node (lf 1204357) (lf 16644276252) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 14832771277) (lf 1007667)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 90673421238059478307602444) (lf 5973401625) (lf 3350935)) (node (lf 100615985488019) (lf 93091568025198314593222676) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 12819095703) (lf 140200686117047) (lf 860201) (lf 3473789))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 1712209) (lf 8523800663)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 6376087579) (lf 3326223)) (node (lf 84628054252200188107194376) (lf 93696104730989123407757334) (lf 15504023779) (lf 3440973)) (node (lf 106113677893785) (lf 106115624206496) (lf 16040943787) (lf 1572999))) (node (node (node (lf 1630343) (lf 12886376500) (lf 1630343) (lf 1630343)) (lf 89464347826474012186542088) (lf 14430134419) (lf 16980599003)) (node (node (lf 29139004465171) (lf 16912449615) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766697) (lf 139103322218715) (lf 3227943)) (node (lf 50031738724379) (lf 94905178124558541550600218) (lf 130307766132901) (lf 3375461)) (node (lf 11476983971) (lf 15369609413) (lf 139104127590573) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 13893025846) (lf 24740957921293) (lf 24740957921293)) (lf 32438747504683) (lf 65426780905495) (lf 115457101795695841518534718)) (node (node (lf 12147990677) (lf 16644866148) (lf 12147990677) (lf 12147990677)) (lf 12550840499) (lf 53332690001951) (lf 3424565)) (node (lf 990879889489084556) (lf 33538661785629) (lf 128108608413863) (lf 3441009)) (node (lf 55528894308389) (lf 745551) (lf 1144045712696787118) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 15906480325) (lf 111830139851395718072385586)) (node (node (lf 1695903) (lf 1695936) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 14564384921) (lf 3514795)) (node (lf 7895918115861830975622) (lf 99517749035156) (lf 123709890961569) (lf 3342661)) (node (lf 18144022470681) (lf 105015911309471) (lf 136904835899561) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 12886310956) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 6510223377) (lf 7986667575)) (node (node (lf 10134659219) (lf 2031683) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 14832853147) (lf 3375385)) (node (lf 119307817394327) (lf 100617260679318) (lf 15504007331) (lf 3473751)) (node (lf 106113677861009) (lf 581699) (lf 7315742765) (lf 1105999))) (node (node (node (lf 2751537157) (lf 117659824472116) (lf 2751537157) (lf 2751537157)) (lf 92919941079177) (lf 14564352149) (lf 17114816699)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 797232803100295312) (lf 15101305037) (lf 3457321)) (node (lf 837756402579759250) (lf 855786745484361882) (lf 1044961022799544484) (lf 3506533)) (node (lf 8338730055520019054755) (lf 1630279) (lf 1135037413930598572) (lf 100065759117336))) (node (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 103367511432038939215052822) (lf 140204511576254)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 123710025195735) (lf 3359031)) (node (lf 4228128799) (lf 11658900734477227884572) (lf 1071984270166769830) (lf 3539313)) (node (lf 55528357404677) (lf 1794253) (lf 663601) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 15906480269) (lf 1859795)) (node (node (lf 2214731785) (lf 15436611686) (lf 2214731785) (lf 2214731785)) (lf 1062946280693858444) (lf 16711950553) (lf 3211529)) (node (lf 13745439023113) (lf 34638441930791) (lf 1013431976446263456) (lf 3424585)) (node (lf 53328528777241) (lf 140200551833775) (lf 136355080077480) (lf 11274616839))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 114912791199888) (lf 16712007896)) (node (node (lf 10403111059) (lf 17047249022) (lf 10403111059) (lf 10403111059)) (lf 3288719405) (lf 9224371956933029675162) (lf 3522841)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 107598678076773038304280644) (lf 3277149)) (node (lf 8265006124671624741008) (lf 1630403) (lf 8389500973) (lf 15033491552))) (node (node (node (lf 2751668233) (lf 16644472884) (lf 2751668233) (lf 2751668233)) (lf 128104447385737) (lf 14832672917) (lf 8389615677)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (lf 3557187619) (lf 123709890863261) (lf 3440941)) (node (lf 51129505521685) (lf 1126002723126591642) (lf 108203214782563847118798918) (lf 3424615)) (node (lf 55528088969251) (lf 1035941177349128326) (lf 1957999) (lf 13087473688))) (node (node (node (lf 112711552966797) (lf 12886425658) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 122609976533143) (lf 1040481)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 140202699612375) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 7047274597) (lf 3252619)) (node (lf 99517413499043) (lf 1925339) (lf 958563) (lf 10469531676)))) (node (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1712335) (lf 8389566565)) (node (node (lf 14026940557) (lf 1597519) (lf 14026940557) (lf 14026940557)) (lf 91277957943850287122169894) (lf 1117015867454570648) (lf 3162383)) (node (lf 84626873552489231146975240) (lf 93694038668630720082395158) (lf 7181475939) (lf 3195211)) (node (lf 106113677910173) (lf 106115624206496) (lf 16846266603) (lf 12080701492))) (node (node (node (lf 581639) (lf 138550008840236) (lf 581639) (lf 581639)) (lf 1384489) (lf 6107586579) (lf 8255266875)) (node (node (lf 14161240211) (lf 15301640271) (lf 14161240211) (lf 14161240211)) (lf 3288702993) (lf 53332555702301) (lf 3178785)) (node (lf 972865490711117960) (lf 34638576050203) (lf 107598678076771388835266596) (lf 3440993)) (node (lf 11208532131) (lf 6778626117) (lf 139104127639781) (lf 2031751))) (node (node (node (lf 92919001391241) (lf 12886392886) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 120960373522580) (lf 16980590812)) (node (node (lf 99516071190661) (lf 16644833376) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 139103053652125) (lf 3359023)) (node (lf 88521223397517) (lf 68723570860085) (lf 128108608643271) (lf 3441003)) (node (lf 29140078370853) (lf 12101532535097922191368) (lf 140203773485287) (lf 123155503644696))) (node (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (lf 26941055131685) (lf 999917328870719638) (lf 3227907)) (node (lf 118207768879251) (lf 93091568025198314593337380) (lf 9371954918371161129118) (lf 3506491)) (node (lf 14966595743) (lf 106115691405471) (lf 7047274537) (lf 3375485)) (node (lf 95119098552453) (lf 6241755205) (lf 974947) (lf 117658213859356))))) (node (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 15906513101) (lf 811091)) (node (node (lf 1302663) (lf 1572931) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 6510288921) (lf 3375365)) (node (lf 118209782145171) (lf 99517816152213) (lf 123710025212121) (lf 3178821)) (node (lf 14966579351) (lf 140200686117039) (lf 136904835916005) (lf 3539325))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 6510223437) (lf 8523800631)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 104576584825608357357961242) (lf 3490065)) (node (lf 88520954929301) (lf 105015642742935) (lf 15772459235) (lf 3359063)) (node (lf 123705863938201) (lf 12953452704) (lf 9224444023324234498218) (lf 1597447))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 14698569875) (lf 16980598971)) (node (node (lf 15944596496389) (lf 16913129596) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 16980353243) (lf 3375401)) (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 128108474179749) (lf 3391845)) (node (lf 12013854883) (lf 13758931077) (lf 130307497500845) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 103367511432038939215151174) (lf 140204578824415)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 12148170915) (lf 52232909938719) (lf 3473717)) (node (lf 990878240020267148) (lf 68723570810925) (lf 1071984270166999238) (lf 3457393)) (node (lf 55528088969221) (lf 876623) (lf 7449976881) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 13758931085) (lf 2056419)) (node (node (lf 927837191354318982) (lf 14362869846) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 136904298930391) (lf 3522821)) (node (lf 7896026205551489900678) (lf 99517749035156) (lf 8302034753247350751392) (lf 3342663)) (node (lf 53328528793629) (lf 140200551866551) (lf 136355080093924) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 663569) (lf 16712007896)) (node (node (lf 10403094675) (lf 2031811) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 14967070875) (lf 3408153)) (node (lf 119307280507017) (lf 104465886920854) (lf 15772442787) (lf 3490135)) (node (lf 123708011454617) (lf 680003) (lf 59930565189677) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 14161584277) (lf 16846250171)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 16980386013) (lf 3506473)) (node (lf 981871590655615122) (lf 1126004372998078634) (lf 1062975421309026468) (lf 3539301)) (node (lf 1351717) (lf 6912925767) (lf 1067481769849749676) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 16644489270) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 122610110882003) (lf 140203706269886)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 140202833862875) (lf 3408183)) (node (lf 6375612447) (lf 1564735) (lf 1071983720075411622) (lf 3359091)) (node (lf 95119098552483) (lf 1925325) (lf 13577299093589848621104) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 11274936360) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 647239) (lf 1859763)) (node (node (lf 5436088337) (lf 2031808) (lf 5436088337) (lf 5436088337)) (lf 3154468903) (lf 15101272217) (lf 3227913)) (node (lf 31337759301653) (lf 31339772698647) (lf 1013430876934635680) (lf 3457353)) (node (lf 53328528777233) (lf 140200551833759) (lf 109412288176133265261609002) (lf 11275395112))) (node (node (node (lf 73735) (lf 125355869110316) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 1728595) (lf 8523849851)) (node (node (lf 12013723795) (lf 14362001487) (lf 12013723795) (lf 12013723795)) (lf 3288719401) (lf 1810525) (lf 3490077)) (node (lf 972865490711134356) (lf 31339772715033) (lf 107598678076773038304280612) (lf 3211615)) (node (lf 2617548835) (lf 1728707) (lf 7315497005) (lf 15301927012))) (node (node (node (lf 79790579942186610048679940) (lf 138550545711156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289417) (lf 120960776290500) (lf 114852565098911132447113276)) (node (node (lf 12147925139) (lf 139652339056726) (lf 12147925139) (lf 12147925139)) (lf 3557187603) (lf 16980353229) (lf 3457325)) (node (lf 85837127663781805736280084) (lf 9224227823600260169882) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 29140078338083) (lf 5436399685) (lf 7449960551) (lf 10201194520))) (node (node (node (lf 918828892453707908) (lf 13087752250) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430763) (lf 999917878962176198) (lf 1024097)) (node (lf 47832446984211) (lf 1482805) (lf 140202699612319) (lf 3359035)) (node (lf 10805829787) (lf 11732696719070832476190) (lf 57731273498665) (lf 3449251)) (node (lf 125905692565667) (lf 1053962173398220994) (lf 958547) (lf 13087506460)))) (node (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 1695943) (lf 8389566517)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 1794139) (lf 3211535)) (node (lf 84628054252200188107210772) (lf 93696104730989123407855654) (lf 6778806307) (lf 3244363)) (node (lf 106113677910169) (lf 12953567408) (lf 15906726059) (lf 12214919222))) (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 57727649128487) (lf 1761491) (lf 8255135803)) (node (node (lf 1220629) (lf 15302516836) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 68725718491165) (lf 3359011)) (node (lf 1269787) (lf 94902964506261946789871642) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 11476967587) (lf 5167947781) (lf 130307900350637) (lf 16912449543))) (node (node (node (lf 684626317392527492) (lf 12214362166) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044931881915957384) (lf 120960776175764) (lf 139105000063196)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 3959840803) (lf 9298167940976811278492) (lf 3457327)) (node (lf 121506572230805) (lf 33539064438813) (lf 128108608643239) (lf 3285391)) (node (lf 24741763391493) (lf 12101532535098593296392) (lf 140203773485231) (lf 125354526933016))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416811) (lf 1777753) (lf 3252619)) (node (lf 100615985504407) (lf 93091568025198314593337364) (lf 1843297) (lf 3244349)) (node (lf 10671579287) (lf 140200686117051) (lf 860261) (lf 3391869)) (node (lf 125905692598437) (lf 5167947789) (lf 974899) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6140474a3787060e04047474b8e961a2417e4a3583d6077440f4a3385a224aa518c2cb12cd168e337866d0846184c2d18329045e178a517c05d014d28b6175835094570b2c04747a18f42023a514c5a504e9289e0f7826f0521289613781cc94470b4c1ae8302944310e427184668cf31de433c80008e171dd43854a1f81ea048250ec0eb08d51a5e3ba8696943715e41e783db08ce1c9c3884a1991ae18b44394a17858a0e7a098c09f004604c402f4a1592b61bb4091449d88ba117c21f849c8e47032450643e98e460fa2509c2ff0dc60472508c1e50b020922507c51b0aee26f44ec8536941b049437182fe94170b441914a09898e12d2503c42d07bd280e186861908b51d2e30e86050c12195c3a5853693ef1484291890293d70b443af49e981e203b448749e583ca274e168830092370d7448d4969842a0cb2366c9690d99272e2478632931f08a44a0495b81ea18b41904905879e15623c2c2c90582023a3a5c7850e9523ee24a86328d6b121c4e946918d221ad2265c6410f8622d430984cb104e241447d8858920b190445a88cb13d623cc265882713d21634474858b11de146c3218647110a263c4e5890512b51a7e34f807e920b18843238641110a0b4c4658643116a24144c786110b521724206883f08ba07ac05f89fb0a6d132e32088f313ee1f9c26588cb0c8622d4482898f0c8e22143e18611047a281c2e1840d11d2115c22e847f091602fc1e980551136279442c89cb1405279632088cb0f8622d432186130c1e035c0738015061218c40de89e50b21281e32088b51196256a502c8fd0e25280e16981e506720bec500c6e3024927a632089e893ef19044fb49ff879e146c2aa49fd81c20c2a4fdc90b0605132e32084cb13f31f9c4fbc91911e527d6072830a8997190432186450c8e22d4465898f120a132c470818b13e2125447944cb8316232c45a81951012226c26583a1082a05940c08169015e05424f8c61113e127ce308849713e3145c201845693df060c0a8468b8d161b324f6c22f065127ae320857113d318c447949e7880e101433049e58ade179415282b1073d1b2e3bb86ca93c7080c18449e184120c3a4efc10706591c7e38f83e893bb04944edc6cd0ed21ac24ecc7470d91275e31988f28997132c33049d5892618ca4e9c19500aa049224dc49b0c6527462c4854a939f01d40b449cd825609624e5c8cb116a0d6c1ac8809107e132c2e486608e6b08a41944721878a153a0efc1df04911a0639a83e90d021c82372c21b06e20c7a359c7410d651a2637286e70d121a2c3c1874b1393195c3008536938f0d64169892a938b161421583de938718ac10f831e938303d446b49bf810a0b241cd83a4924b0e7c1d38389124926f62bb821f048126ee10f857d048926ce26389b28e4f1e2c39349b985d60de41a8475f8c3e0d9c17e44ad815e12b40a74701835a0b2c1d246a38d461d7c38049b782fa26d6052808e9367110422e49b1840a0f242a649af81fe023a4d6c44108ad26ae2d1861a9353037c22d49a7814a0a9404749a58a3614da4d1c321063e03dc1118221121d26862cc85e505620aac1a7499f8c760d024cec90b05f9266e42a81e511c9069e0d281a711211c76313837506410e361c5808f028e0e341a8438b84da0e2a35bc60f0cbd1a3638e83e887170e2c1a743938d1a1ada1c8c3910726023a4ccc4f10cd9265e0f78258932b09bc1aa497186f625c24c9c177130b0d441aa817b130926461c7832a931f190c32283f6931b0e1c1c4808e9317097c0de826093130de41954987845a023a4c2c2a9011d260e2928548930307d4187497f83ea0c224bec4b70cb125ee206840b0cb125e6320865886af19341ab47858ed21e124bbc22905da0cb24bac3850cd525ce180890b0a7525c61be808e92df08b44b6c381065d25ae151817b011d25a634586e68d731a4435c46d78ed21b5a3b1c6d30ec5259e161808e8e8f1e043a3496584c2097c0de821292c707c4184496186fe0d424afc2e706112576220845892b7196c330864312091b4e3c086d292b30ba4067830a92af0b140fd825892ab171432d495385ca0c2229ec2850a7a1b543a4c7770e9121de43b87a100292546070845e929f161c317494d8646252e48986c69293060c0a74947891618ca4a2c11f0ddb1bb43c586ac928701fc1f4869f0ef61c724a0c329065a0614086444b8c2a112c2a6493f89b6197249ec6410cb524ee2c386308e7f1d0439f4939887e11ea49bc2e901ae0c2a3aac7770ea91bd634886f48f131e2c3c448fb86120c2c06b88fa926b0b8c195472b8eee1caa375c6910dd524ce21f847692630484371c6e30f021aba497c3850cd924b6068844308b11dbe3b7860c8d4b1c3c342c07f0d0a1a92495c1dd05f924a61b3892783d60bf2492c1a9011d248e0d181b1011d24860f282fc923f0b4c32b82ff123b24043c1491b85a60bfa3bfc7810efd246624c8632922f111c30d49158e8a1d463c5875092271e2c3764911800a003c108490f800201fc33d877b0d3d19fe23f86328cfb000433f867c921b14dc485c6e712131da43a5490785a20bfa482c4c709ae0fda481c00107d219f43ba871e92031a2437248ff8dda0c8247ec7810dc523ee0f8820100290fce1f9801491f318b407a848308d5132e26584dd07ed23de11185db0aad) (ReplayFast.packedGroup 6 0x2b261b7866a958f075429b4ac585c60c2a561c3b70772186a560c049003e092235ec5c50cbd066e35e819a957b0ebc1d8876e8d6f1adc2a7481990322af255fc20706212af6004801300221c2255dc38507412ae60c3810c956f1b1411345ab8b56147429b4ab585621792559c6430b7a197a558c5d50cd52abe0a18346955b0e9c1d083830f0929ee373868b087922364468a7a949300245244aab807200dc0904aa98d9a0922553c6ab0dcd277619c89dd14212a9628d85770a6d1c4e3a3871295471d3c29d4aa1921214da425c5c30b7a1cce4258732953f078429b4a9d8b32178a54dc329065a061454cc0ad021921964328013001200443ab4a9788d22a5639386ac81a7034c3a04a938172186a548c2bb10592a3e29285870a952a3617183089517159c2b582af0bc922ae37486b311552a2628d855894db00245364a818c8a19724b0c00912c129be461883b14ea29ba092c04f0332049221ec05515010cf61b983710d0a1a1c16c8285050601a4033833d04ce09a41f4867d13d210f43474a8784ce148c0dd4a8580920912541c2b900ca0a12540c585049129ce0048a7294ff0aec1244a05860228141f04a7d89961972399c013002200243994a7b80260044004874094f31b4438d47718cba191433085c90b82223453a80130ee129de35486b094eb197433086430c8a17240044a738022004c3824a719226270a537c65d0cc2190c32285c912c129b6009801110ed296602a89c49493004c00887189437015424389c49167086c45949b789c219b24b0c01300221d7245ac265121d22ce10b89e8915f0484376871c9157015409046a5882e1a941e848a781060b3204cc065085a0262452c1e104912286313831e913b01bc14848898c2211621d4c3a9083e243a430c3c90062172c14a484984de2964009482f85e62924008481585a21dd417f87f791fa1bba3eac5270c350d5e175838f06ad1ebe17982f107e11eb60a5865113711eae16a82d70cf9104e3d484130526103c22e47a98822103422e47a785d60e3c3d2c64d069d1e4e32689608f170b041648971011e051c1a6478185e20d523bdc13d0266123408847798c3211723bbc7e903ca20023bac2d106411dce168831e8ee300443a0408d810e023200ac7b500291da63e087708ecf1e3c3b4475d8f7a1d9a3abc79f0eb91d063d287568e671e743a0472f8f621cca392c7b90e5d1c663c987248e2f1edc38c47158f861c5a384c7970e291c163cc87088e0719144db43f78f5e0fda20fc7ad0e0900d601a8702876b01141da43a98f520ea21e9c41f07a50f5620f83d487a3105c1d683d087ef1eac1fb401380260fda004c00907ed004600883f6802b229400a4771916600523b4c7d500291d9e45780148ebb218400a4757911200523a0c84900291cce45080148e5f22ac00a47258fee005238cc8a700291c5e45a80148e2b205400a4709905e0052382c89d00291c0e3d3801487e30fc400a43b5876a00521d4c3a900290ede1db801487d70fac00a43b3876600521dcc3b90029000638180008d8b1dd4362468d8ef61a3233dc77b0cf51be63bd870880ff1de403f40ab8e0a02aa010c70500411b4638286d08db71c1436d46a78eee1a9a36fc7770e291a763c0869c8dbb1e0437c40998e820262360c7410e5d1afe3a087188d431da435046bb8ed21d9a355c7690ead1aa63b48716894f1e2c253429d8f160a720ddc78b03751a3e3c5868e8c1b1dcc30646a78ee218322cbc75d0b2d129e39984a688031c94200429d8dba0a72350c6df053906ee35f81ba8d3b1b040dd41758d7605d2055c6ab01551a3e35480aa81331a9c04c407f8d3a01fa343c6a100fd008634780208d071a1c01040018d0600024d1c629134527de3148a1a93d300e44f449bf810626fa1c6c2eb071926861d889f68d131874344499388462682046c08d132527ce26689f293e313344f84a2385d60caa47bc62b11ed24a630e89289413187c51149b78882282248dc61f12350e2e175838a93030b9c4c0471d85b21c72113c03b044d089601d822489d7106427544e9883213a21e1c3ab0785015e01b805687a300f41e849a78846269a4bfc421136d10d6173897e80c300fc030405f807e017a20ec41d086910ce20e8432821b0104086411180820442085c0410215043e020810e8473010c11c45e38846178a11bc043046d08ee021823a89fb108427e43cb87660f2a2f2c4230bc914c61dc853089f7108427d43d3876a0f4a1eac3b507a9018e01f806294530aac5144131807e04c2256c15f095929ae2ec8a698a36155a533c38507492996278851090f703d443d467b8cf6000202cc05904b1298e10f82448def1e2c37b496b814a25aa530c5290399297e304853694bb041c195476f8f161dba52dc26f069d2966327834e94af09c40e64a5582120caa529c6130cd912ae25584a90cd9104e20884130525294602080430661293e2d1866d045a293630983288f4321e43d04a4b85d629263278273069d291e32785990cd507260e48a45838e186a3f8c36906ba1fc235ec07f0d3a1de435e4a43810a020c1cd48ff8bba19aa351c36f0f1623fa09ac0eb008e04d21bbc2b7057e0d4e1bb86a300fd0d361a986130699290616889c2947f0dfc1d14a3d931a023c16083a294771b34120498786560ca407f89869473)) (q (ReplayFast.packedGroup 6 0x19bc4a388fb09f605f41d04bdf96722f7c319847f0c6215c4336866b09c217545f088ed10e2146c5a7848b11a92d3e31583cf01ea2d3c2aa4be1976e14325efc0890f8219043358b15962a178a515c38514562f6e0208bb380860cba515c3850c662f7c2d184210c6228ac5d98b7d17b60e925efc385011625bc5e5861305de19b4239810c945718cc4e58a2b011625bc5e58bdd85de0432515c3850b46108428584f31456299a5d9c3851766168c2108bdc9767021404582c317652f761c286310b462e3c5edc2cb04a6023c5ecc187065d2b6e56d8963126e039c3b347d997aa1f943e887d90f1e14363208b390c662c5c5b8893d0cba0e9c1cf84110a1a05ec1bf838517b22cbc2e7813117212f661fa85990cd2251c27d4bd78b52196a5eac6330cee2f4e24a87dc9633119c58c855497a307c410083b68817116c22c840b07952f3e0058003001a1d025e6c04100860cb25e5c22d072a0ca25e4c25b004a097a4c7c2ed131d1cd6176873482ff2b8c23540b5816a05fa56dc311061607c41008ada978f07c4100871492c70b9c4b14bc584020c425dcc2ed17712f0e30f861d10a12f06427833510d12efe1bc839e977b18742d88bbb8a3615cc29b4a6b8c4629aa5dcc2ef0e812ede21184210cd12ed6047898d074a05f43364bb383660e920bfc17f021909ae38f826b0d0d2ec6277864b0cd913f61c184fc975f0bb4119832c975b04dc011813a8acb15941ea4bab94be0c0a5d4c81106721f425d3c811066621725d2c2ed07692e8e470867111bd2e8633a889a973f096c050825c935726ac2f249df85de277a5cec525040a07cc1da856a9493187c47e877f05fa181432b47fb8ff62922580c43f0912133c5804b9b918616f42e18960936b05dc4da42a985520ab40e64b998b8a24f25cbc35f06852e460098b90888f111c05784b4972b004400480e89727087c5814b91802200241fb82f515852e3e1c2839e95c3079416b80c30601147628e8ae0971b0b2c1618a37011e03fc1974b8b82062e262468938970f17841c3866a970b03fc09d4b83830e13ea5c0c6c50d0d2dfe0f2853e96fb06a40ce808e96f706941d34b79870a0e841cf8a53134d2cbe25484ab165e19a25bbc01b078522061b1888096eb2b8c233413196720b1457281fb06120c441cf82e702620e1c11d825896e710fc245845896e30b2c161898d074225fc336866f0c922ce42f14b6f94ee2d4a54bc36f073d06460c884e5152e048a5b6c73709d11a4607a86910dea048c0b6895a921f086c10b890e96d7061c0854b6992261d44191855901d60f3423d4b038c5603d424283cf16ce11ac305860706462c0c2ac4b678c561cc439686f50d560c8c304855896cb0ab411b4b6386462d86305846a8e2714d438983da96bf1394271894296bb16c40f28a110d9223f43a389a594be0bf2441c5b103ca26921b1c633092a21f41b1867711052d6e529839f134e25d45acc66f0c9613ea529c17902fa294a4a2c1a9033a28dc4a24b578d522d4a5aac58103ca09025a9c579079e0f7a535c57314d527fe31285d913fd294e529832a96a30bb41198330969f2c642364b4d95760e140ce89458f0a0e7a1b1c36310e91dd64a28774969711ec23b8187015a042a5a4c1dd04911a6603f869900d525a61678968968f10fc22b4b4588ce2d0e3038554968314ac30d4b3f81be116c0138138967b032435a4aa583ca2a9259dc3cf0aa92ce62c58630966f0b444904b358c8a2cce263865c963b03d419b89db0492062c36386c90742244c3a3836f0a6e18244ad4363928e2c7447d887d0cea2214265865d098e0d8c2cc86690cd60e2427d4b318dc61ad2597c3870bc52bae583863092cf2cb45758a37033a259c1cf4b2d83522cae16583a69653122c31746ed86461bb40904b27879e119a592c2bb08792c8e3b786e096430b9c0fc8308963f0cdc07a89da963b196c330864306c52a562348a95023d21e621f861a86c721e426383629637065408f4b198d821d6258bc58d0c612c562cc865a9627160c02a89db8492276c0914b118c861972587c6430cb529b6292856a86c7135c53640d390ea0d8c56c83610fe6034c4164b0d855a0abc3354a5b85e2296a585c2f302920d42584c2e3065126261758988960f154c2c84b0582f2042a4e1c21f1386156c581c6ab0de12c0622b8aff88b22bf601783ca95f702dc0884ae7898613bc28849af946e0ca41958235135d16be2d78ae695f310e421d890289cf11ac236843b0cfa139a507c2ed05de0eca273c71f09ce1a1a37cc0f301de243a16ec1e1057616cc50742db85b60b7433d46958df21a52538c1e1137a283c36385f914e12b2630a845a8aaf0cdc315821f0aae1754564831e95ef16e454f4af58ad6159c579c2af046d2bc6171830c95df0cdc42e4aed85d20b9c3ae40d385c62a34185802d03ea034a575ca3707412ba61b983710d0d2b9e28e8a9e95cb0e841d382c913191b9616c86e4959b0b640788acc95c7181c2ac4ae18e3e147c33e4adf8f221fd44a14add84120c2256dc2e90ecd2b661ae88448d030644078812289831a042604ad7870a0caa563c51f158d077e2eb8554809301240ef4ad583a2085c1204ad3863e22cc1904ad18a52153a567c249036e091a566c37306412b2e4638013001200443b442b9857209223b8c7711059) (q (ReplayFast.packedGroup 6 0x7944ce8aa48843108c210866911951c8659483d2864b238c0f28852863b0c942ff831c8b230ccc43743998dc6047a1c8c6530cee2e8a137c6470cb5018e0318c3711e209bc1788063112e1e9433888f2869308ac51242a991ca16c4478415b8c8e24fa031c8fb12320034003899500c6212452d826f069a18440a3815b0c9a2e820f7c1f70b8e1c820adc7850826056c1ce4063801a018c137878b186e22440e1c677113106d62df8c3280df0b444ad406380de30dc178826f001a001c4ca863103de018c14982910a8a06f40e185910732004c26c81b5080e02140538b7d03be2eda0dac97107220aa41a4816502f606d2154c61b13260aa21ccc64f0b32186c154c56f051f10fc1e9406f84de0034003899505e201d4037801312e20e4429787810c9e06041c6839905520ac414785a683df09bc0068007132a0bc40f78a27113a01d4009852f0f020aa40c0808e97432e844484c37801a001c4ca864709b6197c61ac5c90b82004a619c5c70025057e22b815f08b530c648582fa985f16c429f4c2d8c8230ae32d84110cb922861ba88a098530b941854c27898e135c43247ab819a1eaa612c6e305f5308e2e286450cbd26560a586510f5e265251ec16500de28f2610c67710e11e961bf87a486f70dec1a64c1f87921de260ec1f9061d306e0cc804f02451e063278780923b18e430f8a09123a195a51cc2e7061500fe01f83a707420a8c0508a38981307d41038768944b0bc429681ef144922962c188a497ef10fc4998b4b030e102c002810a954f15dc28d862b043e174c5538558976f06a444c4ac9959215225dac4cb098e19625a7c05d02652cde2c08b4e90c30f1c430442d80a210b2597c64b165d220e30f8882954b18845524ae18c422b824f2c333166d174e31089e48b9b17341f785d2867b0d7c19e4b5f8c523022569c33715a529de2be8a7695c718b45714b5d976e2ed25a7c61f16b921860158860885b121c21646a787561a9a5a1c485169d2cbe1fa8b2e8eeb0cd43ba49c388322d7a487c03b121d1be601c86f8875318ac4e14035806a0ea257cc6291685220e2bd888295bf0ebc57c47f98ff22b7a04cc19701312126178884895c30ce45704b9d8b122e72482c00d120927fe2b989fe94a70e5c5294b378c422cda57bc61d15ed279619989e4950f0b7c5434bf1858e2fda558c11315611a9601e86a4811b020c0464a7397e2208a418c83114e5258646189608acb010c2b243d5808a0f52603c8cb0012301a60cc1c50471305e36682fc94ef26ec53c83de885b10b40cc83df14ee048a60ac27306a9304e2e0865a982303d42418b1a96cf10ac2bc83da95c70c8c5b386f108d61aac5714c0f904e302e19b821f18153036041805d022204ea09cc1370272027c0304c0b8afa2c0a604c3cf090a047c35686af0e4e23f423585f705fd301e465801300221c52602c403083917e624a843f11990c1621f88d2837f0dec1aa81bf04e90bee17d85f90609300e2bc83cf16871c9c3a88b4308d53006177875c97ff08bc5f94059859601625fec0e30eb92fee1628bbe97f30de4175832897ef07f402c4bf59792096c0f7875c97e716245364bf1867221525f7c6430b7a196a5f6c5910c612f961bc864717c925065e6894097d715c431843d3808a0f4a12eca3714aa023a02fcb9f00be09725f4c4d70cc12f9e263873297cb0bac4dc80b50655137626e866097c718840f585b317752f7e42a833510dd2f665968841066e2032596c3350672203a558c119113623ec544c675112128ae296822b0ad1263e2ba8a88920b003c4c74107888a041c23e48bf8aea146c48247d98402039c578479d862e1562353c3bd0782240a34ec32d030a0ca2098c3150ab1046608c81310bdb18cc24a81de847719341c7866a83bf19dc4484131823218cc3ec8a2b092a08ec3188571167218cc33b88bb178221a446d87b5026220d42f6836303be1ffc59688be8bdb0dfc3ce41df8f6622e4451847f03be14f624588cc83bf0b6431c836b0a3618ac2d8861d01ea0f3c5588657097e18340ec853d03be165c57c453d878207b403387130bda14f20ecc2d90a3618ac110826703b2156434e87528c1b11ac360860c8b2f175c134859683bf1d540ef86a695630f3c16c86390a3618ac2d8861d0efa1e0c3a8876f0e9215642aa8bbd0a6a08842eb81ed077a2be20efc1df15f1255e0728310917f26343cecb71073d14361d3839f070e2df211dcb170f6e22fc5b883a7073e0e1c491867711b1046658b81190f6e22fc473850d162e224c08cc6330c6215c459c87d904761e7408c8947111e21744ab84951121255e44a851b0c8211fc27f8b3312ae138427d8b4f03122ac258ac73d0a09255e336866905622c5208cc1190c66122c447411982322ce4320866d0cd20e5458a41198fb2118459c8895079e18a428d863308fe18c42b884e1092a22442158957042a15643ac86bf0d822d4c08c846c92af19044ab8b3309f5255e1cb8bd88a13142c28480a68f3b226411dcb390fb228ac5ef838707121e743e088c710e2263419a885705960e9c4b18937013e08ec3b4820104b11e763198b170c822edc286865d0cb600fc021879f08220cd43ce89570b9e0fd42cc86690a0e122c27d49fb8b6607ac4fd8bba97bf28ac3ec8bdf17c30b0c1cf4bdf96722f7c324864b0bc6) (ReplayFast.packedGroup 6 0x18cc24589e302260e443ab835d06d20d9c440864d01a628f452387fb06fe0e840a5866d033a0fb427d40d386ba2204326863101a60bac4ba8b5b979a2de23abc7c111321d5c1c28b5b15750e4627f802f072223d24f1c02f0226132c32d8c2b0cba28fc2d484c71876278c61f8339187930fe3f4881906ca17044054c3d8bfa17fc2f8805503ca14dc3a786eb0da20c0412480c905661fcc5c787fa93c7224c61a880117ca278a61dc809180e0d942e0883e947f132c49f448f91c223bc2478c3a944730ec47747a78a4a07fc2a640d38ca60d9c0698a3f105a0bac1c787a70716288c1a88329183202d42af8878987718a446b4c39837a08da55bc6410cd11a6e55b869a982f190432e4b9d89ae22325cacb9517392c56447862911292a86215848714361b7c0ca8b148bd717f42ff85f103ca0bf460b86e70bd62a8261bc7fd0c52200a61ac86b0c5a233a619c8210c52206a611c8db0c5223325fbc8cf0c52238a5cac62b17292e76436862d11a12e365c688d4972b18a44334b9189161254466862d10d12e3631488ec96fb10fc5fb847a96e3190449f4b6b85e600525a6cb6b08ed108617a861a807f108401f4a31884228c2598c421186906d621081b48a1b108428640638842018a4dac42113692c062108b8c95fb10845ca4ae588422e4212ec42104b9259e2108966928b10844a24ad988422dc2565c42116992ace2108b7c955b108457249af884226ba53ac421155900262108008802310840084a5b884229d23c2c4210f091e2e210878a802710840094a37884228da4b5c42112d52636210898c930f10844c349238842248a492c42112492616210898492e310844b8408f8842023a52cc5fd0bfe17c432d89550b5223a40f28581121b243417e4a47905618b44194a3f85ee1904326888115b2226251ec85d0c5a223a417c83f06ce23d20afc1e50b6214da0a5ca5b029619b40af84af09ea12ac27b834d06a209b4179875706d21fec41780030f3e18b4397482f88422df451e47fb8fde18b43fe475790e218b446a415f884219ac52d882f02be0da43fd875700061e7c1fb862b0bba1c923fdc7ef0ff618ac2ee88028eaf1084417866d14b61d5c004807304e6291c3c582928eaf10843ab862b0c5a1c943978b8709f22df43c28a3e82bf21c4565862b0bba23b20a5c42114b600bc47a87c310e60da4316880911ae2c2c38a807302be301c0a5834d04da2df4264816482bf10840178a5b16161c5403987c304e60d3c1a6878b05221864018848b02bd034e069889893c70d6c440449d8776117a017c49d005e1eb633888f089ab009c1e5438d8b121352017c627093a21bc31188eb071a208c117862511a60c143d68489099e115c01789df0eba0bb4296861b0c8619144b083c5160125ce309893e8f5b12743d6402f88ae00bc22c4931898e135c4b046b788ae11644bd8afc893b18cc3128623093a122c468449d9672127226ac525173a26c402f449d871a18cc312848b103501d61b4835d100a01d4440438d8ce20bdc1c684d51336189446983390bfe17c435b848911ba12744ce80c90d6b278c35a449d8cc6188c31284d511a61adc24488dd085611fc11e838d0b2a015447888e50b020bdc4cd830511d60ce408985fd0bfe17c424e853b0a6e0eec2d4845d0cbe02fc307864306022a2c37483cd0d7e296224ec5ff0be21d3c3a686eb0d7e0c041f080bf0776127235bc62509aa23c41c688e50b020bdc4cd830506721adc26787ac8d6f17f42ff85f108ae116405f83bb12e513563128675128e23ec466438d8ce21354440838d067217fc2f888f10d6e133c4ce88dd01920d6c59882fe8d6f1354440838d0c4a234c31188eb06721adc46e848900aa16145a383c51262150c32c8a4b8c8619144b046b789aa2204311838d11d6149431283050672292c2b880550d6e20ec0ee835916a11ade19c85ff0be2171435e8ab30c8a25841e281ef08ba1adc05f802d039e1d7418080d50dd2201435986b4949713544408623071a23ac19c80550b0a24c65258931107607745a8c2bb182d24c62e286bd1566260c322893094970d64559883b0b8a308c4c18931878a258226ac623071a23ac2928625060a189c43788d3112e0de4175861b0c8e193c32888f112c2135426687ad8cea237226ac3c50a4a0ce42ff845708ba11fc24480bf11ba015426a880501c603543ae81ef16a220ec07581dd12621d7a26ac5ff0be20da40ca8a0c880f0854373868b04890e3631286231276251c46842958bfa17c414a434b8b0214da14ac5b30b022a7a03ac42106f2292c3d6896100ea018c0d584d502d20594057875d000600b40118291052a0d2c20380a707192c06580840d0cc1305e2ff85f1182e09225dbc459005e283a5d0cb7311a1278e3718300933b201426d88f09197201c26c84c91595230e26d84c709ae1fea210c4211185231e17189e28843267421048bb8e8e2f8a210c8bb118e232c320842097030f3c5b34a278402289a520c0c30196000245dc8c30c6619dc45d41bf837e0d423d5c7ab05f528ce5c08226944f037418848bb892a22ea512c1210dc6174a0e2c1c5046d267633a88fb11751c8e0ca8722932b077417d499380620f2a450c2d91141227624689329093079419982448f4b0ccc52041b7836e1a9a3c0c33314651b7636e86ee8847)))) (q (q (ReplayFast.packedGroup 6 0x18ac4378385085e17fc2f88641127e119450b866d100a20ec27a80c905fe1b9c484810717c62392083c64111d618ac437842f087e2e345cd896107aa149c3ea8107091e08142a7442f91a618a447540298c2e08bc2b58bc90051076e465839102e202a40ed88dc86372d2c22d426b8f7a0da41ae8367100a220441d864d06fe0d2458582c50eba038c0fe8073052209cc1368ab3105e05a20edc0a9148e005c05485ff0be2190449f880501920654217886f090e1c8c02580511396239423282ff0dc21ba437386f70d661cfc484811f01e203b418d84650c8224fc40287bb115a2304215857f0eae19042fe85fb0bfe17c4335866906fe13844408505068212dc25e84b912f209ac2d4867d03b614da232c641127e20141b28737127a170441d442f8c8210fc1178385085e1194336832f09ea11cc4b084d70d6d232e1c881710e0f005c054811311a618b4437822f070a0ca4197861305de04340c3866c8a17162429289b10a16186a33cc4d717c90ff61fe83da8a1708bc0148bf28a13230c4654477845a023a083c7bd07920f14507861b0faa14a44b083b309ea041a232c5890a4a26c40afc48f0c3501d626b84c7180d00a61778ba4802f02a4411839116b62fdc00b8171005212dc32980a905ee17ec2ff85f111ca266c03a837f11020d7417e89010f060aa432b407581522ec403a88d313321924266896080530e445ad817100520e141c380a90f7a21bc491862d11a61224532402996b605c41c88bb1002e2fdc05482f711ca266c3de807511a613c44cc866f0c92258430884f1091227c401485e1124501d6054862d10de02a402a858300ea1d3c0af40758bfe17c437586d112520bf4124883b056601d2217c6491705074e26684d109122ecc57e845a82af12245d98b46802f0e445ad8171002e2fda038c2af065100a61ea8476802f02a408982f7002e234c1828489004619243258961176613345a34023891213c423c815713320e141c4837f070e042c49180b714ca2b9c3ea84cd15c9005e05488ad118218b443783851762005c30986110c9a192444089611766133422b845d08fe02fc48d80550dd21b9c2c286b30d7e1a2c09080eb08ca0cc41ef8215085e091412381e303a60adc37c4017815218b44378385176218a447585250bfe17c44ba8b870cda1774279896117661334038880501920da417f86e90dce1acc35f868b002e142c49184570c32294200bc4cd07f218b4437862911d61eec4568533184611fc02a8585024203ac23280ef07ba2f34198848f0ef2000c00b80230052023c1e185090e0e0acc5678678979b149410a8563179901c626681ab184601c430d845d01c6123a038c619089a2944047807102d1308e266851708ae10c430c8a51011d2fde5fb8b5a93e312244f84c0180120044009872e976f133c21f84890c362edc5a34bf7815200bc47984a511e12f960088009002600525e6c54d039e0912107c009041d2ece1e483c507ee004400983b2972b004400980090e492e3626b85c312f12e0e2ee897482bf17f42f8815e96f314a430d4b5b8152237402a84870e46291e33b88f0947b0f142e385508e4700bc05488f30c8224fc49e8737100a170439183651075272e320865d127a131c5cd49918cee2372417c4c909b225823abc5dd0e6f197461584c712c117ae175899089d708cc4a044a58c82133c32e448f85da3002231c3c508b90e46054889682e302a401788f282af0104022847a81a72de44ba40a9805e18cc05480d3091e055c4e5889111b618ac4a2886882af18cc01780a901a6123c6118b1502e22e52069c157128e034a0abc02f015218c42c5814b0c66044c19c8b2d175205c440e40d382ae034a0b8c3851576142c336866f0c262d6a069c02f015218c42c5893b029615c43198113172223ec40e88d911be015406985ea82af00bc0548631029618cc08984cb172223ec51e8890829723ec47040a9928e052c0548677171902a61c8814b0c6215c431981130eae20bc58b8119128e11fc5fb842b005e132c2fe85ff0be2196c32e893f0b5212dc61b80c9032a1c8c17f803700961ba437386b307261cfc484811f02ae141429a8537015205c423184a50756076c33d873709d520be3ab802f0996052c319882f148e0ce45968c33070a19b4239832b065e0bb452ccb0d0471291e1c8814b0c6611fc017848b186601543918a3f186d1c8e2ff85f10e4520be0a5894716291d5e017814b11de18a44a388d68723052c01783910eae13fc4a3882e928b0e1455d839f014a25143098bcd06520a8412e4945870a25d43368b7908e62eca417cb15171a0d741b48881186e19341bf866d0cd60e7c1d082a5033a178c1fa84fa8eaf1f0c44d88f511de20bc1b4862b101221cc4a28a748723052c319802f0226122c51f8b15186e0d6c4408be51729052e0a5893b0c62162c319848b0eae0e4419c8b50872318c4319858b1276052c245875709fe15c40898391148e29645a8c6771049291e4498c35148e0e14309864b06560ca42b18b830cdd1d5e017811309961d5c19c8b2d175228f44134757805e132c2b881130eae291c52c881b102218b451e880e94b301542f54a47912630d451ec38512ea278e33685630ff70cbc194818717b91d5e01784cb104e23a452c805503ca2d4441f414b8c6215c42c5893b09fe) (ReplayFast.packedGroup 6 0x24e41187e314da2152010c0c7004100de2418092803300dc00c453f8b5a165a28ec62b135100e601c89a280430f0401041918c5214fa049c0f303210066049801887630ec428e4185830a17f21c8c43f0721108e31084228c7b18a460145978c7a165a3bac0170ee9205600b8814935315dc519446585da119248ec61d185d22fe1ae891c8f4f18a445f47738b121e9a207c1ad169d07be29481ee863b005c3b942a7899e0c72015c40f0055071615381c492d3166c2984831879e1c9c50e8968844b170c41841b9837208920f6ca4d0c9e0042010c06703da012c0108aa2931f017409e49698ea2146c4c789690edd13ae27588228d33080c4d441fb92c60c44185820103f60ba438242db85b62b4a00cc0190d312c2e2e4888c9577163455d4b018c8e197257fc58b045e096a57bc5270a95197e2e4865e93e71844328864f13e5033e17480cf06192bce4b18a2715cf256400a41718a4e05c255fcaff168d2aee29385bd0a9529b64b185f106220c2c17484ea8bff260418889370bfd14fe240857d079e2dd229cc5390bea14fa534c62116fd299620685ce94a3187c4784a4f81ba2afa48bc2f3122d29361798149182a0042519c21f14d1288e1878a0f83f208343ae467983f20834392431d898e19e201cc03900760c724f9cbb308b900ae01583ca93c715ac2b381bd15e5272e2a2865a935308340fc870884bb0974205499983d60bea4cbc0df0eb9243631086050c0224324c8c5270b4d26262638b9c9247146c2bb8af691ff16344ff88d8905f07c4100801488ef2f6c23b832e8f57126440246258932234a311c2a7183117fe103801488eb1eac17e4449898e135c22484750c360fdc004801300220ee22fec08302f604cc030c02500c117c606780dd0eb913f6249889689d707c4100875c88eb190c5a04465801e13aa217c0d701ce2b0a1c8c103091a2e2c59f83b485eb135c0854157870a2f6c232410b8012004c4914059807628ca017c22f065d008e1e489a8802f005c1c8802f0f7a1f8c011842f11d6188c31588f310de0e14081832b065e184c176866d161a08e427c8701011d008e00b802f0fc60e4401188f100b206bc4c84059805e005c3f182f5091a00bc17a815711e61ef41c88059131a11d446e84f10a2a042c21885dd15ce258223ac02f0046291a02cc02f02ae23cc0e382f500b2258401188f1002e1f8c33b88dd13e6266217ac02f02ae23cc1c888d30c5a2aec437426b845e2c0202cc64b00b1071e32488fe82af00bc00b87e30c4a234c246802f0722005c3f1862710de1894469810309fa2eb409b848f065a08cc068875c8047005c01787e307220bdc0ab85f1004621bc31688d30c821ef4182848d141e1774295866b0cd2186c1bf898d04d603f423a82f5038e1c8a135c48d0c822e1c054826b027517c601789cb02ad09fe2db80690509008e01783910046055a0afc42b0bdd055e00b802f0fc61ef41c888f30c4e189443788d3020613f453a815f1076239424681eb0722005c01787e30c4e21bc31288d3131222041ac810309fa1ef42fe85ff0be2055c09d8bad026e0dbc51b804700ba123c05f8823065a0c0c10a86e10dce160c37b868b121214dc4cf827f048513f63de81ad146e20bc0ab415f805e005c3f188f30c4a0e44313815f10dd09ae05083a682bf149446981030f7a0c140af848d0c8a055c23c826b09f9251602d840a905f06b40cf812d011e08d419744a58792082c2a741578f7a0cac197848f046a2eb4054c1ad033e023a017c3911232005c0ab84a5132e00bc4a28632805f02a401741579232251c00b8157105e278c3f2801717a9278e1c286310c82278c2fd4157928e005c48c81569433009c205498982062622507c641087e24c435b4205840a07cc3ae49f18b8e16fc4b049978f9a18ac3f0492380221d9a465c137027a040402e808e905f1f3431687da8fab002400880130e2d1c1e2c38a6c8bf7190433543918722225a163cbf1058e265c3ae415f88c20c140af848d0c36116c06f848e82bf0c141e4815e8a6b0dbc2ea84e10cdd12963ed86290fc10e4600b838d92321f4217fca190c4e189443342a98b160f52135c4cf176e2d1c32186451765055e3f386250fb502a64ea8a230c461894468402f8fce188c3f040238f7a119200bc0230152005c17b8bdf14e6225c01788f3070a10bc3de8a4f09f228c41cf405989ea19b2011c01701520bdc5ef8a73005e23cc44b8385045e0ca4309848f0c320cbc3de8023021228c40ab8b8716ba11cc02c802d04bb00c422d4107845e0ca4177838c8047005c0548897005e23cc17b8a7317be0e14117832f02260ca4177810d030e055a00bc391020e005c054802f11e61ef4011842f11d613c4315886f070a19b43098bcb04ba248c1658a6682171ef4334866f0c92192c4c6843112c1008e1c88107005e02a4479801702260bdc2ff85f10e0e1294278843f11e209ac01181570a6a201406482ff11ca23c4154857f021514d624481ab09a22992085c4f1091210fc23c85fd0bf617c4373890112121e0c29a8657077612dc22f8a65015a068c0854157845e0e14526866c8047008c324864b02ad074e1e9856e82af074c0ab475781aa2ff2391c5dd0a5615ba232c64101a5076e2bf853482e316f42a74107815223740b8839103b6291c00b80a911d6)) (q (ReplayFast.packedGroup 6 0x806100837b0fc1080616d820110a619dc33a889511da23bc2658b2f053e24f46168b951826166441c85fb06b20dfc43f429f912a23ac33a82db11de2cbc33b88ed09960c94100885309ae2e546098839053e0bec0e781dd03d6208455d88e2853f19d433b88ed0996225447582db11de136c4018195053e0c9425b820110a61ba439f842b0a0a13844a3866d11a20e144db886c864b080442980c909b6200a16dc67911d60dec5d487e1053e1c941008853152a2e845b983251042225416d88030192065433a88ef099625e43f0820110a623bc4db886d12ea0e1454e8355811611da192c8eb06f61f8402a8a9517520a7c392820110a60b6c40189c9064a07741aa846285b70b6c5854125959a049437286a5143504b6054812d12dd118e35e883886ab1844231835485930e9c1d082c912e12a5610088530cba2c04330835510fe17241ac88388e4b1c94475894709022342392cb7510fe23ac39286770cea225447688ef099624645b889790fc22ea44018195128e1f8405f820110a623444db886d12ea2a7404582af153225b24dbc01701ea2eb43ba85f706de26dc54a47258402214c1ad835d06b2200c476883901c60354544872485b70b6c32e4ba98fc208044298675067223bc08c882096eb2c0433cc67711d90dee48c88ea85270b4c1ae82fc82bb2acc1bd826d02ba0a4a256c43f091a1162227c2d3068d0df6243805516e9012615d804885b719842e1835481e303c40c6811e853f11fc14f42018402238c59089370cf20b6a100c8eb0a6608045f643558c8a190c5ca41bf85ca30a44a9837d095a0d540df42db889e0c4214ac3370d920b6c3a38294840324dc4b1872504022cfe0738310853f18cc475428791f623aa13ac287053e09d2598c3a707420e0c518444f81ce1c920b3c441089e059a4f7c1bd128e2502039c073167d26ee1bd816482cf18542218167076d076e30e85b103b512ae2d985810c4208f45d489bb153e1d3c37589c710ea27bc16886750386226c42e8647095527be11e8ba90c4216cc2c089bb153e1d3c0ee87d10dd6271c43a81c313de0c024ddc1c3057608f45d487d103ba29ec3048621047a2ea43e881dd138e26ec18049ef96622c024e4c19516e91dfe3a3877f1391274629289d0888b12bc4f740fd888a03f423d499f874e0e7c0d68970916b18ec1a1899f0282050c45a413781c204da48ac7a7122a2eea582c127015a2c12625c85b05f92a9e553882c98930fdc009800900220ecc1db845687ff16ec14283ff0a712c2e26d893f0cc21844322864308ba1ea400483ca943b186421b8a1d065908762ed821d0ab5091e15f824695f307741204ae3879e2b8a577c5d50bdd0666028819902451cae0648c1082eb13940a0846d0e5605d2493c621124d2a9e2e08b0a949b11c41e949bb96622c0443a453581ea1c9c5268af90a6a11b229dc5d30dce2424345858303ca188428d8aa713760f6429d4ab195622bbc40845ed8bda0c2a5b2c72316ca071a623c64d069e0aac33542f585ea197251dc1dd05a20ccc10f8a3b0ebd2d060a1867c85eb131c17a45d78bae2d02622c2d303d60d6417e437b956609b41bd459f85c6167c54d4b318192136c3f945c78b8e16fc00845e78a3a179c4de4a898cc219743228b308bdb225c54485ed11312a2662286330996125454449ff97c624544ff4c458cba310e22986329883170c330433d87da0fd42e742db86be1b1c36489130da61b945668a83050a1a7c19e806705b530fe2458b46987b18cc44b42198576086261dc893105a07844084c37841a07e41db4b5982f204320a8c4430882054252cc93b0472296404582af16b1296649d8a58875f079412443ad875a0ebc2354c358c8230b432d865d0b82131c40c4c338e621d6c5a248618b1608bc4f686170ad509ce07a8b5e806701cc019886104e60a4257bc5bf15ed29761778a5c87330e644834c2f98261cda2bac51b0aea3062611c4110ba130663358bdb0cd922a61d683ab16ce22a260ac4d909922f92601c48b087e1ada5fec5b917ef07ac5dd4bdb89c217545a14bad975a241a0b3c1b50a9d026e0b3809b02c51dd607a8774959f2b3c123821d0df112ae1c784aa90b70b44169885a949b18b45264b238c722c8a2cfc59f04712f561c7832889570bac2554bcd83d6077446c8bcb962e20724bdc97b0b86260a255c66b0cba12ac615865b0b32031a155c5a50556178a063c3f70022031a10cc58103c209020e8c1d104322a1a5dbc3571763060c25784fa88ef02145e58bdd08ed2eb607a839893e327c441d4949895e25225d2c2df04ce267a5cec64500210d56327835496470b4c591891a971b07a417d431f863e0c84111822113d12e0e0de8a9a8b3f0b8c54d808b055a2a6449a43558b3e0d522fec6110c8619142fe4b7f8ffa1fbc605880296eb03245004b6185e60ed2500ca0105f52d6e07380d70eb92d3e07380d700292d2e46688691816236a5a0c5210aa9293607a89130e4e293259fc0e302d12b0e221840a95470354071801494db302441e4a4d96c2256a519c48b16f926a6243848511991286250843908cd265e068899693470f2406f845e8fef00c41d947a588822ecc22f80df076e07bc00945fd9766115a2cbc9e50fee1e9224ec0bf093907b626c84c903d900f601e803b0ab1031e00480131585) (q (ReplayFast.packedGroup 6 0x24fc41a87ff06ca177432c85bd11b21a9440e89190fba032419c8055075d1a9632185dd0cb216f446c8c13106a300c35189ff119917763218c13106a24fc3ff836512321f7406488bb12721a8c40e8055075e23642de85dd0b0e114435243af83d60bec373868b0b060eba49cc33911ff1a8c40e48bb81920d9449c88d9129e0ce43188633103a14f447f88bb0ea5253e0f587b505f524e60648b17103a0ce40ee804300aa15f42bac6e70d1629fa0adc8df11c2132c0ad8c13054e305a143ca13141a03ac23f89391351056e47088df1232056c1b184cb106a22441ac88610fba2dc42ba87ff0cda032414348618fba0ce408c881c8aeb1f741ac8b710ffe032414382d3129e23640f589270dce1a2c48485750c6218cc2b88a4d10c2207402a83af85760eba430cbe310c115d63ee8869164a20744a386a30aea23324a7c7dd16e21ffc0648b17103a25260ee82bb14f6010a143c01705ee0dbc1c2863310d22f0423f853d01ea01bc40a86f30bee1884360846b11b20f3c043415b91c2056c4a4889106fe0a1a4a4c26f182e170415340e9805a03a249dc62117ed24be0288a068553122c59482a9127105fe393875102fd02961d082a102f202940194925859628ba477c27b0b99000e0018b30864b000c192412d800604b2164c00305910576001815c82cf000c0b348ed800626ea475c003186d1fde00187f691c7000c4cf47a580061e92135c00304d502a600180a89197000c46540d38006034a217c003085d22d60018a308a1b000c2864821800626d23dec00317a11ebe0018b5c8f33000c4b3478f80062b623c5c00315951e160018ab28ecf000c55645e38006178a3a0c00314e91c8e00187ae8e33000c3c243b380060eca1dcc00307710fc600183f087e7000c1f943b780060eda38bc0030f150fae00183ea8d7b000c51b4535800625aa23dc003131911de0018986885b000c4d343f7800625fa071c0031249023e00189848067000c04740278006038c1e48031004e17343c2803281030d7c45a404386ca2652020c22b0ad500d60648b1a8017122c005400d81920da4483400b969a11ea001c00d0016000c3c780150cea1e643de800d0016000c02188210ece1d043c78015090e10ac35e858d0e2e146c2b880410c561c5408c808108ee1cbc07a8b03079e19dc60c842d0446088429a876906de0dfc356871116e222045a98719009606546088175018200d2040c0810c92192c1fb46bd80861ef42c587988087000c006800b0f1e005402180458cee1da2021c00d0016000c3c780150cea0034005800308ee1cbc38487bd008201140218715099624643b38c0b0e461af432e4553857628ea155c553055508065b2820091b72744100459f8aa6167a468c553188d22a62a98a9c912b154c454486190c2080243fc97b040121de2a98b4a90db154c5bf48539456080241cc55312d1200e4f682008f872ffc10047c195fe0802224c44904011ee64f182008f6f2ebc100426b84d60802232c46504011ec62a98b14820f041c100402980520802017c02f0401071e0e382008e471c8c100450b8a1608023b9c7730401074e0e982008c47154c3114349869208023d0cbf304011e7e5c382008f2f154c597470795160802352c98304011a8e59c82008cf32bd410045e3935e08022f0ca8f040117764a78200846b08d4100422b84560802119c2330401158e2b182008b271784100458f8bba0802296c52d040108be11782008ac3158410045878b0e08022c4c5890401162e2c582008473154c11c456f8aa6178a2b6c56f040115ae2b682008ad315a410045678ad608022afc567040115762ae82008a63157c100452b8aa614c2292c52b04010fb6292820087ab154c2c743218aa60f52044c5530b25021e49d820081031e3c190800d0006002c00a8081081a10441f783ed0f7a01040448087187e1ec427d87070b922c0443b82d90cf21e5c59c86a50bc62ada33ccbcf0cf21edc24386a28e0f0034001800b0f3e005233cc7bd00821c1c1008c0b0cf11c1e3de804500861c1a3ccc6310f7902063c783ed010e11dc27d80810f2e0034001800b002a0fbc04486a50f32178c3e086688f332ce43de478f91f61ef2040c00d0006002c3a08081064320843c7408182261ef40208313008a1ee451987b10f721edc401847f0f860fb43de80410112021c040800d0006002c24a801509f60c8416c87a106fe19343364321808203d43168055066e1a8c3cc86ad12260c841b7866d0f8319043cfc6770f811e661f7800d0006002c09181210316065405f87190f3e273a351c04101ea18b402a8585066e08f404480810f320b340f082bb162609240c586c70d460e923dcc7bd008211dc3d88c0b0f72161c1e289828fc30cdc51247c38f7a23ec00687c30006002c3f048218f7a1264401c6330f791f8633a80148f6b242c5f146bd898e1af20aac15502451026204841c8f3f132426c83f68e4b015453146bd89ae0fda020c7bd008223ec3da4041801a000c00587410f3e010c020832f070a1a9633a87c28cf32c5c3cb4477808a010449c848b0f79118e30f885486f702bc2224325933e0e841658970850f1934335866d050e28a41a7834d05e62522143c00f05e225241a8420184020a1c46d420184020dec5d488ea85b71904497429f8c42249c0f585b314bd) (ReplayFast.packedGroup 6 0x1ffc0a3836900aa161c46c81e5004d005606e88dd00da213c30f8653174606dc047881d02de23640f2801511061d143a787510dd61b44149897910fa112c434401591ba251c06e81df0ca62e8c46e89190fba023c40e805500da213c0b788d903ca06dc05a89a9002a21a43c587ff06d20324013cb3714020acc0c58a66802b03740ef86531746237448c87dd13522334047881d00aa06dc036884f02de23640f285810b6201cc33888b90f6603d43f080c90ffe07b453483bb00c6009c43e837f002a071c60a41ed85a2015430f87450e9e244c37586d10d2201bc1498377087905be46e808702bb23744a38147864203740ef86531746237448c87dd011e207402a858500da213c30f81b7016a22e445188cd135221dc1e7878b070a08ec3ff87f110fa0324169891b050e1ba4373818b03261acc35f868b074a04841ee82b315822b3a039c6551219018e06e85b111ba01b4427861f03be194c5d189190fba06dc047881d0f0e1e0c375874905262ef41a5887d0c1219341bf83010cda071c0648063182a1ffa031c77916e62ec43c94027811e20742c080dd0b622374036884f0c3e005c48c87dd036e22e445187b306ba0a4c32b86e10dd21b9c25b87270d661a2c484845d08be29a456384370bf211fc02a83c1087a0adc15f86f9024611a4090816f0192066a00ac0b5028e018c55180dd0ca6193400a8073033a1e140ae802704da1de41a741db890a2d4a0dbc8dd011e20740368969109d023e46e8919011d026e054822d139a25ba047c08f01ba194c46e81191745023e46e808f128e2332047c09b10fa2374036884f002e037458b8bc311b2023c3ff88b90f6624643ee86a3019215cc28d83cf12362c8c37086e7087210ec3a889090f4e175c5de81b703b5026e1eb809b11222fec05a409b81ba023c3ff83690c3e224405a82c510d20b4446e809b0fba032448386e112260e7c1b7881512b603ac15488cc8137224405a82c511c5023e44880b5058a03742868294802b02d4031896b002a05240f6809b011e058a225c2eb071e234205ac0b507af213c03688dc86af08e419441f185ce07c4186429f835a263a148c2a1187102d605a88dc85131b3417d423b85d619345ea866d0c462eda094c61f17f902d648c88dd0c6620d409488dd10d20a445e680dd0b6a1f741b3861f047623642c6881d06720aec338843d11c21b2436988fd0506271c131887d06ae17ac24580b4847715c406e85b50fba0d9c144823b127624e414f423b979a15c423f80dd0b6a0d9c30f80170e8a19c447088610ebe2434622853d059e182c43e8bd51062158c11d428983d603742da87dd0ca61b9c3458909174624ec351886105110a4631888dc82530b4406e88350c3e16d409487dd066a237414888d903d624a4373868b12122eec59288fe85231f7419a80dd05a213743af86e70d162c5c144cb25103908c629483b8837b0fb430d41478e2e1c64144814711d901b6036896682b71fdc22d406d80da208440e406d8c6601b4245811310ee0b8c49b830b061225040de8b4e80db18cc318806d09160f4c29e847f01ba08c446c861d022615c42c5881d0b6201540ad852d08ca21a45c880f5066e10d441a82bb114a1b1c36486cb12261c9c3a38765153e1824303832308d608542b685d503c214e41eb85ee82b72d3c185406d89160f4c29e847f0462236430b861305c60b94173815b10d22d3c22585710b1620742ff88e10402224406e861d0b6217fc47080550f3e09e40368311039e2c72036c2b305761ebc41a806d040e0a422ffc67101b9112e3518678846308c404342a7888623ac2254231962e18cc2458113103a21dc44882e315ba0a9c1c2893516122964118800f16b2043445383a4854f037414ac6531745056e17382e90029037646e891911ba18cc3ee80dd02b6213c46e88df128e114c153853d07a62b14185898d0bfe30a4188886905ce207441a8363039e302c07a820105760cdc470843d12961c7206ec9950ffe056c42788dd11be1ecc45188b91602197433083630c26190c31885a906160c244a78545017e073c41a88d901ba21a409487dd126e20bc40e805505760a5419b88a48253246446e40dd91be056c42788dd0cc2197430983090c621514319830b13322bcc0948aeb0f6e03724ccc8df02b6213c46e86610cba184c18486310a8a190c4a782111043258c410421186120c2c016891113de08424cac15b109e237c4ca865d0c2627d24cac4db11bd03760ad884f01ba2b9a4c6c15b109e0c2c18882e9105d208649b8015105e2cfa0adc15b11b90de63238bbf06f226e41d082c31041261e30c80a9035a0e0423b49858a5a0bb430d498386422e2a4bfc2d306b60bf24bdc365133125e64de85e90a3925c615d8af892d70bc45b548bb86b60c0a352c33305b913760ee8bca875f0c5c2ad415b91be056c1d782a7129e20d435289190fba2c5c40e896912d6183c3228be51766170c26e85490ffe22ec2c3496b80aa077449f87ff01920aec2c28aa900851a9646c891911221a9440e86a3075e0a9c4a7883516020d8c17b87dd0f6a2f043cc88bb0ffd1ed631087b5188925a619c896792321f72352c3af054e253c41a8b0106c6246435287dc929f2a2452d86610cba00542e48b9c8d4b015419c8621188a1b9c34585dd857622921d7c6431826))))) (q (q (q (ReplayFast.packedGroup 6 0x2140148589058a24140968a9b0172049c4d581d2824f183c292827904aa0ee438b812684ab104c1e589611366172a014c2c5045e2fd401489df06520e141c083d30ace15ac29285e480b7188402d424d9046009444b41fd89de2db20a2c145028213c20b7c33f0c0a0d12097c12f004a13f40128c3c825f009444741278cb205bc149801080b70b4c02d40ff877a16ec389409b8c7e10e4306402f835e047409e402d85a622ea012c02f1306026c017824d01f603fc45a8025025e00b410281270eba0f544c54127805a093407d823d013613ac42a820511ca188446980ff116a073c01781fd10760f542d98bc9042a2452016c499004b009401681ad0d7a0934093898701f6026c39a815a804b026c012805d04aa1af431a848f08ed097e1f983f107d610cc624402d827a093407f88b50e3e0c9c12f809b005a093407d802f0c661d740f983d4849b25bc054824d027612644b780a9049a04cc4bb8996849b026c126805d0d7a0cba395c675101102065d280808137026c00147258f32202204dc69f01351c7e1d28b851169178e46b8a6b119d09ae254841e80b70d644fd402f845e09ac01787c104b2016c02e848f0bc500be01781ad00050ee63d688f2825b0fcc1dc85e503a500be2f186bd0c320bbc17687f7005e09ac1d28127025a116a38bc67511e5028e22f8c05014604f237cc443076d1b36323831e8d4f047406e892c88d310ec07b84688d3f0b0c054404187da16244d8804107e119561f6854a86a7035c07383ea8337000c32a81a3116a0e7a08fc11f0336048214cc33703c2248c4ec84c481e308bc5fc409586320a6406489070dd21acc0788121073202541a941e383c6032c4e946918d0213fa344c68913c91a362658c1300ea19720f3c1e715091a1e00b8a0a848f013c123468591e618cc2a288f50996197449b8453178e0c42327c6770169007e58b88f2803b007c00e82fa8367037432c410587060414197417b82f606ca13ac091031d0236172839f074222d404681770c9e0d344a9896304e9195635e81b10005188e0a181450a1d182e1cf83a1034622d2304c1a303621c6423d839e8bff068c0d880328bfb0b4400b894d109117e619782ed047104a648581288bd718e448f45c5852605bc44645b181c2097409e8a19140515ee0ee8339057614f22a2c67700c50f9606483e48a7b10f453c8a1a8a2f0b8c30d45158e16134a289c6410cba304c61344e5879e10ac35f86c116a611ac236804b08761394288c67d09a1066e04a819a80b305f41d24027804e0162040c0270101143e0138902831f009c0c74019804e00621d8c0270761141e01386a689ff009c48744fb804e2b7a273c02709cd0d4e013835289e7009c574419b804e066a278c0271285130601384c089df009c34643e9804e0fa2276c0270d09137e013869e80ff009c03f44dd804e22ca269c0270e3d13460138686899f009c4d044b1804e27a201cc0270071106e3e1822f13be0f4a20cc913042a2284191887b0f9d0f9e04588a687c7191432186130c1e2ecc1f3854f07c60c2442543e78832135c26783e68833190c32283e70a8a184c1f187330cc224c4621830a87cf190c3228bb30c1e15243188b9a87c7106432186451766183c1f384b10c8619145d988c305ee106c1f184cf8a8a1982259c2bb14f60bea20dc41b07ce201220dc6430c8a2ecc30888c308ba183c1f3841b09632e6c2a7441b83e61d5a20cc2f702a6105c06e8419023a17f220cc6430c8a2ecc30880dd08ba310457e43e787ce105e33a84ca87cf037405a85fc87cb0ce44a443e38c8a190c30785490a9a170c2e2820f8026083a03ec4b10966186a039c203019d009e03988c50cee009a03dc43f157d01ce0398947118101e6265865a80e722dc03c802700f601cc45e851b1182106420d86751192190448c87d71686222c069886280e7009c03c86751192132c445893d0cba30ac2de879700e501ee2bc80799182133c4648c170d46205c25b83e707ca0f8c03e807b00f2106420b891901ba136c3eb8aa10ff1133e46084cd8c6619d405a431f81ba19720c7c62b063d05d60c7817486fb0ce41be4399866a0e62262c57d0e49130e30e877e893718a46194497890e24ba24ac629164d124619c8b3c89130cd4395421d8af608720ccc48703310d561ca8354889706b449244378c423112037c33500dd06ce27f81b2886713fc26f443189fe10ca20fc4ff09f5005628a801487af143c00a43778a260052180c51100290aa628b8014836306c400a41a1834200520d1c1a300290a5627680148527131400a4287898600520d7c1af002909b624480148477124400a422d886200520f6c4f30029077e2778014836f13c400a41ab899a00520b7c4d3002905762688014828f141c00a411d892e005206ec4cf002902d624a8014811f06ac00a407380260044004841e80db126c00a406391f60052013c01511f6230200ac15d11ba005404388d8802b037446e89190fba023c40e80550b0a01b4427802710d20b4400a80bf0c3e005c33881b71172228c3d985b103ca174c37086e90dce244c359868b1212212421e8a69158e086c15f83bb07822b4c4f487e1023a11fc4d4816d168e0ddc25b88be804f005405f80dd03be194c5d188dd12321f74036884f036e023c40e80b50c661e2c318894708fe) (ReplayFast.packedGroup 6 0x14cc11e8677160e02d431741c7982e17ec0e3831e859318ac5b4425f98361a420ffc3e312a906060ff803082c3058421a89370302097c04789570a1a0d5212fcc43126e10d4188820707d60fc42198062830324dc21a8719058214d41fb81a3033a097c18586130cda11da0b0c7670e820e9c16483a1137e1c640c4818102c211dc0d580b5083a005223bc937086a097c1888355840e3024145c6730e29097e073845304bd058607283110516058218dc5210a7d05ee42a803f807e018a08cc741006100fe01f867510b103ce245843f0635038e2c3817a807f00fc48c87ca81731d9c018403f8c6600fc05a40b7870a01c4333808b083e0fd42b78b0d12da0ca405b810c81170e1404581870bf22b5a01fc03f10a203cc58b880d057600c45cc85a4807f00fc05c858f0cee215c320865d185a2f9a05cc03f091603cc42286a3101a0154159847f109a04641aa884117b203d405c836f070e0dfc07188430fda0b640ca8a14817319bc05c866a807f15fc07982b308fe146c245884d079e18a401f87590bd215521aac38900b219ba08cca6714a6034a01fc84d079e211408988470f361afc50d880d02320a6c420835500e2299c52980d3007e107a14dc3cf0d7e125c3148b0301ea088411184e481e72114215847f0b76203458b86a310a215cc23b8b1710a21a8c28d85730856211c3cd87610eca1c9c3a886df128e21345a983cf0c521e9c0288b670bae155414d83bd138603ca2ddc42b08fe01542ec87650b961b7c5a985ba8bb31614422842b08ef19dc42b848b0c822f5c2f785d508ee131c60b45cb908a122c2e5867710ae305c26384d708ee163c39945cd830e107a2e5c6410b4916ee245884c8b4b19dc42b45a38766153228ac51501520e1c5f0456b835e0e8223dc80508f6201c2b588090996251c4028063127a19741e1833d1186166423b456b80c6198c395447b8cee19c4404878f0a2a0e7c0d8847a8a2b0e841d3838911690f0e32e8c131185027e0ab8725004a055c3f3868510b20de4442823d0192027c58b88e90d1a016c01843ab819225ea091c3ab0a2a0f0a04bc05107be025c09144a38e4e10e43b784a30929156633e80f909a103ce1e7849508da10e407984f08aa309b4499438385c6185421f8443088223ac2a5854f17660f241f983d3011208cc1c18a6089fb1bac3a38baa89d70bdc53987e289bb0bdc267cbdf0fc512be10a86868907121c3f1422f805221ba06ac22f01aa24fc26d83e304f202d444b40d589b6023c18f86cd0c22190c32280d5002600446248009016a1d7206ac4db0cc2279c3d4841506ee0354222816488ef19a43358389083d106e30785250cb630ac2e743258d3e0c92209c0dd1621060e2578183083d0f2e21f826d08b10e0e2d2856c87031b14268434588ba1ea44c9830e85e314a4178861a867f0fb42e8854e864f028c15442eb8cd219ac163c189083d09e618f86610c22190c532845684ab0f8c32e41bd87c606f2052c0a5073d056e21f8a5d02b509361368b46849710fc22182e30f7a0c340708905085d08a64a98880844b0cd450d871b0dd6078c36880550b0a14f44e98245057e030c27f417b87da157c38387b90b321782096c4ff018613743f04107843e1a1a018c12d006219dc41e4031905a08a441480311016258c0fd893701ce1c12018c107025a092c3f58195045220a441d8225106e044c11e824d000e121c319848b01ce20cc1e98ac506160c44614882b0c26073c0188337181603d461589b3162600241598201073e0e9c521817a849b08a4414883b025a18cc20b865d126e114c51c8704849708a441480e5045220a44b9830a845320ec114882b099a055c41f422984521fac096822f8cea28fa114c107044a20dc09680c90452202c2e986e90d661242114c83b045220ec08380c9025a0654241877506de0e7c3c78675107d08961f1865d0cb6131c1124229928e20ca108c2e3042108962de8224825b04b405a883a838f19a40c4826a80e30e14336866f0c261924038856e82ff18b4393875102fe28842ac80f7099d04b6319883a824f131c32284410d6d042626389ac820f1f2448c883a820b037435b408180ce019416c808081e3208c49b896309d62d6c1884029912e00a45c7809e81a70e144ba866f0173192c20f409f904602e444b403f87ea15ba014c029049a208c44b82c5116a0b0c165883b070600fc42a809f020a0cbc0758109030e05e434e87e311a6121430b80d305b623cc2ec86750c7a1d145f188e5040a03c4602841d0b86153a069c8f10ce2168c479409f858a20ec16582c3116a08541258253013e185c30982eb11021f8c05c879912ea201445480c90a96016c472409f802e15e41c18a5511a60f3c04f80d311e619d42ec81a30ab61d4c3a38be311ca041c602841d0b861542083c32b030e03c606e837681a72b5c0c382da813f0e0c478867111e62b5c0c385a2807f208c44b88b5007e0b8c34e403f8452092c5ad8af08053225c411824d005200fc06985cd013e055c47940d3904603c44018613020e1eb406988f2820f03c440186130cb2027c49881c711e503c61c280b991e6027e33a819a807f08bc083858908361af41028b9e805300a435e8a16805308bc5f8848f065a00a44ef82c7013e00fa03ec07d096900a6078822f17e2123c1948385065a)) (q (ReplayFast.packedGroup 6 0x275c23f849909161f9c46b867711ea0a3c184c19b0bc50a3e0a580f50422216451f8037032a03241cc416f856a0af413e84f309be05040b7419b86ca035606a80368297052c47a86770335052e439814b0052209c351809f113509c63e1828f0a1505760ae8036833721cc0a588270336226a0a5c8f3029609c433b82f58bc623d2138c30905ea09c401b430985ea0c2401b435786f60dda184ca3f00c60ee217ac9f904220f9442c42db89022e0213fc2bb03ba09fa047c08f006d08464798211037f24643f340e391ae0f4c0df80e28423084415bc14b11e5084608988f3008a1a1441382bb056e065416d82f511d20784319847f042221cc19b8b130916270217ac67711ea18c426589cb06210b6e47982db0cee23d216dc63308a629f215bc8f3006e0114138c67701aa23d2112c3e70739078e44081e512fd00de01b8804838f0adc113419985ce2de2096c44311d502ce25084c107f60ff2038c3ed07c62a345628517016623aa01bc0370e56018a01bc0630c6600dc3d5894700e21fca01bc0630e5604b401f8087100224641388777006e151440386330c620b6c3f9412d928e021c2a28807008a133440484cb127a30b40e3858f096100de3f782710fd21f1419c85810fea1e4402a8063128e21b423980370bf901c63e282710fd201c44364037825a2b8431081e3090e015410b80010e1e00dc3588681044a13fc1e880f5033100de310812d03c62b8410b80010e1e121c215801700aa160434586a9121228444e283e10b560afc1e883bd09fe13ec01b412d890e10ac02a85810dd21b9c35986bf0d161a041f0884914220f0415f812c851b15ec0ff42718fe62c5c23d41fb83c216e41b584c283eb039c25286170b3d070e17480d70b3d06fe60788728317183c412416183ba06541b2837c824b2c040df826e81a7055c3e640b78afa2cea045c00f05de0d5a038c071016e022c06940b98a5e09c42d34045808a310c022891903ea07ec56281c30c6218cc05c816103fe174449e810b0616144c1888947160e11fc0c58c2d0b76131c3ea828d059e0cdc092839f01ea01541b78a148387011403182f503850bae32483f507de166c17585990c3219ac334845b0312122c13542f583ea24f4145c4e5131101160228207126e0bd418842078ef2148422e404583ea305c02280d700c60c2433b8a6c808b035c073806305ce01120fac1f5099a178a0fac0630c1a081c0fa8937051629b2306c06312be24dc18880e70e2a19cc3b445218a42183418742eb8c36031c21f859905d5183e43887e518162352306c2070df117ee2fd80b88c130cdc07a88ae8b8b1dc42e285d18c861742302c6f908b51036558838c85eb07d43fb427b881a104422b40cf8b96033a018c2f5006105860b0803084f309ec13c433d84f60cf220dc27b0835035613d80d4867f09ec19f43c3878600c22fdc6090061144e28980308bf3197c01844a5894a00c22f1c68d00610f9e13d83e68bc3293c018421184f60842107c27b041d17663b9803082cf059c0184349869200c20dfc27b037d174660980308b9f09ec61145cb84f624422e3c5c70061030606080308b9309ec61d45c1985e00c22dfcaf7006116ee61a80308b631e9401845a5947a00c22cfc9e1006106d60da80308b072fc401841ef83de00c22abca17006114fe13d8a908a6b1c64018438b871600c2290c9810061147613d896485830b04018407784f601da138c2710061143613d85d0851b0a3401844e58b8200c2262c5bf006112c613d85ce858b0b1401842cd84f60b3213bc27b04ed0ae62e48030842709ec10941f583ea00c2103c2070061082e1058030809f013c15c42b184760c020a1c2b10add03062978a5681570b840a180c1087602ac398846a891313cc0ba84d0880b032419a861f1029005600a8301080a10720ffc1ff006111de0ca837c864b0c9447143478766116a140c35f050216dc311834688e71f1407a87fc855b04ec056813c85230b9c60e410b88e630ac23b82ad05222fbc085447788e62cca156c4730cb90a460ab84731856196c08585990b361f8c319863115b6114c4a38b0706220f4c2b68c3905220ab41cf447387be190433a87e685eb304c17a42db8c820b6c1c289750ac60ca419782ef08e62ae207fc42701fd10d65c1859e82af10d43f381570fa110d633a83de88671af41cf43df87be1f8a20cc22d05510f7e5e986328413082401840bd886a00c2057c0bd015e11721aac23b035e10fc2d842ff87be2ddc1ed42498a4a16642ca8568848f18dc16c837506c21c7436e83428483083457641f783ee00c2114ca0f062108062c18beb11c9079e24480c91849049619b831303ce18c431980bf0ae20f4c02a82010c1e184c321864706120d8c0e7864104520bfc23f83370d8e1b3c48986b30d7e049405a4229848a092410a82b30ada2ad41cf420188a619720f3c05507a614cc19b8113062608f41858c290622185c167861305ce0ba4615865b0e5e081c01885cf0576229410085990d8e235c17f84190ad907562c080f5113e0cdc10f83550d8e091c0f3822909620754262422981ea0d543638337043e146c3158581056e23dc5aa82410eb621340e786f50dca08a21aac0f508660d5446a44338ea214742ea821f0a66178c2c0851b122619042fd855705b222041bf888e86ab) (q (ReplayFast.packedGroup 6 0xcb62968a44858f10fc13681b708f10a9e08e80db02ba116203ac075112d02e605c856301810a6e06d84ac851b0794344428b879e12141ee4199850e25720c8c0db02ba117a0a9c485143d048625b81fb02b901d631980750c9e226208bc9130e4e2d8a03dc43f04f601ea082c0b504a903ce2458b73168e02fc1dd8a0480eb133426581171022041442e89190b0a048402286310c660b8c031894702a6224c2e48b070b6611242328659085e01d419e8af1111a172c1a989410c2a158c0794153928e223c215863308fe18c43e88055010e0f3c3d881db0e221c9c3a88153042a156c0c885d509c2007a0a9c2e3143a2a6c30d854115e1048608b881112321f4442281210c66122c05a8087111e0f3c14641218516224a082c29b02f601140cc88930b66045c40885810b9214fc189840d071a2464265843d0d921b3c3a386b30a720eec153862f0242223c21f8b7d020a2c1c2ae81528243015407a848513b6048405f845f01ba065426d42a78332224c14d817b008a045c2e488110b0216cc29f8313081a0e3421e86c90e8e14e41dd86cb0eca1b3c3598055099611fc24580b5111e10ac07a85ef0242175405f801f098a26cc1634199853605ec1c68313022e204426586330916223c1e98c0b0b0e0fb415381990cf10a6e189811710222e9c14588930c6618c42458499010e15c44478b930fa10a2e08b84ab1021045e08b86308497136c32e41178c6602d448c89470996162c2c688930516241408b817b04960b8c217861b061a20e4295824f176a168434e841f003d0a2e2c5858d1126146c3198571016a24643e88947111e121426588870f4621741f0828b05360dbc379806f12b605ec16785ec851713245ed84c4822f045c27a8632822f12ac40889190fa2005c28d857307c2018c33a84870996251c44783cf05161c9c3a887a70aaa08542ea801f098a13841c78395072e11b443a803301d6045c02d858317720cb2145c0630cea1d145f1828a89eb02d433a89190fa213d40f5828a89eb02d433a84f10517132c3b8828b0cb513c65f1819b01aa30c2255c919095602d406e82550b8912ae25584f5154e13c227ac4c70ee113c633a807889cf13842ea84c2886b1494260801f0ada06dc1e9418989c213220b2cac5151a0b8c21a4143803e050c26440758b32166c2ce83f50b5205942c5807482cb224c40885c900c603ce3e880550a7e15fc255817b02a615b410a82430d921d1c29c83bb0cea131400f8189083e10fc28b80f282a70f341e9853d087e145c1f0407782a601da0a7c153029d05360a9814c806f059401b419d833a00da0d4c1a9006d06960d2803689b7136c01b40d981b200da26cc4d9006d05260a480368737198c1cd44d78cc6179200fc669003d1326336801e898b19ac00f44c38cde007a0f6c1ed003d13062c7801e894713dc00f44a18bbe007a1c4c389003d0e1e1c3801e872b0e5400f4397872e007a244c4f5003d11ee27c801e88e7164c00f437f86fe007a1c2c385003d0e3e1c7801e88d3192c00f445b8c92007a1d6c64d003d0a062d6828086bf0eb4273414586be051213cc62d091105be1af816e823f2aac08f408186be020212ac25504f1114631484a2849318844d240d1800a03420f3c33503cd03be2de8248815703bc055440986ba17aa202c3330bf90ff622185b0801b0cd400641bf87c606fa05bc629016d09fe1b2827e83c718840f143fb86d210121f7c651122d041e1998106877b18b423442f58c860ef214bc52705e9092e308824a83730a5c0dc40bd808a02f204ec09d08110f86558889686a70d4c3d443d187da074a1dec5bd13210ee608e8950825f044457d8a9281f704bc3e1846107a5034606880fa83bf077c00f43ab89ae17e21cec0cd018a143a052c2e316120294195437d815212344cb88ca816307044cb80b0836f06dc00f437b923223921b5c515003d035606480d485bf19dc473423f82f621bc5ef89068377078428f826705be2b1c0dd823f05050b8626884f10cfa09a41708aae86c3110408e828708b10c26309830e860f225c32986770bf60ee205ec0bd0be21784576830a82d305a401b416382c600da074c17b14e60eaa058c1c10eae02c418380e885eb131425241c5838a169a175c36111010b2622086450a2d0ade2648036837f06cc2e185bd037d0ac61b38780825307ac09489ea852b0a54158428f96f600da108c293150105e613382690a1d043e0bc8b050796043a0a2c341172e09940a241bf81ba047462441a790ae2d24412414b85921b1a072c0e5006d04e64118139008a18cc0a580b50a8a209460b893d185a114c22882eb0961052e49b8b210d322cfc3844139899a007a07dc0fb027104260d3803681c701741568c0c803f084442c814b11e6007c19a81be81b7036c01b40758e42157a00fc28f05ea084442c861f11ea188447483e311e6007c32c84db006e01d4317858d104e0f944fc40758422216430f88f509b600dc03a8309056e188447488f30296126424584510fce235c0b881cf03cd007e10888590c3e23d431088e911e6052c18985c30b7a301c084849909161f9c00f80e2821318bc2a181088613084442c861f11ea188447483e311e602d431781b30b8616f42a18109180d0bd610888590c3e0bd215bc21110b2187c18488f4851f23cc1088859056e) (ReplayFast.packedGroup 6 0x49e02c80b10aee08f40bd80750012132c57585b317c60aec176842b0e9221bc3b2850a8163002433b8459016201d40bd832906ca01645f187490e9a1afc3a786eb0e8a07ac3108017004a0c94440885b1896016c18d80bf018a0cac02c85730a361d4401e8009024e18cc23f849304c21892093c0590ae6146c3a8803d0b6601d400488ad024e0a64469848102f1049e1ea80590ae6146c004832f024e12344698261879e0b6c22881d90a0d049e03a84cb0012049c14f823b074a067c130843f05290cbe23f8481060a09864a2825d04c10cae48c822e865301d414780b195d6208a042c05d010a0c14469837d091a0724297829f04b202c430d43078cba194c4ce42ed8c421a9216ec17b06de0dfc1c68596859b132c32d865d12c61044513893707e612c2071c025035a038a14cc4cb059622d411d8298851f06941d084f5051d026e04d850e82f31d443d387270dee146c1e780ff05b2114418b831508d611b4301843b0a060d0438983c102f10b1e034842708010a6623d84c884db14b430d42438756196c59a836a846b01142e041d38c2a10fc0e9420186522f7419741fb88e61312004c00909960c7a01bc0dd02d20d5c01b41c790460f940bd41b98cb630ac2cc84b0836309bc61584b082b71744572414f83620474071400980ea00240a7815b098506de234828708820664223814d0969068e1158b5a82b70e841cf81a3085905061a0834304ca06e40a083808013002403a81ed116a0e7c0a7c075047613dc004413d89ee08ea09bc2ed0655043e04783a281d316cc0f08249121a1bec36a834104fe09a40a2402b88b61304262400980ea01640158063104623c40db81e10012044c087886f070a03a45848215026e248c2bb874f0da20aec02a8242826f0b8c03a838506562c24119823516b617fc57883a50b9604dc1f3810c826f09b40ad40e980c600ac47881b70012043c02c85b9104605ec07486e71212071a087c0590c3a208c19b82dd021d04ce0d5896082430eb417284c90c360d440f681df0886053a087c11306260184469833700b2080402a85dd00aa0cdc36486cf03f61acc0994009836e018c478802b00ea1f8c004886f019f06bc023c385074100263f1811d00ea06bc02c882303c20c4c087817b01c2033c100813d008e048436482bb0486002409b821f051904de0d7811d026e020c1aa428d84760b32004c0e1023a116c0048888824316e40f08747024214e41dd83b8821f01642dc882303c2043a0e3caa5104601642c0861d115a05ec4cd8a7306d203243a582fb097612fc373868b12122b1c2d584ef0d86015421e81c7048906de031830711e1064607580f5058e234a0aacc0b07c2234a030c26d00c206ac143896108b61304206413381ea054c2428154821f208c02c836913ca1b9c4848aa50dc2244c03a87e3035e18742c0891d069616ac1468ac70a3212dc25d8301036e234c41183330f7601642ca83d30a0e159c07b84ae80c306dc163810f060100be1d683b6805701d402c808f09fe057401780e5014a01841e5816900c6208c478886f0fc60a642ca83d3005611743bc86150f720c3a017c4ff00ea01640bd8063104623c401787e309d604ca017c15d011e047406d8191055200bc20184d482670d9c15d8055166d036644082cf075a0ae2030c08f01b20c441ee83a10b960614030813289ff01d4129c08f04a513f608c887089cb08ec1d044db88b615ba21ac2210a1d105e39884fd0e510fde260801e86d7139440c434f818a1a3a004c1ab00110cf622d8434822307b4088405980b2144a16fc08f06fe0e8215cc37f069d016602c82de851314d41cf4253874e0e841c48534813f0dfc26483a303da14d202cc0591125000e1c284cb095a0e54001809f08e60fdc1cf410584760e9202cc28911ca144c351805910d619d404f40598a26105c082885105a2144c1b587df11ca13fc12982b9067a197461584b709b601643ea451380c623921bdc37f09890dae472806d0cea0dac144c81f020a21441bd87df06720ae451a84ff057610f406a82888a1717bc2ea84ac852b107c2644293852606bc14a44ff820a21440cd82b984a6174415c8b350fa913ee06e866084a72c3c27d4059832a041442880c90ba2190c1fa83e50856121c40f86a3128e233c33a863100b22d7c19a886b095a0e542ea84e10c7a1cec2824059919e03ac07a886b070a0e54197841f04a6016227dc4f917d21f5227cc6450cb504960ef83948143191c092406181420182082c10511c910ce0d483a6814b0e140524119823206740d48535086513de0d88b2a820b018c08282de89eb0b2c11d41059126011459a8947020a19d4265865d0cb630ac3ea8599003e13141c4826a820b037408242c3835e017411d83a5116a0b0c0f684c30ade116c26444ad870a1312255c57f11c91266260845b038a15b2232c45b1765117e1f686550a1a130422d855f081a0f4a22cc91911e10b3626283a508e60b32224c385074901ee136807a868b184c3088344885f0014561424992021d24124440d836e007a1f0c1b70aa10ede1bf84c8868f241c021822e80130a1c08e80e10012004c00883b7068d0f7604783a684770e241c38032826704f4099823b02210e5e1f6851686ab0d540884395870a13221c7c46908b62582175c2eb11e10e36440835902f5)))) (q (q (ReplayFast.packedGroup 6 0x146c37786f10e8e1a2c35585e70695007e47889190fca007c412819501920b144a3863311aa11fc0188871070a0e7a018ca970ee9000e007807500120164265803b0062132c1e185d1166a0eac39980c90c42031c16780030486079419c86b48007132c001855706fe056a01dc00f099624642e040278952050a010c36f04ea08ea00fc825058a0612007c0090cee009c15d80590b020784007802100ea002401d803d003e23c43f286310cfe01540ca894711aa2c7c4388385126a2c242b184c5098611a42e6401f804e08f4007802100ea0024265865b083630ac0dc865d014a12c4262801f07120e1c135887905ce08dc2b680ef08e218ca01ec075001e009c11e8021014a039401e88f111de18cc245893706160c441e9861705ce1fdc24c85090ef100ee0078027047a116426581b9024d009e00780090042009c09c86770d4623c2013c00f0996016a00cc3ad06f5003e004817b001e00640358027123219dc0b087e4804f003c0bd8079004e0ce419980d2804f132c0bd801906ca003c02c81eb0c42005c01080090b660aec2c08249121a1b5413f8a83050a0a0c033804f1102078c169826704d2099437086e7157a1a2c4848219069600ec303804901d2188c013822702e61b0c1a7867a80f32464035c09b02f60064007800900d605843f1406b804201d4265800f02f601ac2c8838503f602a41d0406b801e01642c082bb0b66132c3dd88ad02f600641b281eb001209243b286d51506013c44082d301d20dbc26285d502bd013e010807509960232024c5b30c4207ac1b287810dce24241a586070d16086410d85810b5e0aec56a86e105a2092436a828500ce09fc54186fb121a03a4311836f06e6132417084e10972129a00cc07500f20164004802102f6003c01e80b10cee160415d85b306b208f40f58621002e1f9419c843704921b8437386d512261a2c48481bb050a0a0c1ff81a7043201240278265003201ac566869a8163246401e809a801f003c0048b5100421a8c007809b91e2021633b8008801f01640bd81eb004201d400484cb001e00f41b280850d461f1c31889471036079c4078385095a0e542b187fa810b008403a84cb010a2204046c37f005606c2042c17b045e0b4401e836500b207ac310800f0fc6032418186e712121ba439f80090052133c3dd81e7060a234c0ca80210b66132c19d80850056132449884e10912196457283f904f611fc4e483990956012c076842b0a6e141425c83b0810b01642d9802100ea0dbc11d80910956026a01ec4cb0495003e03a84cb001e22041bf832511c60dec1d083e70859003e03a803d0042023404280250d46003c43740859232208a007c31302f60b4c1b280590b66008403a84cb03d6188400486a3115a1eec255842b010a1234469800f03f61c0426484c5015200cc27085d5074a05ac15985ef0ec21db439386eb0db60ef41818283050a0334133826500ca1442007c48d004201d41c4823b116a06b402e80050a3a003c12c822b0a62265c097840e801f00140108213001e07043bd844d04d9001600280df0ef5026e169836503d6188417e890d04921b8437d891302820c72042c0750996021407183d3047607ec01584c9015200cc49883a5030e1adc09d861504a2095c2b34085899601d42308084811b01d42658021001211fc31988230902234c042c30505321adc498802b010a08ea01ec075099600240d2828f10460e8432e81b913aa0e24135801e804301640048075016200f409481790272023409c825d0236291c318863308fe026c010867710e20e143ec873516121da412780d715e1026e33b88b08043251c33b82d90c5615cc28d87bf11aa10ac07a83cf0156076413080210bee23e439686a90d56076c24b88f7009619f413c40218156008407f809a84c30c6c3aa85d684bb04e40c282cb116a08ec0ce83a0811b22041bf808c83530b64279818e830b0e7c1d381a9047504a603a803d014a132c32d85a9016201640858129047a06e415d8aeb10de0cdc538836f098904a6265803d00b730ac32e865b0272258c25880f1126e18cc1f98453178900f60588075001201640bd803d00b62f8c176874f0da2046c19c87b50432220410a8bf91841046e33b87e480f30614440405b899601d401e823d02f602c402c8079037216a4256837b098a216c1c682dd08462f643e6403d801200f45a8817b00b200f45f1874f0dd601d405887c703d6188426581b902f612b41bd8b2d071a312a01ec059016201d4004803d02f604a45f1874d0d7e061444087b50cee016c3f2811b0856076c4a388d4830b0eb41bf837b09920e841cf817d085904a60bd822f11e200a42678128807b05ec0588075001201640c2825d0c6611fc01e815706f2032402d8880807b2f8c3a686bf112a15cc00b851b0e8a1d4401e874f0dd61c9c1b281eb0c42251c13087cd10ce035401083cf0606175c07f8a2105aa0b5c28742618ae6005c28d8be30e8a1d4401e874f0dd60d940f5862105a2249c1818335019a03143ed83cf08a21e9c2eb80ff086909760bd81eb0052133c27887e2830b01d426581b9098a0e2411d88b5086505e611e817881630024058867708b102c605884cb03720b34093c4cb0cba002407089fd06221864262801f030a0974246826a81630024058823d024e05e65838631148d) (q (ReplayFast.packedGroup 6 0x2d8443c4061822a19e201dc0fb0027021c01d80130242055c0b4806105ee057c0e3805880c300ec009811502f60b24068806080e3023405480c6802701c401d800f14a223c43f1889700260c4c11781dd06ce0ce409785b505761b2436988fd050624ac4e3826301b1004e038803b112e0e143f18313045e0ce42c281150cee01bc0ad802b02a22584070848f0356035c03c80550026186c22e83eb039e0eb405f80ad1102282420383308173083c096401388821be406b8233028e0304009407180760c4c3d6812102ae05a4117807102f629cc0af80d5033607742594061824205a4092817880b30484183403b807623c409081270e6d00ee329803b0cee016400787ad039e005c26e886f0fc627ac16881910dc21b9c03089130d160c8c10a80b9164a208a05cc3d301fd016601d8677001e1eb40b1886f09ba29443f188971046002402a80610192003446986e302a500ee4378677001e13743d68a510fc6016405c803b104615c415881dd00aa15d202cc7e3112e01844698485032213741298059001a032445588228173046c01d4059822a046c057813308d2110402c828703be1c8c26484b5071202ec0a6400782ce051c0b181150f720ed4079807d01c2116c26081c5000d028e08e811501b60a9c0ae83610c32184437c80e50266052405c40858236045408c80a30b3202142864133814603bc070412f83ba2c9204dc651025d003e043889711e2003c0bd8671070a2c241198b5b15e219dc04d806f0df200ac070813308b9000e118800282f30e5c0014173837e000a0b8c2f5000505ae60f800281f703ec001416984e2000a038c0710005059e105800282c70604001415f83fe000a0adc9f10005012602482fe82a31294001414b8b4a000a0a4c1b50005051e0fb800282831764001413f840a000a097c2f1000504b619f8002825306f400141238092048a093cbef000504961c1800282430f8c00140418082000a08dc5890005046646d8002822b0fb4001410390fe000a07fc7a10005021e043800281ef27cc00140f38b8e000a078cad1000503be2df800281d3268c00140e7918e000a072c3fd0005038e0b880028047008c00140e19766000a06bc1ef0005034e564800281a32e6c00140b1962e000a057c9b1000502a62de80028147153400140a18a86000a04ec1f30005026e1068002811b170c0014085878a000a040c547000501f62a4800280f7152c00140798a9e000a039c529000501be2348124801f05ec00787e300d7038400189590451017e00180e107da16244d8820300e607c42d1405b80060fb42a78655176612642b2833c801f003c478405988d2077c143844100f900ee00183ed00b1003e44b805f02f6003c3388003047a21bc19b811307da19dc0c8805b00c2220402a88d307a60b64242862d007601ac05f8b5b0dda07e41738215067a0f440e6847304ed01ae00183ed00d6283c12087b90886186c2a3838f03561172035c00300760fb4184830f15da0f2460f8a030a9e051c1fb85ce8077000c104803b16b6039c0b382e704da07bc1c7403b80060a440e1859f0eba07d460f828713e1003e00183ed01ca003c035867702ba023c0b48163013a0ddc0f681df088a054417480af08ca186a007c003001e039443783370ce6057404783cb02c6234c09f80f5048e220417281491445003e00180e50522070c2cf875d052e307c007803a80d7000c17283ad061e04b430d405f8006044c1f6817b104616244d8820315da0c340d1805e80b70dfc09040598a9a0f1422f40498a66000a012c025091a040c06887b7072100ee15b89608007000c33a80490076018c022404f81ee1562022c8f100c60374537403b8076018c02280498ce2000a022c00311e2011401d80dd0092104c366865d0cc2095425888810c26184403d834508fe04741a988d3017e1f8c02a860910de2e0c546404980ea23c401d801f01ba011411e81c707be047412a404591e212ac3dd88ad000601d402c85b3104608bc014862701e205ec01d862103d6066c16880dd003e01143f184cf01920bf420b86e90dce1acc48485390a6e0eec303824d11a6121407a815307b211aa022c0dd00ea0b440cd81af023a0c9415483011102138401e8303017e028a01ec3750c76189c37086e70dee1e2436b80810cca17a4142401f811e13ec18386cd1496279c00f403b8cea000a018c031014215aa01bc623068500c60d7856b074e0f9c151839a803f105401b400f81ca13641e38206801300241d0819d051100261c485350309000e042800f0006011447884cb001e08d2003c525098215a2001c0590006215c0078075001223c448c87e5003e079400381950192121c02a847713ba0d6c159888106fe0e7a003c00310ae01d447889190fca0164004800f003e0ce42c081e50c4222c43df84fd02320b4424380550076030c065800711aa03d420282170cfa1bfc12f86ad0d5e1ac448988fd0d1601bc490843d06da0afc27940078012000c42b88f100ea246402c800f003e13f408c87e5006200ec05f8055090e10ac16883390b020794310843f091628cc079862f081610bc2ae85610a12001c00c845b084100ee3f28055090e01642e987e10dd203d435f88d514360f34519403185a20ce42c081e50c42146c10f853b0062041c08a81d5109210fc245814a8063) (ReplayFast.packedGroup 6 0x1c0018a4702be00842bc817b0642001c5c58b8910de1644075821f0081000e523867502f601e40af838d0042000c00380791102057c2bc8017079e0984240822f0052208c02c842b115a1eec00e8087000a02440cb823b00361414042873a8037001c15e8579002e0f3c13082d30856138427184c30baa006c3ac86fd0ed61ba42aa855b0bde17d43008523062a16dc02f80368037001c0cb8065057a10ac2bc83930d7e02640ac82db00360be409185b7050a1d8c2f74005800e005c2bc842b079e098404384810046044c04e809f0eb21dac36c83f900d216dc21880a100720efc02b8389047622d402e81ad014e001403b4039800e16dc16d86df058d007600380791102057c2bc8017079e0984240822f00b20b4c089842b115a1eec028803901061cec3a1873d0e4e1bac35c86db0dbe28845a982db077600740408123057a01940cb83f90b6e0a140ac81cf017e038c4d989608073001c00b8481079e008c169836f0476024404e86f30dd200e40668b8c80470dcc0114057800e005c03f84d10d26015c5a987110e4e028c2ea85e909860a1427081d7077a19f2051c007079e15e41d7863c8143001c15a85db0bdd027e0038017013a1ba437e87590af20f3c13082d3013e017c2f985f50262051204fc007079e12042158579013e1c445a980490d2a015a04fc0070e4e05fc1118221062e0d7a02fc0cd00bd02760038579079e0984240842b0d7e1b045a982db1442006c02b81230d261a5c2db84f3004601fc15a82650bb6088c14e809b8ec217ba043c007079e120425c84bd0a02134c38580490e220216393875108ce11b4303879c8107001c03c888102be15e400b83cf04c21204117805905a6044c21588ad0f76014404186f30eb21bf43b586e9010a17d42fb85550baa130c2708505092a27dc0cb872d003a02045ab4085800e005c13082d3115a1eec1a382fd019a03140eb867d0cf605bc04281970a0a138427184c3073a17542db85ee810b001c27980230071020e00380791102057c1e78481045e01640908113085622b43dd86bf16a60b6c00d8081032e06242824081800e015c34b84f30046134401c82b504ca176c11186a10de1014600383cf090222b43dd84b9097a1404269870b00921c4438d87270dd612542fb8475068e075c1ce402381f205d2001c021148e19d4003882302420c844698305053212345c4889d004603f4244813f0eba000c06881c90c3619640788259039624c422a812b02e212844654035800e0dc42ed83a88043001c215857902f622b43dd867506421f8c2418a470242057c02c80d506ca06541f28029045e133c1688079110201ec46980510be610fc01a86f30dfa1dac37482fb03d2075c0108281098a17542f782bd04fa06a45a0844e806b065409086b30e7e00d4075847d09c2122428280d112f90146003817b045e0b4401484cf0fc622b43dd803b0732283437080ed00a2012c48981a9031e19f418c81d7150d01ee00382d104e501e6090826f160201ce01380d080bf07a4016405b800e1c9c3a884950c0e02da021c073028e01ea020c107129625c201ec19f0449009e00383f5004d003e00783ad071500ee3f18029047d00ce00380e702c900ae1c2810f058214d40f6839509b6130a012c18305560d3200fc1210422034432d401382420c7a007c5ff010d001e0098919000e0484007807901a206cc0078675004a225a007c0070026045401d8033023a02040098007007600cc06e811d01d205ec353800f033621bc45687bb0242225c0d981af003e05cc1498b010b520c040cc83d31102138405f802b10460774199803d008500ee03580128067001c01980d100b500ce33a800702f610ac437800f0242004c08a844100820f4c019882300be16140ee833305762ed4220800f000e066c0908013022a16a405089b3017e265c17d832d0dce15b435d8aee806719d40038013022a01040198896804b001c03c803b001e04840098025072a107c0be8083051901c6090807080f304840098441098e261409482ef00f20fc2040c173011a077c04d81a1036e042202fc11500bd01e606f816a808310fc24684c70912026c14d892d00f21c0a015c11b07ea0fc4020822b013a00aa03cc47902020532030c08d02e5017e2b3832d00c100ce003800f0242004c08a805f023602bc192828f07a6040c2b380770abe10c4157844b098208ec0198ae50946132202dc0070242196a015c4d7054a096a007c15f000f01d400387ad0026291c0674007912e1eb4523802b001e2944009811d000e06bc046805b11e221bc411888105d616d42c28591056218e437389010d161e0c4b88657042a12dc19e8301055203844b081ed045a115c019847303a5016e00981af09ee1392015c00f05ee291c00387ad00ea016c08a8013023a026c1d681af06fe00ac26481fb01c207b405c80330356106202dc3ad022a046c057805b010a130404e86f90c361c8c17980e107d6143403e405b822a157c057885300f20f4a003c7ad148e225c04f8013023a04540d7808d02b6054402d8007028e02044cb8604813711041f7809b00460fc204fc013023a045408d80af02c6027c0a581330146110423481df050e06dc25a808302ee10741eb409f822a046c057816302820d2409983ef076502360ef82870601021e1d6809e80f3))) (q (ReplayFast.packedGroup 5 0x23c00a806d003a003c0c5401d800e000c002806d002a023c004800d01620e1422483e704020a840458239021a04da007c007007e0d9c2da861f0af2005c00e81dd001e217c43387cd079e121419c812f0d8e1b2436787270ea2292435f85d701650076003803f002e1f1c40d880f17b20f3c07a8485016a05741548301084a138423687310e5a1bac3548907093a0f6a002c0031232001c33b801d0012000c01f8015000a1f9446a83cf0af5007600180b1000a2092004c00d00110066003800d06fe0064012802e802b251c001400d899a000a002c1210495000e001802b000a06bc0238005005605ec0018007001a15e443781af06420f8408e802111e2003c41182c3029e04ec156811100290036003800d02be23c41b48a510af221bc16881af023a02340ad801d047a164410f80890086265c06980e101de073c17e86e10dce244c3458107026a091200ec00706420f840d78823029e0b14082400f8aa6001a006c1af004500160038003005605ec19087e3000a00a4037823d0672022400680c907ca057c0ad88f114a20da4007888105a6246c37086e90d7e001c3a880c900aa0ce42bc8017115a1eec1f088d3079e1214506818d0326175c10e81db051613b421483bb07d201f428c8450801b00a419c8013003a23c4528812f057607741b385b50d921b4c47e8a490506271c49582fb096e098c44082cf017e03dc15c4005800e05ec3f18005019221bc16884cf0af200ac00b88ad0f76000c19083e10322234c1e784851606088c110803506ca2d7c0c6819309da137c39c800d11e2048403c81b3110203440558261093e19ec1f484e903d2012c03383bf08da1c9c341400d800e0d94064801708c600341fd85b50dc2240404a84090e4e0c6c25d84bf03fa11b201ac00706420f844698485079e064400b815f008a294400683fb0dc20dbc393863d09ce11b2002c0070006004c478817b00560014440835d14a221bc16884cf0af21f8c00b88ad0f760c841f0819111a6302c1e784851606088c12985b504c200d401d881516be1ba40b68036806b001c5818221090a0f3c31c835d002e032c06180350cfa1ab4388877d0cae02cc39886f5012e06a201bc6b3023d00d6003801712261c9c08b8acd08d611b4110843909d2290439c402b800619c400fc01f11e1008e08e80db02ba0c9a010c11d00c100760158006800b0b7c001c0070cea1eec456817b0af210ac0108a470242057c03c8881000608f415d800511a6120400d886f070a0e54256803d09c2107c2ea84f900b616a404d401b800e0f3c0ee82d30af20ccc10f8a77006a25c4571804d00a61b1c0e8804e800b) (q (ReplayFast.packedGroup 4 0x19d400280a5000100160028919000a01ac0004005800e21bc002854510e1001600281210cba049c615802710c9001e0048063000e0014004800106421f8c00581550271002e002800d0013001c0028001064219dc0098139001e18cc0048121021619740938c2b1816009c0a18011180211bc00540098012001a007c005001d004e00280b1001f23c4090865b00e61972006c13d0c150016338800508b20014006823d000202f433a8030801b044c00082f7027202c404940058ce2001411e86750026001c4788009928e062a002c671000204e433a80b1003d000e036806a8003000c03180031232000400a8003001218cc23f8677000a00fc006815f02c2055a006c0070fca2354215805516de1242000c007002a000c00680090c6611fc3188571070a19dc00280b1007e005c41287951026206c090815f08560f3c1ca84ad09c2060c2ea8a2d09360d8c37589190f8e065406480ab001e017c01681d700021c3400c87110e76012425e85048033001c39387511689003e00383cf0bea17dc58c4009800624640038009002a19dc0028003016200fc0c5815f07ca1f4c3c687db0f9a10ac240801b00320d8a004c0150cee001400180b1007e209440d880f02be0d9400489190f8d00265ec8195019201ea002c007000602c400480050026) (ReplayFast.packedGroup 1 0x75000200140038002800b001400080330012251c47880070002001417181210cb6084403840098002001433880a4800f))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h32 h36 h42 h56 h60 h64 h92 h94 h100 h106 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,Z1931,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z319 71),(R Z4062 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1083,(R u36 Z2228 36),Z3324⟩,⟨Z526,Z1312,(R u64 Z2438 64),Z3610⟩,⟨(R u71 Z745 71),Z1584,(R u56 Z2660 56),Z3875⟩⟩,⟨⟨⟨Z61,Z3994,Z61,Z61⟩,Z932,(R u101 (R u71 Z1999 71) 101),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z366 71),Z4088,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3385⟩,⟨Z570,Z1364,(R u57 Z2499 57),Z3666⟩,⟨Z791,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u101 Z2738 101),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z992,(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨⟨Z441,(R Z4126 u60 60),Z441,Z441⟩,Z1210,(R Z2351 u42 42),Z3479⟩,⟨Z602,Z1469,Z2571,Z3763⟩,⟨(R u65 Z845 65),(R u36 Z1728 36),Z2788,Z3936⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4037,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1022 u92 92),Z2170,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u106 Z482 106),Z4152,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1254 57),Z2382,Z3563⟩,⟨(R Z699 u94 94),Z1509,Z2626,Z3826⟩,⟨Z877,(R u36 Z1844 36),Z2850,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z328 71),(R Z4066 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,(R u106 Z2250 106),Z3333⟩,⟨Z538,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2466,Z3633⟩,⟨(R u71 Z751 71),Z1589,Z2677,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3999,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R u56 (R u36 Z2023 36) 56),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z398 1),Z4093,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3401⟩,⟨Z576,(R (R Z1389 u92 92) u123 123),(R u121 Z2523 121),Z3718⟩,⟨Z798,Z1659,Z2753,Z3913⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,Z996,(R u106 Z2144 106),(R u121 Z3142 121)⟩,⟨⟨Z452,Z4130,Z452,Z452⟩,Z1222,(R u106 Z2362 106),Z3509⟩,⟨Z631,Z1489,(R Z2588 u122 122),Z3778⟩,⟨(R u65 Z853 65),(R u106 Z1758 106),Z2799,Z3941⟩⟩,⟨⟨⟨Z267,Z4043,Z267,Z267⟩,Z1032,Z2193,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z487,Z4157,Z487,Z487⟩,(R u121 Z1271 121),Z2406,Z3569⟩,⟨(R Z704 u94 94),Z1519,(R Z2642 u123 123),Z3830⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),(R u64 (R u56 Z2868 56) 64),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3984 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z334,(R Z4072 u32 32),Z334,Z334⟩,(R Z1123 u94 94),Z2256,Z3339⟩,⟨Z545,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2484 u128 128),Z3652⟩,⟨Z765,Z1594,(R (R Z2696 u100 100) u120 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,Z2052,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4099,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1175 71),(R u101 Z2320 101),Z3436⟩,⟨Z583,(R Z1393 u123 123),Z2537,Z3724⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),Z3924⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4028,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1002,(R u106 Z2154 106),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z470 106),Z4142,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u57 Z1239 57),(R u106 Z2368 106),Z3515⟩,⟨(R Z651 u69 69),(R Z1496 u94 94),(R Z2593 u122 122),Z3784⟩,⟨Z865,Z1791,(R Z2803 u120 120),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,Z1056,Z2201,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z499,(R Z4165 u60 60),Z499,Z499⟩,(R u121 Z1279 121),Z2414,Z3577⟩,⟨(R u7 Z716 7),Z1564,Z2647,Z3837⟩,⟨Z892,(R u101 Z1898 101),(R u57 Z2914 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3989,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,(R u37 (R u7 Z1973 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z360,(R Z4077 u32 32),Z360,Z360⟩,(R u7 Z1146 7),(R u106 Z2265 106),Z3372⟩,⟨Z554,Z1358,Z2488,Z3658⟩,⟨Z776,Z1604,(R u101 Z2729 101),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z428 65),Z4118,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1194,Z2333,Z3458⟩,⟨(R Z596 u92 92),Z1408,Z2564,Z3757⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),Z2771,Z3930⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R Z1017 u92 92),(R (R u106 Z2166 106) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,(R u57 Z1248 57),(R u106 Z2373 106),Z3533⟩,⟨Z678,Z1505,Z2618,Z3791⟩,⟨Z871,(R u36 Z1822 36),(R u56 Z2811 56),Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1075 u69 69),(R Z2219 u123 123),Z3317⟩,⟨Z512,Z1302,Z2427,Z3591⟩,⟨(R u71 Z736 71),Z1580,(R u56 (R u36 Z2653 36) 56),Z3866⟩,⟨Z899,Z1905,(R u57 Z2918 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1098,Z2230,Z3327⟩,⟨Z529,Z1313,(R u64 Z2443 64),Z3613⟩,⟨(R u71 Z746 71),Z1585,(R u36 Z2663 36),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),(R u37 Z2290 37),Z3386⟩,⟨Z571,Z1365,(R u57 Z2503 57),Z3670⟩,⟨Z794,(R (R Z1656 u94 94) u128 128),(R u101 Z2740 101),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z993,(R u121 (R u106 Z2100 106) 121),(R u121 Z3136 121)⟩,⟨⟨Z443,(R Z4127 u60 60),Z443,Z443⟩,Z1213,(R u106 Z2356 106),Z3500⟩,⟨Z605,Z1470,Z2579,Z3764⟩,⟨(R u65 Z847 65),(R Z1737 u42 42),Z2796,Z3938⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4039,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1023,Z2189,Z3211⟩,⟨⟨(R u106 Z484 106),Z4153,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u121 Z1265 121),Z2383,Z3564⟩,⟨(R Z701 u94 94),Z1510,Z2627,Z3827⟩,⟨Z878,(R u37 Z1873 37),(R Z2855 u120 120),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z909,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z330 71),(R Z4068 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1114,(R u106 Z2252 106),Z3335⟩,⟨Z540,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2468,Z3635⟩,⟨Z758,Z1590,Z2682,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u56 (R u36 Z2028 36) 56),(R u57 Z3014 57)⟩,⟨⟨Z410,Z4094,Z410,Z410⟩,(R u71 Z1171 71),(R u101 Z2310 101),Z3410⟩,⟨Z577,(R (R Z1390 u92 92) u123 123),(R u121 Z2525 121),Z3719⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R u56 Z2754 56),Z3914⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4024,(R u36 Z156 36),(R u36 Z156 36)⟩,Z997,(R u106 Z2145 106),(R u121 Z3143 121)⟩,⟨⟨Z454,Z4131,Z454,Z454⟩,Z1225,Z2365,Z3510⟩,⟨Z635,Z1493,(R Z2589 u122 122),Z3780⟩,⟨(R u65 Z854 65),(R Z1761 u100 100),(R Z2800 u120 120),Z3942⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1038,Z2194,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z493,(R Z4159 u60 60),Z493,Z493⟩,(R u121 Z1274 121),Z2408,Z3570⟩,⟨Z705,Z1520,(R Z2644 u123 123),Z3831⟩,⟨Z882,(R u101 Z1890 101),(R u64 (R u56 Z2874 56) 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3985,(R u65 Z33 65),(R u65 Z33 65)⟩,Z915,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z335 7),(R Z4073 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1126 u94 94),Z2259,Z3351⟩,⟨Z546,Z1341,(R Z2485 u128 128),Z3653⟩,⟨Z769,Z1595,(R (R Z2698 u100 100) u120 120),Z3898⟩⟩,⟨⟨⟨Z87,Z4009,Z87,Z87⟩,Z958,(R (R Z2058 u100 100) u120 120),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4100,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R u101 Z2322 101),Z3437⟩,⟨(R Z593 u92 92),Z1396,Z2541,Z3733⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u56 Z2766 56),Z3925⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4029,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1003,(R u106 Z2156 106),Z3158⟩,⟨⟨Z472,(R Z4144 u60 60),Z472,Z472⟩,(R u57 Z1242 57),Z2369,Z3528⟩,⟨Z652,(R Z1497 u94 94),Z2594,Z3786⟩,⟨Z866,(R Z1813 u100 100),(R Z2805 u120 120),Z3946⟩⟩,⟨⟨⟨Z290,Z4049,Z290,Z290⟩,Z1058,Z2203,(R u64 Z3267 64)⟩,⟨⟨Z500,(R Z4166 u60 60),Z500,Z500⟩,(R u121 Z1280 121),Z2418,Z3578⟩,⟨(R u7 Z722 7),Z1565,(R u56 Z2648 56),Z3840⟩,⟨Z894,(R u101 Z1899 101),(R u57 Z2915 57),(R Z3965 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u37 (R u7 Z1974 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z362 71),(R Z4078 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2268,Z3375⟩,⟨Z560,Z1360,(R u57 Z2490 57),Z3660⟩,⟨(R Z782 u32 32),Z1605,(R u101 Z2732 101),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4014 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z430 65),Z4119,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u56 Z1195 56),Z2339,Z3463⟩,⟨(R Z597 u92 92),Z1447,Z2565,Z3758⟩,⟨Z833,Z1712,Z2772,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z181,Z4034,Z181,Z181⟩,(R Z1018 u92 92),(R (R u106 Z2167 106) u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u106 Z479 106),Z4148,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1250 57),(R u106 Z2374 106),Z3534⟩,⟨Z679,Z1506,Z2619,Z3792⟩,⟨Z873,(R u36 Z1839 36),(R u56 Z2813 56),Z3952⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4057,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R Z2220 u123 123),Z3319⟩,⟨Z522,Z1309,Z2430,Z3593⟩,⟨(R u71 Z739 71),Z1581,(R u56 Z2654 56),Z3868⟩,⟨Z901,(R u37 Z1907 37),(R u57 Z2919 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3977 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1102,(R u36 Z2232 36),Z3328⟩,⟨Z531,Z1314,Z2457,Z3620⟩,⟨(R u71 Z748 71),Z1586,(R u56 (R u36 Z2666 36) 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,Z940,Z2011,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),(R u37 Z2291 37),Z3390⟩,⟨Z572,Z1366,(R u121 Z2516 121),Z3674⟩,⟨Z796,(R (R Z1657 u92 92) u128 128),(R u101 Z2742 101),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4019 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z994,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z446,Z4128,Z446,Z446⟩,Z1219,Z2358,Z3501⟩,⟨Z609,Z1471,Z2580,Z3775⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),Z2797,Z3939⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1025,Z2190,Z3237⟩,⟨⟨(R u106 Z485 106),(R Z4155 u60 60),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u121 Z1268 121),Z2389,Z3566⟩,⟨(R Z702 u94 94),Z1517,Z2630,Z3828⟩,⟨Z879,(R u37 Z1879 37),(R Z2856 u120 120),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z910,(R u101 Z1937 101),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z331 71),(R Z4069 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,(R u106 Z2253 106),Z3337⟩,⟨Z541,(R (R Z1338 u92 92) u122 122),Z2474,Z3641⟩,⟨Z759,Z1591,Z2688,Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u36 Z2029 36),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z415 65),(R Z4097 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3432⟩,⟨Z579,(R (R Z1391 u92 92) u123 123),(R u121 Z2529 121),Z3721⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R u56 Z2757 56),Z3919⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4026,(R u36 Z157 36),(R u36 Z157 36)⟩,Z999,(R u106 Z2147 106),(R u121 Z3144 121)⟩,⟨⟨Z457,Z4140,Z457,Z457⟩,(R Z1231 u120 120),(R u106 Z2366 106),Z3512⟩,⟨(R Z646 u69 69),(R Z1494 u94 94),(R Z2591 u122 122),Z3782⟩,⟨Z859,Z1765,(R Z2801 u120 120),Z3943⟩⟩,⟨⟨⟨Z285,Z4045,Z285,Z285⟩,Z1051,Z2195,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,(R u121 Z1276 121),Z2409,Z3572⟩,⟨(R u7 Z713 7),(R Z1524 u32 32),(R Z2645 u123 123),Z3832⟩,⟨Z883,(R u101 Z1891 101),(R u64 (R u56 Z2879 56) 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z339 7),(R Z4074 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1128 u94 94),(R u106 Z2261 106),Z3352⟩,⟨Z548,Z1346,(R Z2486 u128 128),Z3654⟩,⟨Z771,Z1597,(R (R Z2699 u100 100) u120 120),Z3899⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,Z961,(R (R Z2060 u100 100) u120 120),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1186 56),Z2325,Z3439⟩,⟨Z594,Z1397,Z2562,Z3746⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3926⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4031 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1012,(R u106 Z2161 106),(R u64 Z3162 64)⟩,⟨⟨(R u106 Z473 106),Z4145,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u57 Z1244 57),Z2370,Z3530⟩,⟨Z665,(R Z1498 u94 94),Z2615,Z3787⟩,⟨Z868,(R Z1814 u100 100),Z2806,Z3947⟩⟩,⟨⟨⟨Z293,(R Z4050 u32 32),Z293,Z293⟩,(R Z1072 u69 69),Z2214,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,Z1282,Z2420,Z3579⟩,⟨Z728,Z1566,(R u36 Z2650 36),Z3854⟩,⟨Z895,(R u101 Z1901 101),(R u57 Z2916 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 (R u71 Z1988 71) 101),(R u57 Z2951 57)⟩,⟨⟨(R u71 Z364 71),Z4083,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1151,(R Z2274 u100 100),Z3382⟩,⟨Z567,Z1362,(R u57 Z2493 57),Z3663⟩,⟨Z787,(R (R Z1653 u92 92) u94 94),(R u101 Z2734 101),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u57 Z2083 57),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z431 65),Z4120,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u56 Z1198 56),Z2344,Z3469⟩,⟨(R Z598 u92 92),Z1461,Z2566,Z3760⟩,⟨(R u65 Z840 65),(R u36 Z1724 36),Z2784,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z184,(R Z4035 u32 32),Z184,Z184⟩,(R Z1020 u92 92),(R (R u106 Z2168 106) u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z480,(R Z4150 u60 60),Z480,Z480⟩,(R u57 Z1251 57),Z2375,Z3536⟩,⟨Z680,Z1507,Z2623,Z3805⟩,⟨Z875,(R u36 Z1842 36),Z2843,Z3953⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1077,(R Z2222 u123 123),Z3321⟩,⟨Z523,Z1310,Z2432,Z3595⟩,⟨(R u71 Z740 71),Z1582,(R u36 Z2657 36),Z3873⟩,⟨Z902,(R u37 Z1910 37),(R u57 Z2920 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z327 71),(R Z4065 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,(R u36 Z2241 36),Z3329⟩,⟨Z535,Z1322,Z2462,Z3632⟩,⟨(R u71 Z749 71),Z1588,Z2675,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R u36 Z2022 36),(R u57 Z3012 57)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,(R u71 Z1167 71),Z2299,Z3397⟩,⟨Z573,Z1384,(R u121 Z2519 121),Z3716⟩,⟨Z797,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2748,Z3912⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z995,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z451,Z4129,Z451,Z451⟩,Z1220,(R u106 Z2361 106),Z3508⟩,⟨Z628,Z1472,Z2583,Z3776⟩,⟨(R u65 Z851 65),(R u106 Z1756 106),Z2798,Z3940⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,Z1028,Z2191,Z3251⟩,⟨⟨(R u106 Z486 106),Z4156,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u121 Z1270 121),Z2395,Z3568⟩,⟨(R Z703 u94 94),Z1518,(R Z2641 u123 123),Z3829⟩,⟨Z880,(R u37 Z1880 37),(R u56 Z2863 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z911,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4071 u32 32),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2255,Z3338⟩,⟨Z544,(R (R Z1339 u94 94) u122 122),Z2483,Z3651⟩,⟨Z762,Z1592,(R (R Z2694 u100 100) u120 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R u56 (R u36 Z2030 36) 56),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4098 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),(R u101 Z2317 101),Z3433⟩,⟨Z581,(R (R Z1392 u92 92) u123 123),(R u121 Z2532 121),Z3722⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),Z2760,Z3920⟩⟩,⟨⟨⟨Z158,Z4027,Z158,Z158⟩,Z1000,(R u106 Z2152 106),(R u121 Z3149 121)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,Z1235,(R u106 Z2367 106),Z3514⟩,⟨(R Z647 u69 69),(R Z1495 u94 94),(R Z2592 u122 122),Z3783⟩,⟨Z864,(R u36 Z1773 36),(R Z2802 u120 120),Z3944⟩⟩,⟨⟨⟨Z287,(R Z4047 u60 60),Z287,Z287⟩,Z1054,Z2197,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u121 Z1277 121),Z2411,Z3574⟩,⟨(R u7 Z714 7),Z1553,(R Z2646 u123 123),Z3833⟩,⟨Z891,(R u101 Z1892 101),(R u56 Z2882 56),Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,Z919,(R u37 (R u7 Z1971 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4076 u32 32) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1141 7),(R u106 Z2262 106),Z3353⟩,⟨Z549,Z1349,(R Z2487 u128 128),Z3656⟩,⟨Z773,Z1598,Z2722,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,Z2064,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1189 56),Z2329,Z3456⟩,⟨(R Z595 u92 92),Z1402,Z2563,Z3752⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3928⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,Z1015,(R (R u106 Z2164 106) u122 122),Z3183⟩,⟨⟨(R u106 Z476 106),Z4146,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u57 Z1245 57),(R u106 Z2372 106),Z3531⟩,⟨Z675,Z1499,Z2616,Z3789⟩,⟨Z869,(R u36 Z1819 36),(R u56 Z2807 56),Z3949⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1073 u69 69),(R Z2217 u123 123),(R u64 (R u56 Z3278 56) 64)⟩,⟨Z509,Z1288,Z2424,Z3589⟩,⟨(R u71 Z733 71),(R Z1577 u32 32),Z2651,Z3861⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3993,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u101 (R u71 Z1997 71) 101),(R u57 Z2953 57)⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),Z2276,Z3384⟩,⟨Z569,Z1363,(R u57 Z2497 57),Z3665⟩,⟨Z790,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u101 Z2736 101),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z977,(R u121 (R u106 Z2093 106) 121),(R u57 Z3124 57)⟩,⟨⟨Z440,Z4121,Z440,Z440⟩,(R u56 Z1201 56),Z2349,Z3477⟩,⟨Z599,Z1468,Z2567,Z3762⟩,⟨(R u65 Z843 65),(R u36 Z1725 36),Z2786,Z3935⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4036,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1021 u92 92),(R (R u106 Z2169 106) u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u106 Z481 106),Z4151,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1253 57),Z2379,Z3540⟩,⟨Z685,Z1508,Z2624,Z3823⟩,⟨Z876,(R u36 Z1843 36),Z2847,Z3954⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1080,Z2223,Z3322⟩,⟨Z525,Z1311,Z2435,Z3601⟩,⟨(R u71 Z742 71),Z1583,(R u56 (R u36 Z2659 36) 56),Z3874⟩,⟨Z903,(R u37 Z1912 37),(R u57 Z2922 57),Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
