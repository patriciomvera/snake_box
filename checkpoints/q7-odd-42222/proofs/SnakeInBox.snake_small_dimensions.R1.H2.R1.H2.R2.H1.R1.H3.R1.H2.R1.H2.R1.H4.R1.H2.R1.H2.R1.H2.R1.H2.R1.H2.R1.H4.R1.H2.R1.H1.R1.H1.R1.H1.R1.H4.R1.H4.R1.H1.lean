import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426183) (lf 57349) (lf 57349)) (lf 468400752277372964) (lf 1794255) (lf 68726792233005)) (node (node (lf 1140957193) (lf 102265856147496) (lf 1140957193) (lf 1140957193)) (lf 91882494582086001678942224) (lf 46734747664404) (lf 17114800375)) (node (node (lf 17593863929864) (lf 12885549120) (lf 17593863929864) (lf 17593863929864)) (lf 1126004372998013082) (lf 123709890863261) (lf 1144052860462170304)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 12953526433) (lf 61029942616135) (lf 3195197))) (node (node (node (lf 4630814725) (lf 15301640199) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609451) (lf 14832738501) (lf 130307497500845)) (node (node (lf 5570224147) (lf 102266124582956) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 51682885648406) (lf 8523833403)) (node (node (lf 10404369013426501156891) (lf 14228676692) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389140525) (lf 69825498701911) (lf 3178761)) (node (node (lf 123705863938201) (lf 136354877866086) (lf 123705863938201) (lf 123705863938201)) (lf 55531042086981) (lf 62129454243941) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 129754184655018) (lf 53331750395977) (lf 110621361574202983892762670)) (node (node (lf 46731190509573) (lf 102266661453876) (lf 46731190509573) (lf 46731190509573)) (lf 101167217918100) (lf 119311441666201) (lf 139105000063196)) (node (node (lf 121506572230797) (lf 13422420040) (lf 121506572230797) (lf 121506572230797)) (lf 4362592303) (lf 53332689952801) (lf 3211543)) (node (lf 55528357404707) (lf 127008023060679) (lf 66528037642313) (lf 3211615))) (node (node (node (lf 112160656195725) (lf 105563585773596) (lf 112160656195725) (lf 112160656195725)) (lf 26941189365801) (lf 1728595) (lf 16175194289)) (node (node (lf 5838675991) (lf 12482797626) (lf 5838675991) (lf 5838675991)) (lf 136901614280857) (lf 1794139) (lf 17114800353)) (node (node (lf 6375858207) (lf 15435874383) (lf 6375858207) (lf 6375858207)) (lf 140200686117039) (lf 1876069) (lf 3260709)) (node (lf 2751782947) (lf 114912455614601) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 1597575) (lf 286727) (lf 286727)) (lf 828759099802173576) (lf 1053962173398220994) (lf 132507057873069)) (node (node (lf 3288604689) (lf 109962437656616) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 121510599237781) (lf 17114783959)) (node (node (lf 119309428007063) (lf 125357211287616) (lf 119309428007063) (lf 119309428007063)) (lf 4362559517) (lf 139103053717661) (lf 1135043461647171776)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 56631493189671) (lf 3326269))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 14832738445) (lf 1957999)) (node (node (lf 29138736029715) (lf 109962706092076) (lf 29138736029715) (lf 29138736029715)) (lf 417827) (lf 8191327264458147414166) (lf 16980599019)) (node (node (lf 119857371906203) (lf 15033983072) (lf 119857371906203) (lf 119857371906203)) (lf 8389042205) (lf 69825364451359) (lf 3178765)) (node (node (lf 123708011454617) (lf 139654083887216) (lf 123708011454617) (lf 123708011454617)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 13892780056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129754184654988) (lf 53331750363153) (lf 9372026984762365821102)) (node (node (lf 83418980840616371454885892) (lf 109963242962996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228276247) (lf 123709622493337) (lf 69827176546398)) (node (node (lf 990879889489084564) (lf 125357748158536) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956063) (lf 6510215200) (lf 3162395)) (node (lf 55528357437477) (lf 1646665) (lf 1925227) (lf 3342687))) (node (node (node (lf 385031) (lf 10469629980) (lf 385031) (lf 385031)) (lf 62125695688745) (lf 6107619411) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 13893058618) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614182553) (lf 14967087323) (lf 17114603713)) (node (node (lf 10671579287) (lf 16912449615) (lf 10671579287) (lf 10671579287)) (lf 864796144299262110) (lf 59930162274341) (lf 3227943)) (node (lf 6912548903) (lf 972888033719779464) (lf 68726792478821) (lf 10200743943)))) (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 5436448781) (lf 139104396091621)) (node (node (lf 11879456905) (lf 117659019165736) (lf 11879456905) (lf 11879456905)) (lf 132504104607917) (lf 990910679573217428) (lf 136905708208312)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389091381) (lf 9298167940976811344028) (lf 3219847)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 468430992672604198) (lf 3350935))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 647239) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 117659287601196) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 2214830107) (lf 15436636262) (lf 2214830107) (lf 2214830107)) (lf 11658900736126495326236) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 2617548835) (lf 954875284611965122) (lf 66527500754985) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 3355754518) (lf 123709622395033) (lf 17114718431)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 69823216705583) (lf 15101305041) (lf 3326235)) (node (lf 55528894341157) (lf 44535120437257) (lf 7449960547) (lf 3244397))) (node (node (node (lf 1302673) (lf 125354795368476) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 14430150867) (lf 67076786634802)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 1116998273120665752) (lf 14967070875) (lf 16980517089)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592305) (lf 486445941139210276) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 745549) (lf 62129722662989) (lf 11274616839)))) (node (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (lf 32438747488291) (lf 14027432133) (lf 139104396091565)) (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 1761367) (lf 8389615707)) (node (node (lf 7969822190145161560200) (lf 1695811) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362510381) (lf 1826911) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 136354743648356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55530505183301) (lf 130857387475110) (lf 3293509))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292621) (lf 1695943) (lf 69826438324271)) (node (node (lf 29138736029701) (lf 131952938975276) (lf 29138736029701) (lf 29138736029701)) (lf 3557072917) (lf 119311441764505) (lf 2072701)) (node (node (lf 88521223397517) (lf 16644595832) (lf 88521223397517) (lf 88521223397517)) (lf 4362592315) (lf 8265145767599913156766) (lf 3178773)) (node (lf 24741763391523) (lf 56630687899719) (lf 62129454227497) (lf 3227987))) (node (node (node (lf 9887797112474236461060) (lf 92369446043676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226795) (lf 8855446076609906966728) (lf 508967238281003056)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 9150593986187843240088) (lf 17114833137)) (node (node (lf 2080595991) (lf 14362992726) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 6778806307) (lf 3277089)) (node (lf 88255274378863047984037892) (lf 468418346611163144) (lf 16040960235) (lf 3285391))) (node (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 46734814781461) (lf 2056403)) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (lf 105015911211163) (lf 121510733455517) (lf 16712081601)) (node (node (lf 53328528793629) (lf 136353669906516) (lf 53328528793629) (lf 53328528793629)) (lf 12953575609) (lf 1876164) (lf 3211569)) (node (lf 26940786663461) (lf 1695949) (lf 62129722466349) (lf 12080021511))))) (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 155653) (lf 155653)) (lf 468396903785332744) (lf 1794243) (lf 110016382146554406048989228)) (node (node (lf 2214731785) (lf 105564391079976) (lf 2214731785) (lf 2214731785)) (lf 91882494649641645491191824) (lf 5704810516) (lf 16712130791)) (node (node (lf 84122774184073) (lf 116561118134336) (lf 84122774184073) (lf 84122774184073)) (lf 1126002723126591642) (lf 139103322218653) (lf 1144052860462039232)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 869299194036617376) (lf 61029942616103) (lf 3244349))) (node (node (node (lf 1105927) (lf 15301927012) (lf 1105927) (lf 1105927)) (lf 10994736881380318601250) (lf 15906480325) (lf 139104127393965)) (node (node (lf 3025491222364862709779) (lf 105564659515436) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187619) (lf 47834259308566) (lf 8255135803)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8389140509) (lf 53332690001951) (lf 3211529)) (node (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 46734412128261) (lf 66527500755045) (lf 3342663))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 12148162708) (lf 136903762043033) (lf 2089087)) (node (node (lf 121506840682637) (lf 116561655005256) (lf 121506840682637) (lf 121506840682637)) (lf 4362592287) (lf 6510329936) (lf 3227927)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 66528037642281) (lf 3244383))) (node (node (node (lf 112161729937549) (lf 10469531676) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622125) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 2080563219) (lf 13087752250) (lf 2080563219) (lf 2080563219)) (lf 106115288604825) (lf 8255168603) (lf 17114800321)) (node (node (lf 3468267126628559306774) (lf 15436734566) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 140200686117023) (lf 59930162520133) (lf 3309861)) (node (lf 56627600613411) (lf 972891882211819716) (lf 62129722712165) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 101166882300070) (lf 1679437) (lf 139104127639781)) (node (node (lf 5436088337) (lf 11274936360) (lf 5436088337) (lf 5436088337)) (lf 106114751766697) (lf 119311307415701) (lf 16577781975)) (node (node (lf 119309428007061) (lf 126456722931776) (lf 119309428007061) (lf 119309428007061)) (lf 8389140539) (lf 139103053652125) (lf 3162371)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 61029808136231) (lf 3211583))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 128654538801323) (lf 15906480269) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 11543371820) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 9076798002144061571222) (lf 16980599003)) (node (node (lf 119859250970779) (lf 15301640259) (lf 119859250970779) (lf 119859250970779)) (lf 8388976669) (lf 69825364418591) (lf 3195149)) (node (node (lf 8264866511433774596240) (lf 138555109113976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 117111747322053) (lf 62129454243913) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 62127843385361) (lf 9372026984762097385646)) (node (node (lf 99516339658901) (lf 12080242740) (lf 99516339658901) (lf 99516339658901)) (lf 4228177943) (lf 136903762026697) (lf 69827176546366)) (node (node (lf 990879889489084556) (lf 126457259802696) (lf 990879889489084556) (lf 990879889489084556)) (lf 4228341807) (lf 15101321437) (lf 3195163)) (node (lf 29139809902597) (lf 44535120453701) (lf 7449976939) (lf 3309923))) (node (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (lf 62126769446959) (lf 5839151123) (lf 811091)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 864792845361676440) (lf 14832853203) (lf 16980582641)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 1144019871287591070) (lf 486445941139456068) (lf 3309863)) (node (lf 3154436131) (lf 972891882211819656) (lf 59930565189677) (lf 10201653272)))) (node (node (node (node (lf 1589382) (lf 1695879) (lf 1589382) (lf 1589382)) (lf 101166882300040) (lf 7315497029) (lf 132507057823949)) (node (node (lf 14026940553) (lf 123156577386536) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 972894631594852500) (lf 2056315)) (node (node (lf 7969822190145161576596) (lf 139650862661696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959791645) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 53330676293649) (lf 139653010145376) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 495453140528185382) (lf 3178821))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 778319) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 123156845821996) (lf 15944596496389) (lf 15944596496389)) (lf 12483723443) (lf 123709622509781) (lf 17114816699)) (node (node (lf 2214830101) (lf 16107044931) (lf 2214830101) (lf 2214830101)) (lf 11658900732827557789724) (lf 140202833862871) (lf 3260687)) (node (lf 2886000675) (lf 1026932878649893058) (lf 57731273269289) (lf 3211601))) (node (node (node (lf 756688309946753158) (lf 131951596797976) (lf 756688309946753158) (lf 756688309946753158)) (lf 4228243495) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 116558702772373) (lf 125356405981236) (lf 116558702772373) (lf 116558702772373)) (lf 4161060886) (lf 136904298930329) (lf 17114718399)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 69823216705567) (lf 8302034753247350751392) (lf 3178785)) (node (lf 55528357404677) (lf 468418346611163204) (lf 8255299691) (lf 3309933))) (node (node (node (lf 1433745) (lf 126454307012636) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 14698586323) (lf 2056439)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 9224371956933029675162) (lf 16980517057)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 4362592289) (lf 15839568068) (lf 3309867)) (node (lf 95668787273862) (lf 876621) (lf 62129722662957) (lf 11275395112)))) (node (node (node (node (lf 4630585349) (lf 14362402902) (lf 4630585349) (lf 4630585349)) (lf 58827831861283) (lf 14832771277) (lf 132507057627309)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497287824) (lf 47834326425623) (lf 8389615675)) (node (node (lf 1269787) (lf 1597519) (lf 1269787) (lf 1269787)) (lf 4362510365) (lf 53332690034775) (lf 3293443)) (node (node (lf 106113677910173) (lf 138553766936676) (lf 106113677910173) (lf 106113677910173)) (lf 55531042054213) (lf 135255433986214) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 94568200896536) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577771) (lf 1827023) (lf 69826438291503)) (node (node (lf 46730922074117) (lf 136350985551916) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 123709622509769) (lf 8389615725)) (node (node (lf 121506840682651) (lf 16912449603) (lf 121506840682651) (lf 121506840682651)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3195157)) (node (lf 29139809902627) (lf 98530627489893313900199942) (lf 66527500738633) (lf 3277139))) (node (node (node (lf 9887797121270329483268) (lf 94568469331996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452267) (lf 8265082710607389065360) (lf 508967238012370992)) (node (node (lf 17044108140563) (lf 138550545711156) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184565) (lf 9150562459341049888920) (lf 17114833121)) (node (node (lf 6375596059) (lf 15033172047) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 7181492323) (lf 3293473)) (node (lf 88255274414894044026257412) (lf 468418346611146760) (lf 15906726059) (lf 3309935))) (node (node (node (lf 1695903) (lf 139648446742556) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 5704925252) (lf 2056371)) (node (node (lf 17593863946260) (lf 12885450816) (lf 17593863946260) (lf 17593863946260)) (lf 855786745484361882) (lf 139103053766813) (lf 16711950529)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 12953575601) (lf 15839568068) (lf 3309873)) (node (lf 22542605918217) (lf 1679555) (lf 68726792429645) (lf 12080701492))))) (node (node (node (node (node (lf 286725) (lf 1597447) (lf 286725) (lf 286725)) (lf 468400752277372936) (lf 1925315) (lf 110016824881924623630434348)) (node (node (lf 3288473609) (lf 11274838056) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 117112149942421) (lf 16712130775)) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (lf 4362559541) (lf 139103053717709) (lf 1144052859925168320)) (node (node (lf 53328528777241) (lf 136353804124246) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 57731273252903) (lf 3277117))) (node (node (node (lf 73735) (lf 15435874311) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 13758931085) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 51682885550102) (lf 114248139091603012690067514)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 3557138461) (lf 69825498701855) (lf 3227913)) (node (node (lf 123708011454621) (lf 136355548954736) (lf 123708011454621) (lf 123708011454621)) (lf 55531042021381) (lf 57731273498697) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693907596) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 12349513876) (lf 123709622493385) (lf 69827243663423)) (node (node (lf 121506572181645) (lf 117661166649416) (lf 121506572181645) (lf 121506572181645)) (lf 8523358271) (lf 6510329888) (lf 3277079)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 62129453998121) (lf 3277151))) (node (node (node (lf 139271) (lf 13087506460) (lf 139271) (lf 139271)) (lf 62125695688749) (lf 6107603027) (lf 1007715)) (node (node (lf 5838659603) (lf 109963645616186) (lf 5838659603) (lf 5838659603)) (lf 136902151184553) (lf 6376087579) (lf 17114734817)) (node (node (lf 10805829787) (lf 16107044943) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 59930162520101) (lf 3326245)) (node (lf 3154452519) (lf 7969930299079227113608) (lf 68727060930667) (lf 3244411)))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (lf 96768366002312) (lf 5436448837) (lf 130307900350637)) (node (node (lf 5436219409) (lf 13892911144) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 121510330671253) (lf 2039929)) (node (node (lf 119309428072601) (lf 131954281152576) (lf 119309428072601) (lf 119309428072601)) (lf 3959857197) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 35736342700049) (lf 131956428636256) (lf 35736342700049) (lf 35736342700049)) (lf 811075) (lf 495453140528414790) (lf 3244351))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 128655344124075) (lf 1695823) (lf 69826572574827)) (node (node (lf 29139004465171) (lf 13892943916) (lf 29139004465171) (lf 29139004465171)) (lf 3959840803) (lf 9076770979996205891734) (lf 16980598971)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 11658630516849915559964) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 8265006124671624773776) (lf 125908377215173) (lf 62129454243881) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 62128917192721) (lf 1974385)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 4161159206) (lf 119311307448473) (lf 69827176415294)) (node (node (lf 990878240020267148) (lf 131954818023496) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228341791) (lf 123709890961617) (lf 3244315)) (node (lf 55528894308389) (lf 40136939708425) (lf 7315742819) (lf 3342691))) (node (node (node (lf 9961593105864873607174) (lf 117658213859356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 6107586579) (lf 811059)) (node (node (lf 86871620378758) (lf 117660227125306) (lf 86871620378758) (lf 86871620378758)) (lf 1116998273120764072) (lf 16846135515) (lf 16980582625)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 486445941139456036) (lf 3162411)) (node (lf 6912532515) (lf 972891882211803272) (lf 68726792478765) (lf 10469212167)))) (node (node (node (node (lf 872488965) (lf 14227767303) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 5167947789) (lf 132507057823917)) (node (node (lf 14027202705) (lf 125355600674856) (lf 14027202705) (lf 14027202705)) (lf 106114751733905) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 7969822186296669536392) (lf 13422362691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389091373) (lf 9298154428528259072156) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 126459138850916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1613893) (lf 135255904018630) (lf 3195205))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 909391) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 125355869110316) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 119311441764553) (lf 16846250171)) (node (node (lf 144131132739452940) (lf 16107724912) (lf 144131132739452940) (lf 144131132739452940)) (lf 11658900736126092673052) (lf 123710025162911) (lf 3293455)) (node (lf 6644097059) (lf 1026937276964839618) (lf 66528037642341) (lf 3244369))) (node (node (node (lf 900803498022609030) (lf 136349643374616) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449468967) (lf 123709085524113) (lf 62129722499121)) (node (node (lf 116560313385109) (lf 126455917625396) (lf 116560313385109) (lf 116560313385109)) (lf 34088216215574) (lf 136903761928345) (lf 9408965512754617893054)) (node (node (lf 4228128799) (lf 14228774996) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 6913040483) (lf 3211553)) (node (lf 55528894275589) (lf 360328107062231048) (lf 7449960491) (lf 3211631))) (node (node (node (lf 1302663) (lf 131951865233436) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 14698602707) (lf 2023635)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 4228341787) (lf 123709890977949) (lf 16980385985)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 4362477601) (lf 1933541) (lf 3326251)) (node (lf 126455515504774) (lf 876611) (lf 68727060930637) (lf 11543085063)))) (node (node (node (node (lf 2483200005) (lf 15033171975) (lf 2483200005) (lf 2483200005)) (lf 10994520702001000833058) (lf 15906513101) (lf 139104127590605)) (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 52232641372183) (lf 8523833451)) (node (node (lf 10404224882845128286226) (lf 1695939) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389140533) (lf 69825498701915) (lf 3326211)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 46734143692805) (lf 1108016365720617126) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125901) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (lf 12349513906) (lf 123709622509721) (lf 8389607532)) (node (node (lf 86322065875085) (lf 16913031292) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3227925)) (node (lf 55528088969251) (lf 98531217785703672605851654) (lf 66527500738601) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 8855378520966094717072) (lf 508966138500743216)) (node (node (lf 1677910035) (lf 139650057355316) (lf 1677910035) (lf 1677910035)) (lf 101716973658265) (lf 9150593986187843141784) (lf 17114833089)) (node (node (lf 4228112407) (lf 15301640271) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 6913024035) (lf 3326241)) (node (lf 1368103) (lf 119310502125765) (lf 16040943787) (lf 3342703))) (node (node (node (lf 927837191354318982) (lf 94569274638376) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 5704925204) (lf 1728691)) (node (node (lf 13745371906056) (lf 13087801408) (lf 13745371906056) (lf 13745371906056)) (lf 1126004372998078634) (lf 139103322218709) (lf 16175079617)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 12953575585) (lf 15839568068) (lf 3326257)) (node (lf 26940786663433) (lf 1794253) (lf 68726792429613) (lf 12482723847))))) (node (node (node (node (node (lf 155655) (lf 1105987) (lf 155655) (lf 155655)) (lf 468400752277356552) (lf 1925339) (lf 139104396091627)) (node (node (lf 5435957257) (lf 13087604776) (lf 5435957257) (lf 5435957257)) (lf 106114751783081) (lf 121510599237829) (lf 17114783975)) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (lf 4362559533) (lf 121510330736797) (lf 1144050660901912768)) (node (node (lf 35736342732817) (lf 138552827412566) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 61029808365639) (lf 3309885))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (lf 483379) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 8389042221) (lf 69825364451415) (lf 3326217)) (node (node (lf 106113677861009) (lf 138554572243056) (lf 106113677861009) (lf 106113677861009)) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 10201194520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129753983303820) (lf 62128917192777) (lf 8855513644349823500462)) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228276263) (lf 136904298930389) (lf 69826438225983)) (node (node (lf 720662262378037388) (lf 123158724870216) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956079) (lf 53332622835744) (lf 3326231)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 385041) (lf 109961632350236) (lf 385041) (lf 385041)) (lf 35737416622121) (lf 5704933395) (lf 1007699)) (node (node (lf 5838725143) (lf 12482895930) (lf 5838725143) (lf 5838725143)) (lf 136902151184537) (lf 549490837693284378) (lf 17114734785)) (node (node (lf 12819112095) (lf 16107823216) (lf 12819112095) (lf 12819112095)) (lf 140200551866527) (lf 55531981545509) (lf 3211559)) (node (lf 56628003282983) (lf 936859236700815496) (lf 62129722712109) (lf 3277179)))) (node (node (node (node (lf 548899) (lf 1695751) (lf 548899) (lf 548899)) (lf 101166412513416) (lf 7315529805) (lf 139104127639725)) (node (node (lf 2951695242168969035784) (lf 116559507521576) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751766673) (lf 990910679573217476) (lf 16711884985)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857181) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 53328528744465) (lf 136354475212896) (lf 53328528744465) (lf 53328528744465)) (lf 1614019) (lf 495453140528414758) (lf 3277119))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 663631) (lf 62129856929839)) (node (node (lf 46731190509587) (lf 116559775957036) (lf 46731190509587) (lf 46731190509587)) (lf 3959840787) (lf 9076798002144061472918) (lf 17114816747)) (node (node (lf 18143888236565) (lf 15435874371) (lf 18143888236565) (lf 18143888236565)) (lf 11658900736126495391772) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 8265006124671624741008) (lf 125908377247941) (lf 66527500755017) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 4161159190) (lf 136903762026649) (lf 69826371108926)) (node (node (lf 990879889489035404) (lf 136352864600136) (lf 990879889489035404) (lf 990879889489035404)) (lf 8523341883) (lf 15101305049) (lf 3277083)) (node (lf 55528088969221) (lf 44535120453641) (lf 8255283307) (lf 3178861))) (node (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 117658348609670) (lf 123157785346106) (lf 117658348609670) (lf 117658348609670)) (lf 1116994424494424216) (lf 14832853147) (lf 16980582593)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 468429893160960036) (lf 3195179)) (node (lf 6912598055) (lf 630851) (lf 68727060930661) (lf 10470088732)))) (node (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 486432745389064204) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 990910679573102740) (lf 8389615723)) (node (node (lf 7969822190145161576584) (lf 13423370312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389091357) (lf 9298167940976408625308) (lf 3260675)) (node (node (lf 87046200935750735069642768) (lf 131956697071716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 46734412161093) (lf 135255904018598) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 3984712917445207425036) (lf 1712335) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 126455380754476) (lf 46731190542357) (lf 46731190542357)) (lf 3557187621) (lf 136903762043093) (lf 16846119099)) (node (node (lf 88521223397525) (lf 16643981379) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 140202699612375) (lf 3326223)) (node (lf 3615787041520735256611) (lf 1630279) (lf 62129454227529) (lf 3342673))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 132505178546321) (lf 508967238281003088)) (node (node (lf 116560313417877) (lf 131953475846196) (lf 116560313417877) (lf 116560313417877)) (lf 106115288703145) (lf 9150593986187843240136) (lf 17114833145)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 7181475939) (lf 3244321)) (node (lf 88253503491431971867082756) (lf 468414498119122952) (lf 4501501009324950700074) (lf 3244399))) (node (node (node (lf 1433735) (lf 136349911810076) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 1744981) (lf 2023603)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 4501284809600976371738) (lf 139103053766869) (lf 16712081633)) (node (node (lf 35736342749213) (lf 131955623329876) (lf 35736342749213) (lf 35736342749213)) (lf 35738289045536) (lf 15839568068) (lf 3178801)) (node (lf 1384489) (lf 12175328519692063703106) (lf 68727060930605) (lf 11543830572)))) (node (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 14027432077) (lf 139104127590573)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 434227) (lf 51682885648454) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362444829) (lf 53332690034719) (lf 3350935)) (node (node (lf 106113677893785) (lf 131956831289446) (lf 106113677893785) (lf 106113677893785)) (lf 55530236715013) (lf 1108016365720617126) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 96768634470540) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 29139004465157) (lf 139649520484396) (lf 29139004465157) (lf 29139004465157)) (lf 101167217918100) (lf 136903762043081) (lf 16980484317)) (node (node (lf 121506572230805) (lf 17047249022) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956091) (lf 1843297) (lf 3277077)) (node (lf 29140078338083) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3162463))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 8855446076609906966672) (lf 16175194349)) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (lf 136901614280873) (lf 9150593986187708924056) (lf 17114800369)) (node (node (lf 6375596055) (lf 15302516836) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 106993846205060452603936802) (lf 3178789)) (node (lf 25841275035683) (lf 110514274869385) (lf 1126030764565946538) (lf 3252619))) (node (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 46734747664404) (lf 137455463973042)) (node (node (lf 17593863946248) (lf 109964048269376) (lf 17593863946248) (lf 17593863946248)) (lf 1126004372998078618) (lf 123709890928797) (lf 1144052860462170336)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 12953526449) (lf 1892455) (lf 3178813)) (node (lf 26940786647049) (lf 1925325) (lf 59930162339885) (lf 12483354682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a4d6c6770579 0x110c2a449af875a 0x128433782ce9363 0x39c29183431367) (w 0x7bc319858e936b 0x26e607084a2936f 0x163c4ddc66d0599 0x78400849bd83d2)) (q (w 0x1cbc388c7110e1e 0x27061cd847a937f 0x9124e1c2df0d21 0x1f843bb49c585f2) (w 0x1b414087778e5a 0x4438f871c938f 0x272e2f085749393 0xfdc38987df0f51))) (q (q (w 0x273e1d089cd8022 0x15d24e8c0a50585 0x10842b949d38c22 0x4438a871293ab) (w 0x1c3c3f1872e8e2b 0x4a4ebc01100da 0xb0248bc80d122e 0x32c16049d9819e)) (q (w 0x2776231867093b7 0x82a4efc6150ae9 0x25a4f0c2cd03ba 0x1c7c39b49e380ba) (w 0x1cde3d1871f80da 0x33c4f2c2dd0589 0x27a602e824893cf 0x27ae2c7866d05a1)))) (q (q (q (w 0x1c824f6c0d10585 0x1b4024872d0fc2 0x27c623884a693df 0x27ce28084f50811) (w 0x15124fac5090d81 0x5a407649f78a42 0x27ee356867e93f3 0x15124fec4cf0d21)) (q (w 0x1a1434849ff8316 0x280e2ec85949403 0x1242502c4710959 0xe542494a0789fe) (w 0x1f8c3d34a0988e2 0x1b41fb872f1417 0x283e319862b141b 0x4a2508c34f0d99))) (q (q (w 0xb5c1074a1382da 0x13542608984942b 0xb6416e8882930b 0x13440d48116942f) (w 0x1dc63ec87709433 0x4a50dc6db120d 0x1f250ec8e30ffe 0xfaa4aac81712aa)) (q (w 0xac415e4a1f88a6 0xfa2511c2d91443 0xb5c5104a25875a 0x221c3f98012944f) (w 0x28ae16e8a209453 0x1b02516c61f0ae9 0xa2c1044a2f8cf6 0x28ce1d685789463))))) (q (q (q (q (w 0x1dba518c2e31461 0xa2c106476f8fc6 0x228c14b88b8946b 0xa2c146890c946f) (w 0xb5c1044a37946e 0x24e40094a398516 0x24d40094939905a 0x1f8c3a54a3b9056)) (q (w 0x166a51ec7410e97 0x23f40094a3f8782 0x1a2425548fd9006 0xfa420c845e9483) (w 0x118c23f4a4387d6 0x291e0d48110948b 0xfac1f484190769 0x10662398490876b))) (q (q (w 0x23da524c38f0af1 0x4a525c32b0626 0x1f2526c7f7114e 0x10e41f54a4f850e) (w 0xc41074a51886e 0x2956341859694a7 0xfa252bc35d00f9 0x4c52cc38f0722)) (q (w 0x6a4269811694b7 0x15542d1856e94bb 0x298614f82ba94bf 0xbfa531c2e30425) (w 0x21140094a658d5a 0x19cc17f4a678fd6 0x1a0c34283c694d3 0x29240094a6b8d22)))) (q (q (q (w 0x231e463801294db 0x29be1e0868b0959 0x84a3d0c7d90f41 0x17843314a71851a) (w 0x29d6308857c94e7 0x29aa53bc61f0ae5 0x96403e4a6b8066 0x29ee18e89aa94f3)) (q (w 0x29f618c831d1179 0x215a40bc8170025 0xd8c03e4a7f863a 0xc144504a8186c2) (w 0x1fbc0094a838632 0x231e3fd88c6950b 0x205a542c8651509 0x219400948179242))) (q (q (w 0x207c494801290cb 0xaf2494c1a11243 0x3340884a8785be 0xc6c4634a89899a) (w 0xc0c0b38a789517 0x2a2c542416785fe 0x5960b2816694f3 0x295a0b3c5210d99)) (q (w 0x238c0094a5786b6 0x2a360d081109517 0x2a3e28484710921 0x28b44694a91819a) (w 0x2424308890c9527 0x2a5e48e8012952b 0x2a661b2836700f9 0x2a6e4c883211165)))))) (q (q (q (q (q (w 0xfda54ec30711ed 0x34c1614a9f8f4e 0x2a8e28188369543 0x15ca552c3c10961) (w 0x18c432b4aa78bc2 0x2aae2688a8c9553 0x1b32556c34f059d 0x21c1e94aaf8cd2)) (q (w 0x118c2504ab187ae 0x5b4278853a9567 0x172c2e8856a956b 0x2140418376956f) (w 0x2aee1c7857a9573 0x9f455ec44d0cb9 0x2b063f1870e957f 0xfda561c5550ad9))) (q (q (w 0x1e4a386c70d0f4a 0x2b161d487a50fc2 0x11f423d83f7018a 0x1af433386990d2e) (w 0xa64144807c958f 0xb8c02882128513 0xf042ca4213852e 0x2b2630585748533)) (q (w 0x1e3a565c4730929 0x4a2566c7330fb2 0x13dc5654acf89de 0x1e943f087289597) (w 0x110c22683f700b2 0x7a42d9820280b3 0x169c0f482008f4b 0x9c01482d095a3)))) (q (q (q (w 0x2b560f482cc95a7 0x28fa56bc683147d 0x111c1ec4a3f8d16 0x8a41234ad98b8a) (w 0x2b76332856c95b7 0x3f22bbc6150aed 0x20d40094adf8086 0xd2c1664ae1927e)) (q (w 0x17c1244ae383ca 0xfdc38c87aa95cb 0x1eae12f83828e33 0x11fa573c6a715c1) (w 0x17c0a74ae9817a 0x2bb6052814e95d7 0x402577c12b0291 0xe542414af18086))) (q (q (w 0x2bd60c28af095e7 0x11fa57bc39b0905 0x2bee2b78af98cd6 0x3ea57ec0c315ed) (w 0x16dc2b84aff8322 0x15542b54b018736 0x2c163d483f69607 0x2bd2583c4470a91)) (q (w 0x32c1614b09816e 0x2c3616b82bc9617 0x91a587c46308f9 0x5b4095424780be) (w 0x123c085849482db 0x34415f4b118cf2 0x2c562aa858c9627 0x1522397c72f00d9))))) (q (q (q (q (w 0x1ddc0364b17830a 0xa1403e477784fe 0xee42c84b19851e 0x2c7607082ce9637) (w 0x12c20f1c1e30b21 0x19bc23e4b1f8a32 0xe545534b218576 0xf6a591c4830d7a)) (q (w 0xe6c5814b25888e 0x2c9e0e68a609607 0x2ca606f80dd13ad 0x2c8c595c66708f9) (w 0x2cb602883e89647 0x2f40804b2f89aa 0xb0433e84929663 0x2cce33e82c28583))) (q (q (w 0x124259ac44907b1 0xa7c1684b378a12 0x2cee2f086c09673 0x2cf60e685b9040d) (w 0xfda59fc2b10585 0xb5c16247af8f5e 0x125c23884dc9683 0x10a40304b43892a)) (q (w 0x2d1e3418690968b 0x2b725a4c2df0589 0x11f45a5c6bd0572 0x1c963ef8724969b) (w 0x1974223840d158d 0x2d3e0288210958f 0x2d4605e80c30329 0x425a9c7df0f2d)))) (q (q (q (w 0xfda5aac7e10e16 0x53a5abc6990d2e 0x1b325acc05d033a 0x146c24f4b5b8d2a) (w 0x17741154b5d88d2 0x2d863ff807c96bf 0x12aa5b1c3950ae5 0xff42884b6581b2)) (q (w 0x111c32e45118a2e 0x249649280128a2f 0x2d9e1fd84030a19 0x83a5b4c4630945) (w 0x199c23d4b6b80a2 0x2dbe016810e96db 0x25a5b8c0c3161d 0xa545274b738096))) (q (q (w 0x1fcc2e3880c949f 0x22242d8894a96eb 0xe3c1c883e296ef 0x171c2d7889696f3) (w 0xcc2ce4b7796ee 0x71444a4b7b8062 0x1a2c14c489583a2 0x2df633e84aa8533)) (q (w 0x2dfe27584e9094d 0x2e060cf81a90a21 0x2e0e21084270af9 0x4a498c9310025) (w 0xe542bc4b8596ce 0x2e2655386bc970f 0x2e2e33584790add 0x1aec5c6c5630ce1))))))) (q (q (q (q (q (q (w 0xae45c58b4d08f6 0x2e3e33386bc969b 0x2984241847d0ad2 0x1e6a5a6c29f169a) (w 0x104c38e83a90f22 0x9ec023479b8022 0x180c0f082010406 0x1c8c38587d10022)) (q (w 0x1e5c3f187e10fbe 0xea42e687950f26 0x11e623c84130ce2 0x11f2385c46308f5) (w 0x2e462318797817a 0xb43f78aab0fd5 0x27cc42f4b93805e 0xca442d4b9591c6))) (q (q (w 0xea45a987d0972f 0x104c2b180c50c06 0x118c385867108fa 0x100e20180128fa3) (w 0x25c214805d0a29 0x20d452b88f89733 0x217a5cdc33716b6 0x298a5cec7ef14ae)) (q (w 0x115c4f14a63852e 0x23e429088ec88af 0x100428649e391de 0x13bc17f4b9f87f2) (w 0x11dc5c244ed89da 0x17343e84ba18d72 0xa7c23186bd0ce2 0x201c41a881b0d2a)))) (q (q (q (w 0xf2426086e71742 0x2b522e6c6fd0c9a 0x22044798ba3853e 0x18544114ba58622) (w 0x51453081cd0492 0xbc3f98111014a 0x144414885cd1742 0x1bf453186b91702)) (q (w 0x1fdc5d045cd88ee 0x51c214806294c7 0x1bf42e68a62974f 0x19c42e887d08b9b) (w 0x1a5436484630d7a 0x23e44f188ed053e 0x120a2e8c31111c2 0xb45d047d196c6))) (q (q (w 0x173637e85cd14c7 0x22d25d4c02d0025 0x7741064bab839a 0xa7c5d7c2cd175b) (w 0x68c22b4bb1866e 0xc410644578522 0x2ed6314859c9767 0x1a543658bb783ba)) (q (w 0xc4447c829f059a 0x17445d283c10d16 0x2a042e8c64d0792 0x2d8a5dcc33714ae) (w 0x73441184830c2a 0x1fac3f980bd14c2 0x2d8e1488bb11772 0x9245d8c5e10d79))))) (q (q (q (q (w 0x51423e86671773 0x19ec17d4145814a 0x15f447842fb8602 0x2e82180c5e10ad2) (w 0x2ee25ddc2911766 0x50c5d088350d2a 0x2eec17783830dce 0xad4148845716c6)) (q (w 0x11dc5cf85110d1a 0x50e37e85cd0d72 0x17842b4857d1169 0x120c33383950d7a) (w 0x20ec05e8a6108fa 0x13c177838288af 0x298c0a1404f8346 0x50e37e85cd08ae))) (q (q (w 0xb344f181dd147d 0x2e941888b9b053e 0x5140a34457866e 0x25c20d850d09de) (w 0xa3c026805d0b9b 0x1ae423b85111702 0x106e20d845e94c7 0x13bc28684270491)) (q (w 0x2ee62888b63828e 0x1cca5ddc49d0b21 0x2b3403647338fb2 0xe541f34acd86b2) (w 0x130440d870b177b 0xb401981450222 0x14445c08ba1005e 0x11dc5cf8a630836)))) (q (q (q (w 0xc9c47e81430d72 0xae435d8478977f 0x2c3c563801b0162 0x170c5a6829f0e16) (w 0x2f0415c82069783 0x2bca5e0c5c3161e 0x130408883e5014a 0x20ac3f98bc11036)) (q (w 0x20444038033103e 0xf245d0802f0046 0x11dc5cf841b01e2 0x2d9c5d4825f0d72) (w 0x2efc14586b908ee 0x2e04193814314c6 0x106e35c847711fa 0x7740f48a3f116d))) (q (q (w 0xc9c3fb801294c7 0x106c35c847716ce 0x1740a28b628837 0x11dc28881a3051e) (w 0x63c5944af38d72 0x1af432786350a92 0x1a5436580210362 0x23e45b1cb210906)) (q (w 0x2f414f82cd059e 0x23843fe88e71502 0x1ffc41f88f511de 0x2d8a5d4c3370622) (w 0xa7c16682cf017a 0x207c41587eb106a 0xd7c0118811100e 0xcdc5798ba914ae)))))) (q (q (q (q (q (w 0x2d8e35c8477173e 0xa3c02e804f0b99 0x144434682b50346 0x2eca027c6b908ee) (w 0xbbc5d085cd805a 0x2d8c34682b50706 0x2d343cd8ac69753 0x6ec233829f15a6)) (q (w 0x2c8423e84830042 0x1fac3f980bd0b86 0x2044403881f1056 0x97c14580130f37) (w 0x11dc5b383c91752 0x7fc5904ac78d72 0x1fcc05e8b310f36 0xf245d087eb0b9a))) (q (q (w 0x1f22e6cac702e6 0x97c14582850f36 0x13c563819b0b9a 0x2e7c28883c916c6) (w 0xfda027c6b908ee 0x17942e6c5f5158a 0x119401086bd0ad2 0x298423e84830cce)) (q (w 0x22ac45c883b017a 0xf2420d804f114a 0x13e19388fd0286 0x1741bc80d70231) (w 0x2e0422a804d012e 0x364089404d89a2 0xa7c1678379012f 0xf861f085988837)))) (q (q (q (w 0x13445c081450835 0x106e35c8477066e 0x2e741fc84010a29 0x13418883290836) (w 0x13615a86b908ee 0xfe634583c1095d 0x100618883291729 0x91220dc3291509)) (q (w 0x1af417d85e10282 0x26a44f986950452 0xae423c4455926a 0x1c2c58780c50162) (w 0x14565bc801288f3 0x19d4257479b89a2 0x15443cd44a98952 0x23b41ca870a895f))) (q (q (w 0x7a44798a3f07da 0x2aac06c82d103ba 0xa7c23c43ed89a2 0x12a41ef857288f3) (w 0xfb4083847911da 0x1af42f085ef11e2 0x220414f86950b86 0x23d447087fd11f2)) (q (w 0x3c41e481450622 0x1544374814309a2 0x1341c182e30a96 0xf7e35c84771702) (w 0x27cc09f822905f5 0x2024409813f9726 0x3c409683df095e 0x18c42c9404d809a))))) (q (q (q (q (w 0xf0443983df83d2 0xca443d43ed876e 0xca4188885e895f 0x136026841a8f37) (w 0x24b243dc6290b31 0x1af42f78ac59576 0x24d417d86950476 0x1f40098125127e)) (q (w 0x4b4404813e8477 0x4fc374823a827f 0xa14147837b01e2 0x258a09fc143009a) (w 0xb440ee81e9147e 0x10e421d84a901b2 0x8ec23c89588477 0x25b434a86bd0bde))) (q (q (w 0x223414f85c30dd2 0xf24407891912ce 0xf041ef88f286f7 0x3ac29a84a9076e) (w 0x1af42f7847911da 0x134407883c90d2a 0xc44470829f15a6 0x1ba447c43df8b86)) (q (w 0x1ffc03e83df101f 0x4fc18888f51102 0xa2c1bd828f050a 0x50c07884d1009a) (w 0x14d41f684a8827f 0x17bc23c886d01d6 0x1ba425786950d7a 0x218c42c807d0b86)))) (q (q (q (w 0xca443a87ef0fda 0xdec14782850792 0x3c4268804d0516 0x136526813f0286) (w 0x4fe2a785510a29 0x256217cc2f9047d 0x21244468b910476 0x199c5d8423b853e)) (q (w 0x8a423e837b8482 0x2f418887ff07bf 0x202440987eb13e6 0x3540a3413f827e) (w 0x295c09282fb0472 0xa3c14281a500fa 0x12ec587895887db 0x8ee424823b017a))) (q (q (w 0x119c23285f51399 0x120c35e80210376 0x2f434a8b2108fa 0x239c44088f90b92) (w 0x100441f88f511c2 0x1ba414f8ad30622 0x8ec23b82b507da 0x14cc32544018516)) (q (w 0x12a43068a3f0bbe 0x12ec41182290d6a 0xc4440d81cd0ffe 0x27cc05e8b0f14c2) (w 0xc401987eb0fe6 0x8ec200802f1012 0x4fe09f828b050a 0x17842f7857d10e1)))))))) (q (q (q (q (q (q (q (w 0x120c33383950d7a 0x20dc43a80bd08fa 0x4fe09f823b8652 0x8435e85ef0b99) (w 0x11f4241866708ca 0x8ec4f985c91642 0x22b445c883b017a 0x4fc45288ab114e)) (q (w 0x23f40a1804f009a 0x51a026c3270792 0x2e12027c05d138a 0x4fe23b86b91006) (w 0x50e314868b0b2d 0x8ee39687e10ea5 0x2dba200c06d032a 0x2bcc167807d01b2))) (q (q (w 0xe0c19b835d06b6 0x51414f8b81173e 0x11e635c84770a22 0x1b2c345862916f5) (w 0xd7c56a8835104e 0xec42be44af866e 0x12c22e6cae50a2b 0x13a4276864b8cee)) (q (w 0x2b9428644eb89d6 0x178425784eb0ea7 0x1fcc019829f0d7a 0xbc016811109ae) (w 0x1ae45c08511028a 0x11e417184770d1a 0x109c57244799742 0x20d41af84eb0a1a)))) (q (q (q (w 0x44426b84790d2a 0x2e84017802d0066 0x2e04288868d028a 0x4fc02686b908ee) (w 0x13a4344853a88f3 0x118c40d84a9095a 0x1fac05e847d08c2 0x2e84017803300ea)) (q (w 0x2e7c346847909be 0x11e602686b908ee 0x2c3c257c0a50221 0x1a3423b881b09ae) (w 0x167a275c02d005e 0x1a2436a48ad8d16 0x18c419b88350d66 0x13ac456882715aa))) (q (q (w 0x150c32d85190c52 0x2dd43f9829f088e 0xcc40f880d1056 0x1ae45c08ba10062) (w 0xa2c148825f08ee 0x206c28c84a889d7 0x111c5878543138b 0x20343f5882b017a)) (q (w 0x4c0178033103e 0x11e414884eb09be 0x1ae423b8b670d1a 0x2d3223cc04d027e) (w 0xcdc4f044eb8b76 0x2e0414f82e30706 0x278a563c6b908ee 0x77434a86cb0286))))) (q (q (q (q (w 0x2e9416688f91736 0x2e7c19b8af31502 0x1ffc09f86b908ee 0x50e1888479053e) (w 0x2bce2a183cb093d 0x2d8e0f080410405 0x1c4c3aa801116a2 0x1ea43d387df0fc6)) (q (w 0x1af42f282b907ee 0x6ec5b14b6f8162 0x1c4c3aa801116a2 0x1ea43d387df0fc6) (w 0x23d45838b6f16ae 0x278c28d85230dce 0xe5c1ce80b115e6 0x23b4231870b161e))) (q (q (w 0x239c3fe88e111de 0x15da389c5c70622 0x2d9c5dc84290762 0x11dc5c08511028a) (w 0x239427588f10d72 0x13409f84790622 0x1c743c887c88853 0x119c23280110a62)) (q (w 0x2c8423e81cb0376 0x8ee11d806c8f53 0x17d45b784e10ea5 0x11dc28886bd0bc2) (w 0x239c3fe88e10d72 0x195a3a9c0c50622 0x1a4c35d86d50c52 0x55c28c87a90ea6)))) (q (q (q (w 0x2c1c36186890a86 0x10a447a86ff088e 0x171c0a187130932 0x23843468ac71102) (w 0x239447788e70ffa 0x1ae409f84790622 0x2f45914429809a 0x23c4214883f0ea7)) (q (w 0x13418888e509d6 0x2754286442988f2 0x1c4c075817109de 0x220427588f10286) (w 0xa1403e819b0516 0x14445cf87ff051e 0x150c28c86b908ee 0x23bc223865d0bc2))) (q (q (w 0x4fc14888f50b82 0x134188847911ca 0x1bfa0a1c42904be 0x2f458787a90d86) (w 0x5442a18143107e 0x23d4440807d088e 0xa441458285051e 0x23843fe88e70852)) (q (w 0x11e447288ef0ffe 0x1345cf868d0622 0x4fe35c8477027e 0x15f45b384210761) (w 0x1ae423b84eb116a 0x22a434a86bd0bc2 0x50e19388bf064e 0x6520b8cb0f0f51)))))) (q (q (q (q (q (w 0x1e9c13d87e30eaa 0x2dbc35d8b570cba 0x1704385851b072e 0x10a60628157088e) (w 0x196c134827b0801 0x22c434486d50c52 0x55c28c81710852 0x17042238b070a86)) (q (w 0x1b9c17188b910fa 0x22ac45287f50706 0x1ae423b8b8101e2 0x1acc451835f0d86) (w 0x11e619383111142 0x146431486770da9 0x4942a1865b05fe 0x28dc03e85c1088e))) (q (q (w 0x1acc1af8287052a 0x10a4458428784be 0x5c431486d50d12 0x150c32d81570a32) (w 0x1b9c45c8447160e 0x97c143887d0b8e 0x1b0c1af86b308f2 0x4b45cf80f10286)) (q (w 0x1fdc45588a50fea 0x22cc18888a11152 0x11dc28883271146 0x1d4c41d41438d72) (w 0x22a427588b50286 0x4fe0268327027e 0x26720a1cb8b08f5 0x24fc1cd89f30c1a)))) (q (q (q (w 0x1af4333869508f6 0x13c52b41718bc2 0xa1e2be892c809f 0x24fc34a86bd0bde) (w 0x1154009838f0853 0x11dc5c08171009e 0x13e0a286fd0d72 0x17842f785cd12bd)) (q (w 0x259c4b686950d7a 0x1bf423b804f123a 0x10a449a404f8dd2 0x10a60b88013071e) (w 0x39c22ac9bf00d9 0x1041e681e50946 0x2c415c82070402 0x118c3858b0f073a))) (q (q (w 0x258a23cc29f15a6 0xb440ee81e9115a 0x256425e84a901b2 0x259c44685c108f2) (w 0x10ec21684391232 0x1bf414f8429087a 0x1ba4027828b04be 0x14ac2938a0c809f)) (q (w 0x9ec32886c90853 0xa7c569847904d2 0x11944e6442d8b82 0x11f40e581bb08ce) (w 0xca443244eb9642 0x153c088404f809e 0x1ae423b8b81028a 0xca43f7802d005e))))) (q (q (q (q (w 0x13ac25e84ae8a23 0x1af423c85f51036 0xbc14f8ad30d2a 0x170401688071022) (w 0x12bc3748834895f 0x144412f828b0fe6 0x1fbc41589f30b92 0x1bf402788091026)) (q (w 0xca435c84771702 0x25e04b82ce809f 0x12be1c183370a9e 0xedc103865507b1) (w 0x144608884a9006a 0x2e64120822700f9 0x152c28880eb020e 0x23b415c84bd0aa2))) (q (q (w 0x17042fa842d09d6 0x1a5435e86fd11ea 0x1ffc56988f902e2 0x172427a88e711c2) (w 0x220419488e9172a 0x1e6c0a284af05c6 0x1ae423b8b81053e 0x41e3748311009e)) (q (w 0x3ac05282b90a21 0x23b427584bd0a6a 0x1a5435e84790bea 0x239c470829f15a6) (w 0x1f440785c10622 0xa1414788f51102 0x41c12f82910516 0x23a43ff8b950b92)))) (q (q (q (w 0x2e0409f804d009e 0xca435c847711fa 0x13e02689170622 0x1af449685e11575) (w 0x11f424186670736 0x41e0098845017a 0x1fac4f980bd07bd 0x13aa083c1071012)) (q (w 0x2f42e48483072e 0x204440387eb13e6 0xa2c1f687f31012 0x2b4c23b82b5020e) (w 0x2a9c4af4107853e 0x199c1ca839b0d7a 0x212405e847d0906 0x23c2083c917020e))) (q (q (w 0x2f4241839b1646 0x23920a2c311107e 0x41e08381450622 0xe6c35e8aa710e1) (w 0x11f42418667072a 0xca441b8867017a 0x13409f88fd020e 0xd7c570404f809e)) (q (w 0x5162ec8574820f 0x228c09f86fd1171 0x22d20b8c327009e 0x1af42f085ef0a2a) (w 0x5c437488bf0d2a 0x228c09f84770a02 0x134193804f114e 0x136193804f172e))))))) (q (q (q (q (q (q (w 0x2c82027c05114e1 0x190c2ce413f817a 0x89e188883e82e3 0x1af21efc31111dd) (w 0x114c33143ed8d2a 0x114e0e68ac4885b 0x52a23cc8e916c1 0x1f5217cc05d05f2)) (q (w 0xfdc31e87a70fc6 0x144635a82fc895f 0x157c38e87910f99 0x19b415d45358022) (w 0xbe617c8a568a97 0x1740a584030255 0xdb22a8c2f900e2 0x52c122816b04b2))) (q (q (w 0x96622d866282d7 0xb8c19b829f13c1 0x116e2f783ec86db 0x167647c88f511e2) (w 0xfb42f085d104b1 0x23e434a86cb0c52 0x3145b742598622 0x170c2fa8b0709d6)) (q (w 0x96422b88f511ca 0x147429285cb00be 0x17845cd86cb02d6 0x239c440869507da) (w 0xc4447c88e10ffa 0xcdc47e822f009a 0x154454082f907be 0x96602688fd06da)))) (q (q (q (w 0xf7e2de839b0ae1 0x178418883ed11f1 0x115e2a88a8105f2 0x134450c83e10aa5) (w 0x73447883790a2a 0x2774074437991c6 0x1f8c3e687410abe 0x158438e870f0f22)) (q (w 0x314058859d0022 0x18a4316837914c2 0x364479851902be 0x2e6c36581dd03c2) (w 0x1a5416682cf15aa 0x1ff444088f5053e 0x3c423b88f911c2 0x1bf40b5805f066e))) (q (q (w 0x1544540836d08ae 0x13412c831105f2 0x894120416b91fa 0x2940a4812500fa) (w 0x17844f484531642 0x4c49f888707da 0x5ac1c182e3009a 0x146436a425991fa)) (q (w 0x1014524862485f3 0xdb600986b907f6 0x221c2e18b4d050d 0xdb4009838f126a) (w 0xe0c17182590dce 0x2a2a0b5c8fd02d6 0x29820b5c16b0622 0x21c1034259814a))))) (q (q (q (q (w 0x5ae54b816a850f 0x49403e822506f5 0x53c0a4847d00ba 0x4c42280d5017a) (w 0x1af21b6c477056a 0x120c33383950602 0x20fc05e8b2108fa 0x5ac026836d0622)) (q (w 0xc06387801082d7 0xdb61fb8a0b0f81 0x5aa1bcc0e105a1 0x119c338416b952e) (w 0x44560874086f7 0x1ccc036445381d2 0x2cb2275c74508af 0x38425045158782))) (q (q (w 0x2a122cec4630aa3 0x4a0b5c32902d6 0x15542c745cd925a 0x27e2312c6310ba3) (w 0x10ec55a46bb805e 0x96e12d8b5e8e1f 0xf0a1e2c3910789 0xe441e343c38722)) (q (w 0x14e621d8538878f 0x192229ec43b0a79 0xe3c1d94649887a 0x10ee21d853a8767) (w 0x7ca0fac03103e9 0x10f432341f38062 0x3b601780ec887b 0x1162077c02f01dd)))) (q (q (q (w 0x10dc22f4459886e 0x10de21b845c88bf 0x14a02ac02d00a9 0xe3c1d84053805a) (w 0x3a601380e88763 0xeea227c42f089d 0xac1de43bb8056 0xefe01583be877b)) (q (w 0x11a022c0250089 0x940244047804a 0xe9e1c383a68093 0x14b222ec4330a5d) (w 0x10cc298452d8866 0x14c621a86408a5f 0xea229dc4350c79 0x10bc22843a9870e))) (q (q (w 0x18f621a863e88a3 0x11ba2afc38d0abd 0xa40f8446f8716 0xb9e1738a5c83e3) (w 0x2b0a31fc2a71559 0x183c56d46418b46 0x1c4e1c88a6a8c8f 0xed238ec02513dd)) (q (w 0x1ec0b243b594b2 0x59621a84ae80f7 0x2ca202cc42f00b1 0x1c5c00844af804e) (w 0x4638d80108e2f 0x1b238dc73100d9 0x1cd4036472d8e5a 0xfde3d683f680db)))))) (q (q (q (q (q (w 0x11ba398c7bb08dd 0x1ee423747338f7a 0x157e3e5855e88df 0x1a9239ac7e50d49) (w 0x1f843df46a58fce 0x1d263f087488ea7 0x1cb23b6c7e10ed9 0x1f8c395472d8fc2)) (q (w 0x1cee3f1873a8e57 0x1e523c0c7e30f01 0x1f8c18047958fc6 0x1e6e3f18a9e8603) (w 0x1cf23cfc7df0f3d 0x1f7c3a1473d8fbe 0x1da63ef87688e87 0x1d82237c7df08dd))) (q (q (w 0x1f6438b47618fb2 0x1d6e3e3875a8e2f 0x423ccc7c70f31 0x1f1c03640118f8e) (w 0xfde3e383f680db 0x1d1a393c7910e4d 0x1e443a847478f22 0x1d763c8875c8ea3)) (q (w 0x1dd23b2c7910ec9 0x1e443be47758f22 0x1e263c887888efb 0x4a1c7c38f0025) (w 0xe4c00943fb87f6 0x101620280128727 0x4a1c2c3850025 0x201400943918722)))) (q (q (q (w 0x1e9e48d80128f23 0x1022009c93d0025 0xe241dd44099012 0xef61c483bc8777) (w 0xeea1dfc389077d 0x10c41de43bb8862 0xefe21883be877b 0xf123d4c813152d)) (q (w 0x10e41e143c58872 0xf1e21c83c68787 0xe421c2c8070709 0x8c3c843918066) (w 0x1e9e40887a68f23 0x1732204c8130811 0x209c49845cd9046 0x1ee640d89248f5b))) (q (q (w 0x1c4a009c8310025 0x1d403d44398872 0x1c4e3d4807c80f7 0x19f43ddc38f0929) (w 0x1efe14f82cc8f7b 0x12523e3c29f059d 0x12e407747cb8cfa 0x124a3e6c119021e)) (q (w 0x49417d47d98cf2 0x19c23efca5700fa 0x1cc44e487e18ab2 0x147429087af0e32) (w 0x1f9633b8a688fc7 0xa16142828f0fbd 0xa3e15182a50e29 0x12a4255868b0789))))) (q (q (q (q (w 0x1fbe35b84f28fcf 0x1ffe14582e30705 0xe14402c7a713ad 0x203e38f87c89013) (w 0x3ba409c6790921 0x16f444940ef82d2 0xc7c45041699312 0x108c1d848458612)) (q (w 0x2602424c5790aea 0x217a432c6830d0a 0x221e422885b060e 0xefa446c2730cb9) (w 0x80a453c4310e6e 0x812471c1e10372 0x23a625781e504c2 0x2b4247cc2710cb9))) (q (q (w 0x78425749198392 0x247628c85449237 0x1b2a48dc1e51235 0x10c56c4925976a) (w 0x24c648d82cc925b 0x24c249ac92712b6 0x1524241842f070e 0x3ec01b803d126a)) (q (w 0x2a1249ac0b70202 0x24fe50e893d8612 0x256643c830911ed 0xd3c15389310c7d) (w 0x227c18388c092bf 0x47c51e80e892c7 0x166c4134967813e 0x26fe314859692db)))) (q (q (q (w 0x9e41bb49d58d96 0x25dc4f0c19113bb 0xcc1c949ef92e2 0x28324f9c4a90956) (w 0xe741eb49f98886 0x17140c6895f114e 0x9e44a383770086 0x25f44c5898d15ae)) (q (w 0x2b5458e892712b6 0x77431f80df15a6 0xa9c19c82cd03ca 0x246c05d81009417) (w 0x9e40fe89651266 0x282c0c8837704ee 0x1bb431f82cd13de 0x282e19c82a70dd6))) (q (q (w 0x282c4c989e11351 0x1bac36b86ed0672 0x6444ee8a3a9417 0x299a51bc9211433) (w 0x14ea505ca1d1416 0x175451ec06d0fb6 0x1a8436582f704a2 0x29662f98b009493)) (q (w 0x2872505ca0b0025 0x282c49c4a5d860a 0x29a605282c49417 0x29ae36684e5023d) (w 0x23f2540c67b0585 0x119c23e4a8b8dde 0x14fc0c28934952f 0x2a7e3398596926b))))))))) (q (q (q (q (q (q (q (q (w 0x2a9e23380dd0145 0x2a2a556c0370405 0xf42574a0b9416 0x167a55ac10101f6) (w 0x40255dc68b0782 0x2832560c03d031e 0xbda561c51d0a4a 0x1dcc3a7821f023e)) (q (w 0x24e2562c06d08ae 0x72c4af4a0b9416 0x2b5e05e82ba958f 0x169c56cc5550b21) (w 0x277c4cd4adb83d2 0x2ca63cf83bc9647 0x282c0094b2d8e36 0x2d3631886ca9417))) (q (q (w 0x15225abc4bf0d21 0xe4c33f4b5f8316 0x2d8e316879a96c3 0x2d9e22484411585) (w 0x7ce2ca825d03e5 0x19225b7c3c1147e 0x9762ca859b04ba 0x1b2a5bcc1911241)) (q (w 0x2e0631886a1067e 0x59a5c2c6a11699 0x2dc23e4b918d42 0x2e5e0c88376972b) (w 0x2e660c8818310dd 0x17845cec1c90ad9 0xcfc0b34b9f913e 0x27243db4ba18d42)))) (q (q (q (w 0x114438687b0974b 0x15542d3856c9753 0xd1c1a4871a9763 0x2ece51688f08693) (w 0x2ee61ca843f07cd 0x2efe013802501f9 0x2eaa5e0ca2d1499 0x186451d4bab838a)) (q (w 0x1aa430586c09787 0xd4e1a986cc8c17 0x2f1631685e30cb1 0x3ea5e3c46508f9) (w 0x155c2b64bc981b2 0x194c3674bcb8bc6 0x18c43644bcd8a8e 0x2f4619b8382979f))) (q (q (w 0x15ba5c3cb8708fd 0x17c45824bd383f2 0xf8c049805297ab 0x282c514405387d2) (w 0x282e1d0879a87c7 0x11fa5ebcbcb0ae2 0xc0423386710ace 0x2bea5ecc1bd039e)) (q (w 0x282e5ec8bcb1416 0xabc23f83a50601 0x282e505866f055a 0xd445ecc6350d95) (w 0x110c5b14bdb8d42 0x1e6a5b1c65d0cb2 0x9c45b185e70bf2 0x15645c5867097bb))))) (q (q (q (q (w 0x14941a94bdf837a 0xab45ef4be18d42 0x9ec226808e97bf 0xe343384be3807a) (w 0x10cc3644be58716 0x8ec0cc4be7886a 0x5540ab86cc97d3 0x1cbc54b830097d7)) (q (w 0x1a840af835297db 0x2fbe0dc833486a7 0x2fc6232851d09cd 0x14b2505cbc71415) (w 0x3ea5f9c7c5161e 0xdda5fac17b02be 0x231a5fbc277031a 0x2f945634bf9860a))) (q (q (w 0x1a845f382a10576 0x2b145ee872e958f 0x18b40f289350b86 0x1446888d7178e) (w 0x1bcc36582cd01ba 0xd3c31f895f0dea 0x2b1c46288c3054e 0x24d65df86a117ce)) (q (w 0x1a845f5835301f5 0x2fee08f8a48958f 0x2b14397862d0e96 0x2f1c06e81e503c2) (w 0xa9c31f8ad5059a 0xcfc18483070d96 0x2efc3508be7126a 0x1f042964935958e)))) (q (q (q (w 0x2c745fec301158b 0xaec5f281bb0396 0x1bd44684bff8542 0x1b345e38bff1186) (w 0x4040c6834f01ba 0x24d401e8ac101fa 0x24d63508bbf158e 0x235c0a7805717c5)) (q (w 0x230c37a86f311a2 0x18fc4af8bf701e6 0x2ec462885d069e 0x24d405280bd016e) (w 0x24d61f186a117ce 0x2f8e5f28bbf17d9 0x26745ffc61f0d81 0x2ffc4844c01917e))) (q (q (w 0x73460086dd1146 0x3006150830d0576 0x300e46e86dd1185 0x301636e86f31351) (w 0x301448986d91219 0x2fe46008c02980b 0x2f44634bf995ce 0x24d649a8bf91803)) (q (w 0xcd25b7c68b16dd 0x61423e838b17ba 0x1cb43bf85c3056a 0x1a845f38bdb0e5e) (w 0x2f765e38bbf158e 0x2fe6080803712bd 0x300e1c5838708fd 0x1a845f38bdd17f1)))))) (q (q (q (q (q (w 0x2f1c2964bdd9806 0xd3c58e86cd180f 0x302e1538c098d42 0x30361538ac71811) (w 0x2efc5ed84570f8a 0x2f7456386a117ce 0xd3c56a8a4897bb 0x119c08f86a117ce)) (q (w 0x1d2c0c28bc708fa 0x1a845f38bbf0e5e 0x8da607c2a7158e 0x104c19a87150372) (w 0x1c643bf83a3082a 0x47c3a6874f0e92 0x11f433784671492 0x94431c824f0906))) (q (q (w 0x303c1a886cb0c76 0x1a845f382b5030a 0x2f1c6018ac7177e 0xe8e20685488373) (w 0x1a845f381b917f1 0x1bcc4c641b99806 0x1bc448644158dea 0x6e43a4c415120e)) (q (w 0x1f0460441b997ba 0x292601084828e9b 0x300c06e874d0602 0xc043b3474d8362) (w 0x81c153874c97bb 0x2b1c5df85c3040a 0x40404480fd1582 0x6e45608749007a)))) (q (q (q (w 0x115c29f8bf28373 0x1a343268bdb0e0e 0x1d263508be70d86 0x1a845f3819117f1) (w 0x1d3619f8bf71806 0x2fce5e3845717e5 0x11f4337846717f5 0x2c3c29687c10e96)) (q (w 0x1d243a68bf30c76 0x1b2c5fb8309178e 0x6e41b7833f0d9a 0x1a845f38bbf158e) (w 0xc1578be28373 0x9c419a47498016 0x2f8e22185428e9b 0x2fbe5f781e1036d))) (q (q (w 0x2c245fcc3a90905 0x300c180821b17de 0x9c41024bef977e 0x2fee17b83350596) (w 0x47c5fd82170669 0xdc07e8101030a 0x14bc5f1879b17de 0x2f1c23e866b08c6)) (q (w 0x300c2e18a0b0e96 0x1d341034217977e 0x2e541808021006e 0x85c33782ad08fe) (w 0x1dfc2e18c030e92 0x1f14397872d0f26 0x85e5958bbf08ae 0x1d264b586dd1201))))) (q (q (q (q (w 0x1d3601b8021040d 0x80402181bd17f1 0x300c4e481df040a 0x282e0f2820492d7) (w 0x1ebc386879312d5 0x19624b5cbc71806 0x25aa5cac62f1676 0x14bc5058be3006e)) (q (w 0x2f1c23e846308ce 0x1f0413485c3177e 0x81412a865a92d7 0x282e1348043088e) (w 0x110c32e84130905 0x9a45ca896b0f36 0x1d2460285c3042e 0x2f1c6018ae7056a))) (q (q (w 0x19bc19c8930842f 0x24c6601847d0e93 0x25ae21784330a8d 0x40401b893115fd) (w 0x85e10b819112d6 0x24c615687e10751 0x1ebc38689c90f26 0x2fbe0088786972b)) (q (w 0x3ec5fcc15f0a89 0x85e10b8bfb82fa 0x95c10085690cb1 0x402604c26904a6) (w 0x6444b54c0f806e 0x1784227865c9823 0x1cb4609c6c10f62 0x9e457889dd0676)))) (q (q (q (w 0x14c260ac5c3177e 0x1d2456f4c178fb6 0x1d345df872d1826 0x47a3a4c2790b86) (w 0x9443d782f70ea2 0x1b042f086590c5e 0x119c24187490676 0x11f4337866708ca)) (q (w 0x300c5738c150306 0x120a128c5c304f2 0x178432e833b881a 0x9e457382510d82) (w 0x5ec4ee42518b86 0x10d432d433d867a 0xcf41288749885e 0x2632128c5c304f2))) (q (q (w 0x264a19ec6db0db2 0xcf619e89a90de2 0x264a489ca1b1225 0x244a50dc6dd0dea) (w 0x85c19e8a1b04a2 0x244c0c68100842f 0x85c01e8ac11436 0x6e649a83e30372)) (q (w 0x2b8210bc2f10589 0x1a3410b82518dba 0x9407f433d814a 0x15742c84913804e) (w 0x30561538be49827 0x1a8460a8be712bd 0x306e22685489833 0x306660c8c1d831e))))))) (q (q (q (q (q (q (w 0x307e379893312bd 0x1b2a610c0430405 0x307c10b4c23849e 0x2f9c05d80a50d1a) (w 0x175417b4c1f8d42 0x1f54365811b0a76 0xc041a781e90292 0xa743798be510ea)) (q (w 0x8140d882c3042e 0x1522612c6a1040e 0x28fc4c14c27811a 0xd3c16680e103ba) (w 0x1bcc4a6899f054e 0x30942e385b1042e 0xf40c780ff184e 0x306460f806500ce))) (q (q (w 0x2dc052868d067a 0x85a19ec0bb0156 0x257a50dc68d1436 0x1a3410b86f5124e) (w 0x30663508be7014a 0x2b5432c89bf1315 0x1bd436085e1069e 0x85c14e86770cf6)) (q (w 0x9ec10281dd0586 0x1a342e18c19007a 0x105410b4c19814a 0x2ec19e8a1b1832) (w 0x1a3449a81b9014a 0x18bc58241b987c6 0xcf618087150e5e 0xf8e10080190409)))) (q (q (q (w 0x19745b1844d0e5d 0x24d60c48548882b 0x3ea0dcc1b914cd 0x2d8e0be8a1b82ba) (w 0x81260cc1bd0ad9 0x78415482d101ea 0xd5c1aa872e983f 0x6e60dc8a1c984b)) (q (w 0x402614c6111475 0x17320c0c03d0302 0x14643664c299852 0x4c0dc88169857) (w 0x119c055847e8373 0x178c2b487af1392 0x36c07d4c2d8be2 0x17c43cd40db8156))) (q (q (w 0x2f5e5e58bd7185f 0x1962618c34d059d 0x6c4102462f8c5e 0x246c1674c33840e) (w 0x18ac2c64c35859a 0x2a963458aa4986f 0x28320dcc1b91451 0x30e64ae892b1042)) (q (w 0x30ee5df8c031419 0x1af260cc5591831 0x30fe34d8c3d8bde 0xea2620c69b0d79) (w 0x310e0808483006e 0x2ac05d8c1f1391 0x1ebc38687931886 0x3116495895d1226))))) (q (q (q (q (w 0xea43c98c1f16a9 0x2f1c23d80ab0176 0x2c1c32a8c4508ca 0x17d449589130a92) (w 0x2bc46214c1f8bca 0x31161a782cc9887 0x2ec4e482ad03c2 0x1c343c98c430156)) (q (w 0x24ac4ae89130f5e 0x9ec327808e9887 0x18fc4af86cb01ea 0x2ec0a78057069e) (w 0x310c232847d014a 0x307c4c486e9133a 0x24ac62085f50bca 0x1a6c61f895d10e2))) (q (q (w 0x1d341d4408f862e 0x3e461989c88e9b 0x1d3424180ab0176 0x63c61c82691416) (w 0x1e4c3d7882102fa 0x1d36495895d0e1a 0x6c40ed80bb1815 0xf413d8205040e)) (q (w 0x26745ed8beb17d2 0x1f043a689890dd2 0xad43d7879b0eca 0x76e410892b12ba) (w 0x7840f485350ce1 0x2ec07982a705a2 0x76c232847d0156 0x208462085f50bca)))) (q (q (q (w 0x1a6c0478c3f1256 0xb0a047c317062a 0xe1c23d41db853a 0x3d410145358716) (w 0x272e4e58c408e9b 0x282e21784330a85 0x23a60fc5f50d79 0x1b2a047c8fd1396)) (q (w 0x37c07f49cb8c5a 0x23c40b4c3982fa 0x1b2a047c1b90616 0x5f429746398c72) (w 0x1f0422885490a86 0x2b0457b879b0f66 0x11ea621cbc7161e 0xc2c47e4c4788ca))) (q (q (w 0x1f0460689929893 0x256c4c6879b0dce 0x1f046054c0d9806 0x25944d4879b158e) (w 0x300c60686fd0dd2 0x26a61a786ca92cb 0x2b1e51d86e715c2 0x2b1a605c6fd1241)) (q (w 0x3036620869b0b96 0x47c1a8821905ed 0xe945f089c9141a 0x1d443e986031886) (w 0x282c56087af07ee 0x1194233841312ca 0x2efc23e84830cde 0x2e3423d42198a6a)))))) (q (q (q (q (q (w 0x2f7c38a8b0508ca 0x259629a8829054e 0x119423d82a71719 0x14d44198715160a) (w 0x2fc417a8b5a9067 0x8125c6c69b0a3a 0xa403280690506 0x1ebc3be89c9004a)) (q (w 0x1b9c5ef8833171a 0xdbc34d85fb12ca 0x1f4a419c535062a 0x180e301896587ee) (w 0x257a621c77b0505 0x180c2078549031e 0x28ec3738ae1171a 0x2ac29a8a0b1066))) (q (q (w 0xc5c60682190176 0x20ce34d8c41062a 0x854625c34f05ed 0xa440ed82410236) (w 0x21bc45989930292 0x20cc51d86fd0dce 0xc5c6068219014a 0x31042f0869b062a)) (q (w 0xa9c56a42199892 0x23c10c88169067 0xc44463408f8372 0x312a047c1b9011e) (w 0x73c57d4219854e 0x23c5334993874a 0x37c07d408f943a 0x2832620cbeb181b)))) (q (q (q (w 0x31263cd8c2517b2 0x5aa625c2cb0409 0xedc2584c4d8522 0x30ee3d38c3a989f) (w 0x314658285590e29 0x18ba629c0bb0e29 0x19ac2c8462f84d2 0xa9c06f8c3098ab)) (q (w 0x2b8e1538ae29863 0x59262bc5570ad5 0x14c432d4c59849e 0x954127820098b7) (w 0xabe157837a98bb 0x3f2156c2ad0fc1 0x54c5fc47e1806e 0x317e18888cc97f3))) (q (q (w 0x11fa630c5571739 0x277c4514c6388ce 0xc2c18a8909121a 0x319637289209147) (w 0x170c2de88a30371 0x1a6c56348a3811e 0x120c079863e958f 0x180c21f84130a92)) (q (w 0x2b1c31485cb0cc6 0x26741f685e1171a 0x8bc373895d1256 0x5a24cec9df0522) (w 0x5a637e899d13be 0x2c741668a631161 0x22a445f82a7069e 0x28ec3738169062a))))) (q (q (q (q (w 0x5a62de85c70b86 0x20ea45fc51916b5 0x213c42989df062a 0x170c2de88a302d2) (w 0x23e40b81b9011e 0x28720b4c31111a5 0xd2c38d408f811e 0xd3c56a41b9869a)) (q (w 0xd3c5c848a3854e 0x11342218a0e933b 0x1522507c65d0cb2 0x1a145ab4a63831e) (w 0x2d5e052847c958f 0x2e362b5866b08f5 0x166a633c39b0b7e 0x2e720f9c68303e6))) (q (q (w 0x14843644c698bfa 0x31b60f4820498d7 0x30f41cd86650ad5 0x14cc4f84c6f8bde) (w 0x31ce0678b3e98e3 0x2b5263ac1e90b21 0x31d62d98c750cda 0x31de1d387950e45)) (q (w 0x31e615482ab0601 0x31ee0e4827115a1 0x1b2a2f5c5eb18c1 0x2cc0804c618cd2) (w 0x10844094c7d806e 0x1cdc1dd47d98fb2 0x1cde2c7858d03ce 0x2c1263fc1cd0add)))) (q (q (q (w 0x320e1dd8c818f3e 0x152e0e6854b18fd 0xb3a63fc64f07a5 0x23da642c29f068a) (w 0x6415d4c878d42 0x322e0ea82ba9913 0x2882646c79d0775 0x15e44cb4c8f85be)) (q (w 0x324e1858a1c9923 0x1c5c0ae874501d1 0x124a64ac2d1059a 0x280c2ba4c97899a) (w 0x124421083b29407 0x31d61dc8c749933 0x19fa64dc18501f5 0x26dc2574c9d88e2))) (q (q (w 0x32860c88af0993f 0x152a5afc44716bd 0x7a41bc454b817a 0x328e3338c6a86f3) (w 0x196a652c5f30cb1 0x2ec22e2c4470b8a 0x19bc2504bb1839a 0x27e2653c0e1163a)) (q (w 0x1a7c36449f9889a 0x32ae27b84909953 0x12a2656c25f0411 0xe641e94caf81b2) (w 0x32ce34f8a0c9963 0x2d34367869d1585 0x11c42474cb58c62 0x2f562f18bd4996f)))))))) (q (q (q (q (q (q (q (w 0xd1e1a3826b06ed 0xb3265cc57511e1 0x118c24f4cbb955e 0x32ce34e8cb2997b) (w 0x150a65fcac904b9 0x18d4316869f13f2 0xddc367816702fe 0x27e434e86ca9983)) (q (w 0x19942c64cc38ca6 0x5bc0764cc5969a 0x33262a0865a998f 0x331e2568cc7094d) (w 0x15aa665c4470a8d 0xb02666c3e5072a 0x6ec25742c1819e 0x7a43d282d10396))) (q (q (w 0x1af2667c043053e 0x16843124cd18cca 0x16843188b148c4b 0x335625b869099a7) (w 0x151266bc46108f9 0x16ac5544cd9830a 0x18b45064cdb888e 0xe5424a4cdd8c6a)) (q (w 0x16e40e6820099bf 0x152e1cd854a99c3 0x15aa671c39b11c9 0x5cc1c14ce599a2) (w 0x33424b4ce7866e 0x33ae63c82d099d3 0x33b60688b33140d 0x3f2625cc4b01fd)))) (q (q (q (w 0x2ec1804cef8156 0x33ce07e8cf18156 0x76a67ac6830b35 0x2940804cf7814a) (w 0x33ee0688a0699f3 0x33f607083b916d1 0x33fe2f481bd1399 0x11c425b8685198d)) (q (w 0x340e63c872e9a03 0xee4251866f05a1 0xb6c15e4d0581c2 0x3641db84ac9a0f) (w 0x3f2684c2d10b22 0x79422a4d0b83f6 0x34360c780fe88ab 0x127a66ac68519a9))) (q (q (w 0x20c2a34c5598aa 0x21c32e4d0f810e 0x48c09a4d11810a 0x2e9e5d381489a27) (w 0x2b9203ec19b00f9 0xb5c1054d15851a 0x1a2c2cd4d17852e 0x1f60d1807c9a33)) (q (w 0x1c5268dc1cd0ae1 0x58438d4d1d8386 0x9342a48545011a 0x2d543c983a69a3f) (w 0x348e09985489a43 0x150a628c55718a1 0x1a743384d25888e 0x1512398cb050e62))))) (q (q (q (q (w 0x19b42b64d278a3a 0x30b4232847e9a53 0x19ac2b54d2b8ad2 0x2a415d4d2d88fe) (w 0x1af2697c1cd054a 0x342c1684d319656 0x10241598b609a17 0x129c25e80ec8567)) (q (w 0x1ee429986890962 0x3b620483930722 0x13ca699c6ad0025 0x34d623086671856) (w 0x1b2269bc3450d99 0xee4290858d0cca 0x1a0c501825c9a73 0x34ee15882fe9407))) (q (q (w 0x34f6194831b1221 0x2461058091041d 0x175a2a5c5bf0a95 0xb5269fc9f90ca6) (w 0x28ea6a0c2a7069e 0x15b26a1c8fd0df2 0x1b326a2c5550b42 0x351e612872f0a4a)) (q (w 0x123a091c4e50245 0x1bac4bb44e5871e 0x1ab469d4d4992f6 0x352e37089209a77) (w 0x4a6a6ca211925 0x96c36a4d4f8dae 0x354e34a8b4c9aa3 0x21826aac57511a5)))) (q (q (q (w 0x32642494d57862e 0x356634a86c89933 0x127a02ac055041d 0x356e29081670cce) (w 0xe7e1cc839f1399 0x2c6a6aec0d11691 0x151a58dc5a50aaa 0x64c2a44d5f8892)) (q (w 0x24402a4d618892 0x2462d28ad880ab 0xaf456cc2b11439 0x16ac3188d389ac7) (w 0x7442f98d448b57 0x351633e84a69a73 0xf0a6b2c6a11439 0x70c69543c38066))) (q (q (w 0x2e1e3358b869a57 0x9962f982650cb1 0x320e290851d1905 0x233a32ac6551a7d) (w 0x2b8269fc8c90b56 0x7a468246818d02 0x359e4e880fa9a0b 0x124a64dc0e11935)) (q (w 0x8a41814d69875a 0xf401b8d029ad7 0x1ebc1dd8c369a07 0x119423389c90f46) (w 0xf1601983c4986f 0x299a1e3c033078d 0x34440b4d6d8196 0x1ee038807a9adf)))))) (q (q (q (q (q (w 0x229a6b8cbc31499 0x1a7c5f848a78056 0x16962d28b0297e3 0x3452553c2ab154d) (w 0xe1c6904b038c36 0x320e2198c829a2b 0x2b0a521ca511485 0x1e444044a518866)) (q (w 0x10a621984289013 0x1152561c0c51911 0x10bc4fc44558052 0x322621a8cdc93f3) (w 0xe7a5b3c43316cd 0x94681439f870e 0x30262dc8c0899bb 0xcf2681c96b1a3d))) (q (q (w 0x1d24507433d886a 0x283e2198bf28e93 0x312232ac42f0ca9 0x300c5f64bf397ce) (w 0x2e561c38b9497db 0x1f8a624c5211981 0xcc2cc47e38866 0x1acc50e4cc18062)) (q (w 0x2a9e0558aa69a3f 0x31ba641c3891905 0xf46864c6f8b6e 0x330e2178cc29a43) (w 0x1fba3f1cbe50fc5 0x2abc56a47ef824e 0x35d60528b3e9ae7 0x1c5211dc23b032d)))) (q (q (q (w 0x3fa6bbc1cb0376 0xac44f64d798086 0x14462ed85109af7 0x35f635b812705fd) (w 0xb0a6bfc06d0fb5 0x95c3644d8195b2 0xe6c6964d838d9a 0x9226c3c5bb1b0b)) (q (w 0x2341434d89827a 0x16602c8236850f 0x150a11bc35b05f5 0x1a7c28e86c90c9e) (w 0x150c0c78a5086b7 0x362e32786350a92 0x363613d826914a1 0x264a6c7c0ab152d))) (q (q (w 0x34ac15d4d918176 0xaea695c0bd1916 0x1aac3604d939a52 0xac415f4d958c3e) (w 0x22642d5889c9b2f 0x2cd60208b34913b 0xf0a517ca2f0585 0x15c26ccc4c309aa)) (q (w 0x2d3446a4d9b8bde 0x227444b4d9d91ae 0x227644988891122 0x226c6cfc52116b5) (w 0x20f26d0c8931122 0x2c726d1c19114fe 0x368c1bb4da5853e 0x224c13c898c9b47))))) (q (q (q (q (w 0x235c13c887e9b4f 0x36ae04c84549b53 0x36b629a80b10601 0x8126d7c0430409) (w 0x32c1624db181ee 0x25cc05e884e9b67 0x21fc2de88d89b6b 0xd146d24db791a6)) (q (w 0x31161538c449b73 0xb426ddc6830b29 0x2a126dec2ab01ba 0xd141664dbf829e) (w 0x2641684dc1853e 0x37160e682029b87 0x27c26e3c6370f35 0x126c2c849f18972))) (q (q (w 0x37260f482d28937 0x1c6a6e5c1930e3d 0x2c2a6e6c0470e4a 0x3345424b0b8562) (w 0x37461d8857c9b9f 0x2a126e9c559036d 0xac45894dd59b66 0x376629089fe9baf)) (q (w 0x332a6edcd771609 0x1ab43604ddd8322 0x37863338bce9bbf 0x19ec6f1c10b0579) (w 0x379e099847c9bcb 0xe0a6f4c1cd1b25 0x4cc2a24deb833e 0x37be0f486249bdb)))) (q (q (q (w 0xaf26f8c2d913b1 0x11541684df385b2 0x37de26184a89beb 0x75a6fcc3b9093d) (w 0x1ffa3b1c0110ec6 0x27243d14dfb833e 0x2f265e484a89bfb 0x24d26ffc7890661)) (q (w 0x6c38e4935889a 0x1a0c17489fc9c03 0x380e2848a8493fb 0x15d2702c61f1499) (w 0x152c4bb46bf8d7e 0x382618d886c9c0f 0x2ffa705c31b10ed 0xbac5a34e0d8d5a))) (q (q (w 0x38461c78cb69c1f 0x2532709c5b90ad9 0x1fba703c9971c0e 0x90270ac4f508ea) (w 0x197c2ba4e178c1a 0x26be25a89ae9c33 0x24e04980950421 0x2b8204ac0bd15fd)) (q (w 0xc3c50e42118dae 0x10245b04e1b90c2 0x1eb41c881f29c3b 0x21e418e88609c3f) (w 0xc740094e219a7a 0x389632287ac9c47 0x2b82713c1f30f59 0x13bc0954e298d66))))))) (q (q (q (q (q (q (w 0x23f20a3c147029e 0xc645264e2b863a 0x295e3d48a569c5b 0x2e6a144c7a90511) (w 0x1ea454c4b9b8f52 0x1f7e3d487de9533 0x2c62142c7a90509 0x1ea403e4b198f52)) (q (w 0x1ea63d48a4e80fb 0x21f24d7c471135d 0x15ca43ec8951756 0x57407f48959852) (w 0xbc01984ac949f 0x30a606c80fe9757 0x1b9636d86e5134d 0xe3a717c60d0af5))) (q (q (w 0x150a718c3af0812 0x38c42bc4e3388a2 0x171c2de89489c6b 0x38e670180129c6f) (w 0x25ea5e1cbc30d81 0x188c1154e3b863a 0xc6c182885e9c7b 0x167a70dce1b1c7f)) (q (w 0x29fc42046458c8a 0x7741db887a94ff 0x390619f8a1c90f7 0x33a2721c2790b89) (w 0x1aac21d4ce98a12 0x10840a74e458962 0x1b52723c3b100be 0x2a12358c6b10a6e)))) (q (q (q (w 0x2ac40224e498636 0x344547404587ae 0x1fbe23987ee9c97 0x226a726c6ad16c1) (w 0x183c12e4e4f863a 0x1bac69288d69ca3 0x1512729c8c911b6 0x5943644e5586e6)) (q (w 0xc6c4354e579b06 0x396e191897a9cb3 0x29d272eca5d118d 0x2d5439c4e5f8762) (w 0x2d5671188c68e73 0x1512730ce4714ed 0xe7423d4e6382fe 0x399e53a87069ccb))) (q (q (w 0x39a61cd814315ed 0x39b62e68e6b839a 0x21fa4b1ca8312c5 0xc8444f4a839c9e) (w 0x205a53eca7d11b6 0x18643834e4f819a 0xeca738c6c11cdf 0x2c447188e73884a)) (q (w 0x3340a786a90d56 0x2e8446746a98a12 0x22c45d088a09623 0x261c5d088f69ceb) (w 0x397e2108e5e9cef 0x99c1bb4e679cce 0x1c521a4c71b0692 0x39a405780c1037a))))) (q (q (q (q (w 0x399c5ff4e7995ee 0xd2473c88d31ccf 0x1514583852511ae 0x1fe434684771ac2) (w 0x62c46e88cb118a 0x380a46ec8c90b8e 0x216273dca1d0612 0x10346404e7d8612)) (q (w 0x150c34e869f077a 0x14840b38d5b0e16 0xac5b488189903 0x356c4914b69804e) (w 0x10c45964e7f8712 0x3a062908cbc965b 0x1b34133869d1479 0x3a0e1bb89dd0d9e))) (q (q (w 0x3a160bb81870e35 0x357a743c1210145 0xc2c4f14d5f8312 0xc2450e4e8996b6) (w 0x3a3619180129d17 0x216a747c4fb0291 0x2172748c3190636 0x3a46748889f063e)) (q (w 0x21ac4338e6b10e1 0x38fc42e4e9390ba 0xc2470d88c09c7f 0x231a71fce3f1d2b) (w 0x9e46244e979c5a 0x3a6e18c88c69d33 0x2332704ce09119d 0xac2524e599cb2)))) (q (q (q (w 0x20c11d4e9d804e 0x1b0430887069d3f 0x248c290849e9d43 0x81a751c3890716) (w 0x14843dc4ea59a1e 0x3aa672a8b5a9d4f 0x2542755c31d130d 0x118c6fc4ead863a)) (q (w 0x21b2757c5211bf3 0x233a758c9870646 0xe4c3dd4eab9d56 0x2c4658888c08f77) (w 0x21b2759c6110cc5 0x34fc46b4eb593fe 0x3aa62908ea89a7f 0x23b275bc3a908f5))) (q (q (w 0x204c738433f867e 0x39d654885091cea 0x3ae628488130d81 0x39dc754833f1d11) (w 0x15542d38c68867f 0x9be1378ea498d3 0x3a4c733ce670e0d 0x3a5273bc8670b8e)) (q (w 0x2bcc3854e89825a 0x14844c04e9388c6 0x3a960ae84a09d2b 0x39be0668e6f1d71) (w 0x22c445485ab1171 0x30ae3508c2a9d73 0x21cc43a85ab10cd 0x3ae675c88b69d77)))))) (q (q (q (q (q (w 0x296a69fcd3f11a9 0x33459b4a5b80a2 0x3af60168114966f 0x128275fc0511449) (w 0x19945e74de19bc2 0x1c8c0234ec18b1e 0x3b1614e8ad49d87 0xac42588c2b1101)) (q (w 0xb0a615c2c30cfa 0x30ae1a28c2b1d8a 0x3b1622b827707c5 0x3a43a0874518f2) (w 0x10d431d83890a4a 0x16441558aaf004e 0x2b546e489bd1376 0xf146154ec783d2))) (q (q (w 0xe6c52f4c2b8792 0x30ac33b82c29d93 0x311459f88de9857 0x30ac765c88303d2) (w 0x42408583c909ae 0x2ddc7634c2b85da 0x3b36444894f068a 0x3b3e2d883451d8d)) (q (w 0x3b3426089851122 0x1304482498581e2 0x30ae615898511fe 0x23cc28c86a11a6d) (w 0x19dc33e82b10962 0x260426083c50586 0x4240858c2b1216 0x14846b94c2b85da)))) (q (q (q (w 0x3b462c586ce9d9b 0x34dc33482cd1d02 0x3b4e290888f068a 0x3b56176810b0585) (w 0x30ac76983451d99 0x19c4362858e9daf 0x42c76b8eca8d8b 0x7940b24ecb85da)) (q (w 0x25d41a28c809daf 0x3b2c49789611216 0x30ac24c84d70792 0x5fc0c98daa9857) (w 0x2abc2a282cd059e 0xe6c4544dab9416 0x199469b4ecb916a 0x39a44544ed98ade))) (q (q (w 0x11f276dce37116a 0x31e423382cf0132 0x32c276ec5350602 0x7fc1bb4cb1914e) (w 0x3b6c1e983d70a82 0x3b2e71b88a91d96 0x15041bb81ff1cd1 0x3b6e1cd83d307ae)) (q (w 0x1c9402380171325 0x5fc0c981e50e36 0x16f41bb8201040e 0x3b861d2856e9dbf) (w 0x1a7456984351479 0x28f669b8aaf0d9e 0x2872771cc790599 0xc1c4544ee5860e))))) (q (q (q (q (w 0x146469b4ee791ca 0x2b641c886a10962 0x424774c67d0cee 0x1a840ee89d48213) (w 0xa7408488ed059a 0xbb476a82b10cee 0x3202084c3451856 0x126473f8e810862)) (q (w 0x127c43d86ce8863 0x10c440b487b859a 0x11f24eac3c90afe 0x39422a4c819b56) (w 0x30aa6d5c2cd059e 0x42424c84d713aa 0x1cf40634109868a 0x11ec582801d08ce))) (q (q (w 0x42608488fc93ab 0x39aa615cba31295 0x7cc4854ed58b7e 0x240c48288ff1d5e) (w 0x42634781089217 0x1d043a28ec50601 0xaac0af863b01d2 0x35cc6e489bd0552)) (q (w 0x26f61a281e915aa 0x399a4fdc2b113f5 0xb32757c2c30cf6 0x26ec5dd4ec583b6) (w 0x7a42d88d731b92 0x8ee045823a9777 0x1c2a747c1271d1d 0xd147624eeb8742)))) (q (q (q (w 0x42608489209ddb 0x3a2777c1f31315 0x1c6c76e87430006 0x3b766b08bf90e5e) (w 0x1f1c3df81e503c2 0x20944b088d51296 0x135c24c80f11d8e 0x26842d9894e9de3)) (q (w 0x2686778894f96ee 0x253c4d08ec712e9 0x253e07884d70932 0x10c24c2c9851301) (w 0x103423d49a19d9a 0x2684766897496ef 0x253c1e484c1130a 0x399c3568a1c929f))) (q (q (w 0x231c4bac3051d2e 0x1c5c39f80c6930b 0x11ec0de81cf08ce 0x1cfe1cd8e6915ee) (w 0x3b1e4628e9791a6 0x3c44c28e6d0ff2 0x2fe422a4ef1825a 0x3b7c05880c504ee)) (q (w 0x25d44a481cd164e 0x24544a087c70f7e 0x3c477888c91016 0x1a5460f8c889017) (w 0x202e4058b549de3 0x171c46489751d59 0x205c49c880b1c6e 0x15fc21887b89017)))))))))) (q (q (q (q (w 0x37f41de4ead8792 0x3bce2608eac9bfb 0x79477ac1931479 0x1efc4da8ef78a8a) (w 0x25bc77cc5211d32 0x233440a891f12a6 0x15fc40584c11de6 0x4246d988fd129e)) (q (w 0x202e51488fd068a 0x267a4a7c6eb1405 0x24bc4b086eb1d32 0x30ac1a28c75104a) (w 0x1732412c345129e 0x3a644a6494f9daa 0x253c48a89410dd6 0xd1414f882515a6))) (q (q (w 0x253e3568a5c904b 0x1ee429088251ca5 0x3a644bb48258d72 0x247c4a9896f0dd6) (w 0x36cc1a28825102a 0x20966cc84d50986 0xc745d181f31345 0x367c46d4961868a)) (q (w 0x2586755834512c2 0x2582615cd971925 0x366426188251b66 0x135426181091216) (w 0x2484514880b1b32 0x125420483928213 0x1c1c30383b31596 0x1b040a78ea10856)))) (q (q (w 0x1334267810d0d52 0x39c2354c509019a 0x23b4458880b8d5a 0x209646783050632) (w 0x19e43558e310929 0x2b72485cea10c16 0x22d42f08d371c6e 0x39c4360887d1176)) (q (w 0x253e290894f0632 0x19947388b9f0d81 0x36dc4698d370d26 0x2094290890b129e) (w 0x12e426680cd0a12 0xb145148109099e 0x209608480cd0d52 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14942159955973048942596),(9,2064508),(34,653663775507530689626870317060),(35,9740205143287027277828),(36,9740205152083120300036),(38,8154023897059201384501),(39,8892235968219786322073),(41,7969898772232433631384),(42,900821091886612632),(44,10323059698186064803007398237336947566836132839428),(54,14942214005766452543494),(61,1126002723126517919),(62,869290396399935622),(71,544757697216952384430357291049),(72,463926291855884326),(73,941353488532947089),(74,3579051192005664382998),(75,65288783381669163500552242),(109,382823562593116179),(116,10256777031044749778962),(118,77077655090088882574966870),(119,14362566807),(131,106115691405438),(132,5152286702057172136410140181209215),(145,10404391531424638001170),(159,46732801245209),(161,3837377677627759034389),(162,16040943845),(163,6862909458232288379020),(178,277332120402588647808542720046),(179,572024229395619902),(180,1026919679476400187),(181,3570132465858263811203232050970677),(182,122610177753243),(184,9408947495606859382950),(192,184663529318678545),(220,14610172621787475607558),(237,12147916851),(241,3837386691973973614627),(248,10847144907794660253730),(249,136904701427880),(250,15436464295),(264,16980582526),(265,1085478024068276377),(267,9150449851205470584980),(268,572024226845114394),(275,837753101963665432),(283,869297544165146778),(285,1947311891812675323878802223988742),(291,1062962223612510365),(296,16980123774),(300,9999654948),(301,16040427691),(302,9372054006909886062790),(306,4169459613798752444461),(311,31435650401693764931584017),(322,58337570675921678262050950),(323,468418894219214865),(324,1085473624947933318),(327,14647012061241271173124),(332,130857387614409),(342,549494685379813411),(343,549493036313698323),(345,75566940577960761782386868),(352,7969952814327645249689),(371,9187491964736656031880),(380,9408965512754617630815),(381,104466155389082),(384,14499438098204019703812),(413,46734680629268),(414,153826074712310752356334116195437035700228),(415,628949710548714118892003008577),(419,572019279445483552),(420,8032148663392491718352965956927494),(425,69822948040727),(429,572019282398683227),(438,12950091770787864870978),(444,463918593730748441),(445,549493036313624595),(450,67),(455,1613958),(456,199),(457,1728646),(463,2150185509078721673959301611405318),(465,53331481894944),(467,11953868503918762827780),(468,11953940561512800755716),(472,116561924391109),(473,125358017413317),(474,8412688191692790612104),(477,179226167279687),(478,179227241021511),(479,179227241136199),(481,14362935495),(482,15436677319),(483,15436792007),(495,36573990994972750305894436),(496,8781690625512124498057),(497,468400752277372933),(502,8523849836),(507,14942340130748496445506),(508,8523395679932774949014),(509,1679494),(512,1582186419313723367543556622385158),(513,1794182),(514,1925254),(516,128657491853447),(522,1416251145683230387555718943855657895103545350),(524,990912329042010260),(525,10470006837),(532,2576128491667288936085706539925510),(534,8892402629996791275696),(536,38387158345452511361040446),(539,1080978823225868432),(540,136903694803128),(541,1144037465621479582),(542,1080995317913796782),(551,12396644407632368042000),(552,12396716465226405969936),(553,1744450644276205706123557501714436),(554,193138594917351635189179219972),(555,14794640053176776130566),(556,1080987069898653896),(557,69827377897573),(558,12913288357932669026334),(559,1080987069898653840),(567,14647120165776485146642),(572,837765198806908986),(589,31435871780660140518457367),(596,999917878962077846),(599,193138595101796555179694358532),(626,990910679573217414),(629,10293634499191645536262),(630,995415926924337330),(648,1067482317055287474),(650,69823436044569111323549849),(651,4169450606599229481008),(662,12913153249393756520478),(663,12913288357382577635358),(664,13503584176538450182190),(666,696387),(668,1008928926708973726),(669,13503521126143666995246),(670,1144036915530088606),(677,3726625148993387438105),(680,51682885648409),(687,14905446649199623692322),(699,132506520682669),(718,51682885672985),(722,486445391383535689),(725,4685981958111478079561),(738,4169459609948582707241),(742,1867876),(744,495453140528439334),(757,481942341511651369),(769,2271899778577775274351287710793772),(773,139103993372892),(786,572019281996062758),(791,4169450608248966471721),(796,572024230066503727),(798,13503584177088541573166),(799,8523309078),(800,544994935452770340),(802,9408947492308324499622),(803,1139539910891774092),(804,1144046262788374702),(805,8191322758108935512214),(810,1360499281025226840769628169463433708523732998),(832,16712130686),(850,120897231099483473150951482),(852,5152358504695255434821210675060889),(856,9408947493956786774206),(861,10403119255),(863,16980418781),(866,314468205850267247214774861862),(882,140202833051760),(901,5839167556),(902,14352044320389790793794),(903,139653010940059),(904,118779396932024072482635780),(905,95668115996806),(906,14647012050793696116740),(907,14794586003383372529668),(908,14794766178158820032578),(909,14610172612439680614406),(910,193140408490553001469529890820),(911,15089787958356128956422),(914,3252489),(915,3350793),(917,3219725),(918,14351918195407746891782),(919,14462598659850004201478),(920,4460688068078809726915169061851819083729092626),(921,15052948535398095282194),(922,119688305279868843976245306),(923,149741523498488979248837703033949887004678),(924,10219793473103403728900),(925,3219733),(926,3252501),(927,17282012679045747176389351623465566214),(929,3252503),(931,3350807),(932,18777536198221792675459945463086825478),(933,3219739),(934,31433584114150981452881941),(936,3350811),(937,3187039),(941,3318049),(942,3350817),(944,3285285),(945,1338767792904755849467804898082820),(946,3350821),(948,3252519),(950,3186987),(951,3219755),(952,3285291),(954,3350827),(955,1582186420220897410657437207363590),(958,3350833),(960,3219773),(964,3350845),(968,7),(970,3219781),(971,46734747541529),(972,3318085),(973,14499618272979467206722),(975,3252551),(976,3285319),(978,463910896545333256),(979,79),(980,869292046204256390),(981,869299194036486193),(982,1884262),(983,15053020595190753755202),(988,1753174),(989,120960574455942),(990,990909028023566470),(991,4161183782),(995,4161183766),(997,990909029164671124),(998,64382089016960940734840968),(1000,129757740703764),(1004,1130522268021661844),(1007,58337570662409229239976070),(1008,184661330094096389),(1009,1416263395516071695166875080784786096824303620),(1010,135802438246554),(1011,67103352950441143751065734),(1015,8191345281055881388189),(1023,7121298991500185829529),(1026,163421989087109479419942584324),(1028,1697253593662491852804),(1029,628950013665657792779689353389),(1031,12949965645805820968966),(1033,1130524467246309524),(1035,1736788),(1042,345768926170837252072931368712677832269889),(1049,56629010063401),(1058,102266124640285),(1060,15369666760),(1074,136905774383190),(1085,69820151979125756297461810),(1086,1026915284315185189),(1091,102266125385793),(1094,4169450606598088564781),(1098,1139536612960370788),(1102,628946083992661255283329531944),(1105,69825901060137),(1107,3763523139640452431888),(1110,1071983719337214118),(1119,122604070346814),(1123,1474612),(1134,1557204809434297414947885198739333614760221632648800706589),(1137,468399103009906696),(1140,141570425950819764567814723265310247419908),(1148,4169450606598088400937),(1150,1572928),(1157,5152358511949253123921745695735956),(1161,2147688455),(1163,1638472),(1164,463926290177957929),(1165,193138594917351632440735694852),(1166,14966071328),(1168,1835104),(1170,74357461193865742265565246),(1172,88521223381088),(1174,4169401049959085973529),(1176,6571802793738510381642197017845764),(1178,62128916766737),(1180,2031736),(1182,10469515323),(1183,12483526721),(1194,954858789118541908),(1196,1135009371148746817),(1199,314460346467205027742626217988),(1201,102266662387777),(1202,13466600604851732316226),(1203,27204003916433218269806615),(1205,6510207008),(1206,1107994371125469286),(1210,345768926657644802794544372085757290487861),(1218,42208120929888281591130904795624669249),(1225,3837377677625946963973),(1230,69825498636347),(1232,38386973832974677607694377),(1236,69827176546363),(1238,16577396917),(1239,1031445275377049801),(1240,62128917159968),(1241,51682885484566),(1242,53332152950815),(1243,508963939410526255),(1244,47834259308569),(1245,6644285478),(1246,21103604058725962131971427563536056326),(1247,135255433724015),(1248,55531042127945),(1249,1121531561642467497),(1250,7969885235041178214486),(1251,2271823009066154195719340926566406),(1252,15089733908562725355524),(1253,572024230469525566),(1254,2150158270771006118228631549427716),(1255,144296506903552030783294527340900364894212),(1256,12148162581),(1257,16980517093),(1258,1182062011298844235699496008720732231217381397),(1259,1582191371073917402547305542893572),(1260,959367887847833753),(1261,828761849185149081),(1262,508942496181854240),(1263,16175112365),(1264,4169401045560502591513),(1265,9371954913421210411066),(1266,99517144965268),(1267,117110136447129),(1268,1062946280693801105),(1269,495453140527923222),(1270,117110136520861),(1271,594278926524678776545201168409),(1272,9076798001594171441305),(1273,1108007568621101206),(1274,1139548160517644445),(1275,69825498636320),(1276,2292174757820739162940200003551238),(1277,1139545959749345461),(1278,1121523315103834265),(1279,53332622712861),(1280,136903694934200),(1281,9372067517708566831302),(1282,9076770979996407218326),(1283,8302007727800892760212),(1284,972895731307413573),(1285,794703),(1286,2150158270771006118235229424582662),(1287,237713202667162534831030665222),(1288,69827176415291),(1289,122610177507483),(1290,869294245227577480),(1291,833265447134036008),(1292,8854874040282728701977),(1293,283744370790965268),(1294,1523770),(1295,8892344072204908544136),(1296,12550865077),(1297,106115422920857),(1298,8449581680389965529224),(1299,106115422920873),(1300,1376296),(1301,102816485286041),(1302,16980418733),(1303,1139540462862246036),(1304,7121222428107295891592),(1305,15369674953),(1306,869289847181066376),(1307,8855445997435404754969),(1308,7121258459103539544200),(1309,1966192),(1310,2576143349063638749849843394658320),(1311,127008023060646),(1312,9408839395470833500310),(1313,72543814291110806080848008),(1314,47834460618772),(1315,68010047216041584393093256),(1316,46731727372293),(1317,138550947717149),(1318,1409068),(1319,283744370790965256),(1320,2576128492272046993798200480104454),(1321,101166412267655),(1322,136905171460262),(1323,869299743993495686),(1324,4169419070954866581540),(1325,972888031773270150),(1326,12482781237),(1327,544992186539212836),(1328,3557064724),(1329,53331682861073),(1330,1139515171880190106),(1331,1245208),(1332,12349513749),(1333,698236570053012033175984234514),(1334,1876102),(1335,8523368657784919367830),(1336,1085468676877262984),(1337,1085498366040080493),(1338,139104396026052),(1339,139103590449325),(1340,12080873537),(1341,1135043453592805429),(1342,138550546104385),(1343,1135012669414613016),(1344,16845807764),(1345,1135006073418686504),(1346,1277980),(1347,136901345820841),(1348,64382716206258897103798408),(1349,16980582464),(1350,68010047053911997807755400),(1351,9335025397028340605076),(1352,9335025397028340605081),(1353,1139509673381888052),(1354,9335119959969353203776),(1355,5704417299),(1356,1148522920890466438),(1357,1135030262943187009),(1358,1135009369000779821),(1359,138004683088038),(1360,954862638751514776),(1361,9335065932719427125272),(1362,8523395679382683590806),(1363,46730989215763),(1364,4685981960860727042128),(1365,68009493651589786521206920),(1366,3837107435809445978117),(1367,69825297104947),(1368,468414498119122961),(1369,51682885672982),(1370,1582191371074175674986433171587076),(1371,499958389490360388),(1372,35738288791561),(1373,1071983719337238694),(1374,4169450606599229276177),(1375,4169450606599229415441),(1376,436871705521192977),(1377,382835108740145157),(1378,14462679751585358856222),(1379,136903627710648),(1380,16980467941),(1381,1139531116543770772),(1382,2555776748051376657561661292544006),(1383,121506639347867),(1384,463926290177925156),(1385,409607),(1386,56629009989673),(1387,382835108740366361),(1388,12148170810),(1389,56631627399209),(1390,554002134774620196),(1391,328785314464317460),(1392,2080894),(1393,3959808041),(1394,1062962223813861533),(1395,16980598910),(1396,382851052867067929),(1397,8117490725474308169876),(1398,990879889488969749),(1399,66498963696978244198965396),(1400,328785314934104084),(1401,3579091736498885173317),(1402,3578997135614385790996),(1403,55531042054164),(1404,54431530385428),(1405,3837377677627759034388),(1406,454910296507981853),(1407,436884899660742676),(1408,4169450604949156732964),(1409,1085480221749354653),(1410,14610298737421724516418),(1411,62128917127200),(1412,3579051196402905620505),(1413,102816485187737),(1414,106115020243113),(1415,5839167508),(1416,64684394348895839225126964),(1417,959367887847833757),(1418,495453140528439366),(1419,53331682893849),(1420,869292046472691846),(1421,463926292795432998),(1422,47832916967449),(1423,9076766473646993752159),(1424,46732801245204),(1425,1135039608859361380),(1426,4169432588350818648072),(1427,55528894308372),(1428,218259903807559),(1429,8255086612),(1430,30830265051100522454581254),(1431,9187383881097264046233),(1432,382835107532316680),(1433,14161453204),(1434,3837359656632314044433),(1435,9335025395928627650713),(1436,3557081110),(1437,139104999932013),(1438,4169419053361002782728),(1439,12550840468),(1440,106115020169364),(1441,614085967448973804700899147924),(1442,121506505031821),(1443,136904701575352),(1444,136901345747092),(1445,4612172464368526991381),(1446,572024230469492798),(1447,7416419876731041923225),(1448,713079154663467799570886598672),(1449,3252549),(1450,16912908353),(1451,9999917138),(1452,8117346601489669456017),(1453,69827377741886),(1454,53332421566534),(1455,508960089106292765),(1456,137455463710854),(1457,436883800551792660),(1458,9076798002144061571095),(1459,2576128492272047016320048250077190),(1460,14361993223),(1461,905324691513983129),(1462,8255086660),(1463,127008023060648),(1464,47834460495901),(1465,62870636635070971071570060),(1466,900812293511520361),(1467,46734747770957),(1468,123149664657433),(1469,135255904018567),(1470,9076798002144061317270),(1471,9076793500193768792262),(1472,572019281995767867),(1473,15369740493),(1474,572019281995743291),(1475,125900725854228),(1476,125907235741818),(1477,3837377677628765667349),(1478,486445941139349572),(1479,8389492819),(1480,572010484828979259),(1481,8301940138067320078360),(1482,1360489751789420792851608668341622488193613828),(1483,436884902143983641),(1484,1008892082800304153),(1485,76773910849008106535108666),(1486,3984965149814423920681),(1488,572010484829003835),(1489,56629010014249),(1490,12433402761948549922820),(1491,6346400623618463793296),(1492,2271892346101135253292025345753104),(1493,1108004270019068039),(1494,96768365756455),(1495,792726452277067826),(1496,486445391383273513),(1497,1139512971916771386),(1498,1108012515215065199),(1499,1108012515214614567),(1500,905332385880088645),(1501,4686017986907825750057),(1502,936859236700323909),(1503,1677885447),(1504,16980418604),(1505,1139548159443574896),(1506,4685981960310971211824),(1507,6107602964),(1508,67103352950434535405985812),(1509,508965588745101348),(1510,38387564173825979718180896),(1511,572024230469492830),(1512,869295894964731967),(1513,31435797993673398038110247),(1514,119687825596956837415600194),(1515,7971266780119782930207345771823140),(1516,572024230469156911),(1517,69826572148783),(1518,10883876259756947587076),(1519,302088805383567908729929359381),(1520,69825498406943),(1521,62128917299277),(1522,8187830322),(1523,8523825231),(1524,1947304459941199242945950717706246),(1525,69827175915551),(1526,1724197948860421944642633392504836),(1527,11695532999000167858180),(1528,572010485097603098),(1529,21103969166863673719611631572235714566),(1530,427877700808679444),(1531,292768063391211537),(1532,6509813783),(1533,53328394526740),(1534,15952663001186538795149480332208685060),(1535,1139548160047939757),(1536,98961750958101),(1537,5704802324),(1538,139096677548096),(1539,105784551419031454325391380),(1540,4169419062158102487081),(1541,16174817376),(1542,17594266624020),(1543,184665178586120197),(1544,53331616079897),(1545,468430990793293859),(1546,8187830331),(1547,14905536726140376105006),(1548,486445941138989091),(1549,62128916791313),(1550,62128916733969),(1551,68727664943181),(1552,3837251552646923583513),(1553,572024227046498351),(1554,14462819353826145992710),(1555,53329602543633),(1556,83015275585544),(1557,828761847171620929),(1558,1260140483612286810789112826616193675690033156),(1559,973055027054580654505458253890),(1560,3959676953),(1561,468400752277348360),(1562,193138595692164431928665178116),(1563,84566139638681152807645978325592464899312247187226628),(1564,53328394526728),(1565,2150158272886626212480041504374800),(1566,68727664943205),(1567,68727060865083),(1568,572024224965926932),(1569,122105640140007374858846224),(1570,8523309094),(1571,6107603012),(1572,21103786585557416757035583448711299078),(1573,31434395815928970195705864),(1574,40046908306449711013435598026268213301),(1575,9076798001593969721415),(1576,2048768509300306193827614299308036),(1577,982950083301382103002163331078),(1578,3837386689776091447334),(1579,486447590608248900),(1580,277332120402588647808542720049),(1581,7423673909982476873281310869028910),(1582,499956736397221924),(1583,954862085438341179),(1584,69826370846771),(1585,46733807747091),(1586,17114734688),(1587,486444290798067753),(1588,563006585048506409),(1589,572024230268117079),(1590,468430989316923400),(1591,563012082606973001),(1592,77078097811945552831226054),(1593,117110539198617),(1594,463918595274424361),(1595,9777152703221035737092),(1596,1769950940862922756),(1597,508963389520060457),(1598,184665178854596613),(1599,34156250072247176593457220),(1600,21103462059575513779260663918384979972),(1601,38387305919409498479984711),(1602,69823350874134),(1603,1135009369202589819),(1604,2576145827663652890332513010057222),(1605,454892702778163205),(1606,215510050996295),(1607,136901748498601),(1608,131954549588068),(1609,12483272769),(1610,1744450649112204177523799582883844),(1611,7859258841836089974932),(1612,8412688192243150422164),(1613,436896994557108244),(1614,1126035161202991282),(1615,153824911901540238392103666090521324027908),(1616,3578997148809330630676),(1617,572017632325853267),(1618,4169459613798752452653),(1619,51682885484569),(1620,69826371108955),(1621,9335038908376978964628),(1622,828755251309903921),(1623,999917878962077719),(1624,17282033001073361610727133560252383248),(1625,2576170576490284032236265043787782),(1626,172882219830605574496700169146098136514566),(1627,990910679707459780),(1628,129754855145530),(1629,69825297104934),(1630,51682885673030),(1631,76776124706047714859458758),(1632,15973802119),(1633,172882219708893786620565563086518396108806),(1634,38387564232378275183771710),(1635,9076770979996205891736),(1636,34156213156237184223019041),(1637,508960090515644448),(1638,4381515518200931488604199255318626),(1639,2089281329887581989890235014782992),(1640,8389492835),(1641,572019281996062790),(1642,136903627808952),(1643,14160666644),(1644,53332622417945),(1645,4685981960860659884105),(1646,193138595286318047908881178633),(1647,990909030103941189),(1648,4169419053361002782758),(1649,7379535354545553580090),(1650,563009334029361220),(1651,869295894963937313),(1652,9335025395927688126617),(1653,14499438100403311394820),(1654,1013428677709832349),(1655,382819713698390024),(1656,118780098020886115820675078),(1657,973046562987099060803037364230),(1658,136904701427878),(1659,12147122197),(1660,81915763957768),(1661,8302007727800892956829),(1662,463918596079820825),(1663,1393944954803470532306562123364968728857985028),(1664,1121514519011049624),(1665,14610258190179724689414),(1666,463918595274252313),(1667,136902151151794),(1668,4990007617582793113798049062600742),(1669,1844859075298320367636),(1670,436862909226819592),(1671,53332622319625),(1672,508966138500227081),(1673,5719862354967447539159380231602188),(1674,207996898847158477818741964804),(1675,1085473625216458918),(1676,127008023036070),(1677,3984965149812410720297),(1678,982954919004746136508650536964),(1679,17114816570),(1680,436871705521209361),(1681,53331682893845),(1682,62128917299273),(1683,69825498669088),(1684,486445941139071012),(1685,18777556473198315224145453590945931270),(1686,3984965149813551693844),(1687,454892702174224403),(1688,68726725189652),(1689,16845856892),(1690,75565981279679744934830142),(1691,69827176415297),(1692,508963389520125997),(1693,1139515171880214682),(1694,138551350435869),(1695,594280739987717655566857543732),(1696,69822948098070),(1697,16711024704),(1698,9076798002144061472947),(1699,970583378695953346030236467206),(1700,1121512863770214484),(1701,17114800224),(1702,101167217483841),(1703,17114800252),(1704,77078245480477031539245227),(1705,572025879736934462),(1706,129754452492340),(1707,864776898751234107),(1708,69827377872990),(1709,572010484829044798),(1710,1121513417351700637),(1711,436900845800628241),(1712,53331213426705),(1713,12349513786),(1714,12483289211),(1715,815249391236620310),(1716,8449581680390569533588),(1717,9224430485583491866778),(1718,99516339626008),(1719,99516339626068),(1720,139104126631980),(1721,572013783833624617),(1722,12550840341),(1723,119988322805682997972582406),(1724,328785314934104086),(1725,117110539198621),(1726,986392784549593245),(1727,13540261456164526620678),(1728,12147916858),(1729,69827176415279),(1730,3984965149813551734804),(1731,4464598510128509558804),(1732,8707655931443618734229),(1733,21103786620226387982191397370113236998),(1734,21103786607843360405955800021114101766),(1735,5704458259),(1736,3837377677625947004933),(1737,3984965149811403948052),(1738,1139536614571860141),(1739,102816686710932),(1740,136903761911961),(1741,4612194982366663966756),(1742,72544035489869416978956340),(1743,572025878663061566),(1744,76170591740929347642966056),(1745,76168968148188647481917488),(1746,47832916992025),(1747,8855446054062535483441),(1748,8855247895676850700337),(1749,1764762774113387491315339862605828),(1750,118780097962339320396300292),(1751,3837251556495415623705),(1752,31433842382079912317231127),(1753,101167217746073),(1754,8412670144302153113621),(1756,572004985794371609),(1757,136905171460294),(1758,2550341651),(1759,990879888884989980),(1760,69823350874150),(1761,27490341003283),(1762,3837377660033761067016),(1763,973059258368722765155406544962),(1764,56629009915926),(1765,1012664271464551554390421651462),(1766,1582206226354241226135316910358532),(1767,117108257234972),(1768,1062975420369567944),(1769,3726467505962992566307),(1770,101167217713180),(1771,959369537316626589),(1772,572010484829003805),(1773,17614096554156082120614530692296097798),(1774,4169401061504159588377),(1775,139104060407995),(1776,4685981958111276752918),(1777,977380636888342677),(1778,1130522815629566101),(1779,46734747377693),(1780,3984965149811403989012),(1781,7121298997547969519769),(1782,53332622417941),(1783,572019281996062761),(1784,959372835650158745),(1785,106115020243097),(1786,1582191372283101476581165808877572),(1787,9187478466035421749398),(1788,463922444504834121),(1789,7121298991500185804953),(1790,252561531298705554139634515972),(1791,15089995133836471926812),(1792,193140409339130255956431208457),(1793,139103053717532),(1794,139104127590444),(1795,594280135451020834569070125081),(1796,963869286773473345),(1797,1116978477548445749),(1798,1139536614571597997),(1799,75264155639655804647571608),(1800,990910679707459718),(1801,4169450604950028886052),(1802,8302034752697527656605),(1803,1058471818326024362),(1804,16175194341),(1805,105565599793205),(1806,9224480051020600803506),(1807,16711483494),(1808,138551351279669),(1809,16911966261),(1810,140203773485158),(1811,136902486589542),(1812,16845856894),(1813,12885925941),(1814,11543257141),(1815,129207985799341),(1816,1053968221517553861),(1817,101553901355202207617187856),(1818,128658230165717),(1819,1026930674324283433),(1820,121510330073116),(1821,1135023659967586357),(1822,9335119983065339117739),(1823,864793395117391937),(1824,102263104741439),(1825,4169459609948582846505),(1826,42208120937321059761590064915854639254),(1827,64080448024509075166568596),(1828,10469515317),(1829,9335025397028340801693),(1830,1139545958205767814),(1831,86321931657300),(1832,628950013591942883427355246765),(1834,53332622712895),(1835,2576168110887181895000464695066690),(1836,954862087518715969),(1837,1135023659967586333),(1838,12483723329),(1839,76473450452714648235475141),(1840,626466878703895658916027277460),(1841,53332622712863),(1842,46734747705349),(1843,42208120934845784330437085914031718573),(1844,468429892288585764),(1845,3837377677628094717993),(1846,8412183718706945630249),(1847,42208120929886770138712980530109063321),(1848,628950013739552857666486796461),(1849,125357748953229),(1850,1557204809251609732063083283813982643733194227655050272812),(1851,190088477714180304755944612586894342594242233254617116),(1852,8052374134706397737965214496956422),(1853,1139532216055316545),(1854,756690503667769384),(1855,963840145755758654),(1856,572010484829167686),(1857,172880391959522638153491512957325705084934),(1858,119686534126683053747314694),(1859,46857112471322310882193662088403124243),(1860,864793395116646429),(1861,12482781213),(1862,16911966237),(1863,9335038892430503157908),(1864,98967590502465),(1865,436900846740611145),(1866,8486466114052485292127),(1867,310367428371382109937521628768310491545606),(1868,21103786585557416757035583448711241734),(1869,12080128045),(1870,6308945927),(1871,1947304454500553425822304320954374),(1872,628950013739552860415534530752),(1873,117656267792451),(1874,423386199232077855),(1875,117656267792479),(1876,572025878663061569),(1878,69823362194501733127462974),(1879,345768926657644802794544372085757358481556),(1880,1135024764311224385),(1881,9335137999664482746544),(1882,7895909078422180773953),(1883,97926681120450758465617924),(1884,594280739987717651168811032620),(1885,594280739471010633980314312732),(1886,7969822186296669536391),(1887,69218973125754597615673497),(1888,38387564232378275183968294),(1889,14462571626156672491524),(1890,99515734933542),(1891,37886648971115980216919564256287064070),(1892,4464575992130372706340),(1893,2542557207106884110032658448162409055842041897),(1894,4685936918815998197801),(1895,314473343784996107988297392152),(1896,4685936917165657014311),(1897,524937356227361969798564552744),(1898,454910296507981865),(1899,2271904730338006202847581962575911),(1900,38387232150447051858518052),(1901,17282012708762957912317225020045115433),(1902,1081703213387585689118622784822127237896790022),(1903,11053732451991162110369584753948178737605252415494),(1904,3837377684775725465605),(1905,14499438113598524669956),(1906,12482781229),(1907,900822191598796865),(1908,7932915201644019310657),(1909,55531176370253),(1910,815232904937873446),(1911,9187487463886813970528),(1912,2576175538829833475567915760746502),(1914,21103766315530236403059303932124995614),(1915,21103766315530236403059303931789500446),(1916,172880392020392153814310256877135412404230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a4a7c30b11d9 0x1c0a4b0c8911d52 0x23f408484cf104a 0x22cc40588ee904b) (w 0xb144688319060a 0x133c06685090d52 0x1aa641289070212 0x2344639830b11dd)) (q (w 0x241c3548991063a 0x39da084c109104a 0x2172354ce910636 0x130435488cd11ba) (w 0x38fc74886ad1c12 0xf244d08e588d53 0xd14354849909ae 0x1aa470588d88d53))) (q (q (w 0x29d472f8ea08d53 0x14944de88a71d96 0x22a44ff86ad0b8e 0x228445c87f5114a) (w 0x62c4ee896b115e 0x14941a44825868a 0x238447889ff1cf2 0x25ac1848b3f11d6)) (q (w 0x22a60c5837704ee 0x2376013802905a5 0x13043548eaf1151 0x277c2e646a9868a) (w 0x205c51d8af71153 0x27742e386a9014a 0x9dc133826d104a 0x2a14184818b06ee)))) (q (q (q (w 0xd1446e80f10982 0x2bc22a8ee28d53 0x1edc228833b0182 0x1524292871f0e5e) (w 0x1aa448a894313fe 0xddc13b826711ba 0x2a140c5896b13ba 0x1b2a354c4c1068a)) (q (w 0x18a42068b9f96da 0x18643db866308a2 0x149421f88b10e3e 0x97c13b826704da) (w 0x260c1bb8eb50a92 0x21b41e4818b13ba 0x135c4ab881912de 0x1aa608483450d52))) (q (q (w 0xf244d089ff10d5 0x1aa424c852109ae 0x2cfa354c109068a 0x24e240cc2b11bc6) (w 0x277c43a46a98d52 0x358439f8ef110e2 0x216c26088670b8e 0x1b2c758851d0a4a)) (q (w 0x1a547548b5b0642 0x218c4358879068a 0x2c8a4abc0f10fda 0x13044a885c71cf2) (w 0x14942908349130e 0x24ec41788bd13fe 0xc7c4d3827712f6 0x25ac4ee83770646))))) (q (q (q (q (w 0x38844ab83450316 0x26ac191887692af 0x1aa608486a912ae 0x21ca43bc17f1b95) (w 0x219c1a28c7503e6 0x366426a84c310da 0x255e6ec87b890e7 0x21ca591ca2d1161)) (q (w 0x42435484c312ae 0xc2440c88808d53 0x365a439c31b10fe 0x21cc42c4db7814a) (w 0xb32354c1090d52 0x120a439c66f08aa 0x21ca1cec0c1073a 0xe6c57b847b015e))) (q (q (w 0x112448689d31212 0x15142a48b070a4a 0x23fc1ce88fb1202 0x110476b48739206) (w 0x349434e869f059a 0x35cc55786cf0a86 0x274c3834dcb8d9a 0x19bc0fd82cc9bb3)) (q (w 0xe6c734847b07b6 0x372c2a08dd91212 0x23ec47f85c710e6 0x21ce487890310c2) (w 0x7c0c481791b55 0x1c2c2a28aaf08fa 0x1304482852108c6 0x218447d890110e6)))) (q (q (q (w 0x119c6bb48739206 0x30c6f38b211bb3 0x143c2108a749bc7 0x230c15886c109da) (w 0x2c846ec847c89db 0x242454a84ed0186 0x1124486871b1cf2 0x23ec4808549160e)) (q (w 0x1ab448188611002 0x206446144ed8b8e 0x13b40c4871b1bc6 0x218440088fb1202) (w 0xd5c19b890f1206 0x21cc1a788df06aa 0x2fc46e386c889db 0x4bc6598c25165a))) (q (q (w 0x150c23e840d0312 0x118c3858e810a8a 0x23fc26089050a42 0x21cc1ab835509da) (w 0x218440088fb1202 0x206446f44ed9206 0x244419483171186 0x365a276c86109da)) (q (w 0x2dc4481487385c2 0xac417082bc91f7 0x240e1a788df1203 0xb845c88a2111bd) (w 0x241447d88c31206 0x220c43084ed0986 0x3aba276c1090d52 0x27ea354ce671bca)))))) (q (q (q (q (q (w 0x23ba430c47b08c2 0x26241cd88610612 0x22cc18d88d10d52 0x26f44c5868b063e) (w 0x256c24c89470b8e 0x20744c78971124e 0x1aa626b80f1120e 0xd142318aaf10f5)) (q (w 0x9dc0c3837690c3 0x2bc22a8eec90f7 0xd1443d80a50182 0x249c18d88d1161e) (w 0x2184295890712b6 0x13044be8bbb1316 0x263c19189910d52 0xd14084886f12e2))) (q (q (w 0x1aa627689071126 0x2186451881911dd 0x3bba441c2b11c99 0xc6c468889310c2) (w 0x241c43786a91b32 0xb32276c10909da 0x3a644da8aaf1dee 0xd142908c750d53)) (q (w 0x21a4431886d10ce 0x4244ab88590fda 0x23f427684b9099a 0x19dc6a241099242) (w 0x1fb64b2860489db 0x3b3c4c28b6f0f59 0x218649c80f10932 0x23740788e6d1d8d)))) (q (q (q (w 0x1512431ce37068a 0x9dc1ba84550a4a 0x2c9c76f80b1018a 0x23244a487bf039a) (w 0xd1446e89151282 0x2184078886310d3 0x19a44924861902e 0x1a2c16982cf03ba)) (q (w 0x1b3c5db82cc90c7 0x3641fc8519155e 0x1eb434583c110c6 0x4240788ecf10c2) (w 0x28a449c8499068a 0x14846e5486196aa 0x39fc4ba88cf1192 0x3b3c4c048c3868a))) (q (q (w 0x3c41e48ead1342 0x3bd44fb48df868a 0x14844da88fb9d32 0x39ac0f2897f12ba) (w 0x237473f8ba30f7e 0x9541664903868a 0x21a44818e96920f 0x3c446f88c31c6e)) (q (w 0xd1443088dd1cfe 0x3a6477b87be90d3 0x233429089b51d9a 0x237473f895312de) (w 0x21a45aa48c3868a 0x21a649c88611186 0x14847698e930861 0x21a4461c88f1122))))) (q (q (q (q (w 0x372a430c34510c2 0x3992434c535068a 0x1cbc1678c790cde 0x237e46e8d611dba) (w 0x3bb40f281e10a6a 0xd1443484330a4a 0x3c47578b0b1dce 0xb0a434c4990196)) (q (w 0x23cc31f80d91dd2 0x32c4348b6f1616 0x21a607884991d9e 0x24bc4ca873f1295) (w 0xd1446e84991d9e 0x3b6c495473f9c6e 0x359469b49038712 0x7940f088de9213))) (q (q (w 0xd1476288df8866 0x2c2c48489030a4a 0x3c424c80cb068a 0x3644f949039c6e) (w 0x2394484863f0a32 0x1cfc34589031616 0x218a39fc0f1056a 0x77455d486381b2)) (q (w 0x1a84166862911e6 0xd1469b8aaf0d9e 0xb0c33b8b7c9207 0x3b3c479863f01b2) (w 0x218c1fc49098932 0x1464484890d8782 0x21a439f8b0b1206 0x218406583450212)))) (q (q (q (w 0x1cfe07884991d9e 0xd145ad8c871a6d 0x268c18588f290d3 0x237e29a88de9207) (w 0xb3a484c3e3008d 0xb0c14e867d16ca 0x21a448185190d16 0x3c4767873f1616)) (q (w 0x218406583450212 0x172c1cf473f8932 0xaac69486cb0ade 0x21a6334866d0552) (w 0x3b8239fc73f102d 0x1cfc49c490f839e 0x103443b87ae8e7f 0x9542a1854508f6))) (q (q (w 0x199c34e869f059a 0xd143668aaf0d9e 0x1cfe39f8a2890ef 0x2374367843510ed) (w 0xc1c5914877868a 0x148416182b111da 0xd1473f80cb10ee 0x245674989a090ef)) (q (w 0x25fc2de890f1901 0x1b343328667122a 0x21dc75383451cfe 0x21de39f88611272) (w 0x25bc5d08b3f11d5 0x1cfc43080cb10ee 0x21dc59f833e90ef 0x230c39f88610196))))))) (q (q (q (q (q (q (w 0xcfe54283450e7e 0x11441d0840f1719 0x22dc5b788248e7f 0x99c43d8309063e) (w 0x3b3c0c5834506ee 0x3c419f89ff0a42 0x20944ef8706904b 0x27fc290831f1646)) (q (w 0x3b6c39f4825867e 0xe74771473f8b7a 0x1cbc29a894911be 0x1c7c3db88a70e7e) (w 0x23744b5837704ce 0x277443d89ff0a92 0x24344bf439d8316 0x209439f8995073a))) (q (q (w 0x1c7c76787b7114e 0x99c28c85250a42 0xddc4ff896b0a92 0x3c44ee88dd10f6) (w 0x42419f83450316 0x1cfc4cd439d902e 0x3b3c3db88a713be 0x99c29285210e3e)) (q (w 0xddc4ff8549117a 0x27744d3831f10f6 0x62c191882f12d2 0x3c41ce8e5b068a) (w 0xa021cec939067e 0x2340368cc30ef6 0x1cfe63082cc8503 0xa04412c24b049e)))) (q (q (q (w 0x349c2a4831f0a4a 0x1fc41a2837713fe 0x62c1ce888b110a 0x314219fc8fd067e) (w 0x2e2c23d86710742 0x73459380b1018a 0x7a42e8439d853e 0x21861db8cae8ba3)) (q (w 0x32c43bc2e10589 0x22de4fc865a9117 0x387a348c2e10d21 0x230e19f83451746) (w 0xd1446fc6310d9d 0x32c17082be922b 0x222e44588c6924b 0x1652461c33f1186))) (q (q (w 0x1a4446d49418722 0x252e4d186831293 0x2b524a4c6851291 0x2a124a9cb4d0cd2) (w 0x220c74548c39186 0x245648a8a3a92af 0x25761a2818b13b9 0x235c4cf82e1168d)) (q (w 0xc6c375891512ba 0x1a140178956922b 0x12a4019895692bb 0x235c4c1868512ba) (w 0x148428c834512a6 0xd146d4837692af 0x1bac4ab88650d22 0x2454290818b0636))))) (q (q (q (q (w 0x21961a28d728d23 0x21942908949130d 0x1a4418d83231296 0xcfe19f81091186) (w 0x3a2348c0b1152d 0x19c2432c46308ce 0xcfc51448c39966 0x18d45f18cb2867f)) (q (w 0x322248ac6cf0d9a 0x252636786cd0d3e 0x252e6448cb30d95 0x3b0219fc33f11f9) (w 0x1a0c65f49578c62 0xcfc5488e4892bb 0x3b3a4b2ce230212 0x242a4bac3451776))) (q (q (w 0xc6c54280cd0a12 0x16f42908ed89217 0xe5445a88b110fa 0xc644858ce91cde) (w 0x21f6084833f12ca 0x242e3568e031ce1 0x382a43ec87d1c91 0xc6443e88bb1cde)) (q (w 0x225a43ec109067e 0xedc2c586290b32 0x370424f86cf03ba 0xd142908d370cce) (w 0x21f64b2887d1122 0x20bc4b48ef9130d 0xd144ba831d1276 0x21f44b080f114f6)))) (q (q (q (w 0x103c3f6487d92ca 0x12446398e7a8fdb 0x42423888c7019e 0x101244bc33f10fa) (w 0x23ca4b2c68b1756 0x25d44d1830b1616 0xc2c450497f81e2 0x25944bf48a1917a)) (q (w 0x124427c84931c62 0x218a4b2c0cf08e2 0x240c64c8a6f0782 0x3c44ba83451af6) (w 0x2a144b280cf08e2 0x7e44344863918e 0x24e4746886290d3 0x225c19f887d0212))) (q (q (w 0x148435448639452 0x1fe446288cb119e 0x26d474146a9868a 0x21ec47688e713c6) (w 0x225e542818b0612 0x225c0678ee51ce9 0x25d435488dd18e6 0x21f419f810901e2)) (q (w 0x1c7a354c34510c6 0x14ec0b287dd088a 0x1aa449c444593f2 0x9542c584448d53) (w 0x26d424f86cf0a8e 0x199c34e869f059a 0x14841a28d370cd2 0x1aa63548a28912f)))))) (q (q (q (q (q (w 0x236c481cea9119d 0x261c6bd894e92cb 0x26d40f288fa929f 0x39fc1668ad312d2) (w 0x148469b86690d2a 0xc8c54248fb868a 0x23ec4c3894f12ff 0x23ee4b280f112ea)) (q (w 0x23644a7cc731925 0x1aa44b088fb1356 0x1aa619f887d10c6 0x2cda431c0cf10ed) (w 0x183c204487d8726 0x108c59b847310fa 0x33a435685090d82 0x173246cce2d10fb))) (q (q (w 0x236472448fb97fe 0x236619f810914ba 0x21ce46380cf10e5 0x2cdc33e8925118d) (w 0xc24431885c92c3 0x23644398a1d12c2 0x426354833f0212 0x2f92439c8310725)) (q (w 0x388a46cc93b0d2a 0x1aa444589618212 0x25966cb8a1c9117 0x21e418480cf05c2) (w 0xb84615497591b6 0x25d4191885d019e 0x1aa419f89611116 0x139a084c8fd0212)))) (q (q (q (w 0x1484692433f88d2 0x16cc1dc8c5489cf 0x42608489208d53 0xd142d88bbb1379) (w 0x254e1a289529117 0x1b3a4b0c31911f9 0x17324bac4350866 0xae4601498183aa)) (q (w 0x1d145fc80e8930b 0x2c4631498f8e2e 0x95400f8b9e932b 0x1d1439d8457018e) (w 0x25d404c80e90e82 0x1d1412a84568e77 0x11f433388650d96 0x276a39dc9750e76))) (q (q (w 0x32c4f249a185ba 0x19bc5ab82be937b 0xb324edc2dd053a 0x3a043678aaf0b16) (w 0x10c61a285210862 0x29824f1c0c51915 0xdda4c0c0c51302 0x115c4f9c193184e)) (q (w 0x3a44c7874503d6 0x237429a869117f2 0xd144ba8dc1190a 0x3c47168a2d1302) (w 0x245451e49818932 0x1b3c0c983b904aa 0x225c21889b51d02 0xd144ba88dd0a42))))) (q (q (q (q (w 0x260473f87b90863 0x13aa48ac3451b82 0x13ae4c780e903d6 0xa024c0c24b0501) (w 0x263e1bb8549049e 0xb3a53dc5251cc5 0x32ea39dc2cd0e76 0x10c61a285210862)) (q (w 0x26061bb89810a91 0xb3439d818b1a4e 0x2a561a289f314f6 0x1c2a48ac915118d) (w 0x2a5254bc431070e 0x29ec4f9873b063e 0x25d446e8a970a6a 0x26f4542473b868a))) (q (q (w 0x3c44ed873a952b 0x245408482b503ee 0x2a5e0d881f0922b 0x2c52591c5bb1cd1) (w 0x245447e4b158b46 0x7d40494915902e 0x231a039c45f00e6 0x32c542409385ba)) (q (w 0x24c6ea88c683eb 0x236a049c8fd1c46 0x3c4191873b13b6 0x24c47e831b03ee) (w 0x231a049c9150212 0x24c40b445f991e 0x23b4284880a8127 0x28f239dce091162)))) (q (q (q (w 0xdd42c582551892 0x26d46ad86cf0326 0x39fc6e08975112e 0x14841a2829f15a6) (w 0xad418c83050e76 0x1cee04984b906eb 0x225e42d890b1c35 0xc6444b8a9106e9)) (q (w 0xdd639d80930636 0x2cbc1f583ab00e5 0x1ce17484cf00a2 0x287443e8ebb1c11) (w 0xc6c18c83051d72 0x280403984cf056a 0xba44fe86eb0872 0x24c0848375099e))) (q (q (w 0x1cc4f388c680e7 0x231c71180930212 0x23f4049810913ce 0x24e4e4873280e7) (w 0x32aa084c5bb156d 0x1cc490437588e6 0xfae656837680e7 0x2b8221cc6311989)) (q (w 0x1f5462d407380e6 0x147472a86cc899f 0x2543f447338d3e 0x210a04ac027102a) (w 0xe2c1c3891f15d2 0x1a7c28e86cc8e77 0x363c6bb813e90fb 0x225e39d883b115e)))))))) (q (q (q (q (q (q (q (w 0x25cc6c78d7714c1 0x22be39d884f1b6a 0x115405c80c51095 0x28b44578b270132) (w 0x27cc0f2871b112e 0x2541a28dc1190a 0x29ec50583190e76 0x2f43e8489780e6)) (q (w 0x1f46716861f14ce 0x13aa457c07314cd 0xa7c505884f13c6 0x29ec505898089d7) (w 0x10c43e884ea9217 0x242c0c8884b0d22 0xd146e08c8513e6 0x1cec04a8a7b0e66))) (q (q (w 0x25644b831900e6 0x10c60d8824b095d 0x37c69b81b117f9 0x11940108dc1190a) (w 0x1e5c58784830cce 0x20744938d8f027e 0x25c4039884d017a 0x263c3654095812a)) (q (w 0xc04391804889d7 0xf40dd8bec8e67 0x10c23e8c019017a 0xd141668da31572) (w 0x40409f82b70032 0x24ec4b4819115fe 0x29fc18e80bd1322 0x205c04a82b500e6)))) (q (q (q (w 0xade31186c0812b 0x14945e644318a16 0x21361a383771296 0x120a44bc27d06ed) (w 0x343c07f490b8742 0x247e221833c922b 0xa3a04ac09511f9 0x1c9c3db4927874a)) (q (w 0xf4422880491303 0x152408080870676 0x187436049c98906 0x27f6314866293b7) (w 0x38ca500c2530b1d 0x28f638f8a510f6e 0x2f45e38d8f1bb5 0x27f64fe86ca94ff))) (q (q (w 0x2722548c095118d 0x2ba624181010036 0x21361bb827d1099 0x27f612f861113f9) (w 0x22d2597c19106ee 0x246a1efc8bb07be 0x40407f82030176 0xf7c30c86629177)) (q (w 0x9b412f8b670b96 0x6444898267087e 0xf7e35086cb0c52 0x24ac29d86050c81) (w 0x1b2c1ef83f5126e 0x1f3c136864d0d72 0x99c03687db0e5a 0x1a840c8891304ee))))) (q (q (q (q (w 0xddc21f8b2f0882 0x78a1efc6a10322 0x120c23d8cf10cd6 0x169c2b841e38b62) (w 0x1b2a1fac1e31332 0x103c4fe83f5088a 0xeec1f783f3081a 0xccc35083df08a2)) (q (w 0x10fc3cf87850f62 0x115c396872f0a42 0x29ec2a285490e36 0x244c326812d0d72) (w 0x99c1368d2712d6 0x2540c8837704ee 0x1a7431c43df915e 0x1ecc3d8879b0e5a))) (q (q (w 0x16fc73443f588a2 0xccc3c487ae8c73 0x198e350869d0d3e 0x1f3e53d898f0d96) (w 0x271a1efc3df1451 0x266633189379846 0x1b2c3148eb30b99 0x97c4cc82631966)) (q (w 0x1ae459183770a6a 0x25d40fb864d025a 0x110421f8d6114f6 0xf7c04a89390a92) (w 0x266645781911226 0x8c438a81ed036d 0x93c4c7871b088a 0x19bc333866b0d96)))) (q (q (q (w 0x103419d847b0176 0x363c29a83f507e6 0x152453d8d2712ea 0x6de4f9819106ee) (w 0x64448981f70c9a 0x8c645783df1332 0x14d43338b770cc5 0x11141dd81e287bf)) (q (w 0x14d41fa83f3081a 0x22ea0f1c9750e5e 0x1e7c0f180430b8e 0x194c4c7824f0692) (w 0xddc4ba83df0d96 0x29ec29a89f31a4e 0x6442a285210a92 0x8c6118870683c7))) (q (q (w 0xcec08083d107e9 0x15244f980b70906 0x25d429a81e314f6 0x2540f1c1911a4e) (w 0x22bc0c889130d72 0x274c43843498c9a 0x9b432681b71646 0x244c1188349063e)) (q (w 0x6de457819106ee 0x15240f184431099 0x64469389750a6a 0xc7c139887483c7) (w 0x244c1bb81b703c6 0x22bc0c886b9012a 0x6de1a289390462 0xf541ed85af077d)))))) (q (q (q (q (q (w 0x8c663c8c3483c7 0x8c41a4c6eb1131 0xf564e881008463 0x1c7c3db8b0908a1) (w 0x115c3c283330676 0xcee35c826704f2 0x1bac44c826b0501 0x349c2a4833b110a)) (q (w 0xbcc543819112d6 0xa065cb8d750562 0x1bac3f882791051 0x214080433b991e) (w 0x35d453d833b0502 0x1f3a140c191172e 0x10cc13c89b1110a 0xddc35086cd0a3a))) (q (q (w 0x8c621982308677 0x1cba1fac6eb1265 0x149421982670462 0xd241fa819106ee) (w 0xd26219895e8463 0x1b3435c833b0461 0x2ec50e83090d42 0x8c60528b490322)) (q (w 0xcee18481910675 0xfbc4958af708a1 0x303c35086cd0692 0x1c7c3db8d710aea) (w 0x1b34292843304ce 0x24dc0c883770d42 0x149421986b90676 0x28741bb86a10d9a)))) (q (q (q (w 0x6442a482810462 0x1ee425f84a88463 0x24da19dc391122e 0x18fc06c833b088e) (w 0x14642a4823103ee 0x1b3429085250866 0x28740c883770d42 0x8c64f987910502)) (q (w 0x271a140ca871451 0x8c40db433b8496 0x8c604a88af1522 0x8c21a4c0d3167d) (w 0x9b41bb4231868a 0xac45438a290322 0x2a4411883451dca 0x6de49081b7115e))) (q (q (w 0x276a118c1e519b9 0x29ec27543f58a16 0xac46b682c289d7 0xc8c1858837107e) (w 0x17ec35e466390ae 0x1f3e2f486bc8f6f 0x1a5469387b7141a 0x10c2e382069053)) (q (w 0x10cc29a84ea909b 0x4a275c6cd0a3a 0x6dc38148718642 0x198e03986629133) (w 0x22ee0db8095118e 0x167249bc0bb181d 0xf24424495f8a42 0x1cb43d8864d08a2))))) (q (q (q (q (w 0x1a5420786bc931f 0x22a44c788b49333 0x2664414891308ee 0xc845cb827704ce) (w 0x1a5436685250866 0x14d40c885491226 0x231c16f8a291432 0xdbc23b80951132)) (q (w 0x287415882bd0d86 0x11dc04a88c70616 0x11dc45d86c306de 0x4c1a286c306de) (w 0x1b0c1b78477036e 0x10ce0ff8b96836f 0x1ae41b786c30cc5 0x20a64ea84828cc7))) (q (q (w 0x28a4219c4330201 0x287415882c3014a 0x64416f83450616 0x85c05284329133) (w 0x22640fb819106de 0x244c1a2832109d6 0x1cc6a686630322 0x1a540db836f0d86)) (q (w 0xdbc23b8095118e 0x19bc23d46638d86 0x1b0c4574899859a 0x64421948a986de) (w 0x6dc15882c3014a 0x3112219c8a9068a 0x28740db8b9703f2 0x10ce45483450866)))) (q (q (q (w 0x22be0c88b2b09d5 0xf7e27583df0a91 0x13ae0c8823306ed 0x13ac1ef48af915e) (w 0x244c45780b712ea 0xd1445484330322 0x11dc04a81b70cc6 0x2a420dbc6c306de)) (q (w 0x6dc361836f08ee 0xf7e11e82fa836f 0x1cba219c1b71241 0x169c5ce44eb831a) (w 0x36cc43346638aaa 0x22be03381969153 0x46245ac2731949 0x231a45dc1a10196))) (q (q (w 0x254c4d1498f863a 0x1eb24ccc89b134e 0x268e5148a3b12a6 0x15aa4eace2311b5) (w 0x25024edc387071a 0x1a0c34a86cb0c52 0x250600989a3068a 0x25064a086f70865)) (q (w 0x268e46b895311a9 0x120a48cc26d1231 0x113a4fec2c3014a 0x10ca4c0c0471302) (w 0x4a4a0c9410dda 0x25046478a199926 0x13ae0bd84ea9283 0x218621c8861059d))))))) (q (q (q (q (q (q (w 0x10cc376894116a9 0x60c05b80fa9283 0x2a4616f8d4c94f7 0x24e2597c2df00a9) (w 0x9474f4b659282 0x25041b7870096df 0x140457547018d86 0x77c38a875695d7)) (q (w 0x283a0efcb6f032e 0x1d5e36586cd0c6a 0x20fa45dc0511175 0x28ac4634a0f8616) (w 0x225e0c6889696ef 0x1a7c167849d0a59 0x2df636784390cd2 0x1d5a45dc4d11175))) (q (q (w 0x5ec60647579656 0x2cac366417b8eae 0x1d5e22b87c5180e 0x29ec1a380e101be) (w 0x10cc29f8183016e 0x31e41674b91912e 0x2e862e18204973f 0x9401487f104f2)) (q (w 0x23ee47d8a4c9777 0x1ee25e6c5031509 0x2a4c44f4be3961e 0x2fac48781de97cb) (w 0x2fb6334866d054a 0x15bc5eb839b1d85 0x77c5f586650d3e 0x2fb415d89e30162)))) (q (q (q (w 0x7346708b3d1572 0xddc4ba84330a7e 0xe342b741df84f2 0x77e0e681df070e) (w 0x19125f6c2d91b65 0x1a2435846458d0e 0x13f627e89208d63 0x36525fec0cb118d)) (q (w 0xac5964c0d89f6 0x14562608514965b 0x23a2d3c5a70ba1 0xe34628408f83ee) (w 0x1fb621787ec8ba3 0x296a11dc42f0475 0x10d4222442f899a 0x1f4601287d0888b))) (q (q (w 0x252a607c62d1b15 0x282c51e494b92ea 0x28f61b78e889417 0x30da611c0c51b59) (w 0xabc1804c2788c6 0x2a4a157c1cf0aca 0x2df45a64a938b6a 0x2a4c44f4b7d8c62)) (q (w 0x30de5148a2b1527 0x31261d085f11a59 0x3a2628c2f11441 0x2abc4a482cf001a) (w 0x170c5878c49180e 0x364ba871f0f92 0x25d4219853f0ead 0x2eec5878177068a))))) (q (q (q (q (w 0xe1c1b6475783ee 0x1a7c20784810a5a 0x196432d86670d3a 0xdb64ba86cf0d96) (w 0x2c3c1b686350ead 0xd14219853f0b86 0x1f24603448182ee 0x22143abc71f1292)) (q (w 0x315662489750fe2 0x28ac46e88c50ead 0x2c3c4ba8c4918aa 0x2f945158a288eaf) (w 0x18d41b647578eae 0x120461b8b0f0eae 0x1c041bb813302ee 0x10cc29f864d068a))) (q (q (w 0xdb65338b65063e 0x120646a8abb1191 0x1d5e13c8b771451 0xdb25bbc1b10ec5) (w 0x299c3ab8377030e 0xb3a0c3c31b068a 0x56e0ad8159155e 0xdb631a81e50e7d)) (q (w 0x3a143a1800d1765 0xc24422813302ee 0x23744ba887b06ee 0x14fc1a2827906da) (w 0x61c32687010866 0xb746b1400d96ca 0xc2451e883f1102 0xb3a006c187001a)))) (q (q (q (w 0x61e0a98beb0cd2 0x17843568bcd0d81 0xddc0c3823b0cba 0x24e42e1836d11ba) (w 0x19341a287011282 0x9e400684330a7e 0x1d5e551808e8e7f 0x2a1428180cb145d)) (q (w 0x19c43a08864908b 0x18fc6aa8565055e 0x230446282a70d42 0x77c65c42af8bc2) (w 0x1d5c42282af060a 0x19741038c330bc2 0x5cc0c3823b16de 0xdb446e897506ee))) (q (q (w 0x9e439f8b650b86 0x19341a2870108ee 0x77e00684330a7e 0xabe0c3823b0cb9) (w 0x1fa411d89bf0cb5 0x1cfe34f8c2e8477 0x6d40748eeb1185 0x2df443281f10016)) (q (w 0x115c3b587c90e8a 0x1fa43abc06d0e3e 0x210e2da8843108e 0x21fa422c00d1509) (w 0x18d432c48479616 0x9cc1bb8b3b055e 0x167c3d648c391ba 0x28be59d82ae937f)))))) (q (q (q (q (q (w 0x1c0446e85030d5a 0xd14219853f001a 0x14d43d74a3d8c9a 0x1d7434e869f081e) (w 0x65c36586590cb6 0x61c51e80670c6a 0x34422897506ee 0x28f61a284330a7e)) (q (w 0x231c42382b11341 0xe6c55d8916908f 0x18c4328856b0f5a 0x1b3c3dc86650c52) (w 0x1d5c0af80e70d9a 0x29345ff83850b9a 0xa7c3e38dc103ba 0x28f413e826b108e))) (q (q (w 0x14fc46e89751186 0xd1400681df0d5a 0x2114219850314ce 0x211a461c64d0e02) (w 0x230c2da88fb0632 0x24e435688450a06 0x2504326870103be 0x2202422ca670866)) (q (w 0xc1c4b1883f137a 0x19cc11d4847845e 0xddc15785e10d82 0x28b4427884304fa) (w 0x2e040ee835310a2 0x140c622863f17b6 0x2a14423883b0fd2 0x77c219853f001a)))) (q (q (q (w 0x21543268701068a 0x211441f82a71282 0x16d4516884e8477 0x211c42a883b0476) (w 0x21144a0800d150a 0x8ee326870103be 0x1b0241dc1df1451 0xddc15785e1153e)) (q (w 0x28b4469875704fa 0x36740ee83530c52 0x311431f8bdb0d96 0x230446282a70d42) (w 0x258c4ba88dd0a06 0x2a1411d883b137a 0x77c219853f001a 0x19341a288450e02))) (q (q (w 0xc1454f88f2855f 0x1a4c5a686cb0c52 0x2182421cdc103ba 0x127428c88ed097a) (w 0x18c45c284390d9e 0x140c51783768873 0xabc42188dd150a 0x2114380853f001a)) (q (w 0x213e219864d068a 0x194455d8ce30ad5 0x1b3c47686650c52 0x1d5c0af80e70d9a) (w 0x23cc478884f04fa 0x25d446e830511c2 0x210c5ff8dc103ba 0x20ec4de89630a06))))) (q (q (q (q (w 0xa7c3e38439150a 0x14fc00681df055e 0xd14422823b0e02 0x1cfa21cc4330c9a) (w 0x1b2c32c8755178a 0x18d40cb88e111e2 0x1ac1358bdb068e 0x210c5ff843900ce)) (q (w 0x140c4ba8963055e 0x2a1411d883b137a 0x10cc29f800d108a 0x19e3268701068a) (w 0x26f40338a5d1525 0x211c11d89391076 0x19343808941150a 0x3642281df001a))) (q (q (w 0xf12033c64d0e01 0x318458e41df8976 0xabe25d83f88477 0xd1e23b812d1541) (w 0x5ea0c6c18d1c01 0x3444b84330a7e 0x13aa0bdc00d177e 0xb3c63c866917b2)) (q (w 0x24ac2da856e87f3 0x5ea21cc387071a 0x1cfe158834513a2 0x244c47383451721) (w 0x1cfc00681830612 0x25d447083f88eaf 0x39041bb80f30c7e 0x1a8453582f687f3)))) (q (q (q (w 0x1cbc3a587810666 0xb3c25780df0366 0xad4161829d059a 0x2ec05580a512ea) (w 0x23843508c149077 0x9ac139883a9087 0x2ec44b86b907f2 0x1d5c720817b1086)) (q (w 0x2374006873f00ce 0x5ea033c73f1c82 0x19c00683451802 0x5ee2fd856a80cf) (w 0xfe601580290b21 0x218c39fcb65102d 0x14464c475794ce 0x1d5e3ab89389077))) (q (q (w 0x263a422c4d300e5 0x21cc50348478eae 0xc6c3768879019a 0xdbc3618073108a) (w 0x1d5c533873f118e 0x38c4247473f908e 0x123e33c86b50d6e 0x273239fc73f1271)) (q (w 0x108c12141bf837e 0x2cfa121ce730766 0xc8c475886b1ade 0xd140b347578616) (w 0x211e6b782c4908b 0x2a12427c941102d 0x39cc0a7485181a2 0x21ce23484a090c3))))))))) (q (q (q (q (q (q (q (q (w 0x230e46b8cfb10e9 0x1392470c6c70b1d 0x21b2473c39309fe 0x219a478c2b113da) (w 0x812479c2b113da 0x9e4495c6cb176e 0x33b41a2869510ea 0x34143d686830dee)) (q (w 0x23c447980430b7e 0x26861e18323098e 0x23c46bd884510dd 0xc8c34a89a1137b) (w 0x1bdc6d4892a9343 0x211446a88d10d06 0x10c2df83451a0a 0xf0c4d088c9119e))) (q (q (w 0x2a122dfc1f70d2a 0x24ae23884b719f6 0x1b3428c8c290fcd 0x2e6402183450d2a) (w 0x1a142388bab10ce 0xac449589ed096e 0x12dc68083c51c1e 0x3c41b781f70b7e)) (q (w 0x2874191884f0e7e 0xac414045bf8616 0x1fec26388e68503 0x16fc14088c68fcf) (w 0xa062e6830b143a 0x4a2dfce73092d 0x941ec42818502 0xc7414048678056)))) (q (q (q (w 0x212642482818026 0x1214246848f0cfd 0x12161588b3f0af2 0x23c423886f71185) (w 0x123626389531a0a 0x121626386830909 0x12143d6848d1451 0x2d1c4d1448591e6)) (q (w 0x121454182eb0dee 0x1cfc078836f0646 0x324c42484c70502 0xc8c3f3885c890b) (w 0x123e54888c6891b 0x12123f3c6851409 0x1632242c31d091e 0x34144c5448f8ab6))) (q (q (w 0x23c242ec94712fa 0x12dc461c8cf0646 0x12dc34a885d02ce 0x7cc1a28da1068a) (w 0x324c18e84b70786 0x239e24288490e7e 0x38d2479c31d10fd 0x19fe33f86b50d6e)) (q (w 0x217434a81671185 0x230e18e83451b42 0x1a0c2ca8e190e09 0x1b0c1b783c31186) (w 0xbac158867e8e0b 0x1a1468083c5168e 0x3c41b7870508e2 0xa0439f88e71926))))) (q (q (q (q (w 0x2342140c4851092 0x240a33fc31d191e 0x19fe33f831d191e 0x19fc382c3911a01) (w 0x12141408c9301e2 0x24e4009873f1092 0x18042f687ae8503 0x17b62598cfa890b)) (q (w 0x13ce25886bb09e5 0x21d2300c50909c9 0x180233fc6eb0636 0x3402300c4711756) (w 0x21261758b47078a 0x6442908ccb12ed 0x250c37689710dd6 0x332a461c94112de))) (q (q (w 0x21744a981911d2a 0x328242ec6c3113a 0x1484653489d9aea 0x227644e889111cf) (w 0x2c4c0a7868f0b7d 0x5cc5cc850901a2 0x25f402180e101fe 0x1bb4158889d1126)) (q (w 0x27844a3489d9186 0x251e444892b929a 0x227637586ed113a 0x25be13c8b9906ed) (w 0x23444bec5211bb9 0x2cf44c449a1919e 0x10c4d089dd0322 0x25f444949a184f2)))) (q (q (q (w 0x22e24d0c9a11122 0x19fc18c85091786 0x251c35689a111ae 0x2276461889d0dda) (w 0x2272461c31b1c05 0xc2443a489d8dd6 0x19f43478490928f 0x142423b88470586)) (q (w 0x21143dc49a181a2 0x268e37686a11242 0x2332517c30511ad 0x232251ec6c3012a) (w 0x268c50e4a5d860a 0xd14140873f113a 0x260c682899e913b 0xf0c361895d10ba))) (q (q (w 0x1bb449586eb0dda 0x1cfc44e8a290dd6 0x253242ec3450502 0x235a44ec94300ce) (w 0x1bb4140492b9c0e 0x9e45cb89709287 0x25044bb495d80ce 0x2eac441497792ba)) (q (w 0x268e25b868508e2 0x1a144bb847113f5 0x24ae4ae892a94d7 0x18044b7867f11ad) (w 0x1a14535892b096e 0x12dc725896e8cff 0x25dc25b8e4b128e 0x257618288d0928f)))))) (q (q (q (q (q (w 0x25bc54780a51942 0x28bc4958a5d096e 0x250c33f8a1d128e 0x1cfc42e83450502) (w 0x223a33fc2810dd6 0x392c73e492b9282 0x223c4d18a1d096e 0xa0442e89479282)) (q (w 0x180442c496f8cfe 0x25425b86850636 0x1b0c1b7896f10fe 0x2174140867f0dda) (w 0x18060338a3a812b 0xa04376834513de 0x25414089d30e7e 0x268c51688868cff))) (q (q (w 0xa0433f84b71c96 0x212204ac85d012a 0x19fc04a8849896e 0x217439f80f106de) (w 0x21741408947012b 0x2544a0888f1092 0x1cfc078836f10ba 0xc0e2ed8302812b)) (q (w 0x21ac2edcd6f1691 0x323c50e89410612 0x1bb451e467f812a 0xdbc33f88499282) (w 0x3574436467f8502 0x1bb44908309133a 0x25433f8c8f143a 0x25416f8cd50502)))) (q (q (q (w 0x1f1c46840958cfe 0x21746d28d3e90bb 0x251242ec7b901c2 0x972443c8c91b4a) (w 0x14243608dbb0bb2 0x1ab4467831b10da 0x1b022ecc6c30d06 0xc6428488b31ca2)) (q (w 0x1b0c468831b10de 0x1a0c2ec897d0d5a 0x260c6d288d68bb3 0xf0c42e88870bb2) (w 0x2c4446843c38dd6 0x250c1e18a1d060a 0x19fc1a282810e7e 0x3c433f8705012a))) (q (q (w 0x233204ac9390e7e 0x25044bd42819282 0x17664a087568787 0x2d3451d43c38786) (w 0x266434a87ad068a 0x14e1d680528cff 0xb4a33fc6f70cfd 0x1b2c3148a5503ba)) (q (w 0x2874478834501c2 0x1cfc34a830b0646 0x60c67688788d07 0x269c13c834506ee) (w 0x1bdc1e184cb0d06 0x28a404a867f0e7e 0x1a0e1c984e48cff 0xc2c19189bd1439))))) (q (q (q (q (w 0x19a442246f78d2a 0x3841a28757859e 0x1bdc4c88987108b 0x263c39f83c30cfe) (w 0x1c142ec43c38026 0x17661e1873f01e2 0x2541e182eb158d 0xdbc39f80f10bb2)) (q (w 0x176637683c38026 0x25c46a4834513c1 0x1cfc49586b91282 0x262a33fc5d90786) (w 0x132c02946f792a6 0x224c422889080a7 0xddc4d08b98908b 0xd141e186eb1b4e))) (q (q (w 0x217639f867f0bb2 0x260a3abc0e10ead 0xd1442e875713c2 0xf0c39f88450dd6) (w 0x14246ef47578bb2 0xc1418d8a1d10de 0x23444c48bb10bc2 0x278439f485d9316)) (q (w 0x14c1a2885d1476 0x1bac2ec8845078e 0x19fc39f80f10eae 0xbac5a380950786) (w 0x1cfc078836f0eae 0x14e04a867f0996 0x267a37bc6f71319 0xd144f0899715b6)))) (q (q (q (w 0x34041e086f7076e 0x25402986eb01e2 0x1cfc2ec83c30cfe 0x176435f89ae8bb3) (w 0x254029867f0786 0xc244fd8a1c8bb3 0xbac2388e4b10b2 0x14c34285d9158e)) (q (w 0xdbc1e1867f0996 0x14e04a873f01e2 0x14c16f89ad1385 0x123216fc0950996) (w 0x213c16f8013063a 0x264418e88d085d7 0x123618e89028787 0x12344c38da511b5))) (q (q (w 0xbac16f83c3068a 0x1ee216fc84f0e7e 0x1cfc1a2892111ce 0x38ea16fc2df0dda) (w 0x12fc4e182811282 0x14c16f8685012a 0x12fc4e1836f1092 0x14c16f8685012a)) (q (w 0x1cfc078870480a7 0x14e49c82df00a6 0xb3c0f781ed095d 0x2b1472b4095859a) (w 0x13a140cbe70f36 0x10cc42542df85ba 0xbae361836f00e6 0x120a1e1c6f11475))))))) (q (q (q (q (q (q (w 0x34b2246c3770266 0x1ac0b245d98572 0x21a416942818502 0x1c7c0af8529059e) (w 0x1b3455b853b0fba 0x14a62de89750d96 0x19a43328bd30599 0xe6c24682670a52)) (q (w 0x14c2de887b00ce 0x222c1c48ada891b 0x22bc1bb452980a6 0x1c6462c81650eb2) (w 0x25d403385270a56 0x1b2c03382810cff 0xe6c55b8c470a6a 0x1a5436587b716b6))) (q (q (w 0x1edc3e7867e8503 0x14a45ad86950d96 0x1ee429f897511ba 0x2d6c28c87ad121a) (w 0x14a4140891709a2 0x14c2de897511ba 0x1c2c491467f8a7e 0x19fc1c3892f121a)) (q (w 0x1464140891709a2 0x2374294853f16b6 0x19fe02985bd12ea 0x4a342c39b0e15) (w 0x19c233fce8d0cfe 0x14ec2ab890f18f2 0x99c036872f0fb6 0x118c2958de706ee)))) (q (q (q (w 0x237443d897500ce 0x14ae02985bd0d9a 0x22744c184d11219 0x24cc29586bf933e) (w 0x19c36685190de2 0x15ba246c8dd091a 0xddc00881f9070e 0x1f6c38f817701c6)) (q (w 0x7940f0853b0fba 0x1a7416782cd121e 0x25d403386690cca 0x14c2de88dd10f6) (w 0x18144ed40e3891a 0x1f4c2968dab07de 0x79422b806d0f8a 0xb3c166890f02be))) (q (q (w 0x19a4332869d0d3e 0x14a407186cb0d9e 0x14fc18f887b11ba 0x14c2de897500ce) (w 0xbac533867f0d72 0x7940c38b6e81c7 0x9b41008377040e 0x14c4ba85bd0392)) (q (w 0x18fc1a9871e82ef 0x1e041df83331562 0x1f5c3ea87dd0f3e 0xaac5f743538a76) (w 0xb341f18333037a 0x794571826718ba 0x2adc1a943ef91ba 0x14a4033839b0d0a))))) (q (q (q (q (w 0x5dc1f7897511ba 0x2aaa1a9c0530b7a 0x5240ee80ef07c2 0x68428185531dda) (w 0x21d426880cb0932 0x267c44e88d70d7e 0x1ae403383530de2 0x19fc4ba88dd0a52)) (q (w 0xbac29f80e314ce 0x3be36685190c52 0x19c43ed85570a75 0x7840588b8b0022) (w 0x370459389e318ba 0x19c077829f039a 0x16f44ba88dd0a52 0x1bc449940ef80a6))) (q (q (w 0x1e040e6833286a7 0x14ec1d087d50ade 0x1a8416681e502ca 0x19a4332869d0d3e) (w 0x237429486b901de 0x14fc0bb835312ea 0x16f4533867f01c6 0x3be02982eb00ce)) (q (w 0x1c543a980e50a59 0xf860af87830efe 0x2c9c2b780b1139d 0x7841f08333039a) (w 0x1a8416782cd121e 0x19a4332869d0d3e 0xd4c07786cb0d9e 0x1ae407188dd02ee)))) (q (q (q (w 0x14fc2de89750cfe 0x299c029806705d6 0x28ac18d88da81c7 0x226c077c30911ee) (w 0x14d441441778646 0xd4e1cd8ec9188e 0xf8646482dd1151 0x83416e828d113d)) (q (w 0xedc2c881dd041e 0xf842688051143e 0x155431b83531452 0x1a543db831d0642) (w 0x29c442d435380a6 0x231c02882dd1176 0xa0448b8a2907c3 0x14fc4ba86cb06a6))) (q (q (w 0xc7419086950e02 0xc7419083e08503 0xa042dd89171452 0x5dc00980530e02) (w 0xd140718a6705d6 0x23541e088ce81c7 0x36cc510885e82ef 0xf0c071428185ba)) (q (w 0x205c2e6806705d6 0xbae4ef870081c7 0x10cc1a9c6f10c01 0x2a72175c2eb07c3) (w 0x123645083ef8642 0xf8443882eb1499 0x140e1908a4c85d7 0x10cc03383c316a9)))))) (q (q (q (q (q (w 0x3c40fb8c508787 0xf0c029868d06de 0x10b457b89168a53 0x274451485cd051a) (w 0x10cc1a286cb0c52 0x4c29486950562 0xa3638083c305d6 0x1a341b780f118a1)) (q (w 0x17841f6801285d7 0x1ad46b5428d851a 0x15bc67f856a8787 0x2932216cc470ba2) (w 0xc0a146c321051a 0xa3400943038d6a 0xd4c0098c9307c2 0x17442b7428d8866))) (q (q (w 0x8861108dd286a7 0x28a41f0cc8f1271 0x14a60da82d08867 0x22c434485331aa1) (w 0x335c258452b9536 0x1a2429980a50722 0x140402f87b9029e 0x14ac114892101da)) (q (w 0x1aec17e83210d72 0xbfc0928d7d01e2 0x1a6433840ed8562 0x1c5463c845d0a52) (w 0x115c38d872f0f8a 0x1c4c575840888bb 0x29405d845d00fe 0x2da425180fb0712)))) (q (q (q (w 0x46c1468ab3154e 0x126417f81251afa 0x89411480e108c6 0xd041a180ed0a06) (w 0xac419b82fd06e6 0x4dc16140ed9242 0xac419b82ff01da 0xa345708323150a)) (q (w 0x245a076c28d1c52 0x1b7c14d41379942 0xa6e1b786211b12 0xa6c09b84bf0769) (w 0x2f8c1c880a508ee 0x2d84016806f0812 0xac405289390d02 0x2cfc146843307c2))) (q (q (w 0x8941148d7d01da 0xcdc17f82fd0a06 0x102438941378562 0x197c33089e915ca) (w 0x35f435c86d50e12 0x89411482ff024a 0x2f8a14dc2b105fa 0x1a2416183b5814a)) (q (w 0x151428c829b07c3 0xac41b781370d1a 0x140c076853f06e6 0xa34570897f066e) (w 0x284a076c28d1c52 0x1e9c076413789e2 0xa6e1588b6081db 0x2b82076c0ed1925))))) (q (q (q (q (w 0xce450e4433851a 0x31e4294867088bb 0x3b4463452999e2 0x5740b08ab281db) (w 0x14b60aa8a1a8a57 0x3b6009831d01d9 0x180640e81911225 0x1952302cc1112b5)) (q (w 0x6c23f86670cd6 0x14bc2a38ccb0e3a 0x1f145e381011806 0x207c14d465588ae) (w 0x332c00280488cbf 0x2f1c32a852f043a 0x1f1438d87250202 0x1986036877308ae))) (q (q (w 0x387233fc6db1241 0x203c29746858862 0x1afe48e86d48d77 0x177470e843104b5) (w 0xac417e8d7d0d7e 0xa3457383730cbe 0x3b436d80ed066e 0x1a243dc425b943a)) (q (w 0x2a8212dc33904b6 0x96e12d847701e2 0x96c22ec2b108b9 0x18a417c425b918e) (w 0x359a17cc65b0a8e 0x117412d837301c2 0xfc35d425b918e 0x19fc076445d9996)))) (q (q (q (w 0x117460d871c8cbf 0x1b641a183411476 0x2cc45e387d10032 0xd041a1860514c2) (w 0xa3407686db017a 0xdcc32f825b1226 0x117607080fa81db 0x3b612d80bd01da)) (q (w 0x3b212dc5a90b1d 0x252076c43306e6 0x13ca32fc03f0072 0x29ea23ac4750a6e) (w 0x13ce23084b101b2 0x12aa32fc65f0201 0x77e23084f303be 0x374a255c0e10f71))) (q (q (w 0x2dc58744f3837a 0x1afe5948b048d77 0x1642375cba508a1 0x1b7c49c46f7970e) (w 0x1c1637089388e03 0x2a1c51480ed146d 0xc2c50e89390562 0x1c72380c7050e02)) (q (w 0x1c04009473f84d6 0x1c044ea898f0e03 0x1d4e668856c8e03 0x1c0638086d71271) (w 0xa6c281c5031061 0x188430684088537 0xe541cd85cd0af6 0x118425d847f101a)))))))) (q (q (q (q (q (q (w 0x14cc70a84b10952 0xbc59f80a50722 0xac459f8b61076a 0x7bc0c6429b8536) (w 0x3ec07e8bf5148a 0x3842ce82d319fa 0x1ee43d687a7014a 0x1a1c0fb80ed167e)) (q (w 0x1c020c6c29b0d12 0x2c7a0c6c18d05d6 0xed42a2829b88c2 0x294017819108fa) (w 0xb0c5b089210722 0xac40c683e10562 0x13d4204418d918e 0x388c0c642eb8a02))) (q (q (w 0x3b45fb8c34831b 0xed40e58a60876b 0x16321dac29f017a 0x16a400d83bb15f2) (w 0x1c540f881010cbe 0x3741668b1d19e2 0x28621f0c79f059e 0x3b44f9418d831a)) (q (w 0x86c2ea83e089eb 0x2c745e38655141a 0x1b43b5871b0e5e 0xa9c166824b1862) (w 0x31e45d7421b9362 0x6344bf86e487c3 0x20bc49d83e08a03 0x11fc15781de87c3)))) (q (q (q (w 0x2dc01c801b12a2 0x261c344853307c2 0x37c07080350e5e 0x40412f826b01b2) (w 0x140444b837714f6 0x60c417896901da 0x6344bf8879016e 0xf4439f89c883bf)) (q (w 0x27cc2a480df0036 0xddc53d81010906 0x3b40fb81df1322 0x21e405b818312d2) (w 0x3c4628818d12fe 0x25fc46d87010d1a 0x77e0c6836f1c42 0x2564191830b10bd))) (q (q (w 0xc2c68f818d03be 0x14bc2a2418d8026 0x98c5e384570f8a 0x38436c88b9131a) (w 0x40407d8ab901be 0x1b6c07686010c0a 0xac44e8828d031a 0x314a0efc0ed06ee)) (q (w 0x2bfc15582638552 0x1e1422b80df059e 0x229445583330f06 0x9ac13e88b30fea) (w 0x3b41bb80ed04e6 0xad409682f30d72 0x77e0ef818d0db6 0x2bfc13580df08ad))))) (q (q (q (q (w 0x28ec3c8889706ee 0x2cfc05287a71242 0x8bc36c83330f0a 0xbcc35c80ed03be) (w 0x63436d82b5025a 0x235c18c88b883bf 0xabe0ef818d0db2 0xed406f8ab90675)) (q (w 0x24cc3e38b310f7e 0x1b6c36c860511ae 0x244c0768377031a 0xabe0ef82af045e) (w 0x36c167826315fd 0x1e0c3c2845701be 0x1ae446288d10666 0x98e30280ed1226))) (q (q (w 0x3740d8801913ad 0x1efc530873b01be 0x98c05e87c71662 0x3b423b80f10c0a) (w 0x63436d82639226 0x122199c12d05e6 0x9ac199433b8032 0xddc157889704e6)) (q (w 0x6320efc1df01da 0x644139c9210db6 0x3c41a441df83be 0x1982157c1df08ee) (w 0x181407d80df01c2 0x3b44ee828d0c02 0x29e2199c27d04d6 0x246a0efc2af03be)))) (q (q (q (w 0x92c27a89c7126e 0xa9c61882cf059a 0x1b6447a8933060e 0x2484489860506ee) (w 0x63436d81df01da 0x2e2c35182ac855f 0xcca156c5b517ae 0x294601821b1dca)) (q (w 0x225c14689dd0586 0x25ac07683771226 0xa34601821a8667 0xddc489889713ba) (w 0x26fa1a4c96b01da 0xe1425880950da2 0xb3c06c87b90722 0x2ec58e82cd03ba))) (q (q (w 0x25ac44b8a1d0692 0xccc33b867d053a 0xabc0c686db04e6 0x2de4076870103be) (w 0x23ba139c18d0db6 0x8bc131433392ba 0xddc135889712c6 0xab4469426381da)) (q (w 0x1cbc25781b1145a 0x30c416782cd0176 0x2314468821b054e 0x1b6c13183051196) (w 0xddc44b891304d6 0x1c0407682af13ba 0x258c096828d031a 0xcca076c1df04e6)))))) (q (q (q (q (w 0x9cc07681910db6 0x77c49f81df031a 0x75468e40ed8866 0x77e0768816831b) (w 0x24e210dc4b318e1 0x2562131cc9308be 0x3b446d8c8f0bb6 0x290a131c93904c6)) (q (w 0x9ce1c8802d00de 0x98e5148e2304c5 0x2c72146c9390dae 0x216a156c2a70672) (w 0xc8419182b113da 0x128a157c1df091a 0x29f2199c3890716 0x35ec47b42af855e))) (q (q (w 0xc7c6bd88788693 0xabc45e81df091a 0x35fc31e41df94fa 0x11c42f642af886a) (w 0xf860aa8a4e876b 0x10ce1dc85af0b21 0x4620afc15f0f8d 0x1eb221ac0cf0992)) (q (w 0x20ca22fc5cd0b46 0xb4529448d8672 0x14060178ebc89eb 0x4aa2edc6870b35) (w 0x1222f6c6ad0d56 0x26e41e783bd03d2 0x31e406482d108d6 0x3ec07f8333002e)))) (q (q (q (w 0x3b4297831d01c2 0x1e7c39785490646 0x1f1438d873d0e4a 0x5844b5891308ae) (w 0x19c2199c1910a8a 0x934659409d813a 0x2cb21e7c6c90d9e 0x1806250849f01ce)) (q (w 0x2acc24f80e51bf9 0xef4251460588c6 0x2c144e6879f01ca 0x195623186050a4e) (w 0x2b32330c4b3196d 0x12dc65b46a384a6 0x1bb435380728da3 0x13140d288608dcb))) (q (q (w 0x1f411282368e03 0x123e315848e846f 0x196a39fcd7b106d 0x53a3abc3e7087e) (w 0x148425247d381a2 0x1ed65a987b48faf 0x28323e7c6970f9d 0x33723fac27b04d2)) (q (w 0x37242d382d104ae 0x20c5f4480f83d2 0x20a62d98dae903b 0x3432419c0b51935) (w 0x845807e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,572019280787808280),(8,14942159955973048942596),(9,2064508),(34,653663775507530689626870317060),(35,9740205143287027277828),(36,9740205152083120300036),(38,8154023897059201384501),(39,8892235968219786322073),(41,8523808833),(42,900821091886612632),(44,10323059698186064803007398237336947566836132839428),(51,69826572361793),(54,14942214005766452543494),(57,139653010686105),(61,1126002723126517919),(62,869290396399935622),(71,66498742336049359281397801),(72,463926291855884326),(73,1825629815405912092242252031639556),(74,255039224581520290294152691716),(75,65288783381669163500552242),(78,549493036112060435),(109,382823562593116179),(113,1026937271796375576),(116,10256777031044749778962),(118,5704785945),(119,9297920205607601184797),(131,106115691405438),(132,4464612024227000295492),(145,10404391531424638001170),(155,14966554779),(159,46732801245209),(161,3837377677627759034389),(162,16040943845),(163,6862909458232288379020),(173,69823149367323),(175,52230963503135),(178,277332120402588647808542720046),(179,572024229395619902),(180,1026919679476400187),(181,3570132465858263811203232050970677),(182,122610177753243),(184,9408947495606859382950),(187,7416487432919978786868),(189,4612154448320548937796),(192,184663529318678545),(195,69823149383711),(198,119989614136321549866778630),(219,1008876142029611073),(220,14610172621787475607558),(223,144294678971646624732074253445688142643204),(237,12147916851),(239,138550008356889),(241,98531918798011668768522248),(248,10847144907794660253730),(249,136904701427880),(250,99516071190556),(264,16980582526),(265,1085478024068276377),(267,9150449851205470584980),(268,572024226845114394),(269,9408947486809692741830),(272,49515893028487522547644576202355933219),(275,837753101963665432),(280,193138595286295528811232698377),(283,58337570657900681810362502),(285,572017631654559769),(289,8412616125850737549482),(291,1062962223612510365),(296,16980123774),(300,9999654948),(301,4464621033075656900646),(302,9372054006909886062790),(305,1134973081157435417),(306,4169459613798752444461),(311,31435650401693764931584017),(313,1080987070368391303),(320,815244451554738204),(322,58337570675921678262050950),(323,468418894219214865),(324,1085473624947933318),(326,1148483880039546905),(327,14647012061241271173124),(332,130857387614409),(333,9076766467046702309459),(342,47833118367769),(343,311994743918519630106273644550),(345,75566940577960761782386868),(347,1139548159443837101),(352,7969952814327645249689),(367,8892235966570518880409),(371,9187491964736656031880),(373,1053966022695166087),(380,42374213577169033840686215346713395232),(381,104466155389082),(384,14499438098204019703812),(385,1067482316853887130),(409,2555893124389703650842717131579408),(413,9740205152084529643529),(414,153826074712310752356334116195437035700228),(415,549490837693325338),(419,815249399290175517),(420,9298118379386583351354),(425,17282012691426659095524608977703845892),(429,572019282398683227),(438,572019279244156969),(442,1139531116745236628),(444,463918593730748441),(445,549493036313624595),(450,67),(455,1613958),(456,199),(457,1728646),(462,20272836556409838738393102458462478342),(463,2150185509078721673959301611405318),(465,53331481894944),(467,11953868503918762827780),(468,11953940561512800755716),(472,116561924391109),(473,125358017413317),(474,1013428127954018461),(477,179226167279687),(478,179227241021511),(479,179227241136199),(481,1058448728716058778),(482,15436677319),(483,15436792007),(487,21103725730898245409430911948840632326),(490,815249391236620296),(495,8744612477683476152461),(496,34636696854536),(497,468400752277372933),(501,55616823449442165161705504),(502,8523849836),(503,138550947881005),(506,1139548160047816861),(507,14942340130748496445506),(508,57181517660167),(509,1679494),(512,1582186419313723367543556622385158),(513,1794182),(514,1925254),(516,128657491853447),(522,1416251145683230387555718943855657895103545350),(524,990912329042010260),(525,10470006837),(532,2576128491667288936085706539925510),(534,1393938149156030701489274671420268841783050244),(535,959377232891158662),(536,1139548158436941981),(537,4464575990481239482406),(538,68009936495060139323367560),(539,1080978823225868432),(540,1026887243077804068),(541,1144037465621479582),(542,1080995317913796782),(546,18445188629502782599727253331441336326),(551,12396644407632368042000),(552,12396716465226405969936),(553,1744450644276205706123557501714436),(554,193138594917351635189179219972),(555,14794640053176776130566),(556,1080987069898653896),(557,69827377897573),(558,47830903496724),(559,126459139006569),(567,14647120165776485146642),(570,631424986976058851116046663832),(572,837765198806908986),(576,71939019177761330239701044),(578,123315045777652445849600045),(582,56629211389993),(583,508965588745117766),(589,31435871780660140518457367),(596,999917878962077846),(597,14361501719),(599,193138595101796555179694358532),(615,7951016559677420304303939402465326),(626,990910679573217414),(627,572019281593294921),(629,118477608307068424572575750),(630,999917878962077875),(633,3726467505963193909283),(634,12349415559),(638,139103053717600),(640,972878684850651271),(641,138550008930369),(648,1067482317055287474),(650,8523364146487770816665),(651,4169450606599229481008),(660,65300799957380229853090809848243732484),(661,47834460577823),(662,34636696854548),(663,12913288357382577635358),(664,13503584176538450182190),(666,696387),(668,1008928926708973726),(669,13503521126143666995246),(670,1144036915530088606),(677,3726625148993387438105),(680,51682885648409),(687,14905446649199623692322),(699,132506520682669),(718,51682885672985),(722,486445391383535689),(723,60480052568105),(725,4685981958111478079561),(735,68916889258320926084333709),(738,4169459609948582707241),(742,1867876),(744,250093812170447533423001124868),(748,32644834507272615476240421),(749,140203236311206),(757,481942341511651369),(758,139105066533019),(768,30831076779917153740898320),(769,2271899778577775274351287710793772),(770,2069038538597128882140475176304644),(773,139103993372892),(786,572019281996062758),(791,4169450608248966471721),(796,454910296507883556),(798,13503584177088541573166),(799,8523309078),(800,544994935452770340),(802,1148547113099509926),(803,1139539910891774092),(804,1144046262788374702),(805,8191322758108935512214),(810,1416241616779690773762605192223672119733567492),(815,2089281329887582030424830080393236),(816,1013430876867567812),(817,486445391383207977),(831,17114832992),(832,16712130686),(833,120960776315014),(834,626473226818980379858994307229),(840,5704687635),(849,2555776748051376657557813001846790),(850,120897231099483473150951482),(852,3800452665382795550758),(856,1148548761561784510),(861,47834460299289),(863,262474119257666047147497807938),(866,314468205850267247214774861862),(872,1121517267924459716),(882,1139548711145701529),(885,18610835004355367077211853694760435716),(891,69214840559622347399938068),(896,4624946529149186202891307931902100),(898,17114603640),(901,5839167556),(902,14352044320389790793794),(903,139653010940059),(904,118779396932024072482635780),(905,95668115996806),(906,14647012050793696116740),(907,14794586003383372529668),(908,14794766178158820032578),(909,14610172612439680614406),(910,193140408490553001469529890820),(911,15089787958356128956422),(914,3252489),(915,3350793),(917,3219725),(918,14351918195407746891782),(919,14462598659850004201478),(920,4460688068078809726915169061851819083729092626),(921,1460496911638618596537382763282436),(922,119688305279868843976245306),(923,149741523498488979248837703033949887004678),(924,10219793473103403728900),(925,116558433640501),(926,3252501),(927,7859155248046590361624),(929,3252503),(931,3350807),(932,18777536198221792675459945463086825478),(933,3219739),(934,31433584114150981452881941),(936,3350811),(937,563009334029361188),(939,497711744852530023226852311088),(941,3318049),(942,3350817),(944,3285285),(945,1338767792904755849467804898082820),(946,3350821),(948,3252519),(950,3186987),(951,3219755),(952,3285291),(954,3350827),(955,1582186420220897410657437207363590),(958,3350833),(960,3219773),(964,3350845),(968,7),(970,3219781),(971,46734747541529),(972,3318085),(973,14499618272979467206722),(975,3252551),(976,3285319),(978,463910896545333256),(979,79),(980,869292046204256390),(981,869299194036486193),(982,1884262),(983,15053020595190753755202),(986,2761029),(987,68727664844877),(988,1753174),(989,120960574455942),(990,990909028023566470),(991,4161183782),(995,4161183766),(997,990909029164671124),(998,64382089016960940734840968),(999,8389484645),(1000,1724197950976484900374946167070729),(1001,8117526758669373644940),(1003,572010484829044758),(1004,1130522268021661844),(1007,58337570662409229239976070),(1008,184661330094096389),(1009,1416263395516071695166875080784786096824303620),(1010,135802438246554),(1011,9187451444438664528022),(1014,307042983687591156904517713964),(1015,8191345281055881388189),(1018,18777495598732707710884511605890203654),(1023,7121298991500185829529),(1026,163421989087109479419942584324),(1028,1697253593662491852804),(1029,628950013665657792779689353389),(1031,2089338276640546337849174147645449),(1033,1130524467246309524),(1035,1736788),(1036,119309562454169),(1038,1947304459941199242945950717648902),(1042,69823149514799),(1044,3800358068347996520473),(1049,436896996167753753),(1053,564565947767651419570452988041),(1057,12483289155),(1058,436889297707253777),(1059,101167217746004),(1062,4464440855001540362265),(1064,117110136283164),(1073,136903493329049),(1074,10256772556582583205911),(1075,57179973951495),(1081,51683154124822),(1083,136901345616020),(1085,292768063391244305),(1086,69825498669118),(1089,1139545958205792390),(1094,4169450606598088564781),(1098,1139536612960370788),(1099,508942496181723153),(1100,46733808091174),(1105,69825901060137),(1107,3763523139640452431888),(1110,1071983719337214118),(1114,4169459613798752591917),(1115,153825908883399166913718010793817719160838),(1119,122604070346814),(1121,1139532216054325301),(1123,1474612),(1132,138546988474418),(1134,507911),(1135,572019281996005438),(1136,38387232159456451948437542),(1137,468399103009906696),(1139,572010484828979225),(1140,141570425950819764567814723265310247419908),(1145,810740300292562984),(1148,4169450606598088400937),(1149,1139548159442976812),(1150,1572928),(1152,136901748498585),(1155,61027056500783),(1156,5354813648654648176182131672875017),(1157,55531042086932),(1159,3837377684775725506565),(1161,2147688455),(1162,3579091706258489786385),(1163,1638472),(1164,463926291318808617),(1165,193138594917351632440735694852),(1166,14966071328),(1167,1260143205206608170497214324796108801478541316),(1168,1835104),(1170,1121495824964231321),(1171,982954919705794484848919207942),(1172,88521223381088),(1174,4169401049959085973529),(1176,6571802793738510381642197017845764),(1178,62128916766737),(1180,2031736),(1182,10469515323),(1188,2576145822525201603098079853150214),(1189,21103786568222931218296436754846187526),(1191,959366236700909633),(1194,954858789118541908),(1195,4685981958661636603942),(1199,572010484829167641),(1200,12885336109),(1202,101167217672250),(1203,27204003916433218269806615),(1206,1107994371125469286),(1215,10470006849),(1216,237708971094869580593655521284),(1218,46733740908581),(1223,12080619585),(1225,3837377677625946963973),(1226,46733808017427),(1230,69825498636347),(1236,69827176546363),(1240,62128917159968),(1241,51682885484566),(1242,53332152950815),(1243,508963939410526255),(1244,47834259308569),(1245,6644285478),(1247,1108016363505762406),(1248,55531042127945),(1250,7969885235041178214486),(1252,277327888387177490444472975364),(1253,572024230469525566),(1254,2150158270771006118228631549427716),(1256,12148162581),(1258,138550545711169),(1260,959367887847833753),(1261,59380608049219),(1262,508942496181854240),(1265,454910295165779973),(1266,99517144965268),(1267,117110136447129),(1269,495453140527923222),(1270,117110136520861),(1272,9076798001594171441305),(1273,53330676531217),(1274,1139548160517644445),(1275,69825498636320),(1276,2292174757820739162940200003551238),(1277,1139545959749345461),(1278,99517748387908),(1279,53332622712861),(1280,4058752127208773902383),(1281,9372067517708566831302),(1282,9076770979996407218326),(1283,8302007727800892760212),(1284,972895731307413573),(1285,172882053737953329588560583673355924799494),(1286,2150158270771006118235229424582662),(1287,837753101963763736),(1288,69827176415291),(1290,869294245227577480),(1291,833265447134036008),(1294,1523770),(1296,12550865077),(1297,106115422920857),(1298,8449581680389965529224),(1299,106115422920873),(1300,1376296),(1304,7121222428107295891592),(1305,15369674953),(1306,869289847181066376),(1308,7121258459103539544200),(1309,1966192),(1311,127008023060646),(1312,9408839395470833500310),(1313,72543814291110806080848008),(1315,68010047216041584393093256),(1316,46731727372293),(1317,138550947717149),(1318,1409068),(1320,2576128492272046993798200480104454),(1323,869299743993495686),(1324,4169419070954866581540),(1325,972888031773270150),(1327,544992186539212836),(1328,3557064724),(1329,53331682861073),(1330,1139515171880190106),(1331,1245208),(1332,12349513749),(1334,1876102),(1335,8523368657784919367830),(1337,1085498366040080493),(1338,139104396026052),(1339,139103590449325),(1343,17613995142108063862262410956039725062),(1344,16845807764),(1346,1277980),(1348,64382716206258897103798408),(1349,16980582464),(1350,68010047053911997807755400),(1354,99517144965148),(1355,10847144907794660253733),(1356,1148522920890466438),(1362,8523395679382683590806),(1363,46730989215763),(1364,4685981960860727042128),(1366,3837107435809445978117),(1367,69825297104947),(1369,51682885672982),(1370,1582191371074175674986433171587076),(1372,35738288791561),(1374,4169450606599229276177),(1375,4169450606599229415441),(1376,436871705521192977),(1377,382835108740145157),(1380,16980467941),(1381,1139531116543770772),(1382,2555776748051376657561661292544006),(1383,121506639347867),(1384,463926290177925156),(1385,409607),(1386,56629009989673),(1387,382835108740366361),(1388,12148170810),(1389,56631627399209),(1390,554002134774620196),(1391,328785314464317460),(1392,2080894),(1393,3959808041),(1394,1062962223813861533),(1395,16980598910),(1396,33853502000387877251522580),(1398,990879889488969749),(1399,66498963696978244198965396),(1400,328785314934104084),(1401,3579091736498885173317),(1402,3578997135614385790996),(1403,55531042054164),(1405,3837377677627759034388),(1406,454910296507981853),(1408,4169450604949156732964),(1409,1085480221749354653),(1410,14610298737421724516418),(1411,62128917127200),(1412,3579051196402905620505),(1414,106115020243113),(1415,5839167508),(1417,959367887847833757),(1418,544996034964398150),(1419,53331682893849),(1420,869292046472691846),(1421,463926292795432998),(1422,47832916967449),(1424,46732801245204),(1425,544991085953884196),(1426,4169432588350818648072),(1427,55528894308372),(1429,8255086612),(1430,3763460089245669244944),(1431,9187379368149975875736),(1432,382835107532316680),(1433,14161453204),(1434,3837359656632314044433),(1435,9335025395928627650713),(1436,3557081110),(1438,4169419053361002782728),(1439,12550840468),(1440,106115020169364),(1441,614085967448973804700899147924),(1442,121506505031821),(1445,4612172464368526991381),(1446,572024230469492798),(1447,7416419876731041923225),(1448,713079154663467799570886598672),(1449,3252549),(1451,9999917138),(1452,8117346601489669456017),(1453,69827377741886),(1454,53332421566534),(1455,508960089106292765),(1456,137455463710854),(1457,436883800551792660),(1459,2576128492272047016320048250077190),(1460,14361993223),(1461,905324691513983129),(1462,8255086660),(1464,47834460495901),(1465,62870636635070971071570060),(1466,900812293511520361),(1467,1338767792904755858476653420265476),(1469,135255904018567),(1471,9076793500193768792262),(1473,15369740493),(1474,572019281995743291),(1476,125907235741818),(1477,3837377677628765667349),(1478,486445941139349572),(1479,8389492819),(1481,8301940138067320078360),(1482,1360489751789420792851608668341622488193613828),(1485,76773910849008106535108666),(1486,3984965149814423920681),(1487,14499438113597450928132),(1488,4464620998986635198472),(1489,56629010014249),(1491,6346400623618463793296),(1492,2271892346101135253292025345753104),(1493,1108004270019068039),(1494,96768365756455),(1498,1108012515215065199),(1500,905332385880088645),(1501,756671265435557895),(1502,936859236700323909),(1503,1677885447),(1504,16980418604),(1506,4685981960310971211824),(1507,6107602964),(1508,67103352950434535405985812),(1509,508965588745101348),(1511,572024230469492830),(1512,869295894964731967),(1514,119687825596956837415600194),(1515,7971266780119782930207345771823140),(1517,69826572148783),(1518,10883876259756947587076),(1519,302088805383567908729929359381),(1520,69825498406943),(1525,69827175915551),(1526,106115020071065),(1527,11695532999000167858180),(1528,572010485097603098),(1529,21103969166863673719611631572235714566),(1532,6509813783),(1533,53328394526740),(1534,86321931657268),(1535,1139548160047939757),(1537,5704802324),(1538,139096677548096),(1539,105784551419031454325391380),(1540,4169419062158102487081),(1541,16174817376),(1542,1139536614504374429),(1543,2576145827664353961188406121930758),(1545,468430990793293859),(1546,8187830331),(1547,14905536726140376105006),(1548,486445941138989091),(1549,62128916791313),(1550,62128916733969),(1551,68727664943181),(1552,3837251552646923583513),(1553,14499523677043374071814),(1554,14462819353826145992710),(1555,10323015092612445390802234088533407480576980598788),(1557,828761847171620929),(1558,1260140483612286810789112826616193675690033156),(1560,3959676953),(1562,193138595692164431928665178116),(1564,53328394526728),(1565,2150158272886626212480041504374800),(1566,68727664943205),(1567,68727060865083),(1568,572024224965926932),(1569,122105640140007374858846224),(1570,8523309094),(1571,6107603012),(1573,31434395815928970195705864),(1574,40046908306449711013435598026268213301),(1575,9076798001593969721415),(1579,486447590608248900),(1582,499956736397221924),(1583,954862085438341179),(1586,17114734688),(1587,486444290798067753),(1588,563006585048506409),(1589,572024230268117079),(1590,468430989316923400),(1591,563012082606973001),(1593,117110539198617),(1595,9777152703221035737092),(1596,1769950940862922756),(1597,508963389520060457),(1598,184665178854596613),(1599,34156250072247176593457220),(1601,38387305919409498479984711),(1604,2576145827663652890332513010057222),(1605,454892702778163205),(1606,215510050996295),(1608,131954549588068),(1609,12483272769),(1610,1744450649112204177523799582883844),(1611,7859258841836089974932),(1613,436896994557108244),(1614,1126035161202991282),(1615,153824911901540238392103666090521324027908),(1617,572017632325853267),(1618,4169459613798752452653),(1620,69826371108955),(1624,17282033001073361610727133560252383248),(1625,2576170576490284032236265043787782),(1626,172882219830605574496700169146098136514566),(1627,990910679707459780),(1630,51682885673030),(1632,15973802119),(1635,9076770979996205891736),(1636,34156213156237184223019041),(1637,508960090515644448),(1638,4381515518200931488604199255318626),(1639,2089281329887581989890235014782992),(1641,572019281996062790),(1643,14160666644),(1644,53332622417945),(1645,4685981960860659884105),(1646,193138595286318047908881178633),(1647,990909030103941189),(1648,4169419053361002782758),(1650,563009334029361220),(1651,869295894963937313),(1653,14499438100403311394820),(1655,382819713698390024),(1656,118780098020886115820675078),(1657,973046562987099060803037364230),(1658,136904701427878),(1659,12147122197),(1660,81915763957768),(1662,463918596079820825),(1664,1121514519011049624),(1665,14610258190179724689414),(1666,463918595274252313),(1667,136902151151794),(1668,4990007617582793113798049062600742),(1669,1844859075298320367636),(1672,508966138500227081),(1673,5719862354967447539159380231602188),(1674,207996898847158477818741964804),(1675,1085473625216458918),(1676,127008023036070),(1677,3984965149812410720297),(1679,17114816570),(1680,436871705521209361),(1681,53331682893845),(1682,62128917299273),(1683,69825498669088),(1684,486445941139071012),(1685,18777556473198315224145453590945931270),(1687,454892702174224403),(1688,68726725189652),(1689,16845856892),(1690,75565981279679744934830142),(1691,69827176415297),(1692,508963389520125997),(1693,1139515171880214682),(1694,138551350435869),(1696,69822948098070),(1697,16711024704),(1699,970583378695953346030236467206),(1701,17114800224),(1703,17114800252),(1705,572025879736934462),(1707,864776898751234107),(1708,69827377872990),(1711,436900845800628241),(1713,12349513786),(1715,815249391236620310),(1716,8449581680390569533588),(1718,99516339626008),(1719,99516339626068),(1720,139104126631980),(1722,12550840341),(1723,119988322805682997972582406),(1724,328785314934104086),(1725,117110539198621),(1726,986392784549593245),(1728,12147916858),(1729,69827176415279),(1730,3984965149813551734804),(1731,4464598510128509558804),(1734,21103786607843360405955800021114101766),(1735,5704458259),(1736,3837377677625947004933),(1737,3984965149811403948052),(1739,102816686710932),(1741,4612194982366663966756),(1743,572025878663061566),(1746,47832916992025),(1749,1764762774113387491315339862605828),(1752,31433842382079912317231127),(1753,101167217746073),(1755,102816686710805),(1756,572004985794371609),(1758,2550341651),(1759,990879888884989980),(1761,27490341003283),(1762,3837377660033761067016),(1764,56629009915926),(1766,1582206226354241226135316910358532),(1767,117108257234972),(1768,1062975420369567944),(1769,3726467505962992566307),(1770,101167217713180),(1771,959369537316626589),(1775,139104060407995),(1776,4685981958111276752918),(1780,3984965149811403989012),(1781,7121298997547969519769),(1782,53332622417941),(1783,572019281996062761),(1784,959372835650158745),(1785,106115020243097),(1786,1582191372283101476581165808877572),(1787,9187478466035421749398),(1788,463922444504834121),(1789,7121298991500185804953),(1791,15089995133836471926812),(1793,139103053717532),(1794,139104127590444),(1798,1139536614571597997),(1800,990910679707459718),(1801,4169450604950028886052),(1803,1058471818326024362),(1806,9224480051020600803506),(1809,16911966261),(1810,140203773485158),(1811,136902486589542),(1812,16845856894),(1813,12885925941),(1815,129207985799341),(1820,121510330073116),(1821,1135023659967586357),(1822,9335119983065339117739),(1825,4169459609948582846505),(1826,42208120937321059761590064915854639254),(1827,64080448024509075166568596),(1828,10469515317),(1831,86321931657300),(1838,12483723329),(1840,626466878703895658916027277460),(1844,468429892288585764),(1849,125357748953229),(1859,46857112471322310882193662088403124243),(1861,12482781213),(1862,16911966237),(1863,9335038892430503157908),(1865,436900846740611145),(1869,12080128045),(1870,6308945927),(1873,117656267792451),(1874,423386199232077855),(1875,117656267792479),(1883,97926681120450758465617924),(1887,69218973125754597615673497),(1896,4685936917165657014311),(1898,454910296507981865),(1905,14499438113598524669956),(1909,55531176370253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2424c69b0ce1 0x9ec102484f8d42 0x164a020c04110b3 0x2a5a319c63303ce) (w 0x102434141fb83f6 0x1fec18e88308d07 0x574074485b9006 0xf6242ec2d1059a)) (q (w 0x1cbc22083010076 0x28a2430cb35141a 0x5b2434c0a5164e 0x414256416d89e2) (w 0x12cc50341058216 0x394430486d88e2 0x156c4dd82d104ae 0x164c291866d0aba))) (q (q (w 0xee4354843316ba 0x81a219c5c703d2 0x63c01e8549011a 0x1aa647188e88b27) (w 0x52a430c0cd029d 0x5e42a2486f846e 0x221e644826490e3 0x3ea445c24b114d)) (q (w 0x33aa0bac0df02ea 0xef4596879d03ca 0x19bc2358df483cb 0x3f401b81e50946) (w 0x3840c0817515be 0x14b40ab89b283cb 0x1c7a0abc0df01f6 0x14942228549031e)))) (q (q (q (w 0x224e29d87dd0a3a 0xdb244ec6a11421 0x17dc47c436d86aa 0x1c7c0be85488bef) (w 0x1974298827b0fba 0x1fd4267489f8cae 0x27e444f85f50f36 0x227e34c86bc899f)) (q (w 0x11523eec7270fb9 0x3f416880b90152 0x228661c829f1a42 0x229623884b90921) (w 0x8dc11281390489 0xa44124407d80fa 0x49453242378c2a 0x1bbc36b8072848b))) (q (q (w 0xaec56181be8c2b 0x36c3668aaf0d3a 0x14945b189b10202 0x2c8206dcbc702fa) (w 0x22a632c81bf8466 0x22a431a81bf0829 0x1efa06dcbc701b6 0x63458241bf83e2)) (q (w 0x22ae0c68bca9153 0x2832457c4cd1d7d 0x34c2455c71b1156 0x17bc5a588b18bde) (w 0x22ee30789f49167 0x17944e648bd8d0a 0x113413d865c9197 0x12a445f883491a3))))) (q (q (q (q (w 0x2c7440d84b30dd2 0x3a1a45fc033005e 0x1c543a580a901ba 0x8c1ac878d0f16) (w 0x237c41a478b900e 0x235634586890f5a 0x102246fc3190fed 0xbf46be85111c7a)) (q (w 0x20aa288c07713ea 0x205c03388e98de2 0x15d62ba882291df 0x209a478c19f1509) (w 0x188c20449038b3e 0x248e18288fc921b 0x1fca495ccc1104d 0x16a4415492f841a))) (q (q (w 0x235441549378f5a 0x11e417f86f3066e 0x1fec194830f1062 0x229472780cf150a) (w 0x1cc387843b09d2 0x19dc33986890a32 0xcc0178a050952 0x11dc03b807500de)) (q (w 0x200c36e8830927f 0x22f24a0c31b0652 0x1a9c526867d0cea 0x216c18c8b3706ea) (w 0x334088819f11fa 0x22f63fd802d005e 0x1fec45e89411509 0x2d143238408917b)))) (q (q (q (w 0x24324a0c06f0a0a 0x24364a08ddf0c1e 0x208c5938a310fe5 0x293448684f71c1a) (w 0x4b4018802d064a 0x14041c08110921b 0xca4418890d014a 0x227423c802d005e)) (q (w 0xe0603a806f00ee 0x2a14066819f0221 0x20d403985210702 0xb401787fb117a) (w 0xe0649f881b1242 0x22f6248867d13d9 0xc2c23c8ad90785 0x4ec41885030812))) (q (q (w 0x22f4284850709f2 0x44416c88fd035a 0xbc1c080cf0a02 0x1dc03a806f005a) (w 0xf0e36c882a8703 0xce4418850393ba 0x23f41618ad90616 0x2ff428082dd0fe6)) (q (w 0x1bc0b981ad056a 0x206a45ec07300ea 0x27fc28c8b0f0952 0x4440528bfd150a) (w 0xb401788fd117a 0xe0440b89210066 0x27142a248bd856a 0x24fe019802f161e)))))) (q (q (q (q (q (w 0x45c2808173014a 0xb401788bd05b2 0x22f61c088171242 0x361c4ca818d17a9) (w 0x201c40880230736 0x20ac2bb88de9283 0x20341cd8b071046 0x23f4385839507ca)) (q (w 0x2a14254819f1036 0x15240618519087e 0xbc0b9893f0a8a 0x1fec4908033005a) (w 0x250e1c08817117a 0x6dc5f58d830801 0x1a242a188350116 0x118425481050a32))) (q (q (w 0x2c3c23e8b2b1036 0xcc4088023127e 0x45c40b80f11242 0x44406b812d014a) (w 0x22f4016802f1286 0x91c20440d78702 0x3834606861f045a 0x7144118a4d0c16)) (q (w 0x41603b87f310d2 0x6de2e186f31055 0x34d4116c3370fc9 0x1dc44e84790ce6) (w 0x208a123c07500de 0x160c2f086110ad6 0x20ac16686651bbe 0x2abc36686cf1062)))) (q (q (q (w 0x11e41168b5b11aa 0x1eb441a870f113a 0x32dc3458689072a 0x1dc03a806f140a) (w 0xcc01784a90a32 0xe060a48a84845b 0x4a405a8d3b0ff5 0x18a2c1c075150a)) (q (w 0x10ae21584090c1e 0xd2c34d85290e5d 0x2ec40388110046 0x1fec36e88311b02) (w 0x3b44018ae1017a 0x1af460f88ca8697 0xd2c58e86690552 0x8c373882b183a))) (q (q (w 0x118c07088071022 0x146c29180ab0176 0x148457086dd1062 0x3b44018b0f0b3a) (w 0xd2e06b8a671242 0xbfc0948acf0831 0xc5c23c8ad906be 0x1dc03a806f025a)) (q (w 0x14a659984908833 0xb440f48b410fe5 0x19143d682c3053a 0x14a428384f90812) (w 0x1b744188419150a 0x299c07080330062 0x1d41a5895501ae 0x111220cc06f00ee))))) (q (q (q (q (w 0x141c2c584090b92 0x12441688c6b09de 0x199c23482ff150a 0xcdc0c284610cde) (w 0x150c250847915b2 0x1f5c1ab835513ee 0x20d4290899d11ce 0x248440380230832)) (q (w 0x255406b8a6701c2 0x1bc03b80750696 0x18a42c5892a8833 0x128433384ef98d6) (w 0xa7c16885210fae 0x1a1c5bd460b81c2 0x2a1427c8490917b 0xdd423988310652))) (q (q (w 0x208c1d7849688e7 0x1af454285ef0a0e 0x102436e88310652 0xcc018864508e6) (w 0x255445e86431056 0x1bc03b80750696 0x10643fd860b15c2 0xebe49080d714ce)) (q (w 0x2b34239c9f914c5 0x1b7441883110d2e 0x199c25085230a36 0x22f4321882b075e) (w 0x94c40388110046 0x3694070829f05a2 0x10643fd860b15c2 0x248406b8a671006)))) (q (q (q (w 0x124605c8c8a875f 0x20343c58a251046 0x12841dc85230a36 0x94c019802d1372) (w 0xa7c16881ed1b4a 0x5c38a43b981c2 0x63c3c680fb01fe 0x20440118acd06b2)) (q (w 0x5f42a2478b900e 0xee4235878b02c2 0x20cc36e88310622 0x2b841d787ad03da) (w 0x369416882530c16 0x200c20c87fb053e 0x35c53380e11242 0x1dc03a834b12aa))) (q (q (w 0x2c1c1e143af80de 0x1154199871d1062 0x369405482d10682 0x26d44038811053e) (w 0x3ec07f801715c2 0x160a1dcc0e10322 0xccc41883750a22 0xce41a0847915b2)) (q (w 0x1dc03a806f066e 0xddc125872e8667 0x1fec19982d3173e 0x5c28d80870772) (w 0x3ec07f85450a92 0xebc0c889b513ee 0x8c070834b12aa 0x1d403788071022))))))) (q (q (q (q (q (q (w 0x35c533892100ee 0x10ec27481488667 0x2ccc256434b8e1e 0x5cc03a834b0d12) (w 0x14642a28185150a 0x299c019802f0952 0x1e5a1d7c92101ae 0x2814256881708c2)) (q (w 0xd2a1dcc033005e 0xebc3fd83b90d12 0x15140b98185150a 0xccc40d84a90a32) (w 0x248403a8033005e 0x8b2199c0d714ce 0x206c254843b09d2 0xcc01788350c16))) (q (q (w 0x35c533892100ea 0xebe34483b8845b 0x202417a846b0145 0x20c00c8191159a) (w 0x3f407d82530362 0x3840ab8da505a2 0x8b436183af1036 0x1fec06a829f14c2)) (q (w 0x299c49088110046 0x2a12051c0a501ae 0x29464d8b0f1ade 0x331c66b8816845b) (w 0x294019802f140a 0x11f4274824685eb 0x35bc41a870f0876 0x61417a8a850d12)))) (q (q (q (w 0x206c25485190a8a 0xbc05280a3045a 0x299c49080750066 0x267450e40a381ae) (w 0x1abc35a8835045b 0x1adc3ec8408848f 0x26742ce847912aa 0x1dc03a806f0a42)) (q (w 0x19cc256881b048e 0x91e0198679005e 0x287418882c30ff5 0x2b8457386b31062) (w 0x28c199867b048e 0x28e49080d714ce 0x19bc33384ef05a1 0x38429087d70942))) (q (q (w 0x91e2ed882681af 0x15aa17ac0330062 0x2452199c6410042 0x5c39943af831e) (w 0x201c011852d07c2 0x1fec5a088028773 0x3ec53083c38322 0xf0a20cc0170032)) (q (w 0x106407e80ff0172 0x1fcc1d783b91012 0xf2417a81e903da 0x11ac49080d715c2) (w 0x2c7407082d104a6 0x179426743b98cde 0x1fcc41581e90b86 0x1fec5268a390dce))))) (q (q (q (q (w 0x20c435e8311090a 0x64440183590dba 0x2b84018802d100e 0x8c22b878f0e3e) (w 0x1221acc81104a6 0x3ec07f801708aa 0x8c396872106b2 0xf0e12988071022)) (q (w 0x1522267c5b50cb5 0x63c07f84ef810e 0xb441dc85230786 0x199c2358469163a) (w 0x35c1e480e10cde 0x77c47e43b99242 0xa7c3fd8d1714ea 0x20ac1d682d10aee))) (q (q (w 0x16a422f85850fe6 0x77e2bf80310b62 0x126426e8a3309b1 0x13ba1d6c68d0146) (w 0x94c38e83c3831e 0x13ba22fc3c91022 0x95c404878b09d6 0xaa415582a718f2)) (q (w 0x106422f82d113d6 0xeb4411880f0fe6 0x201c408802303be 0x128429189b901ae) (w 0x126426e84d90772 0x299c070868d0146 0x35c57082f51242 0x8c20efc92114ce)))) (q (q (q (w 0xbd2118c8071022 0xf0c40442f583de 0x8c43f982f50832 0x2c7416982a90556) (w 0x148c06b8ae103be 0x126426e83b90942 0x299c070868d0146 0xb5c6eb41df9242)) (q (w 0x8c615387fb08f2 0x1d40378b1d1b4a 0xa7c11842f580ee 0x8c603b807500de) (w 0x94c1ac869b1599 0x8c17a823105a2 0x146c29180e11022 0x200c36e8831031e))) (q (q (w 0x6145428ae10322 0x94c0f48b2c8463 0xbd60708b1d05a2 0x1fcc45087fb03b6) (w 0x77c07f818f0462 0xee44dc84a10a46 0x136407088071022 0x126426e80d70792)) (q (w 0x2484533868d0146 0xb4418886a283b7 0x1b7414f8da51062 0x6446b788030ff6) (w 0x55c07d8a85031e 0x2b840ed80a51936 0x38426c847701ae 0x1a3440880230932)))))) (q (q (q (q (q (w 0x35e53380a31242 0x640d8818d03b1 0x2d4409f80fd0fa2 0xfb45f88485065a) (w 0x6444038acd023a 0x1d3c38d871f030a 0x1d7c22b87850eb2 0x63c01182530e5a)) (q (w 0x76e6c7817d1022 0x78422a8cf10fc1 0x1fec5268a390fe6 0x363c0ed8311062a) (w 0x200c018802d100e 0x8c129872f0322 0x76e0c7881102fa 0xcea0efc63f04a1))) (q (q (w 0x2d4407e8a610fa2 0x1cb439084570eb2 0x77c19788110046 0x12d440b81db1062) (w 0x35c40d80a30792 0x1e140c281911006 0x8c0be825308ae 0x20444908a67031e)) (q (w 0xafc0b6864a83b7 0x28e416b8ba71bae 0xcc018802d005e 0x11dc6b7847100de) (w 0x12c42ed834a82db 0x1fcc0f488270d16 0xc40178d6f02da 0x200c0b980750066)))) (q (q (q (w 0x24840c28a850322 0x77e40d847108ee 0x201c40880431141 0x7b468c88268463) (w 0x3f405c80a91012 0x5f40c780330062 0x137c0ef87fb1036 0x1a3406b82530146)) (q (w 0x299c16782d103b6 0xc44418432f9242 0x8c36186dd159a 0x1bfa19dc8031022) (w 0x293411484091606 0xbf46be8831064e 0xd6633b86730a22 0x11041cc85fb082d))) (q (q (w 0x7646ac8637141a 0x8ac02b822f0662 0xbec20384e10296 0xd2c387843b0912) (w 0x11e41ac84b10a32 0x7ec19d88350c7e 0x3e401c8a610362 0x1fec11887f3065e)) (q (w 0x203426f847103be 0x1e143af876b03b6 0x94c22b872d00da 0xbc16782d1066e) (w 0xcc40388110046 0x1a3403b807500de 0x5cc06b881b0146 0x2a140c8817d031e))))) (q (q (q (q (w 0x15e4908a67030a 0xbec031823d0af5 0x122c1fe84790296 0x10ec411834f0912) (w 0x63441a834b0e1e 0x2044011871b0676 0x1dc03a806f100e 0xb451a41d9866e)) (q (w 0x2dd410241db8062 0xc9c52681db0fe6 0xd5457086dd1062 0x200c16581d9049a) (w 0x12d45338a6101ba 0x76605180d71036 0x201c40881cb1235 0x170411a865c83b7))) (q (q (w 0xa2c41587f7088e 0x1fcc106825f052e 0xb40ec87bf03b6 0x5f40c781730062) (w 0x61454281911006 0x3cc53080f71242 0x12d44068a6700ae 0x76606b881b0146)) (q (w 0xf6c1eb85411da1 0x20443df80950042 0x1fca010c18f100e 0xd3c667847906b2) (w 0x16bc010833706aa 0x1a2c34487ad106a 0x12d440681d90962 0x201c408802f08e2)))) (q (q (q (w 0x1dc03a806f0066 0x35c40d80a30d1a 0x24840c28a85031e 0x15c0798a6101ee) (w 0x1bdc411402194ce 0x1c6c3d1818d0776 0x8c41a83550e3e 0x7661e488071022)) (q (w 0x20c41938a351499 0x77e018802d0dba 0x1fcc17787ab0409 0x8c651f882683f7) (w 0xc40fd81df03b2 0xad406b881b0d1a 0x24da0ecc33714c2 0x8f61068a3f052e))) (q (q (w 0x201c0118d770fe6 0x8c2129c031005a 0x20aa177c0310b52 0x2b84177832f8dce) (w 0x764129871b06aa 0x206c40880230596 0x299c53080dd01ae 0xc4016823c83b3)) (q (w 0xb414b820c847b 0x8d406d42538062 0xa2c0ef87f7106a 0x8f4129882b041a) (w 0x7643df81db0fe6 0x2984010881709be 0xb440388110046 0x206c051868d0062)))))))) (q (q (q (q (q (q (q (w 0x5f40c7817301ae 0x3cc49081911006 0x86533805701ee 0x36e01680311429) (w 0x76601885b10461 0xeec2c8866b08f9 0x814126871f0f46 0x20440118ad503d2)) (q (w 0x36c3f981d90462 0xc41e484b5102e 0x63c06b881b0146 0x24840c8880302fa) (w 0x299c02b80f701e6 0x2d0a02bc0210ff6 0x34428387d3084a 0x52459f812a81b7))) (q (q (w 0x1eb2095c0d100ea 0x17bc3ed863d0b4e 0x1af4036889d0c8a 0x1a6c57185190696) (w 0xbc33b8ad90962 0xcc01888110046 0x208c4f685c900ea 0x11c403780631c5e)) (q (w 0x142441880d11036 0x18c6bd814680c7 0x1d4204812b090e 0x1fcc068817d031e) (w 0x36c06b881b02da 0x61454280a309be 0x299c49081911006 0xb0a031c68d02e6)))) (q (q (q (w 0x52427880db8c96 0x34403184f90257 0x1fec02b84df08e2 0x5cc0c28a850042) (w 0x24843468033005e 0x35c40d8a670146 0xbc068812a8043 0x293202bc4710066)) (q (w 0x111c354882b046e 0x31f407f83db0892 0x2d043f98b750086 0x20445a183950766) (w 0x299c490868d100e 0x1bc0308a85101a 0x12d4018805480c3 0x29457887f305ae))) (q (q (w 0x2034010805700c2 0x35c40d80a3096a 0x80a02aca6707fa 0x10c42687a51116) (w 0x2b6439e81b880af 0x744f680c9186a 0xf5c06e844900ae 0x2bc407f8c3907b6)) (q (w 0x2d043f98b750086 0x4b40688b43072a 0x204401180550356 0x1a3403a806f100e) (w 0x11dc0108a671242 0x206c05184b5101a 0x360202ac2b501ae 0x11d202bc3770672))))) (q (q (q (q (w 0xce45708d1f0d12 0x85a030c033068a 0x29402b825f041a 0x1a34018802d0202) (w 0x24ba02bc8fd14ce 0x15c018802d0086 0x206c05184b5101a 0x841bb825f01ae)) (q (w 0x23f403088fd14ce 0x15606b881b00aa 0x15424484e901b5 0x28c2388033005e) (w 0x36a02ac0d71036 0x15e24485450a32 0x10ec66581711055 0xbc34584b10a32))) (q (q (w 0x248403a80330062 0x332c197406188e2 0xbc25885190876 0x11c449080750066) (w 0xb5c57887f280c7 0x19dc16182bd014a 0x20340108a6700c6 0x35c40d80a3096a)) (q (w 0xd1432f406380aa 0x1a241618835014a 0x32640388110cee 0x2a140688d7b15dd) (w 0x324258851919b2 0xcc01780610f5a 0x15c238892100ea 0x299c4908033005e)))) (q (q (q (w 0x12d440684710042 0x15406b881b0146 0x1bc03181af11fa 0xa44120405580ea) (w 0x102441586090452 0x15e27c8507160e 0x2b9412082290811 0x146441587ef0522)) (q (w 0x18602b8545160e 0xa445ba85171055 0x18e406825f0516 0x1bc03b806108f1) (w 0x28c25a880d00ea 0x18649080d71036 0x2d0c33b813d0605 0x90c66585190962))) (q (q (w 0x8a4306882b047e 0x2484019802f0c12 0x326406881b08e2 0x1a243d68cdb1069) (w 0x332c28c84b10d16 0x1fba06dc033005e 0x20ac30d8409123a 0x178403180c901b6)) (q (w 0x11e4526805700c2 0x1bc42d8311064e 0x11c4346807700ea 0x206c05184b5101a) (w 0x20c41948a8501ae 0x12c202bc9210ff6 0x15402b40618d12 0x19cc72240578042)))))) (q (q (q (q (q (w 0xcc01786d90d82 0x1bcc1b5406380ea 0x12c423c86890fca 0x2a140948519061e) (w 0x18c27b85090a8a 0xcc0178b071056 0x248403b807500de 0x28c25a880d08e2)) (q (w 0x2b2a031c0d71036 0x208c1d981d104b2 0x185c30887f70812 0x36c41586190c0e) (w 0x248402b80630bc2 0x12d440684710042 0x1fec06b881b0146 0x2ef423d405580aa))) (q (q (w 0x27f202bc033005a 0x12c433b83e7072a 0xb4017805708c2 0x152421f85190066) (w 0x8406b881b0a8a 0x205c34680a309be 0x120a02bc92100aa 0xcc01685491772)) (q (w 0x137c02b87fb017a 0x1a340108055102e 0x8653380a31242 0x19bc14e89d108f9) (w 0x156010829f0ff6 0x1fea02bcd7b1509 0x18e010829f19ee 0xfc365863b1011)))) (q (q (q (w 0x3ec08082c90072 0x32615582a90cd2 0x18c064818500ad 0x12c4406868b0f5a) (w 0x1544aa8471096a 0xcc01785190a4a 0x206c53380a31242 0x11e414f87fb01ae)) (q (w 0x1bc03b8021054e 0x12d44aa405580ea 0xe400d880d08fe 0x1dc03a806f01fa) (w 0x2cc02b89548193 0xebc40480c90176 0x360c36683570592 0x299c051892100aa))) (q (q (w 0x19bc33480d71036 0xa7c3fd82ab0552 0x1dc01082a708f2 0x255202ac07500de) (w 0x1acc031847d193a 0x11e402a8ae10d12 0x8414e866f054e 0x1d403780d71036)) (q (w 0xb64162402180ee 0x15e0108055819e 0x18e27c85070811 0x178422382790cb9) (w 0x1a9c36c86c11056 0xc2c18488311c72 0x1fcc5ba8d8111fa 0x33c05184cd101a))))) (q (q (q (q (w 0x15c490802100e6 0x15e01080cf13ca 0xecc565810b0411 0x2ffc30786230812) (w 0x1974446825f149a 0x178441584470b82 0x1a9c46186c10db2 0x20344908031005a)) (q (w 0x15c3fd80a3099a 0x216c010807311fa 0x10cc12340bb80ae 0x204401180bb0fe6) (w 0x24840198031100e 0x12e440d84cd101a 0x2ee01080730146 0x53c3f7805f0811))) (q (q (w 0x1484570864500c6 0x32601980310a32 0x52402f81270811 0x2ed2031c063029e) (w 0xbf434a86c90cee 0x1ad411488351736 0x209c06480630c8a 0x1f3417187f30866)) (q (w 0x11e452680cd033e 0xca41888327150a 0xb440388110046 0x1d403780330062) (w 0x1334406892100ee 0x28c01084b91036 0x32605d80570ff6 0x11e44fa8e8f0855)))) (q (q (q (w 0x20d40a4899d0bda 0x67c36e850910c2 0x1dc03a806f019a 0x14842238c0481af) (w 0x11e44868ded1a46 0x1bc06b8a85061e 0x2034490807700ea 0x8425c881b099a)) (q (w 0xdbc02b87fb0146 0x15e06488310176 0x2ee1fa8ac90811 0x146c38c86a50739) (w 0x201c40880230a42 0x115413082008193 0x151413780e70802 0x17ac77580c91566))) (q (q (w 0x31405880bb1046 0x71423c8a611d1e 0x17b43f981b7061a 0xbc0878ba705c6) (w 0xb440388110046 0x248403b807500de 0xdbc35c881701e2 0x15c5428021033e)) (q (w 0x29458740c98fee 0x15c40b80c901af 0x20d4356822c8193 0x2ee60686dd0176) (w 0x36e018802d1461 0x8041018085008d 0x8c392871503c2 0x2141014129900e))))))) (q (q (q (q (q (q (w 0x2674128412b8402 0x2c409487830662 0x1fcc0db8b27039a 0x2ec41189e301b6) (w 0x205c01080f11242 0xf24542836f0d72 0x28c346849909ae 0x324117829f00ae)) (q (w 0x2ff416c810e8177 0x67c016802f0ff6 0x293430f8dd08193 0x4140e288230a16) (w 0x130402b87f310d2 0x3240528a610146 0xbc087820f0042 0x840cf8031005a))) (q (q (w 0x5b64568826828f 0x8042e281e90c52 0x39843fb81c504e2 0xcc01886f31056) (w 0x208c5ba810b033e 0x51c17187f31daa 0x15c40b80c91242 0x8405184c1101a)) (q (w 0x8406480bb1036 0x1b4c2ef40bb950a 0x191c114814105f6 0x1024307892308f2) (w 0x1d403784fb0a16 0x377a0a0c6a700ee 0x11e474784090c1e 0x5040a7805f1246)))) (q (q (q (w 0x1cc03b807500de 0xbc08782dd0ff6 0x1fec46f8021005a 0xbc08788fd05ba) (w 0x25b20a3c021005a 0x19dc56c833915aa 0x1fcc17682c3053a 0xb4017810f028e)) (q (w 0x23f401080330062 0x4ec17d41478d1a 0x4ee30782291bbe 0x49c36083df0299) (w 0x10c409d840909f6 0x4ee19b833908f2 0x1d403787f30a06 0x23f403986a700ee))) (q (q (w 0x536010814702e6 0x1dc03a806f0275 0x51c47e80730d4e 0xb40a683eb0042) (w 0x4340b988fd0062 0x4ee0518021028e 0x9b43fd82810fe5 0x5361bb8319060e)) (q (w 0x11e46cb83190ff5 0x4ec3fb814d0672 0x1bc0a38173021a 0x84051807700ea) (w 0x4ee05d88fd150a 0x208c4a08b6b1019 0x20ac0a08bff020a 0x1cc35380310db2))))) (q (q (q (q (w 0x205c5e380a30216 0xc645268a6100ae 0x23f40108bfd014a 0x2ee54280bb0276) (w 0x2b640108bfd0585 0x23f41858e2b0ff6 0x41654280bb1062 0x4a2085c91d0961)) (q (w 0x135c1e483a90b7a 0x27340f0885d0932 0x1e4c6bb8a61018a 0x1c643868b050e8a) (w 0x1a3440388110046 0x1a4414f80f10146 0x8454281050192 0x208a094c057102e))) (q (q (w 0x20c43e786971712 0x96a09dc3950176 0x1eb4415862903d2 0x183432286e70bbe) (w 0x52409384090452 0x1a4c33280a515c2 0x208c35e8d3107da 0xc420583a10826)) (q (w 0xdbc026819f0066 0xc9c5268dfb0fe6 0x2ec418831108f2 0x1dc0648057102e) (w 0x84542807500de 0x15cc4114141820a 0x17843388563028f 0x4a434c889f08ca)))) (q (q (q (w 0xa7c1ca813b0282 0xc9c5268dfb0fe6 0x15c40b80bb1062 0x4140108a850192) (w 0x178459181468253 0x130435e880d1c8e 0x206c33380a50572 0x4a4385847b0906)) (q (w 0x15c40b819f0146 0x2ec4188327149a 0x8454281050192 0x152404181e28253) (w 0x1e8422b8b67072e 0x9542e5880d0f36 0x1b2c26087410e8a 0xfb428e881b01d2))) (q (q (w 0x2e6c5fc8d9f0d2a 0xd7c3e387bf106a 0xc4423c8129066e 0x20c408280c90d22) (w 0x20440118a850176 0x1dc03a806f100e 0x8407880a31242 0x42a05dc057102e)) (q (w 0xafc087867702e6 0x30c23087fb05b2 0x206c241847b014a 0xcc016802f0e16) (w 0x205c49080bb0042 0xa6c4ff410580ae 0x1c2c40d868908f6 0xbc08288fd00e6)))))) (q (q (q (q (q (w 0x248405d80210066 0x206a082c057102e 0xbc230846300c2 0x2ccc25840618066) (w 0xcc017810b8d12 0x4a41f384d68253 0x10fc030847d014a 0x1fec4ff85490a32)) (q (w 0x23f4039831b0316 0x28c3468033005a 0x205c49080bb0042 0x186082839500ae) (w 0x4a60308df30041 0x15c40b8a69161d 0x4ee030802105b2 0x12c428c889d04a1))) (q (q (w 0x206a0a0c033005e 0xc5c41881410276 0x4a433b867d15b2 0x208a030c0610176) (w 0x29344068afd14ee 0x206c19288310982 0x1843fd8b710652 0x205c05d80210146)) (q (w 0x86082839500ae 0x43a02bc6f51061 0xb401782d901ae 0x1aec3f580210352) (w 0x28e37e882a80c3 0x2945a087f30b86 0x166205dc021161e 0xe6c4138823028a)))) (q (q (q (w 0x416019803119fa 0x20341f3854d07d1 0xbac3858395020a 0x299c0108033005a) (w 0xad40308a850192 0x4a63c2832c820b 0x204431686310d7d 0x1624338413b900e)) (q (w 0x1e6a0a0c9eb058e 0x16643ce86490b92 0x8ec0a08827077a 0x204436186950276) (w 0x1dc0198031100e 0x118c251882b01c2 0x20ac60f859d0a4e 0x20c434a80bb0dfa))) (q (q (w 0x32453380e10dea 0x840308a85056a 0x107c5768ade8177 0x154c58684370fe6) (w 0x1bf405d83c909b6 0x1a34037863f15b2 0x14640d2849908ee 0x299c07081050b3a)) (q (w 0x18454282b50192 0x1ba457040618042 0x18601080610177 0x1bc185881908f1) (w 0x3b43f5807700ea 0x2a146b681a10222 0x84016802f0646 0x18447e80ed0fd6))))) (q (q (q (q (w 0x4161838d808193 0x20c401086db15c1 0x34474413b8192 0x3b406488310276) (w 0x36010806111fa 0xb401784bd148d 0x115c0c087f280c3 0x301c52687c51472)) (q (w 0x30c4622831304aa 0x20440118a67016e 0x213c29f8031005a 0xc5c4188251113a) (w 0x12a2064c021001a 0x227428c80c9097a 0xbc18b883104a2 0x3440d80210066))) (q (q (w 0x6a416c81168193 0x4ee016802f097a 0x4ec0648ad9068d 0x326010800d1036) (w 0x1bf4415863102d9 0x3440d80330062 0x8459586c90c52 0xcc01888ac8283)) (q (w 0x51e28c8140828b 0x115c2f2844b0cad 0x301c3e087c50f36 0x18c460f816106aa) (w 0x16bc37e882b169a 0x14fc40388110046 0x19220a6cbc70042 0x167c17e85dd0dfa)))) (q (q (q (w 0x209c34584b10cf2 0x12ec4068141029a 0x1bd441881470952 0xc4017847915b2) (w 0x1dc03a806f0066 0x2cac361800d1036 0xe5c0f141418042 0x1754080879b0116)) (q (w 0x47c40682f7007e 0x1e7c3a584570976 0x1f0c3e087c50952 0x37428c8bc704aa) (w 0x22741a7884f180e 0xa9c618863f188a 0x206c0198023005e 0x14fc40888071656))) (q (q (w 0x18dc49541478042 0x22c0f183970f36 0x201c408803f0202 0x12ec4068629178e) (w 0xcc01785190952 0x1e7c3e080211036 0xe4771414d8f86 0x66422b810104aa)) (q (w 0x1f143e4875d029a 0x1b2c0118c070f82 0x14fc40888071656 0x146425484bb101a) (w 0x8440d8033005e 0xcdc4188b5b1882 0x2cac0a381410dea 0x3440d813b14ce))))))))) (q (q (q (q (q (q (q (q (w 0x2ec40180c90042 0x42a064c8030042 0xcc0178ae10a66 0x2e14051410b9036) (w 0x213c31481450f5a 0x42c59f8a1d069e 0x206c40180c9014a 0x20c2051c021001a)) (q (w 0x20d41a28b5b11de 0x12f425485190a66 0x206c05180ed0fd6 0xcc0178477001a) (w 0x34ec23c400d8042 0xdac34a86a11062 0x4dc28c836f1a6e 0xed4019802f0952))) (q (q (w 0x11c45d58689106a 0x1d400689550966 0x28e010806f00ee 0x227423c8b9b0fc9) (w 0x28c40186f51062 0x1a2428c8137106a 0x11c42598bab0952 0x84019802f076a)) (q (w 0x1dc03a800d12aa 0xde43f940a380de 0x32616c82d714ce 0x42e0d482d90869) (w 0x19b466e82570b1d 0x3240f485b11b92 0x2940f280fd02ae 0x20440118a21167e)))) (q (q (q (w 0x42c53380e1100e 0x1dc03a800d12aa 0x28c40d802100de 0xb40188a390fe6) (w 0x1dc23c832b149a 0x2a1418b807500de 0x35ec23c40c99006 0x1d400689550192)) (q (w 0x2ea064c06f00ee 0x299c07080c90c7e 0x344aa88030216 0x84037807700ea) (w 0x15c051881b005a 0x359a064c0211006 0x2552085ca850306 0x1bc03b807513da))) (q (q (w 0x3841568ad90216 0x3406480a31036 0x28c63987ea8147 0x1dc03a800d12aa) (w 0x6845428e8b00de 0x1fac26480cf0222 0x344aa80c90146 0x1d4037802d005e)) (q (w 0x2a32006c02100ee 0x200a051c02d005e 0x84182831100ae 0x32650e800d0ff6) (w 0x7341cd8d9b00ad 0x200c00687fb0042 0x1fd4225865a8217 0x1b2429585270852))))) (q (q (q (q (w 0x18342ef86290d96 0x10242e486b50452 0x1a54093805f183e 0x20d40a4814f06da) (w 0x1bd4374854f1062 0x1bf4415810b1046 0x32440388110046 0x18440d880d0146)) (q (w 0x43c1718b750fe6 0x694016802f0fd6 0x4b40108b931006 0x1fdc193805680c3) (w 0x200c00687fb00c2 0x178469840618042 0x35dc5e38b048217 0x42c120828b0fe6))) (q (q (w 0x2a9c20485c90452 0x307c08d812700be 0x1a540a4814f149a 0x20d4415804d064e) (w 0x1bd437486fd1062 0x8c03080bd14c2 0x343fd88071022 0x8440181a50192)) (q (w 0x19640468c2480c3 0x18b42f286cb0cae 0x8c6bb8301160a 0x6ec34a88071022) (w 0x1924481410b8396 0xcc01885c90ab6 0x104612411180ee 0x2d4c5d181e90752)))) (q (q (q (w 0x2c141fb879b0abe 0x10640388110046 0xcdc3108d7d0811 0x44436586770af6) (w 0xe5402085c90c5a 0x42c23389950ce2 0x6ec0e58823178e 0x36c3f985c3164e)) (q (w 0xc9c34a8a4d183e 0x1bf441888351056 0xa7c01086f50dd2 0x11dc06a88030192) (w 0x1fec03080a514c2 0x3340514041801a 0x19f417e40618992 0x18c4098a070452))) (q (q (w 0xbea051c4ff034a 0x240a06ac23f027a 0x10243f78519179e 0xc409e805f0fca) (w 0x198429e40db8066 0x102420e84230aa6 0x36c0a58249024e 0x28c06a82290c92)) (q (w 0x1a5437e882b09fe 0x22fc19b86e9106a 0x2934030829f14ce 0x340d287fb064e) (w 0x1044aa86f51062 0x200c037807700ea 0x3f206ac0210192 0x204401180fb103a)))))) (q (q (q (q (q (w 0x1f2c70b87008047 0x18c35a822905fa 0x206c0708023014a 0x14fc1bf80d50966) (w 0xd541ab84ff025a 0x293419b86e9106a 0x299c45f81a5064e 0x255437a883100c2)) (q (w 0x1bc03b80750082 0xa7c01080c91006 0x2132031c00d0ff6 0x38440680230572) (w 0x21b4051881b098a 0xd541ab812d0a7e 0x1fcc12f86e9106a 0xcdc03183830516))) (q (q (w 0xa7c0308a67117e 0x20c41938a4d034a 0x1d402089550dea 0x324401806f00ee) (w 0x28e00687fb0042 0xb2c257803d03f5 0x298401181bb0396 0x1fcc2e180a3014a)) (q (w 0x204403183830516 0x20ac096853f100e 0x20d41aa83570dfa 0xc9c52683370dd2) (w 0x299c45f868d034a 0x255437a883100c2 0x1bc03b80750082 0x1fec14f80211006)))) (q (q (q (w 0xca402b4023801a 0x844018023150a 0x1fea011c00d0ff6 0x106011800d1c92) (w 0x841b786db10b5 0x293202bc023001a 0x216c18c88ef1176 0x8435a8057106a)) (q (w 0xdbc064800d0ff6 0x1eb202bc0410046 0x124444b859f012a 0x1842888a670cee) (w 0xdac324834511de 0xc44038811106a 0xa7c03b80750066 0x1b6c41586ad06de))) (q (q (w 0x29343788e0d1046 0xdbc3fd885b0632 0x8c020805705d6 0x36010800d0192) (w 0xa343f582e9041d 0xb40fb825311fa 0x86006882d0062 0x3441686d710b5)) (q (w 0x1060768a668047 0x20b202bc81709aa 0xb12030c00d0dbe 0x33d4413406385b6) (w 0xcc0188cf48147 0x350a064c00d105a 0x20b4030883500a6 0x28a06ac64d001a))))) (q (q (q (q (w 0x20b401980310b66 0x14c41a40a3801a 0x34129802111fa 0x36e56c8d068043) (w 0x10ec2d58df71035 0xb401782e71242 0x3441680750066 0x37bc2ba410b906a)) (q (w 0xcc01885990f5a 0x1dc1ff8649106a 0x20c2088c0d51056 0xb4173861508b6) (w 0x46e006882d005e 0x3441686e30221 0x49e18b8a848223 0x4de00686e31059))) (q (q (w 0x34029802315c1 0x324c418402391fa 0x2b8441686e50d66 0x4ee00688fd00a6) (w 0x4ec36a890106d1 0x14c3408ae100ee 0x1d429c800d105a 0x7cc21e802311fa)) (q (w 0x1dc01984c309a6 0x7dc1ff83fd105a 0x44442d413b801a 0x14c570882d0dae) (w 0x4f6006811111fa 0x45c2808d6d0359 0x4ec09e86e105c2 0x1bc016802f0fd6)))) (q (q (q (w 0x2b8406a882d00ea 0x3408888fd00a6 0x3840c880fe827b 0x504370881e8283) (w 0xcc0178a051036 0x10c029868115c2 0x4f40768955101a 0x1dc03a811111fa)) (q (w 0x516006882d00de 0x12dc49081411035 0x2554006882d098e 0x1bc03b807501da) (w 0x203409e8043028a 0xfa209ec11111fa 0x3b44aa83ab0996 0x1d40378033005a))) (q (q (w 0x516006882d00ee 0x5143f584d504e5 0x1c14006882d11fa 0x23f40298ae1027a) (w 0x35606a800d0222 0x20b402986e115c1 0x1bec4014111801a 0x446006882d0222)) (q (w 0x3543f982e509e9 0x83a09ec00d105a 0xb4006882d05ca 0x15a0a2c7f30062) (w 0xcc0168a430996 0x15e006882d00de 0x34029828d15c1 0x20b417484f4828f))))))) (q (q (q (q (q (q (w 0x51c3f58149801a 0x3543f9813d11fa 0xb846b6850081ab 0x4ec5af8a850046) (w 0x1fac41680611056 0x3447e805315c2 0xb426a83e48047 0x108c006882d0066)) (q (w 0x208a030c0d5083a 0x42c4138a030236 0x3441680330c9a 0x350c09b8835101a) (w 0x2034011836f07fa 0x24840a487f300c2 0x8e3f5800d105a 0x2cbc3f980a30bed))) (q (q (w 0x20c43fb83270ff6 0x20b4018861d0c42 0xf2407880d5001a 0xc649084470046) (w 0x208c2f08b8f1381 0x3b4377880280c3 0x184418800d105a 0xc606a80230062)) (q (w 0x1fec57b82db14d1 0x184c3f988230a96 0x200c018882b0042 0x354006882d01da) (w 0x34140a240218046 0x1b4440d80c90f5a 0x255406a84270846 0x1bc03b80750042)))) (q (q (q (w 0xc6011800d105a 0x23f40a380430281 0x1b4440d803100c3 0x1d4037802112aa) (w 0x109c006882d00ee 0x8c49080d50846 0x841f3880c8043 0x10742118033005a)) (q (w 0xf12010c11101aa 0x15fc1e340238afe 0x28e32187ac8063 0x1eb206ac5950f59) (w 0x165c3d6410b8b36 0x4de2cc87ac8237 0x1eb209dc68b0f59 0xf043d6413d8d0e))) (q (q (w 0x51653787ac8283 0x1eb20a3c25d0f59 0x2a943d641498532 0x53628a87ac8297) (w 0x20b2064c0c90f59 0x38142be414f801a 0x2b8436f805682af 0x4440a7800d00a6)) (q (w 0x5c6088827282db 0x13543dc895f14cd 0x1be45708171097e 0x53c0b688fd0dc6) (w 0x1d44aa81111242 0x336a0b6c06f00ee 0x173406485730bc2 0x24841b78d4318de))))) (q (q (q (q (w 0x2b8437780130222 0x3220b8c14f0dc6 0x2cfc42d40c98b56 0xc2c50e847d014a) (w 0xbc26184ad08c2 0x3402986810066 0x4c0768a67029e 0xb8442d419991fa)) (q (w 0x53c016802f022a 0x1a3c615885a8343 0x1ee42318b570342 0x299c36b80130332) (w 0x23f402980ed15c2 0x5b448b83b102e2 0x1dc03a806f12aa 0x860a78021001a))) (q (q (w 0x299c68080610f71 0xc2c5428ad9124a 0x53c019832310b6 0xdbc35c81111242) (w 0x12dc3f340758042 0xbe0a78033005e 0x23f437180c915c1 0x53c088892100ea)) (q (w 0x1d6010802f0f72 0x1b7c03bc05315c1 0x53c0068a3b1a86 0x18540308a668193) (w 0x32403a80130dde 0x1ee40888921029e 0x23f2017c021005e 0x2b8437186df00ae)))) (q (q (q (w 0x53c01789170222 0xb437c8a4280af 0x245c265806f0066 0x444010814f005e) (w 0x3402b805311fa 0x2d471c87ba801b 0x245a010c00d014a 0x3843dc84b5160e)) (q (w 0x64407d83191ae2 0x1b041c984e50042 0x205c35c8d331c72 0x8600688fd01da) (w 0x2b82016c2710cb1 0x198436d87b91b72 0xe3c71c80211242 0x1ae447e80ed102e))) (q (q (w 0x231c47e831b001a 0x1b74010c8fd1cba 0x1eec6b7893c805f 0x1b7447e80ed102e) (w 0xbe0068a1d005e 0x14fc26484fd0d05 0x15e18b80128067 0x294542818308b9)) (q (w 0x3b440b821b0f72 0x1861c8867714ce 0xbcc03080d11cb9 0x299c47e80ed102e) (w 0x231c36d8e2280c3 0x23f40308ad900df 0x1ba030cae10176 0x299c076881701a2)))))) (q (q (q (q (q (w 0x1a2422e87b880df 0x1bc542818316c2 0x1840528ae11a3e 0x27b2030c00d14ce) (w 0xc8c542830b15b2 0x263c00980ed102e 0x12245e4406f8026 0x1ee456c82c3014a)) (q (w 0x15144fb83090a32 0xe4427e8e030322 0x12aa03ac0ed102e 0x2874526880b0cc2) (w 0x60c184831f01f6 0x1eec0528d6f150a 0x205c361836f071e 0x8403a800d01da))) (q (q (w 0x1be1b7868d00de 0xb0c3dc80a51935 0x287456c89fb0d12 0xe4c27e8e030612) (w 0x1d600680ed102e 0x24845428c9b0f71 0x2940308d6f0d12 0xbc3dd82f313f6)) (q (w 0x205c57080f10726 0x2b82017c00d01da 0xdbc010802f00ea 0x36044c7402180de) (w 0xbe18580210026 0x3b40178d6f12fd 0x331a017c31d118e 0x60c07d4061896e)))) (q (q (q (w 0x124c0528d6f150a 0x38418e88c7071e 0x14c34080610f72 0x3b440b802f1272) (w 0x341c8839301e2 0x245c6828e2680df 0x98c0fb806f0996 0x1a0403087b90d72)) (q (w 0x205c017893900a6 0xe441c980f101da 0x14c108402f801a 0x18601780130d1a) (w 0x4c03080211271 0x158444a4021805e 0xcc40b80e300ce 0xfec1c78403080a))) (q (q (w 0x8453386c300e6 0x1eea017c00d06de 0x11dc5428e391c9e 0x12d42534033801a) (w 0x14945f5854480c3 0x1d61dd8c1280df 0x295a05dc00d0e25 0x3414440c9801a)) (q (w 0x53e00684028223 0x5aa0b6c00d1531 0x343ef416b801a 0x60e00683fa82e3) (w 0xe4a0c8c00d0509 0x342024199801a 0x6ae006838e8343 0x2c620d7c00d0f79))))) (q (q (q (q (w 0x3427241b7801a 0x76600687a8838b 0x10ba0edc00d1105 0x343dd41df801a) (w 0x7960068a5a83c7 0x38420f9c00d14d9 0x3443741fb801a 0x1f6006807c8413)) (q (w 0x4da006c00d1899 0x81209bc3b70b16 0x2dca107c2030466 0x2146e6421b852a) (w 0x5745688dc5049a 0x7a414f82d11746 0x8a606788a4810b 0x8b611a82330cb1))) (q (q (w 0x42a118c1dd137d 0x294565410b83ba 0x7c406e8bdc846b 0x45a11bcc450c7e) (w 0x4ec66341178096 0x51211dc4710282 0xd041bb423d896a 0x494104424384d6)) (q (w 0x6460c881b70472 0x21220dbc2e3169d 0x18a44df4209854e 0xe9c3da844e8473) (w 0xb5c5894247881a 0x94e0d584928493 0x297c3d283cd15b5 0x976454860284b3)))) (q (q (q (w 0x299c130c02111f9 0x23f2039c07304c7 0xa5c0db426f80ee 0x1bbc3768072836f) (w 0x1bc403942738dae 0x1c40b840738db2 0x1314490407180f2 0xa0637a892082e3)) (q (w 0x24820d2c1a51241 0x1bec49042858dd2 0xa3626489208513 0x248214ac4ff1241) (w 0x12f4490429989a2 0xab625989208537 0x10ea0d4c1a91241 0x14fc22c42bf8a7e))) (q (q (w 0xb9629f8708858f 0x1432173c53f0e0d 0x14fc28742e98a7e 0xbb629f851285d7) (w 0x1c0a0d6c53f0359 0x14fc37f42ef8a7e 0x1ce379807285ef 0x18ca0d3c1a70435)) (q (w 0x5540c3421b8b5a 0x361b7800c830f 0x182181c1ab092d 0x29a469840618282) (w 0x23f40658040860f 0xcbe01788fc8083 0x114a19dc05311f9 0x311431f899d03c2)))))))) (q (q (q (q (w 0xd2e15082ba868f 0x12ba1acc7a70e39 0x1e9c55a43698f4e 0xde63d3871a86d7) (w 0x1cb21bfc7a71609 0x1e9c036438f8f4e 0xe4e3d3872e80db 0x1c7a1cbc7a708ad)) (q (w 0x1e9c3d7439d8f4e 0xeae3d3879a8753 0x1c321d6c7a70e31 0x1e9c1fb43b18f4e) (w 0xee63d38bd6876b 0x28321dec7a71729 0x1e9c61243c18f4e 0xf163d38c348787))) (q (q (w 0x10520dcc7a70371 0x1e9c61643c78f4e 0xf963d3873687bf 0x2b321f3c7a7193d) (w 0x1e9c22a43e98f4e 0xfd63d38cb487d7 0xe7a1fbc7a71a8d 0x1e9c398439f8f4e)) (q (w 0xff63d3877687f7 0x34aa1ffc7a719b9 0x1e9c61344038f4e 0x10063d38400880b) (w 0x1742203c7a71b55 0x1e9c65944098f4e 0x104e3d38a7e8817 0xd4a04ac7a70129)))) (w 0x1e9c4e643538f4e 0x105e3d3842c882b 0xf3a20cc7a71751 0x3cf8f4e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(6,596745435989643792530539192373),(8,14942159955973048942596),(9,2064508),(16,532505),(17,13423403111),(22,4169459615997977010217),(23,16979583041),(24,14362927207),(25,117108257030172),(32,864790644794761301),(34,653663775507530689626870317060),(35,9740205143287027277828),(36,9740205152083120300036),(38,8154023897059201384501),(39,8892235968219786322073),(41,8523808833),(42,117110941851801),(43,16911917085),(44,10323059698186064803007398237336947566836132839428),(48,74357129229059453252870246),(49,136902151151764),(51,69826572361793),(54,1823983139865886726),(55,69827176439839),(56,869297543829512349),(57,2072817),(58,98531291685277654776594467),(59,17046634561),(61,1126002723126517919),(62,71333744642745472147267741),(66,141574580498272641970194997951589228003332),(71,66498742336049359281397801),(72,463926291855884326),(73,1825629815405912092242252031639556),(74,31132275104545097275015172),(75,65288783381669163500552242),(78,549493036112060435),(81,140203907735654),(93,11678236816),(100,106115691405456),(106,135255903748198),(107,9999933525),(109,136902151151674),(113,1026937271796375576),(116,10256777031044749778962),(118,5704785945),(119,9297920205607601184797),(130,99515734958125),(131,106115691405438),(132,4464612024227000295492),(133,135253218607143),(136,132504104607902),(139,65288783422205408773849233),(141,135255903486054),(145,10404391531424638001170),(147,10470006843),(148,14757683521233120231452),(149,468396903785332753),(155,1071947978228949031),(157,16577650790),(158,17114783846),(159,46732801245209),(160,118210990497894),(161,3837377677627759034389),(162,7969961829224621981798),(163,9372054006909885792358),(164,130856313757798),(165,8191322758109136601190),(166,7933005282983690838118),(167,219),(171,139103590449196),(173,69823149367323),(175,52230963503135),(178,277332120402588647808542720046),(179,572024229395619902),(180,1026919679476400187),(181,435807185773673309542933856309),(182,140200551866512),(184,119311307448416),(186,17044376592404),(187,7416487432919978786868),(189,4612154448320548937796),(192,184663529318678545),(193,205),(195,8523096095),(198,119989614136321549866778630),(200,8117436689976502100125),(204,211),(208,235),(210,106113677893728),(211,7674714822310257369228),(212,106113677860960),(213,197),(214,7084274890716363227233),(215,120960574709908),(219,8892235973167320187033),(220,1783460091014545414),(223,88859811156718598131875874),(226,120960776315090),(236,106114751733918),(237,139104731226293),(239,117111478624409),(241,14765695124),(242,118760746066073),(248,10847144907794660253730),(249,229),(250,99516071190556),(253,120960776331477),(260,68726054076475),(263,468399103009931272),(264,16980582526),(265,1085478024068276377),(267,9150449851205470584980),(268,572024226845114394),(269,508963387439702057),(272,49515893028487522547644576202355933219),(275,837753101963665432),(276,990910129817165977),(278,508967238012084261),(280,1108016363505238055),(282,1139531116543770645),(283,21103563402291030491521309228341968900),(284,1107994371125272678),(285,7969961830873889439846),(286,7933059333877948137574),(289,62126769430560),(290,9334908288042517389469),(291,29017319088586640263872516),(292,7859182269646100570269),(296,16980123774),(297,118761551708308),(300,4464575992129567137828),(301,4464621033075656900646),(302,1248990111843788979252152375211680836838637574),(304,1572889),(305,1573016),(306,4169459613798752444461),(311,17047224440),(313,2072825),(320,16980123744),(322,17114341472),(323,468418894219214865),(324,16711688288),(326,119311307055200),(327,14647012061241271173124),(330,121510330343520),(332,119310501748832),(333,119311441272928),(342,119311441764448),(343,311994743918519630106273644550),(345,75566940577960761782386868),(347,1139548159443837101),(351,1144036915529629793),(352,7969952814327645249689),(355,1080978823225868385),(367,8892235966570518880409),(370,1135043461646909537),(371,1144050660901650529),(372,9298154428528259072097),(373,8154442781860312612961),(374,9298154428527721807969),(375,1144052860461776993),(378,215423330120072092147719020560),(379,1144052860462170209),(380,42374213577169033840686215346713395232),(381,104466155389082),(384,14499438098204019703812),(385,120960776315028),(387,828761845627977813),(407,16980115583),(409,36573991008493446672171013),(413,12885942392),(414,153826074712310752356334116195437035700228),(415,549490837693325338),(419,21103461990243012048656707260688416772),(420,9298118379386583351354),(421,32439150084116),(425,2109620689871344523598971118075908),(428,21762362033678585266511876),(429,572019282398683227),(436,19948973277232295430979588),(437,163421989345381918547571277828),(438,69826572050473),(442,1139531116745236628),(444,1783450743219552262),(445,549493036313624595),(447,1783483732595408962),(448,990879889287708700),(450,67),(455,1751925545827958790),(456,199),(457,1765436344710070278),(459,1805968741356404742),(462,1841997538375368710),(463,262473817026188621641226010630),(465,53331481894944),(467,11953868503918762827780),(468,1837526928123854914),(469,1769972933713297474),(470,1806001730732261442),(471,436900842579345425),(472,1751958535203815490),(473,125358017413317),(474,1824016129241743426),(476,973055026870090689722576289828),(477,179226167279687),(478,166075409153982029772783138995967258312708),(479,179227241136199),(480,262470491963644309505084358662),(481,1765480877145587718),(482,19949563645109044401799172),(483,172882219932034959418422668585538846703622),(487,2576138394884965890809283632824326),(490,815249391236620296),(495,153825742628452979832212521878988984991748),(496,34636696854536),(497,468400752277372933),(498,18278994567686642974684595030203695110),(499,18777455066105985688982614147023896580),(500,311980235037580650697946431494),(501,19948788832312304915841028),(502,8523849836),(503,138550947881005),(506,21103786600415719469222205375257903110),(507,118479416344720865287602182),(508,57181517660167),(509,544517586435401577992574348369483201396754),(510,158471136067117589551607054342),(511,19949157798725024617799689),(512,158470228893074475671022075910),(513,2292182186669716159834600509743110),(514,1260133678297417650244413267080431723813584900),(515,215421516399301276877184958468),(516,30529029805961730265759748),(517,314473947251642101741538902022),(521,2150145890765781361194148189904902),(522,262470491963644302907209203716),(523,170158465473148278385631907805168402481156),(524,277330608654923735874344075280),(525,10470006837),(537,2454426607009606120078737112637446),(540,1026887243077804068),(546,18445188629502782599727253331441336326),(551,12396644407632368042000),(552,12396716465226405969936),(557,69827377897573),(567,14647120165776485146642),(569,18777495616067494669313715428829306886),(576,71939019177761330239701044),(582,56629211389993),(583,508965588745117766),(584,454892702778204165),(589,31435871780660140518457367),(615,4464621033075522535472),(627,572019281593294921),(630,999917878962077875),(633,3726467505963193909283),(651,4169450606599229481008),(660,990910679572979860),(663,12913288357382577635358),(664,13503584176538450182190),(666,696387),(669,13503521126143666995246),(680,51682885648409),(713,3837359639037846167569),(718,51682885672985),(722,486445391383535689),(723,60480052568105),(735,68916889258320926084333709),(742,1867876),(748,32644834507272615476240421),(757,481942341511651369),(768,30831076779917153740898320),(770,2069038538597128882140475176304644),(786,572019281996062758),(791,4169450608248966471721),(796,454910296507883556),(799,8523309078),(800,544994935452770340),(810,1416241616779690773762605192223672119733567492),(817,486445391383207977),(831,17114832992),(833,8634067138275356352716),(834,626473226818980379858994307229),(840,5704687635),(850,120897231099483473150951482),(856,1148548761561784510),(866,314468205850267247214774861862),(885,18610835004355367077211853694760435716),(901,5839167556),(904,118779396932024072482635780),(906,14647012050793696116740),(907,14794586003383372529668),(914,3252489),(915,3350793),(917,3219725),(922,119688305279868843976245306),(924,10219793473103403728900),(925,116558433640501),(926,3252501),(927,7859155248046590361624),(929,3252503),(931,3350807),(932,18777536198221792675459945463086825478),(933,3219739),(934,31433584114150981452881941),(936,3350811),(937,563009334029361188),(939,497711744852530023226852311088),(941,3318049),(944,3285285),(945,1338767792904755849467804898082820),(946,3350821),(948,3252519),(950,3186987),(951,3219755),(952,3285291),(954,3350827),(958,3350833),(960,3219773),(964,3350845),(968,7),(970,3219781),(972,3318085),(975,3252551),(979,79),(987,68727664844877),(988,1753174),(991,4161183782),(995,4161183766),(997,990909029164671124),(999,8389484645),(1003,572010484829044758),(1006,3006729),(1009,1416263395516071695166875080784786096824303620),(1014,307042983687591156904517713964),(1018,18777495598732707710884511605890203654),(1023,7121298991500185829529),(1026,163421989087109479419942584324),(1028,1697253593662491852804),(1035,1736788),(1042,69823149514799),(1044,3800358068347996520473),(1049,436896996167753753),(1053,564565947767651419570452988041),(1057,12483289155),(1058,436889297707253777),(1059,101167217746004),(1062,4464440855001540362265),(1063,8523726907),(1064,117110136283164),(1068,4169432557562143842312),(1070,10256777042040805589010),(1073,136903493329049),(1074,10256772556582583205911),(1075,57179973951495),(1080,53332622434333),(1081,51683154124822),(1083,136901345616020),(1085,292768063391244305),(1086,69825498669118),(1091,1416251145018555525099057819221079660219727878),(1097,1416249785052263779421932486318483657443188742),(1100,46733808091174),(1102,8523595835),(1103,8389492827),(1105,69825901060137),(1107,3763523139640452431888),(1109,10323015089888857085444739451215692337922449735686),(1111,8449568162993812086937),(1112,563012082606972948),(1113,4612194982366664106037),(1114,4169459613798752591917),(1115,153825908883399166913718010793817719160838),(1123,1474612),(1128,4169450606599229218833),(1132,138546988474418),(1134,507911),(1136,38387232159456451948437542),(1137,468399103009906696),(1144,106113677860892),(1145,810740300292562984),(1148,4169450606598088400937),(1149,1139548159442976812),(1150,1572928),(1155,61027056500783),(1156,5354813648654648176182131672875017),(1157,55531042086932),(1159,3837377684775725506565),(1161,2147688455),(1163,1638472),(1164,463926291318808617),(1166,14966071328),(1167,1260143205206608170497214324796108801478541316),(1171,982954919705794484848919207942),(1172,88521223381088),(1174,4169401049959085973529),(1176,6571802793738510381642197017845764),(1178,62128916766737),(1180,2031736),(1188,2576145822525201603098079853150214),(1189,21103786568222931218296436754846187526),(1191,959366236700909633),(1195,4685981958661636603942),(1200,12885336109),(1202,101167217672250),(1203,27204003916433218269806615),(1216,237708971094869580593655521284),(1218,46733740908581),(1223,12080619585),(1225,3837377677625946963973),(1226,46733808017427),(1240,62128917159968),(1242,53332152950815),(1243,508963939410526255),(1252,277327888387177490444472975364),(1253,572024230469525566),(1258,138550545711169),(1260,959367887847833753),(1261,59380608049219),(1262,508942496181854240),(1265,454910295165779973),(1266,99517144965268),(1267,117110136447129),(1272,9076798001594171441305),(1273,53330676531217),(1274,1139548160517644445),(1275,69825498636320),(1276,2292174757820739162940200003551238),(1279,53332622712861),(1280,4058752127208773902383),(1282,9076770979996407218326),(1284,972895731307413573),(1285,172882053737953329588560583673355924799494),(1287,837753101963763736),(1291,833265447134036008),(1294,1523770),(1296,12550865077),(1297,106115422920857),(1299,106115422920873),(1300,1376296),(1309,1966192),(1312,9408839395470833500310),(1316,46731727372293),(1317,138550947717149),(1318,1409068),(1320,2576128492272046993798200480104454),(1324,4169419070954866581540),(1328,3557064724),(1331,1245208),(1332,12349513749),(1337,1085498366040080493),(1344,16845807764),(1346,1277980),(1348,64382716206258897103798408),(1349,16980582464),(1354,99517144965148),(1363,46730989215763),(1364,4685981960860727042128),(1366,3837107435809445978117),(1367,69825297104947),(1369,51682885672982),(1372,35738288791561),(1374,4169450606599229276177),(1375,4169450606599229415441),(1376,436871705521192977),(1381,1139531116543770772),(1385,409607),(1386,56629009989673),(1387,382835108740366361),(1388,12148170810),(1389,56631627399209),(1390,554002134774620196),(1392,2080894),(1393,3959808041),(1395,16980598910),(1396,33853502000387877251522580),(1401,3579091736498885173317),(1402,3578997135614385790996),(1403,55531042054164),(1405,3837377677627759034388),(1408,4169450604949156732964),(1411,62128917127200),(1412,3579051196402905620505),(1415,5839167508),(1418,544996034964398150),(1419,53331682893849),(1421,463926292795432998),(1424,46732801245204),(1425,544991085953884196),(1426,4169432588350818648072),(1427,55528894308372),(1429,8255086612),(1430,3763460089245669244944),(1432,382835107532316680),(1433,14161453204),(1434,3837359656632314044433),(1436,3557081110),(1438,4169419053361002782728),(1439,12550840468),(1440,106115020169364),(1445,4612172464368526991381),(1446,572024230469492798),(1449,3252549),(1452,8117346601489669456017),(1454,53332421566534),(1460,14361993223),(1462,8255086660),(1465,62870636635070971071570060),(1467,1338767792904755858476653420265476),(1471,9076793500193768792262),(1473,15369740493),(1477,3837377677628765667349),(1478,486445941139349572),(1486,3984965149814423920681),(1487,14499438113597450928132),(1488,4464620998986635198472),(1494,96768365756455),(1501,756671265435557895),(1503,1677885447),(1504,16980418604),(1506,4685981960310971211824),(1507,6107602964),(1509,508965588745101348),(1511,572024230469492830),(1512,869295894964731967),(1514,119687825596956837415600194),(1517,69826572148783),(1519,302088805383567908729929359381),(1520,69825498406943),(1526,106115020071065),(1527,11695532999000167858180),(1528,572010485097603098),(1529,21103969166863673719611631572235714566),(1532,6509813783),(1533,53328394526740),(1537,5704802324),(1540,4169419062158102487081),(1541,16174817376),(1543,2576145827664353961188406121930758),(1546,8187830331),(1547,14905536726140376105006),(1548,486445941138989091),(1549,62128916791313),(1550,62128916733969),(1551,68727664943181),(1552,3837251552646923583513),(1553,14499523677043374071814),(1564,53328394526728),(1565,2150158272886626212480041504374800),(1566,68727664943205),(1567,68727060865083),(1569,122105640140007374858846224),(1570,8523309094),(1571,6107603012),(1573,31434395815928970195705864),(1575,9076798001593969721415),(1579,486447590608248900),(1582,499956736397221924),(1583,954862085438341179),(1586,17114734688),(1587,486444290798067753),(1588,563006585048506409),(1589,572024230268117079),(1590,468430989316923400),(1591,563012082606973001),(1593,117110539198617),(1595,9777152703221035737092),(1596,1769950940862922756),(1597,508963389520060457),(1598,184665178854596613),(1599,34156250072247176593457220),(1601,38387305919409498479984711),(1604,2576145827663652890332513010057222),(1606,215510050996295),(1608,131954549588068),(1609,12483272769),(1610,1744450649112204177523799582883844),(1611,7859258841836089974932),(1617,572017632325853267),(1618,4169459613798752452653),(1620,69826371108955),(1624,17282033001073361610727133560252383248),(1630,51682885673030),(1636,34156213156237184223019041),(1637,508960090515644448),(1638,4381515518200931488604199255318626),(1641,572019281996062790),(1644,53332622417945),(1647,990909030103941189),(1648,4169419053361002782758),(1650,563009334029361220),(1651,869295894963937313),(1655,382819713698390024),(1656,118780098020886115820675078),(1657,973046562987099060803037364230),(1659,12147122197),(1660,81915763957768),(1665,14610258190179724689414),(1667,136902151151794),(1668,4990007617582793113798049062600742),(1669,1844859075298320367636),(1672,508966138500227081),(1673,5719862354967447539159380231602188),(1674,207996898847158477818741964804),(1675,1085473625216458918),(1677,3984965149812410720297),(1680,436871705521209361),(1681,53331682893845),(1682,62128917299273),(1683,69825498669088),(1684,486445941139071012),(1687,454892702174224403),(1692,508963389520125997),(1694,138551350435869),(1696,69822948098070),(1697,16711024704),(1701,17114800224),(1703,17114800252),(1705,572025879736934462),(1707,864776898751234107),(1708,69827377872990),(1711,436900845800628241),(1713,12349513786),(1716,8449581680390569533588),(1718,99516339626008),(1719,99516339626068),(1720,139104126631980),(1722,12550840341),(1723,119988322805682997972582406),(1724,328785314934104086),(1728,12147916858),(1729,69827176415279),(1730,3984965149813551734804),(1731,4464598510128509558804),(1734,21103786607843360405955800021114101766),(1735,5704458259),(1736,3837377677625947004933),(1737,3984965149811403948052),(1739,102816686710932),(1752,31433842382079912317231127),(1753,101167217746073),(1755,102816686710805),(1758,2550341651),(1759,990879888884989980),(1761,27490341003283),(1764,56629009915926),(1767,117108257234972),(1769,3726467505962992566307),(1770,101167217713180),(1771,959369537316626589),(1775,139104060407995),(1776,4685981958111276752918),(1780,3984965149811403989012),(1781,7121298997547969519769),(1782,53332622417941),(1784,959372835650158745),(1788,463922444504834121),(1789,7121298991500185804953),(1791,15089995133836471926812),(1793,139103053717532),(1801,4169450604950028886052),(1806,9224480051020600803506),(1809,16911966261),(1810,140203773485158),(1812,16845856894),(1813,12885925941),(1820,121510330073116),(1821,1135023659967586357),(1825,4169459609948582846505),(1831,86321931657300),(1844,468429892288585764),(1849,125357748953229),(1862,16911966237),(1865,436900846740611145),(1869,12080128045),(1870,6308945927),(1873,117656267792451),(1874,423386199232077855),(1875,117656267792479),(1883,97926681120450758465617924),(1909,55531176370253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5220ec7a70fe9 0x1e9c32a441f8f4e 0x109e3d38432884b 0x224a214c7a71155) (w 0x1e9c042442b8f4e 0x9763d3825c810b 0x16a11ac3950469 0xe9a00ac0150822)) (q (w 0x31dc02444118f2a 0xe9c5a9837e885b 0x4ec2388060885f 0x10c60f980e280c3) (w 0x384a219c5fd0c81 0x10d62f786bd0cca 0x50609d814116fd 0x91a21bcd6f01a5))) (q (q (w 0x1974688801b07a2 0x72413882070ae2 0xfda123c5b50be6 0x6c33283a70f2a) (w 0x15c42238443089a 0xdb432e8207173a 0x7242da85f3048e 0x1e643ed43d184e2)) (q (w 0x110c00d8531074e 0x31742f58571088e 0x91c32e8659040e 0x9c40e485b50be6) (w 0x5440ec443b98f6 0x46e0ee811a887b 0x112e21f864f1999 0xfaa173c07305cd)))) (q (q (q (w 0x9ec0f0836919de 0x30e4103820304d2 0x114e01e8858840f 0x11561b48cf30725) (w 0x81c10281bd04d2 0x16e42298d911872 0x15140b083fe840f 0x3d407c82d105a6)) (q (w 0x242c5fd841c87ff 0x7fc5e583ff178e 0xffe10385b904d2 0xf7c32e891f0cb1) (w 0x11ec60482d287bf 0xf7c2328bc701ea 0x1c54103845306f2 0xffc10081bd1b7a))) (q (q (w 0x2ab2103c5b91b22 0x3044c942d3839e 0xb3406e871087bf 0x1d21ffcc79173e) (w 0x37c1bc83690f3e 0x2e4530407581c2 0x9dc63640b98396 0x81410782828397)) (q (w 0x22e0458542841f 0xb3424f81dd026d 0x1b3c55786670c52 0x299a09bc52102ce) (w 0x115e5a08277819e 0x116602884cd0231 0x21fc46488af11a5 0x168c6b188cd107a))))) (q (q (q (q (w 0x9dc161445d8b5e 0x117e3798a3a84ef 0xb2c4ab446191fa 0x14842308de10b52) (w 0x31aa230c137068a 0x1b12234c6650b0e 0x11a424f446b8936 0xb4223ac5210cd6)) (q (w 0xb24250446b88d6 0x11d423582c98cde 0x151223cc1e90b62 0x238c18044858802) (w 0x71e0ff8283038e 0xa0e31689f90a85 0x2cb43008b5d1946 0x3a7424c8ea309ce))) (q (q (w 0x11342a144878a42 0x22c2a24487890e 0x8961128a4c8117 0x20e206ac39101a9) (w 0x122e50b884105ae 0x121a24dca1d1442 0x4dc1aa83570a42 0x2bcc300446188c2)) (q (w 0x121e045846308f6 0xd1447e846108bd 0x148423c4461826e 0xcfc1e04479826e) (w 0x150c09885cb0882 0x14842a28d5f07da 0x21cc1e041318d2a 0x172c200844101c2)))) (q (q (q (w 0xfb42a2808b0a86 0xd541ab83450a42 0x1a3417b433f826e 0x37aa251c6c308c2) (w 0x154442b44a985b2 0xbfc09281110952 0x244447b88790562 0x31ac6ac86930cce)) (q (w 0xd1423083370a42 0xe0a088c137069e 0x3a8c19f4297852e 0xd242908e9d0932) (w 0x128c0888461069e 0xcfc4bd4349826e 0x3a7424c8ea308c2 0x37e424344a98a42))) (q (q (w 0x148454283490952 0x128c088813706aa 0x4c60988d588223 0xd2609b834f1ac5) (w 0x3a7424c8ea30261 0x6146bc41318a42 0xb5c42b889b01c2 0xd14098891105b2)) (q (w 0x118409b835506ae 0x19c2088c3490222 0x150c234840d0816 0x32f4243847b0116) (w 0x3a8c1aa835708c6 0x4dc1648e9d0932 0x162c23541318a42 0xd5c59684750b02)))))) (q (q (q (q (q (w 0xd2629082c906aa 0x244442b82d908b9 0xfb401884790b22 0x11441f9840f088a) (w 0x2d74165866b0506 0xd141a487d7093e 0x3a8c0888461069e 0x6142a181310932)) (q (w 0x22c1c787b10a8a 0x14844638e9d06aa 0x37c2018c13706ae 0x23dc42b897b0562) (w 0x6140188d591222 0xd3c1a285210a8a 0x231c0988461026e 0x129416482f48063))) (q (q (w 0x226c42b80e1075e 0xac46eb824905b2 0x244447b887912f6 0xebc1a484a48263) (w 0xdfa124c52101c2 0x22c1a442838f3e 0x356409b88c70222 0x1cfc42542c98a42)) (q (w 0x92447e82d9107e 0x44401881311ab2 0xd3c1ab8461118e 0xb2e2908137068a) (w 0x212c41f8dd7106d 0x21ac15889d885eb 0x1f5a1a4cdb310be 0xd2417a80e10592)))) (q (q (q (w 0xd1429081310596 0x118409b8357069e 0x44601888c70222 0x244443c8bed10ad) (w 0xc42308cbd0592 0x167409b88c7068a 0x4a018c5210222 0xcfc124411188c2)) (q (w 0x2b4c23088d9026e 0x4446ac8329053e 0x4c653380310a42 0x1212124c2e3052d) (w 0x64447a42978116 0xa5a164c8751172 0xd141ab835515a6 0x3c40888329026e))) (q (q (w 0x4c42908031053e 0x44629384a08063 0xc0a098cdff0751 0x10c45734137851a) (w 0x1a0a14bc0ed08ee 0x6840a7818305da 0xbd621186c08597 0xcfe05080e108dd)) (q (w 0x195a1a2c1f90cb1 0x18c4669856b0796 0x2341fe43498aaa 0xebe2e38c20871f) (w 0xdea1e2c3c30789 0x39c168437b8556 0x9ec0fc839310ba 0xe3c32b40e78e82))))) (q (q (q (q (w 0xaac6e1438f8cb2 0x5c00e82028797 0x5ee0bd8416802f 0xdfa211c66b08ce) (w 0x14c2218c6970d32 0x11162b58c570aaa 0xea222ec76906f1 0x11a63e786bd0bf6)) (q (w 0x1c541cf803907ad 0x36f416683bf0552 0xdfc12a863b0f3e 0x29441aa851d0d96) (w 0x1f1a1ebc5bb0062 0x1b52087c10f01b2 0x264074446b9c4a 0x21942a0848708fa))) (q (q (w 0x38e07680e288eb 0x7c04c8305018d 0x1d0c432847b08fa 0x27cc5fc83790e7a) (w 0x6c080409981da 0x58a1d3c3a7003e 0x37e06f815b0a4a 0x306a23cc9091741)) (q (w 0x63411044858326 0xe4c1bc876f0602 0xa7c59c87bf02ba 0x2fe41a182ce82bb) (w 0x308c5248a608443 0xbe2243c6910602 0x9f40c9844d02da 0x123c20a427d80fe)))) (q (q (q (w 0x5fc1a1837685f3 0x12661a08906891f 0xf12250c5a90e91 0x5e41fe43c58602) (w 0x4ac03a41798312 0x31e412b81bd05a2 0xeec3ce83ff0602 0x7a42d38adb1b7a)) (q (w 0x614583412b8b7a 0xa640d481188313 0x5f41ab80de8533 0xffe01f83fc81bf) (w 0x128e20180bd1b0d 0x346068850903c5 0x189a0f1c1d10ae1 0x66424a44a58342))) (q (q (w 0x320c654837e8953 0xfd2255c5e70bf2 0x234221839d06ae 0x1e7c2558aa90cb2) (w 0x12ae31883bb0f46 0x205a257c30d1439 0x12944fa40d181a2 0x12bc46344a58de6)) (q (w 0x29340f984a50d5a 0x78e2da81e2894b 0x205a13ac2751579 0x23f40688183094a) (w 0xf461e8843a81a3 0x105221dc2571401 0x129623d846708ca 0x64e0bf81930725))))))) (q (q (q (q (q (q (w 0x107a257c51d1951 0x360c50544b38f3e 0xd9417e44bb8116 0x11162228658897b) (w 0xe4a148c2911499 0x152225fcd830116 0x1e741df83d90106 0x130e22383ab0782)) (q (w 0xf3a262c35b113d 0x9ec66586cf02aa 0x15a442686511b1a 0x170c223804307b6) (w 0x31a1e7c5f10bc6 0x31e587870b003e 0x145a1edc5231d49 0x53c17444c78b82))) (q (q (w 0x122416544c98306 0x132423b82c5108e 0x98a165c2db0512 0xc5c50e448990c6) (w 0x12d411d44cb9442 0x134e0f985cc89a3 0x10762f2841d116d 0x2fe40ad818702c5)) (q (w 0x5aa0adc52506ae 0x1af40c885e100fa 0x320c10d407d809a 0x14941f2855b14a2) (w 0x111c22684430a42 0x32320b1c5ad0c62 0x102c2c683ab07b6 0x79c33286670d3a)))) (q (q (q (w 0x58c4ab86cf0d92 0x111c2268443095e 0x195a0b1c5ad0c62 0x1eda10dc65d049e) (w 0x1092127c3a116da 0x3bac320856d0ab2 0xa7c2da89e31796 0xf962f988f886af)) (q (w 0x3292205c0c51325 0x77411c442584e2 0xefa11ccc450d96 0x113413f44b38966) (w 0x1df420f86570cb2 0xeec25587a30f3e 0x18c466989b7095e 0x169c2e6427f8aaa))) (q (q (w 0x312c12683688957 0x3d607a80f3002e 0x8a26ac06d1885 0x11c43448a051ad2) (w 0x121c1c944d78972 0x12ae0f984aa89b3 0x21226dc68915c1 0x2b82042c1cd002e)) (q (w 0xea226ec1e9188a 0x137e23288650e8e 0xa14270c48d11f9 0x194c2a144e589ba) (w 0x139c49981c689cf 0xe4c10282030ef6 0x16c40c780f700da 0x164207bc4ab03d2))))) (q (q (q (q (w 0x15120e3c389071a 0x123447e86e701ee 0xd3456982d115c6 0x7a46de82a715aa) (w 0x36c42a440f789ca 0xeac44f864f0ca2 0x114c34d8393183e 0x1b744c189870c56)) (q (w 0xe262d889050dce 0x11f41748b8312e5 0x23e0b980f3011e 0x40407a84531921) (w 0xf401b807481e7 0x19ac2ae808f01e6 0x164456d83c9096a 0xedc01183dd0dce))) (q (q (w 0x1a9c52084b111fa 0x1a2435886d50cf2 0x18a407b85190712 0x2b8c24682f30956) (w 0x2b541a6833715a6 0x3842d881c701b2 0x13940f482a705a2 0x20c0448204806f)) (q (w 0xdc53340758802 0xde0f48c4515c2 0xe5c3e1852f0115 0x11f443287450e86) (w 0x1382041cb0f178e 0x15e26e80570dba 0x2264678311130d 0x34242aa81691335)))) (q (q (q (w 0x364066847109ae 0x1a240f482a705a2 0x3ce62f897a811f 0x23e5f68089011e) (w 0xa9c5698d771a05 0xd41028203118e 0x1d40e380d91512 0x2b8c569834d01e2)) (q (w 0x2b545f6819f091a 0x7a415382d101ca 0x254418888c881cb 0x394266808e81eb) (w 0x23c25c808881cb 0x3cc07280f5084e 0xa9c5698a8517da 0x13842d881e9038e))) (q (q (w 0x139401b84dd00ae 0x193c37388748113 0x21e434d86bd0a92 0x193c37388d6811f) (w 0x236c34d86bd0a92 0x8046bb81b881cb 0x1b9c4d38653089a 0x1d418886910a92)) (q (w 0x23c5f680e5069a 0x1d427086dd0112 0xdc07884dd00ae 0x2b4c1a684e5038e) (w 0x16c42468ae315aa 0xde15384ab03d2 0x12aa02bc69d1395 0x24c408e40758c62)))))) (q (q (q (q (q (w 0x7c097809b0e2a 0x15141bc87950e96 0x2f1c23d8d250116 0x18d45f8806f097e) (w 0x147434f83f10d92 0x8fc526408988ca 0x7a40428b26811f 0x57a042c29f15a6)) (q (w 0x95c3df409b82c2 0x12e40fd40e584aa 0x1f1c0ec8bd081e7 0x2722075c0d901d6) (w 0x2f45908b310032 0x3d60a184828033 0x293207bca690905 0x17c526411d8482))) (q (q (w 0x4be117822a80bf 0x29320a1c28b1499 0xa4c526415f8c1e 0x17602e8a4c82d3) (w 0x29320dccb591499 0x1ffc526416b82d6 0x8ae16f8a4c838f 0x293211fc6851499)) (q (w 0x644526400d801a 0x90615b8a4c8323 0x342027c04f1499 0x1f452640d1845e) (w 0x8be6fd8a4c80fb 0x2b84144868d0675 0xa2e1858d568513 0xa2203bc68d00ed)))) (q (q (q (w 0xdbc24442899a96 0xade0108a668527 0x1b3216fc15f1c39 0x12dc350834f1d4e) (w 0x341c33e81c515c2 0xa2450e84890596 0xac468388fc8597 0x122437782930596)) (q (w 0xa4c37184888527 0x17c42ac84a48527 0xb2e5e585710ade 0x299a174c18f0785) (w 0x20da1a6c0ed10ee 0xd3447e4389862e 0x18e0318293102e 0x15e41a6c45b0b99))) (q (q (w 0x1b8c3778ae10026 0xadc0d580411a86 0x18c14980d31ade 0x49c009438d81e2) (w 0xe3403186ef1ada 0x1b5c1458012824f 0x32c09388fd00ee 0x1041c4428b80c6)) (q (w 0x1b5c145884b10ae 0xa4c09388fd00ee 0x1de6b1838d00c6 0xb6c031804101a5) (w 0x106149807705c2 0x1dc02082e1086d 0x12c2020c29300c6 0x35c40b4063857e))))) (q (q (q (q (w 0x288c50e4077819e 0x34e191831711fa 0x16f42d1814d1451 0x2874037834681af) (w 0x49e3608ddf15ce 0x40c32c844b0cb9 0xc040a2862f01ce 0x30647098405082a)) (q (w 0x119c09385e11ae2 0x2f1c23e866f0cd6 0x120c1d283a11656 0x130405283c901e2) (w 0x23f413f825081cf 0x14644ff8791070a 0x28ec0a682bd09da 0x39c514822b05ba))) (q (q (w 0x173406b80d30026 0x1dc3dc84c103e6 0x32c40b82eb150a 0xe440cc83c9019e) (w 0x6ac3c88385029e 0x1de02089390306 0xb3a065c9e51451 0x23f418483390132)) (q (w 0x287416c829d15c6 0x1e4459f82c50586 0x325c40b80770196 0x1de0cc81ab00ee) (w 0x26647e82d912c9 0x11f203bc077122d 0x25ea057c467015e 0xdfa065c85701da)))) (q (q (q (w 0x1be413740d388de 0x231a06bc6df0d1a 0xca442b40e7864e 0x4ac0f482d28207) (w 0x2b6c41041278b7a 0x1b9c570402b8056 0x384c2db88888257 0x35c49c41458ada)) (q (w 0x340cf8a66829b 0x1f8a006c327029a 0xeac25f825d027e 0x4fe1bf828f00de) (w 0x1f6c0ae81ed0a75 0x12fc045806d0602 0x21f428e84af04ae 0x135209fc06f027e))) (q (q (w 0x11241d7884d0496 0xfd41f083c08307 0x9ec0fe85e30be2 0x12bc0f384cf1552) (w 0x168c318862502c6 0xcb43c483a882c7 0x11c21380e883cf 0xddc55c8153032e)) (q (w 0x1c8c1558dc901da 0x2b5463c87550e82 0x7a42d883e3040a 0x19fc11084d8808f) (w 0x33241214197853e 0x1b460b41f384d6 0x640b9816a80db 0x16d45348d848033)))))))) (q (q (q (q (q (q (q (w 0x8ae238823c83fb 0x8f659f80cf056d 0xb02121c39d0f91 0x45a12bc4cd05ba) (w 0x1efa08bc28d05c6 0x39432c824b049a 0x93631684c28497 0x1f1c17b80d9022d)) (q (w 0xcdc1af80c906fa 0xb8c50b887e822f 0x2fb4542425d86de 0x6960d28a8484df) (w 0x3d423d81cf0845 0xa2e0618bc681eb 0x92a147c2951509 0x34454242938ad2))) (q (q (w 0x17c425240d1864a 0xb2c0e185d90bc6 0xb0e14f89e30b6a 0xa7c0c6822106f1) (w 0x79626081e485a7 0x2ce2068c31901a1 0x6ec0f08a610e9a 0x63c68881008377)) (q (w 0x63c6888b3085b7 0xb861ac80fc85bb 0x70c12582dd06d2 0xaec24884a30806) (w 0x28ea16ecbfb053e 0x5841c742eb81ae 0x17d420e43478876 0x26c0c38cca86fb)))) (q (q (q (w 0x2b8422d8012830f 0x1a340298a8b09a6 0x35e06b8a3b15c2 0x11241eb43898dc6) (w 0x19e0338e3a871b 0x71614a828d0389 0xafc03c812f00e1 0xb8c3dc80eb0962)) (q (w 0x1b0c1978461033e 0xe440a7867d0cee 0x1c615888c70342 0x1c457086dd12c1) (w 0xac446383270026 0x1e614982d280e3 0x4be24c826b0ead 0x20240ae81ed0215))) (q (q (w 0xe4403c8bcb0442 0x1e4416183a50b6a 0x2c0cb4079870a 0x9f4028812f00f2) (w 0x16d4161839b122e 0x1b7451d85cd11fa 0xe4417986d902ae 0x1e63c883850356)) (q (w 0xc7447e835f045d 0x19dc14e80790026 0x1c415888c70cf6 0x3ac1ae806280f3) (w 0x19dc0cf822f05c6 0x231c1c8814f0cfa 0xcbc71140638562 0xc43dc806311fa))))) (q (q (q (q (w 0x231c038807915c2 0xc9c11740638562 0x2b8418e88fd06be 0x124c25c87b90062) (w 0x18c40b8e4f0066 0x231c0d5867d025a 0x9a41be40638562 0x1b54314865b0cae)) (q (w 0x150c28c809b0a36 0xd7c3738a3b088e 0x171c3dc803115c2 0xcc24989170972) (w 0x4b440b8e4f192e 0x6ac33e867b0cee 0xac44638791070a 0x5aa038c0631452))) (q (q (w 0xdbc02683270322 0x28ec03a814680f3 0xe4436e86f315c2 0x18c51486770342) (w 0x67c03880790026 0x4a038c2b1118e 0x1d6463831d00e6 0x3ae40b831d0065)) (q (w 0x1c447e82b100e9 0x3ae09680ea80eb 0x6ac0e681570b99 0x2c424783ea8217) (w 0x42c15d8201018a 0x3ac18e827d0026 0x9e41c2867b0cee 0x1d451d83190b86)))) (q (q (q (w 0xac4463807111fa 0x18e0318a29053a 0xc74197803300cd 0x1d451d806315c2) (w 0x231c096807111fa 0x353c06b40338562 0xc7401980639272 0xe2447e82b1118e)) (q (w 0xa24019c0331272 0xc7433f801280cf 0xac4463828511fa 0xa0419740718066) (w 0x24a403c40758026 0x231c33e81c5102e 0x2b8401980750562 0x38ac033893900e2))) (q (q (w 0xcc0388ae100ea 0x231a019c2b1118e 0xe404a40678132 0x17340618b2680e3) (w 0xe841d283bc80eb 0xcbc57040798736 0x2660718816812b 0x244206bc0d11199)) (q (w 0x1a8411c40cb8196 0xc40bb40e38cea 0x3c4006841a81d7 0x42e1f58200801b) (w 0x1a54194807d1509 0x3194570407d86de 0x10342078570825f 0x53e0ff83d4828f)))))) (q (q (q (q (q (w 0x12f20abc15912cd 0x11740f84159844a 0x2ec0b6824482ef 0x64619c82cc82db) (w 0x96a0cbcbc10b99 0x11340ae419f8aba 0x16d40e184cf1796 0x2c002800f0012)) (q (w 0x2874019823e82bb 0x57447d84fb14ce 0x1b54314819f08d6 0x1cd20aec7bf066e) (w 0x3a4338874309c6 0x1644315849d09be 0x4f42d4855d033e 0xdc41a089b102ba))) (q (q (w 0x26c3df8b3906e6 0x146418d8a8501da 0x3c40b8297060a 0xc6436182a30016) (w 0xf020aec6d91476 0xe84242867109c6 0x241618bcb1716 0xe5a007c2a3001e)) (q (w 0x2427186a5090a 0x14bc2428242833f 0x3ada0d0c46508c6 0x195c1bc844716a6) (w 0x14004800f157e 0x142da85cc800b 0xfcc2e985cf1782 0x7ac0d08671033e)))) (q (q (q (w 0x6c40da82bb0136 0xc6436c8a3b02ba 0x2440b83050d86 0xdbc17340058546) (w 0x57634686d9001f 0x1362072c0e503e5 0x26c2da80e5090a 0x5b204dc817032e)) (q (w 0x26a072c1590372 0xc6414f8ad30a6a 0x263c002815d1476 0x205c34688c7001e) (w 0xdfa002c98f0026 0x2f1c15d8afb124e 0xde43a18474801f 0x181204dc1eb03da))) (q (q (w 0x64c07481ef1d26 0x1f1c04d84870e82 0x150c11083730f7e 0xa7c07685450116) (w 0x26e40b80b1018a 0x26a019c03301c9 0xa7c5308ad30a6a 0x26e40b88c7000a)) (q (w 0x1d02072c985102d 0x1f1c43281b1090e 0xae41b9847d0f7e 0x5fc14f8ad301da) (w 0x231c00280e50a8a 0x2ce2002c09b102e 0x1b2a04dc0270052 0x3963508c5d06a2))))) (q (q (q (q (w 0x19fa074c67f15c1 0x388c36b8939000a 0x3340194159856a 0x1ab418e81591c72) (w 0xc1418d8a85143a 0xdbc04a8e230632 0x902019c2b71c46 0xc2c44040958a0a)) (q (w 0x10449c40cd9136 0x56040801482b3 0x10b2040c2910591 0x17cc0f1415d8036) (w 0x5fe1c584de82db 0xf920cbc5b90849 0xe1c217419f8b72 0x6d62e08b248343))) (q (q (w 0xb20c8c2a70321 0x23745cf402d8b86 0x7161aa88248373 0x12920f1c5550665) (w 0x170c23c41eb8a6a 0x7fe03784be83e7 0x2b8208bc389022d 0x1b8c570413d827a)) (q (w 0x88636c8ae08403 0x2b82051c0a315c1 0xd84570422f8a6e 0x8fe1b18ae08473) (w 0x2b82120c36715c1 0xa14570424386ca 0x9a636a8ae0848b 0xbba135c6c3057d)))) (q (q (q (w 0x1b0c17b427d8d86 0x4e609c8a84850b 0x2a12092c1251509 0x17c54242938a0e) (w 0x6760ce8a8480bf 0x2a120d1c1a31509 0x66c542405d80ba 0xa5609682ec8337)) (q (w 0x2c82096c12d0359 0x9aa0d6c0bd0826 0x9ae256816f82de 0x52a14bc28f092d) (w 0xf1a0a5c51901b2 0x17cc1388bdb0112 0xeca151cbe10b7a 0xe641e042a785ea))) (q (q (w 0xb0e5a08a28857f 0x5be115816f00c1 0x352164c0310f71 0x23f2166c0a3027a) (w 0x8e405d42d38132 0x169c0514239847e 0x18a407680991072 0x33c0cc8252847f)) (q (w 0x5644634199851a 0xb9e59f88e484a7 0xbb6428828f0a51 0x12d40fd814102dd) (w 0xbe01780128283 0x8ea0fdc5b51475 0x4a0efc4b503be 0x10340d0423b865e))))))) (q (q (q (q (q (q (w 0x6942df8dbe8343 0xe0a0d2c28f055a 0x45e60581a9022e 0x2ce40ee81b70509) (w 0x261c260811501b2 0x1a3402882990062 0x14653080a505c6 0x11041a984b91411)) (q (w 0xc46918d27130e 0x45c09980a5105e 0x30c47b814312f6 0xc3c0568325017e) (w 0x1444a88a6105c6 0x2c0424e8c7e822b 0x25ec4c389a70736 0x45e146829b1816))) (q (q (w 0xc44bd84b9130d 0x227442781171646 0x364064811311ee 0xcdc08782cf0096) (w 0x2984052829f05c6 0x25ea025c05112a2 0x49452c8381051e 0x7644d3828511ee)) (q (w 0x71c1c18249061a 0x254408a88f10096 0xb8c53080a500a2 0x89417e404b8d1a) (w 0x7840de820280a3 0x348401e80dd0e2e 0x1bc25d403d872e 0x31e43a3885c8193)))) (q (q (q (w 0x3252087c79d0f46 0xeec2c8866d0aba 0x7a41e58017021e 0x17405d40178b62) (w 0x44e09282fe821f 0x146714824300a1 0x44e71482410225 0x365a08ac8510589)) (q (w 0x78420a411790a2 0xa4c02f8dbe824b 0x6a6158805080bf 0x6de31484ab0145) (w 0xf0420a80dd1a41 0x1a5428e80c88483 0x7160e284d48487 0xa9a124c3eb040a))) (q (q (w 0x23a142cacb099a 0x2ec11282fb0272 0x1742648dbe811f 0x68c0cd808e8273) (w 0x66e1448938811f 0xe8434c869b03cd 0x68e67286bd0f9e 0x19ac233890f02f5)) (q (w 0x1440878dbe82f7 0xe6c5c6410f8226 0xcc2de88c903cf 0x2ea112c5cd0bde) (w 0x3520d4c1a90226 0x169432c813d0c52 0x3562f782790b7a 0x7d406a830b05cd))))) (q (q (q (q (w 0x231a06ac5cd044a 0xa2647e82258066 0x72a149c1f5167d 0x1f5422785311a22) (w 0x1a6424c83ab0f66 0x1f3c35e83a10cd2 0x197432c89db19ca 0xf242de82790bde)) (q (w 0x173447e8a3b01aa 0x33206ac12f0336 0x35435c88f30526 0xbb414440cd91fa) (w 0x3360668817051a 0x4a06ac5f103d5 0x46a066c0cd01d2 0x334131411b827a))) (q (q (w 0x3340748e8c819b 0x285c16240cd91fa 0xac40d4412f83ea 0x70434c84148337) (w 0x1d4c3e786bd074a 0x93c2fe8d8f171a 0x44c02880ba8353 0xc8c54a822480a3)) (q (w 0x3bc54a89d48177 0x205c0768a670176 0x24e2066c0cd11fa 0x3a406640ed85d6) (w 0x8453382890332 0x80449c40cd91fa 0x33612280cc81d3 0x28ea077c0b71161)))) (q (q (q (w 0x7ec2e64113859a 0x15140b089dc8333 0x7cc12a83c10326 0x196421883ab0e4a) (w 0x1f3c35e889f090a 0x5641278bbb0a6a 0x9e42dc8c6f0bde 0x4e40fa8a668327)) (q (w 0x1ce406341398336 0x26d420382a90556 0xc8c09c40c791ba 0x123408d81908397) (w 0x72c440411b91ee 0x64644d83210616 0x5c1338bf90105 0x23b40a480471b92))) (q (q (w 0x1ff40db89f3018e 0x2a04134401791ca 0x11e28c81f5027a 0x7a415780870409) (w 0x15142a480470956 0xd041a1837106e6 0xe941cd8017066e 0x4e450787fd01ea)) (q (w 0xc2c29a87cf0646 0xad40ac85bd036e 0x226200bc3210c9a 0x11e31c839b03f2) (w 0x2e3460c83a10dd5 0xddc12f804714e6 0x24ec417864d10f6 0x10fc1ef80af0316)))))) (q (q (q (q (q (w 0x33400b8012808f 0xb940c885cd102e 0xa2447e80cd0082 0x28c0cb8a3a802f) (w 0xcc12940838c52 0x28e191819c8067 0xac40cd807b0259 0x28c649807b9c52)) (q (w 0x5a453940a38642 0xbc411f807b060e 0x152421f80a3107e 0x140c98a3b0616) (w 0x33419080330d1a 0x5c0b985cd102e 0x13cc18040a391fa 0xe4c1f5821518f2))) (q (q (w 0xcdc0b0834105fa 0x27fc1ef8549008e 0x1ec03f819d015e 0x20bc0b98e290562) (w 0x46c0db85bd1276 0x89406582e5036e 0x9a2023c9ab102e 0x4f419b8e29123a)) (q (w 0x2464041837707de 0x894020804704da 0x173406688fd0146 0x14200bc01702e6) (w 0x5c5144047833a 0x36fc0868dd4802f 0x14a424a84cd1ce6 0x5a028c0cf1666)))) (q (q (q (w 0x1ee14488fd129e 0x5c03d823d141d 0x5e009828911fa 0x93c5e381810831) (w 0x1f3c05b8b0901de 0x339203dc1850a92 0x227c2a487cf0342 0x5e130801680ff)) (q (w 0x352023c047021d 0x6d4084803b037a 0xe6c7348c671c86 0x23f45dd80770b7a) (w 0xa240ac82211476 0xadc2e680cd002e 0x14410b403b91fa 0x1060208e0310a2))) (q (q (w 0x1460c58b0700ed 0xa240208a67019a 0x5c47e803b102e 0xc2463988f480ef) (w 0x884020807710a6 0x5c01d88170512 0x7d4082403b91fa 0xa2401d821110aa)) (q (w 0x1b2020c8fd002e 0x2b4c24784991796 0x190445a826d1a52 0x16f42f98abf0392) (w 0x1de1108a3a80db 0x23f4066804100da 0xc7c00b85cd0076 0x5e130803b11fa))))) (q (q (q (q (w 0x16f468d82351bd1 0x5e00b8a288077 0x10040aa8153059d 0xafa020c29f0496) (w 0x33943e7818f02fa 0x17bc44f85b50a92 0x2d2c6c9406d888e 0xce01988fc8107)) (q (w 0x23f400b80bb14cd 0x11e0d780468147 0x23f401080a30025 0x28e1d08b8c8043) (w 0x2ee5fc85231565 0x31e05e85b505b9 0x229c3cf841f0435 0x6d41e9803f077e))) (q (q (w 0x16d41cd8447188e 0x8413989388197 0x1454a8262819f 0x23f400b80cd019e) (w 0x11e6e78046819f 0x11c159828506e9 0x57c04a8a951b9e 0x11e5738e030d82)) (q (w 0x5c09e80cf056e 0x24e2067c02111fa 0x23f406680050422 0x35600b8a950042) (w 0x11c2b5867519bd 0x380c6e786c10bc2 0x84573801701aa 0xadc2e685a10aaa)))) (q (q (q (w 0x12023c8fd019e 0x279c112400580a2 0x5c0198263000a 0x1647e80cd008e) (w 0x1da019c15d0ad5 0x24e2002c021000a 0x1334181402190c6 0x2a5474d8004808f)) (q (w 0x12200bc8fd002e 0x98a028c4450fba 0x2fec1704017802e 0xe4c0248c3880ef) (w 0x33e03b8cf10e46 0x115206ac9b707ce 0xda4067410586b2 0x5c18f8004819f))) (q (q (w 0x4bc463400591fa 0x8041b789ab064e 0xe0a00bc25103ee 0x8cc08384a1087a) (w 0x190418a86991182 0x23143fc85f3187a 0x373c22c41099a72 0x34e408488da821b)) (q (w 0x28ec1288017025e 0x7dc1b788f10256 0x84c002401785c6 0x3a607480048213) (w 0x42451d8d39118d 0x944002410f8b9a 0x147c1dd82f88237 0x1e741c988710176))))))))) (q (q (q (q (q (q (q (q (w 0x2bc1d089350602 0x20bc49d8b8d136e 0x190419581c103a6 0x205c2d085f30aaa) (w 0x42451d811b0792 0x3342e68005002e 0x6ac12b401781d2 0x1200bc10f002e)) (q (w 0x42651d80bb8256 0x28a2087c3891271 0x17f40094017802e 0x173400b82510cc6) (w 0x41c1c14017800a 0x173469c80ec825b 0x4ac51d40ed918e 0x974478812c8273))) (q (q (w 0x31ec195825f1182 0x232446d84c7062a 0x46c09c85f31a72 0x1406685cd01da) (w 0x844bc40ed802e 0x245c10089ab18de 0x3b408d814d1476 0x862e68005002e)) (q (w 0x8bc16084210529 0x136c25c822913e2 0x4b600282d9019a 0x4ba09ec32b0025) (w 0xcac002812f86de 0x46c076801712a2 0x25ec09689868293 0x77458d812f0656)))) (q (q (q (w 0x169432e825f0416 0x28ec2f98149088e 0x5c01180cd0176 0x46c00280ed05b2) (w 0x28a401085cd0b46 0x861008004802f 0x269a011cc691355 0x31ec21980bb8256)) (q (w 0x724010802301db 0x1734002811b002e 0x34e419380ba802f 0x155463780d48043) (w 0x6e41c940238b46 0x2eb404840bb87d2 0x76403f8035079a 0x2ec0a8817d1872))) (q (q (w 0xdbc4db83e70046 0x15542b580cd000a 0x8e51d85cd0b46 0x173408d8021118d) (w 0x21445a04021800a 0xc1c06ac84b0123 0x4b61b788390916 0x15541fc80231451)) (q (w 0x168c002812d13b6 0x7040e982750b9a 0x168c0098433062a 0x46c0958a3b0be6) (w 0x173400280170042 0x292a00bc0cd01d2 0xcac44d82d71442 0x46c0108005002e))))) (q (q (q (q (w 0x5c0e480ec802f 0x142e6811b01d2 0x4a00bca3b059a 0x1d4a010c11b064e) (w 0x1d4a011c5fd045a 0x57402840ed8bfa 0x110c1b480bb1872 0x36f419e40518cba)) (q (w 0x110c028806b04aa 0x7040e982330cba 0x227c18a802301da 0x8e0d485fd04ea) (w 0x10d2010c021118d 0x4bc01040518392 0x45c3fe40ed800a 0x86c0364117902a))) (q (q (w 0x276c08b8023088e 0x4c183812d062a 0x28ec0cc85f301da 0x46c1b780cd0256) (w 0x8416b85cd01d2 0x46c09e4021800a 0x8ac4c340218042 0x28a2011c0d901c2)) (q (w 0x46c00940218042 0x173400b805100db 0x26c06340178042 0x32c0ee84808043) (w 0x3ec60d836880a3 0x63c1b480768197 0xb340cc40778196 0x2b4c20440ed8b46)))) (q (q (q (w 0x2f2a08bcd290ada 0x2f1c61d83691a16 0x173208dcac11216 0x23140d140ed81da) (w 0x4ac51d88b30bde 0x141b780e901da 0x3b62e6806d002e 0xb1c11c805d16e5)) (q (w 0x373c086838300be 0x28a2096c14311e2 0x23a09ec00505c6 0x4f4533408f820e) (w 0xb1c02e81a6827b 0x373c086823900be 0x23c443f88cd038e 0x23ac08381c680bb))) (q (q (w 0x4b4514405f911e 0x17418888f100be 0x41c047838280bb 0x20f441c8143044e) (w 0x3b409e812b00ba 0x1b400b8005019a 0x231c194806c802f 0x9640424017802e)) (q (w 0x44c02ec1cd0b7a 0x10d42e6801701d2 0x17340368017039a 0xda405d4017918e) (w 0xae45fd405f983a 0x124404181c300be 0x276c188829f0496 0x20a02fc5ef0b6a)))))) (q (q (q (q (q (w 0x17a041c5ef0b6a 0x1409c809b06de 0x334036801701d2 0x315a00bc8c70b9a) (w 0x17e1e083930822 0x21609780d51071 0x299a047c39b01e9 0x2ee00b800504de)) (q (w 0xc5c56c8df1102d 0x4ac51d85ef060e 0x1b405d8a6705b2 0x2ee00280170b9a) (w 0x205a06ac2d71451 0x28ec2f78307022a 0x5c06a85cd0256 0x354265800500da))) (q (q (w 0x356002801700da 0x29442888b1102d 0x3b461f8d8081db 0x173403680170212) (w 0x4d404f8122802f 0x1ecc395874b00b6 0x2fe403f85fb08a2 0x31f457a8ac101f6)) (q (w 0x2c5c0c28545062e 0x2c1c03f405b8b7a 0x31f409c85ef01de 0x3a42de8017030a) (w 0x1403680bb01aa 0xd62002c5cd019a 0xcfc1bf401786aa 0x1fe11d800480db)))) (q (q (q (w 0x1fc04fc6f30025 0x6ec05c83c48177 0x17fc05140b9853e 0x33631b85d68147) (w 0x3740f8884508b9 0x21f40b240d59b7a 0x3a61a78ae3109e 0x52a076c121154d)) (q (w 0xd3c44e863f01c6 0x17342fe86bc81c7 0x2ee00280bb0d2a 0x3be05b818515d1) (w 0x253205dc0bb1475 0xdaa07ac98309a2 0x2a2a083c11b02fa 0x24e4009800500a6))) (q (q (w 0xc5406d88fc8213 0x1408480e700a6 0x1bbc49c40539272 0x39e223819e81b7) (w 0x278c0588089022d 0x74414f8a610136 0x66400289db0146 0x2ec2f980530c9a)) (q (w 0x1ac1fb41098b9a 0x2b745e583b917e6 0x276c04482750146 0x17cc3268199000a) (w 0x1ae02985cd0176 0x20f406f8887019d 0x1ac0e081d303ca 0x1fe443f88cf0112))))) (q (q (q (q (w 0x28c4ed82750212 0x19340cc85cd0be6 0x1402980310176 0x35e06b897a819f) (w 0x226c4c3804b09a1 0x17cc0e8864101a2 0x2ec32681990b9a 0x43600280530062)) (q (w 0x14c2e685f30c81 0x43446341138176 0x33e03f80cf01ae 0x23244a8810901a1) (w 0xf6c59640cf819e 0x35e13a866b093e 0x3384014810907a1 0x2ec13880530b9a))) (q (q (w 0x14c03583d08213 0x4362e681c90176 0x2944111887100b1 0xe943b986351912) (w 0xed40168275033e 0xa8c60c85eb0ae2 0x6642f980890146 0x72400280530c9a)) (q (w 0xb605d82710b9a 0x18d40b380d71c25 0x17cc2908add0d92 0x31ec0e4864d0332) (w 0x173402980bb000a 0x1640a088ce80b3 0x2314464802d119a 0x33c63d81090ff2)))) (q (q (q (w 0xb605d80050b9a 0x1dac3a281f110b9 0x2c41ab80110e2e 0xa7c5698d39017a) (w 0x5b400f824b13b6 0x142b6855914c2 0x14c0cc81d10be6 0x462e680bb0c9a)) (q (w 0x25444bd8171052d 0x5b41ca801101a2 0x14c53080a5064a 0x462e681d10176) (w 0x4200fcd2915ad 0x6c4c04011805a 0x51c59e816d1a22 0x9c4123801f033e))) (q (q (w 0x17342f981d10022 0x2ec029864d0332 0x102008c8c7005a 0x229c66583d901f2) (w 0x2b4c192818714a2 0x276c320803114c2 0x111c10d82751796 0x15b4336816d0732)) (q (w 0x17340e885f3000a 0x2ec32680530332 0xe7a00dc005005e 0x261c05480e10222) (w 0x25ec02581a514ce 0x19ac2ac89111136 0x5b42b68bcb01a2 0xa7c0528ad3064a))))))) (q (q (q (q (q (q (w 0x19340cc85f314c2 0x74452c83c9005e 0x173405d800500a6 0x39c123401b8036) (w 0x74452c801b003f 0x6e05d80530b9a 0x29444a48ce70a8d 0x4400d88c6805b)) (q (w 0x9bc189849a8023 0x1fc002802f01e2 0x221c03b401b8022 0xb1453380a501be) (w 0x1ac04481c103a6 0x276c051801b0022 0x14c0cc800504ea 0x2ec2e685f30c9a))) (q (q (w 0x1ff46db8bbe8083 0x9c01487e91a82 0xb5c00d80050082 0x5da020c01100fe) (w 0x23aa025cc4517b6 0x288402588e503be 0x37c2b682750ab2 0x6642e685f314ce)) (q (w 0x2ec00280530c9a 0x992025c11305ae 0x210c03b80598c6a 0x288416280a514ce) (w 0x173402581c103a6 0x14029864d0332 0x1ee43c882d70176 0x1402980310082)))) (q (q (q (w 0x10600d807f0022 0x74c64482650209 0x1ac04480a30382 0x37c13a84d1111e) (w 0x1fc4448883904fe 0x6c0208889110a 0x19340cc85cd0be6 0x14c018802f0176)) (q (w 0xa45d04041800a 0x9c4029810d004a 0x1fc14080410176 0xa0400940418026) (w 0x17342f983488097 0x14029864d0332 0x7c46de406b8176 0xe4c1bc83010ed2))) (q (q (w 0x66402c85cc80ef 0x2ec00280530c9a 0x37c658802c80b3 0x9d44ed806b0062) (w 0x97c32b862d00b2 0x14c0cc80050cba 0x2ec2f984470c9a 0x7f440b402d8b9a)) (q (w 0x17cc020801105ae 0x28e02985cd0176 0xb5c051802d08ad 0x512008c0410022) (w 0xb62f985590382 0x229c03b803907b1 0x20e4433803101be 0x1644338011005a))))) (q (q (q (q (w 0x111c03589db04ea 0x19340cc85cd0be6 0xf2405d800500a6 0xa0400d807f0082) (w 0x7a008c01300fe 0x10400881c914b2 0x4605d80530b9a 0x4200dc2d30009)) (q (w 0x2ec2f9800507da 0xd3400240118b9a 0x24e4016c2eb003f 0x4c2020c0630073) (w 0x44002869d0d42 0x28ec04f88fc80a7 0x129a02cc0050132 0xcb2031cb7f04d6))) (q (q (w 0x44027406b8f12 0x23841df404f85c6 0x7fc0d8804505aa 0xeac3b187270f3a) (w 0x74337817f08d2 0x2bdc23d8c4706f6 0x1fe4462806f0e16 0x3dc2b285e90bf6)) (q (w 0x16ec1cd8b230d7a 0xb8c006804f122e 0x28ec2e6801101e2 0x16402080050d2a) (w 0x1f441f401d8036 0x11600280110622 0x28ec00882910032 0x7b410f82188033)))) (q (q (q (w 0x164408f832d0c76 0x1d443ba8789162a 0x90c06484691906 0x442aa85a307f2) (w 0x14d4002824f0d2a 0x38c196404f8b9a 0x2d043c488cf01d6 0x120c62380a508d2)) (q (w 0x1401886950022 0x11a203ec5cd0a6a 0x3ac12180e300d6 0x1a5400887f9119e) (w 0xfb42f4824f0062 0x1ae2e68535000a 0x85420a866f1ba5 0x2efc5e3847d03ba))) (q (q (w 0x2d040528d17023a 0x1f41d2856900d6 0x17a429a8d8f009e 0x3bc06f824f0bc2) (w 0x142e68a6707da 0x6451d80110522 0x16400d801d122e 0x13e00280990082)) (q (w 0x2bdc0528b41118d 0x26400e8019009e 0x16402080050b9a 0xe6c07b40198036) (w 0x6600c8a288037 0xcfc58a86c7059d 0x90c064837f1906 0x19c41f687cf0bf6)))))) (q (q (q (q (q (w 0x1434a85cd0aaa 0x302c51d401d853e 0x354c1a38bce809f 0x1a5400885550c62) (w 0x173400285b50bde 0xb5c265885080d7 0x70c11b407d9682 0x28e1978004813f)) (q (w 0x2ee2e680a5164d 0x20fc41e82b104ed 0x12e00f804a817b 0x18c432083450c49) (w 0x33e2e685bd000a 0x231a025c04b009d 0x12c03f404f80aa 0x1fe02588fc80ab))) (q (q (w 0x1fa02ac0550646 0x373c09b407f856e 0xb4c02a828f00fe 0x26dc1c74055800a) (w 0x142e685550c62 0x9ec1e1407f8022 0x10541808057178a 0xf0a068c0050b9a)) (q (w 0x15c5e28657011a 0xc0420a841f0c5a 0x17340e18005031a 0x2fcc2f18c1880af) (w 0x17342de80d102ea 0x2360028181177e 0x872025c04b00a9 0x155c31685d70c5e)))) (q (q (q (w 0x142e68771075a 0x15600881290022 0x5ec20b809d08fd 0x16f40e785650ad2) (w 0x3461e89a4813b 0x1a542e68159118e 0x22c0ca400d800a 0xeb43ad851d1a4e)) (q (w 0x11dc04c87850f0e 0x3a2045c04b000a 0x44045832d1146 0x17a461e84770132) (w 0x1bc29a83ed0bf6 0x12c00285cd0d2a 0x147414384188117 0x12c0028ded1a46))) (q (q (w 0x2b4c09282d081af 0x2f1c23e866f02fe 0x2040b540e18a6a 0x23c4045804d0622) (w 0x3c423b80990022 0x1434a85cd187a 0x20606b80e0809b 0x30f43fc808f013a)) (q (w 0x14d41f685fb0bd2 0xf7c194869500de 0x142e680af0b7a 0x15a404040e18096) (w 0x38416c801b01ee 0x1bc02683df015e 0xfb42f485fb0a6a 0x17340068c3d0b7a))))) (q (q (q (q (w 0x3c402580050d2a 0x173461e8018801b 0x1434a84770096 0x26400688fc8033) (w 0x3600c800508ee 0x7fa00dc1c50215 0x114045404d8a3a 0x39419640458032)) (q (w 0x164c2348a510f12 0x23c04e82430192 0x11dc04c8011035a 0x17ec2f48695187a) (w 0x1429a85bd07da 0x20600c804b0b9a 0x15a43bc8c470755 0x1940348203041e))) (q (q (w 0x11404080250052 0x1a5461e84770132 0x16f41f685fb0bd2 0x173400280190a6a) (w 0x9403d8a66804b 0x12c2e689390a6a 0x26447e800d0032 0x36016800508ee)) (q (w 0x4416583a10261 0x2f2c00684770132 0x17342da84390112 0x660258041000a) (w 0x9615280b10575 0x1a840078bdf0829 0x9416580190742 0x26c21c8bcb0112)))) (q (q (q (w 0x12c2da81cd0816 0x3e00280410b9a 0x26c15c80c50031 0x445e581308033) (w 0x300c00684770132 0x142da8bc71216 0xdea012c5cd0082 0x15c02989950ace)) (q (w 0x300c00684770132 0x142da8bc71216 0xb62e681d50082 0x6604d8019004a) (w 0x2f2c5c580790595 0x1a8405880c50572 0x17342da80050112 0xd2c012c04b0082))) (q (q (w 0x26c00c86a1182a 0x3054012802d000a 0x1404d80190d42 0xb640fa8d968033) (w 0x2172012ca1d118e 0x1d02016c1e10552 0x16d401681bd0772 0x640128a66805b)) (q (w 0x11dc04c88fd004b 0x1db43bf4045800a 0x55c10c821f066a 0x18fc0f0862d0a3a) (w 0xc4622884f113a 0x3423b80990022 0x140208bdb0d42 0x11600c80450096)))))))) (q (q (q (q (q (q (w 0x21fc46781e51191 0x14020804b0062 0x79c25983d280a7 0x1042e685b50736) (w 0x1ee54a8a2880f3 0x1fe402989f900f1 0x104025803100f6 0x18b428e8a67000a)) (q (w 0x213c44e834f169a 0x1a845ed8be1182a 0x140258019004a 0x11dc04c88fd008a) (w 0xd543654019800a 0x2bc04d8c890852 0x242c14589350a6a 0x140618b2b00de))) (q (q (w 0x17342da80190096 0xdb440240258082 0x2bc018802d02b6 0x14d404483df126a) (w 0x142e685b50032 0x1ff2016c04b0082 0xac6a0813b03b6 0xa44178b690ff2)) (q (w 0x14006802d004e 0x2ddc12d402d804a 0x2c8c06085550c62 0x442238af700f2) (w 0x14d40448025015e 0x10400285cd0032 0x358c02940458096 0x1040258031008a)))) (q (q (q (w 0x94016825d000a 0xf1c2f883aa808b 0x2f841fe8393178a 0x44044804517b6) (w 0x24d429a84770132 0x173402585b50032 0x6601680050082 0xa43fc8d410935)) (q (w 0x11dc04c8019004e 0x23f40168025000a 0x299c00284770132 0x3e03a800e8033) (w 0xfac38a841f11a1 0x960f0804b0b9a 0x9405582ab020d 0x37c1b6820703c2))) (q (q (w 0x646c888c50112 0x1042e6804b0b6a 0x92016c00f000a 0xf4103874f01da) (w 0x646c880df06da 0x17342da80050112 0x9201ec04b0082 0x3644622863f01ba)) (q (w 0x16d45f080890032 0x1402085cd0096 0x26c4595808c804b 0xf40578185016e) (w 0x646c88089004a 0x1042e6804b0b6a 0x35d46014025800a 0x1401680251086))))) (q (q (q (q (w 0x1fe467b8ad2804b 0x3c00c8025177e 0x12c0638040801f 0x9600785cd0032) (w 0x289c514402d918e 0x3c0168a1d007b 0x18a43188050805b 0xc44278c45119e)) (q (w 0x17340258be10032 0x28a2022c0050082 0x18c41184051801e 0x311433b83910c52) (w 0x14416b82bd109e 0x94002802d008a 0x1cec01e88c4804b 0x3c400284771086))) (q (q (w 0x1fe2016c00f0032 0x350401087fd007a 0xb401280270052 0x1402085cd0096) (w 0x26447e800f0032 0x3402c800508ee 0x3e40b800d88ee 0x6602580310009)) (q (w 0x12c3dc8141122d 0x4ec0314021800a 0xe443dc84b908e2 0x1ee2012c0050096) (w 0x373c01283030972 0xd3c4a54025801e 0x227c468805517c2 0x17bc1b68c1f1832)))) (q (q (q (w 0x12c00286950b7a 0x1341d640298b9a 0xcb42fd87850f02 0x442e683ed0f9e) (w 0xb600286950096 0x1f3c01685fb01d1 0x1734025800507da 0x6401240298052)) (q (w 0x195a00cca67021e 0x92c60f8187049a 0x17342f78447098a 0x9600286950096) (w 0x6d41df83990505 0x12c22385cd07b2 0x373c70180468083 0x11473984a8808b))) (q (q (w 0x380c4788dcf1b7e 0x1742e64045801e 0x11c01b8066808f 0x3c00c8dcf06de) (w 0x2840694047821e 0x71c19b82cf10fa 0xfb43e785fb1452 0x1401888f1001a)) (q (w 0x19c400885cd0096 0x1a542e68555053e 0x20ec08c404d800a 0x97446784b908e2) (w 0x1466e788f110fe 0x71c25c8337012d 0xa7c44d898705c6 0x2140188051009a)))))) (q (q (q (q (q (w 0x23c46e7810f008e 0x14008800d0096 0x1145338019001e 0xe4009401994ce) (w 0x102468a856a8073 0x5a022c00d0b9a 0x3ec3e380fd031e 0x12c002804501ba)) (q (w 0x26c2c980b8802f 0x12c2de81cd1a5e 0x11600280190b9a 0x2403280691011) (w 0x37c0148001000e 0x6402280050096 0x2144463400186de 0x228c015802c800f))) (q (q (w 0x114002836f0002 0xae40e180168003 0x131460f80250106 0xc434a85b50bde) (w 0x12c14f849101be 0x1f1a004c5cd000a 0x3741d580fb05d2 0x17ec09f82430152)) (q (w 0x1a5400883ed0f9e 0x12c14f84910622 0x1f1a00bc5cd000a 0x2c06e80d506aa) (w 0x4fa005c04b000a 0x441f687cf0bf6 0x1402583110d2a 0x5c00580258b9a)))) (q (q (q (w 0x12c14f849101be 0x2600485cd000a 0x11b442281ef0781 0x942fd80dd1b7a) (w 0x124406f83ed0f9e 0x1554338800d003a 0x1434a85cd0096 0x26c004806b053e)) (q (w 0x10aa004c01906de 0x213c622889d04aa 0x1f3c01680050096 0x4004801f0b9a) (w 0x1e12005c36f0032 0x6cc0eb832d0ec2 0x19040f1858f109e 0x442f48637019a))) (q (q (w 0x168c2aa80050d2a 0x21f403640178b9a 0x17ec1a7863f0412 0x155400b83ed005a) (w 0x241b7800d0016 0x12c2e680190002 0x2443fc400b800a 0x2400580178fe2)) (q (w 0xe400780130002 0x148403088908003 0x222402580050a32 0x2602580050192) (w 0x2e46780611191 0x230200ec03d118d 0x7600e88810122 0x2c1e383ff0081))))) (q (w 0xc444e85190a3a 0x2f6c1c7862d0c62 0x16d4025801117c2 0xb0a012c0050b9a) (w 0x5c00e802510a2 0x400c845f06de 0x4b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135032463375482908),(2,1867902),(3,117107988004892),(4,2542574901125370320491430610642188354552397830),(5,67103242112291333256839220),(6,1867861),(7,1867988),(8,1867821),(9,2064508),(10,1207009233309114377),(11,7859182198718338400263),(12,1026926822341967896),(13,11601918229613591696396466466606030214583021518852),(14,7859182202017678688284),(15,15301845105),(16,1026937819874639944),(17,76170185853988739943178263),(18,4624916810424451823553822840913948),(23,8523841601),(24,69827109331031),(25,17946687563788653775548177312309706761),(27,66527366176809),(29,626463856425884290381859168297),(36,9740205152083120300036),(37,1867872),(39,117110941622324),(43,310356296086929791574173282399301448810500),(45,170161290305785447400738084935358843396116),(46,4464575992128224960536),(47,9866295828222950045200547376770221205823554633732),(49,609133300449902632736692101217),(55,69827176439839),(56,255037713424245772007684309001),(57,2072817),(59,16948995699194092516736370865665523716),(62,959372835650084989),(63,4624669196726293868870368474939398),(73,1825629815405912092242252031639556),(74,1139548158974074924),(77,434183),(79,1416236172095240544291959672876933155362226180),(81,16980410560),(93,125354325221417),(94,959350287406366744),(101,2292152465529233398915513681346564),(103,8412260295296122937385),(104,310356296086929791574173228354456652922884),(107,310356129974029799988313920396890493657109),(109,16980123768),(111,69825498177561),(121,120960709206169),(122,72543408174461873608638536),(129,1134990672538083352),(147,2454426608218495019179771135467526),(157,16577650790),(160,7933059328925179363425),(161,106114751733804),(167,54710460599151134968643609),(173,8523620383),(177,21103948884453163779499441867626586118),(183,65894390228326215200850017),(188,1967552202690279148712435183230982),(193,1349347547130015785323133463859855702976831494),(196,508960089105997849),(204,131956697145449),(213,197),(223,88859811156718598131875874),(239,968391031363280998),(283,21103563402291030491521309228341968900),(288,1182071540035844929757387300300013553194156036),(292,11601918229613591696396466466384615241402929954820),(293,508966138500522031),(318,1135043458425151585),(319,1416251145018596117159293585375634891890556934),(356,117656267989089),(365,34156139369260884686962705),(367,626473226818993890659621290028),(384,14499438098204019703812),(407,16980115583),(413,12885942392),(429,572019282398683227),(438,69826572050473),(447,1783483732595408962),(450,67),(452,2040001),(454,11602029756485432190695307541506420752190298857478),(455,18777576772944821306855459870476582918),(456,199),(457,1765436344710070278),(465,53331481894944),(467,97926090784102505085403161),(470,1806001730732261442),(471,4464440851153048338457),(472,1751958535203815490),(480,262470491963644309505084358662),(481,1765480877145587718),(487,172883549261455172962130883881838143807494),(502,8523849836),(508,57181517660167),(509,544517586435401577992574348369483201396754),(522,262470491963644302907209203716),(524,277330608654923735874344075280),(527,14610330273066020192322),(553,4169432557562143907857),(555,959372835650084888),(559,16980123760),(564,15053106181177403457602),(569,18777495616067494669313715428829306886),(584,454892702778204165),(615,4464621033075522535472),(616,968391031363141734),(660,990910679572979860),(742,1867876),(799,8523309078),(906,14647012050793696116740),(907,14794586003383372529668),(914,3252489),(946,3350821),(960,3219773),(988,1753174),(991,4161183782),(997,990909029164671124),(1014,307042983687591156904517713964),(1035,1736788),(1044,3800358068347996520473),(1049,436896996167753753),(1063,8523726907),(1064,117110136283164),(1107,3763523139640452431888),(1123,1474612),(1128,4169450606599229218833),(1150,1572928),(1161,2147688455),(1163,1638472),(1174,4169401049959085973529),(1178,62128916766737),(1180,2031736),(1240,62128917159968),(1243,508963939410526255),(1275,69825498636320),(1294,1523770),(1296,12550865077),(1300,1376296),(1309,1966192),(1328,3557064724),(1331,1245208),(1402,3578997135614385790996),(1411,62128917127200),(1427,55528894308372),(1433,14161453204),(1434,3837359656632314044433),(1439,12550840468),(1440,106115020169364),(1449,3252549),(1517,69826572148783),(1520,69825498406943),(1527,11695532999000167858180),(1532,6509813783),(1543,2576145827664353961188406121930758),(1548,486445941138989091),(1575,9076798001593969721415),(1598,184665178854596613),(1601,38387305919409498479984711),(1644,53332622417945),(1660,81915763957768),(1673,5719862354967447539159380231602188),(1677,3984965149812410720297),(1681,53331682893845),(1683,69825498669088),(1684,486445941139071012),(1694,138551350435869),(1711,436900845800628241),(1737,3984965149811403948052),(1775,139104060407995),(1793,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xcc4054855917dd 0x34a46c9856d0922 0x6fa014c5cd0022 0xc042a387670d8e) (w 0x1dc1c780a9089a 0x4406f824b0196 0x70c002804b0b6a 0x1fc015c5cd03aa)) (q (w 0x1ae41b7802901be 0x422f85b50136 0x142e680190096 0xe623983c0805b) (w 0x2f842f885e306b6 0x5c00e802517b6 0x64025800108be 0xe200bc0050b9a))) (q (q (w 0x1e14037833117b6 0xd6c36083ad0d26 0xdbc2f085f10bc6 0x470186b90022) (w 0x173400c804b0136 0x1fc03b401d800a 0x7540c7817d0496 0xdbc014802d0386)) (q (w 0x12c2da809b0d72 0x5c00e85cd0032 0x8da012c00108be 0x124404d856d0ab2) (w 0x27c2e680050542 0x2f84248838f0c62 0x7401282a117b6 0x441b780170136)))) (q (q (q (w 0x12c000845f0b6a 0x3c00285cd0032 0x23940b788ec802f 0x23d41e781630062) (w 0x142e6804b0ffa 0x12c607884e803b 0x962e685f1000a 0x94013c0270c7d)) (q (w 0x1b04355801d1476 0x6400b85e11bbe 0x470186f3000a 0x1c59f88c6803b) (w 0x12d449688e4800f 0x214429488ed114e 0x2304018836d01be 0x28ec46880cf000e))) (q (q (w 0x16f40008e030de6 0x1400c85cd002e 0xa2003c01d0096 0xdbc003809b039a) (w 0x5c2de80010d72 0x1e00e80190b9a 0xcd200cc45f0001 0x2f6c46883930f02)) (q (w 0x1ae4008836f0032 0x2f842de801d0002 0x17340258007004e 0x1b02003c005002e) (w 0x19d433c809505be 0x346c1ca84950f96 0x74003803b0176 0x16f400080111c06))))) (q (q (q (q (w 0x36c00785cd002e 0x12a000c3850002 0x14000868d04fa 0xcec0008005065e) (w 0x2a000c001000a 0x27dc004851900fa 0x103c2f4891319b2 0x17340c2854907da)) (q (w 0x12c00f80050d2a 0x115c41e40078002 0xe3466c40099072 0xfb422085e91226) (w 0x240c280070a92 0x12c00286950b9a 0x60c06b40078002 0x1bc0538415037a))) (q (q (w 0x31f42a489131a4e 0x34008818500b6 0x42de801f0d2a 0x262e6804b000a) (w 0x2e02581410009 0x17a42fd800914cd 0x142e6800707da 0x40405981d6800f)) (q (w 0x1644043856f0362 0x146418419074e 0x17342aa800d0022 0x2d4c0258001030a) (w 0xe34234876506fe 0x6142a485451a4e 0xfe4000801f0d2a 0x168c00285550096)))) (q (q (q (w 0x1f441e400f8b9a 0x2f200bc00f1072 0x17a42fd80170012 0x1734003831707da) (w 0x2d02003c001000a 0x1064447808719f2 0x33646938009071a 0xfb42a485e90bf6)) (q (w 0x205442588cd030a 0x1734006801f000e 0x402580050d2a 0x2c1c688fe800f) (w 0x17a4004800f19b2 0x15241f68905081e 0x200453381850062 0x3434a8007102e))) (q (q (w 0x12c00285cd0002 0x62402540078026 0x9fc51d40098002 0x1402580310de6) (w 0x1ee2005c5cd0b46 0x2242007c91703be 0x24007888909a2 0x12c01886f31476)) (q (w 0xfc038400f800a 0xa7450e8101069e 0x2d0415e8a21014a 0x40c2800505ae) (w 0x3c0058a290096 0x40c28913118e 0x2e53380070096 0xf0412081e108a5)))))) (q (q (q (q (q (w 0x178c468805e801f 0x3d41b689b1001e 0x16f4006803101be 0x614693891318fa) (w 0x12c00285cd0002 0x2cd428c8c4e801f 0x260c124813b1abe 0x244c63e85bd0022)) (q (w 0x3fc06c8af5014e 0xc400081850086 0x1402585cd01be 0xf3c60c80d0802f) (w 0x31f42de80171362 0x29c0c28d271226 0x1402585cd15ea 0x2bd40528b330002))) (q (q (w 0x12c00086f3001e 0x17340188126801f 0x53a00bc04b000a 0x23d441483af0562) (w 0x1bcc01b81e9002e 0x244c463800f02c6 0x2c0038001030a 0x299c002804b0b9a)) (q (w 0x443f685488017 0x40c280051a4e 0x28c003400f8096 0x1e00688170016) (w 0x2e00783a30ad5 0x77401f83c30f7d 0x20bc011820d12a2 0x1a74005400f806a)))) (q (q (q (w 0x15542d1867107f6 0x404593889b001e 0x349c41980930e2a 0x70c38b8301001a) (w 0x1244194882f0576 0x3ec06e85cd053e 0x2d40258185000a 0x26c402b400b8002)) (q (w 0x50c06e800b0b6a 0xaec07d8d270922 0x20bc593829f1136 0x440c28329016a) (w 0x12c00285cd0002 0x344a005c0010206 0x2fe402480150006 0x1d3c39489350a92))) (q (q (w 0x107c1d683b10e4a 0x349c2e680110bc6 0x12c00280011362 0xc0158d928007) (w 0x3ec187809b0b9a 0x28ec0cc80b50202 0x12c000818500e6 0xb6c2aa8032801f)) (q (w 0x26c40048003001e 0xc3c2e6800d1476 0x61405a810101f6 0x402580730332) (w 0x173405a8003964e 0x299c003800b0002 0x2d40018d3c8013 0x42e6800914ce))))) (q (q (q (w 0xe0068817000e 0x4a003c8fd009e 0x3ca004c0010652 0x12e409d839100c6) (w 0xb24025800508e2 0x2e00180050096 0x111c2678179160d 0x28ec31889b704fe)) (q (w 0x15542d1809b00e6 0x400880310016 0x2402580050b9a 0x112400d4009800e) (w 0x445838d2302b6 0x1402585cd0b7a 0x2b401080010266 0xc402e8a61017e))) (q (q (w 0x26c0e6800301e2 0x24002804b0b9a 0x3440b8001000e 0x4191802e8007) (w 0xe140014001800a 0xe49c80018002 0x1400083890675 0xd585790006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h30 h44 h46 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3909,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1895 101),Z2773⟩,⟨⟨(R u7 Z335 7),Z3983,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1205,(R (R (R Z2142 u46 46) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4068,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1497 u94 94),Z2370,(R u128 Z3312 128)⟩,⟨⟨Z769,Z4142,Z769,Z769⟩,(R u128 Z1651 128),Z2600,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1047 u5 5),(R u101 Z1936 101),Z2798⟩,⟨⟨(R u1 Z402 1),Z4001,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R Z623 u5 5),Z4086,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1515 30),Z2388,Z3351⟩,⟨⟨Z797,Z4159,Z797,Z797⟩,Z1729,Z2648,Z3647⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,(R (R Z1124 u82 82) u94 94),Z2022,Z2832⟩,⟨⟨Z458,Z4018,Z458,Z458⟩,(R (R Z1338 u82 82) u122 122),Z2258,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z687,Z4103,Z687,Z687⟩,(R u27 Z1558 27),Z2444,Z3424⟩,⟨Z871,Z1799,Z2664,Z3752⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3965,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1183,Z2064,(R u128 Z2894 128)⟩,⟨⟨(R u27 Z503 27),Z4051,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1436,Z2276,(R u128 Z3296 128)⟩,⟨⟨(R u7 Z725 7),Z4122,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1588,Z2541,Z3493⟩,⟨(R u27 Z919 27),Z1851,Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3914,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1017 u82 82),(R u101 (R Z1904 u69 69) 101),Z2783⟩,⟨⟨(R u7 Z342 7),Z3987,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,Z2156,(R u121 Z3037 121)⟩,⟨⟨Z582,Z4073,Z582,Z582⟩,(R u30 Z1503 30),Z2374,(R u128 Z3316 128)⟩,⟨⟨Z773,Z4147,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2610,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,(R u101 Z1940 101),Z2806⟩,⟨⟨Z443,Z4005,Z443,Z443⟩,(R u57 (R u27 Z1250 27) 57),Z2218,(R u121 Z3136 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4090,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1519 30),Z2398,Z3372⟩,⟨⟨Z803,Z4164,Z803,Z803⟩,Z1735,Z2652,Z3665⟩⟩,⟨⟨⟨Z164,Z3950,Z164,Z164⟩,(R (R Z1128 u82 82) u94 94),Z2029,Z2856⟩,⟨⟨Z465,Z4022,Z465,Z465⟩,(R u27 Z1353 27),Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z701 u94 94),Z4108,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1563,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3441⟩,⟨Z877,Z1818,Z2700,Z3757⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3969,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1189,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,Z1440,(R u101 Z2304 101),(R u128 Z3300 128)⟩,⟨⟨(R u71 Z742 71),Z4128,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1600 u91 91),Z2560,Z3501⟩,⟨(R u27 Z926 27),(R Z1868 u116 116),Z2758,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u116 116),(R u37 Z1909 37),Z2790⟩,⟨⟨(R u71 Z366 71),Z3991,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1223,(R Z2166 u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z594,Z4077,Z594,Z594⟩,(R u30 Z1507 30),Z2378,Z3320⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u59 59) u179 179),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1078 30),(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨Z450,Z4009,Z450,Z450⟩,(R u121 Z1268 121),Z2222,(R u121 Z3143 121)⟩,⟨⟨(R u30 Z655 30),Z4094,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u30 Z1524 30),Z2408,Z3385⟩,⟨(R u1 Z814 1),(R Z1760 u66 66),Z2656,Z3689⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R u7 Z1145 7),Z2034,Z2863⟩,⟨⟨Z485,Z4027,Z485,Z485⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2267,(R u128 Z3245 128)⟩,⟨⟨Z705,Z4112,Z705,Z705⟩,Z1568,(R u128 Z2475 128),Z3449⟩,⟨Z882,Z1831,(R u37 Z2712 37),Z3813⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3974,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,(R u121 Z2093 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R Z1445 u91 91),(R u101 Z2317 101),(R u128 Z3304 128)⟩,⟨⟨Z754,Z4133,Z754,Z754⟩,(R u30 Z1608 30),(R (R Z2567 u58 58) u178 178),Z3522⟩,⟨Z940,(R u37 Z1875 37),Z2765,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,(R u101 Z1932 101),Z2794⟩,⟨⟨(R u1 Z389 1),Z3995,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1228,Z2170,(R u57 Z3111 57)⟩,⟨⟨Z598,Z4082,Z598,Z598⟩,(R u30 Z1511 30),Z2382,Z3324⟩,⟨⟨Z782,Z4155,Z782,Z782⟩,Z1724,(R (R Z2643 u113 113) u116 116),Z3639⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z1105,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨Z454,Z4013,Z454,Z454⟩,(R u30 Z1305 30),Z2253,Z3158⟩,⟨⟨Z680,Z4098,Z680,Z680⟩,(R u27 Z1554 27),Z2430,Z3412⟩,⟨Z865,Z1773,Z2660,Z3701⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3960,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1169 71),Z2058,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z493,Z4031,Z493,Z493⟩,Z1432,Z2272,(R u128 Z3292 128)⟩,⟨⟨(R u7 Z716 7),Z4117,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1577,(R u57 Z2497 57),Z3472⟩,⟨Z887,(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2126,(R u121 Z2940 121)⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,Z1487,Z2362,(R u128 Z3308 128)⟩,⟨⟨Z762,Z4137,Z762,Z762⟩,(R u128 Z1639 128),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3546⟩,⟨Z971,(R u101 Z1889 101),Z2769,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3910,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1898 101),Z2776⟩,⟨⟨(R u7 Z339 7),Z3984,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1206,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,(R Z1498 u94 94),Z2371,(R u128 Z3313 128)⟩,⟨⟨Z770,Z4143,Z770,Z770⟩,(R Z1653 u94 94),Z2601,Z3601⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R Z1049 u5 5),(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z410 u137 137),Z4002,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1244 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1516 30),Z2389,Z3352⟩,⟨⟨Z798,Z4160,Z798,Z798⟩,Z1730,Z2649,Z3651⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,(R Z1125 u82 82),Z2025,Z2837⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2259,Z3211⟩,⟨⟨Z693,Z4105,Z693,Z693⟩,(R u27 Z1559 27),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3425⟩,⟨Z873,Z1813,Z2665,Z3753⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3966,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1184,(R u57 Z2067 57),(R Z2908 u116 116)⟩,⟨⟨(R u27 Z505 27),Z4052,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1437,(R u37 Z2290 37),(R u128 Z3297 128)⟩,⟨⟨(R Z728 u143 143),Z4123,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1589,Z2547,Z3495⟩,⟨Z921,(R Z1865 u116 116),Z2754,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1018 u82 82) u116 116),Z1905,Z2784⟩,⟨⟨(R u7 Z343 7),Z3988,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1219,Z2158,(R u121 Z3039 121)⟩,⟨⟨Z588,Z4074,Z588,Z588⟩,(R u30 Z1504 30),Z2375,Z3317⟩,⟨⟨Z774,Z4148,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2613,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1941 101),Z2807⟩,⟨⟨Z444,Z4006,Z444,Z444⟩,(R u57 (R u27 Z1251 27) 57),Z2219,(R u121 Z3137 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4091,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1520 30),Z2401,Z3373⟩,⟨⟨Z806,Z4165,Z806,Z806⟩,Z1749,Z2653,Z3666⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,(R u7 Z1135 7),Z2030,Z2857⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,(R u27 Z1358 27),Z2263,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z702 u94 94),Z4109,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u27 Z1564 27),(R u128 Z2464 128),Z3443⟩,⟨Z878,Z1819,(R u37 Z2703 37),Z3773⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3971,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1191,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,(R Z1441 u91 91),(R u101 Z2307 101),(R u128 Z3301 128)⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1604 u91 91),(R (R Z2562 u58 58) u178 178),Z3505⟩,⟨(R u27 Z928 27),(R Z1869 u116 116),Z2760,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3920,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1911 37),Z2791⟩,⟨⟨(R u71 Z367 71),Z3992,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,(R Z2167 u122 122),Z3105⟩,⟨⟨Z595,Z4078,Z595,Z595⟩,(R u30 Z1508 30),Z2379,Z3321⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u59 59) u179 179),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3937,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1087 30),(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨Z451,Z4010,Z451,Z451⟩,(R (R (R Z1282 u73 73) u81 81) u91 91),Z2250,(R u121 Z3144 121)⟩,⟨⟨(R u30 Z664 30),Z4095,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1525 30),Z2414,Z3386⟩,⟨(R u1 Z823 1),(R Z1761 u66 66),Z2657,Z3690⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3956,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1146 7),Z2054,Z2869⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4028,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2268,(R u128 Z3246 128)⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1569,Z2483,Z3469⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),(R u37 Z2714 37),Z3816⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3975,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1447,Z2325,(R u128 Z3305 128)⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,(R u30 Z1609 30),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3524⟩,⟨(R (R Z964 u81 81) u91 91),(R u37 Z1876 37),Z2766,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3924,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R u101 Z1933 101),Z2795⟩,⟨⟨(R u1 Z392 1),Z3997,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1233,Z2185,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R u30 Z1512 30),Z2383,Z3325⟩,⟨⟨Z787,Z4156,Z787,Z787⟩,Z1726,(R (R Z2644 u113 113) u116 116),Z3641⟩⟩,⟨⟨⟨Z157,Z3941,Z157,Z157⟩,Z1106,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2254,(R u30 Z3167 30)⟩,⟨⟨Z682,Z4099,Z682,Z682⟩,Z1555,Z2432,Z3413⟩,⟨Z866,Z1787,Z2661,Z3703⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3961,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1171 71),Z2059,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z494,Z4032,Z494,Z494⟩,Z1433,Z2273,(R u128 Z3293 128)⟩,⟨⟨(R u7 Z720 7),Z4118,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,(R u57 Z2499 57),Z3473⟩,⟨Z889,(R (R Z1844 u44 44) u164 164),(R u101 Z2736 101),Z3824⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3979,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4065,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1494 u94 94),Z2365,(R u128 Z3309 128)⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,(R u128 Z1641 128),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3550⟩,⟨Z973,(R u101 Z1890 101),Z2770,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3912,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1899 101),Z2777⟩,⟨⟨(R u7 Z340 7),Z3985,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,Z2152,(R u121 Z3028 121)⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,(R u30 Z1501 30),Z2372,(R u128 Z3314 128)⟩,⟨⟨Z771,Z4144,Z771,Z771⟩,Z1659,Z2604,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u101 Z1938 101),Z2800⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3129⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,(R u30 Z1517 30),Z2392,Z3353⟩,⟨⟨Z800,Z4162,Z800,Z800⟩,Z1732,Z2650,Z3661⟩⟩,⟨⟨⟨Z162,Z3947,Z162,Z162⟩,(R Z1126 u94 94),Z2026,Z2843⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),Z2260,Z3226⟩,⟨⟨Z696,Z4106,Z696,Z696⟩,(R u27 Z1560 27),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3427⟩,⟨Z875,Z1814,Z2666,Z3754⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3967,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1186,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R u27 Z509 27),Z4053,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1438,(R u37 Z2291 37),(R u128 Z3298 128)⟩,⟨⟨(R u71 Z733 71),Z4124,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1594,Z2548,Z3496⟩,⟨(R u27 Z922 27),Z1866,Z2755,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3916,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1906 37),Z2786⟩,⟨⟨(R u7 Z344 7),Z3989,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,Z2161,Z3052⟩,⟨⟨Z591,Z4075,Z591,Z591⟩,(R u30 Z1505 30),Z2376,Z3318⟩,⟨⟨Z775,Z4149,Z775,Z775⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u59 59) u179 179),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3934,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1075 u69 69) u81 81),Z1958,Z2808⟩,⟨⟨Z446,Z4007,Z446,Z446⟩,(R u57 Z1253 57),Z2220,(R u121 Z3138 121)⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,(R u30 Z1521 30),Z2404,Z3382⟩,⟨Z808,Z1752,Z2654,Z3668⟩⟩,⟨⟨⟨Z185,Z3953,Z185,Z185⟩,(R u7 Z1137 7),Z2031,Z2859⟩,⟨⟨Z479,Z4025,Z479,Z479⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2264,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z703 u94 94),Z4110,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u27 Z1565 27),Z2472,Z3445⟩,⟨Z879,Z1822,(R u37 Z2706 37),Z3774⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3972,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4057,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R Z1442 u91 91),(R u101 Z2310 101),(R u128 Z3302 128)⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1605 u91 91),(R (R Z2563 u58 58) u178 178),Z3517⟩,⟨(R u27 Z932 27),(R Z1870 u116 116),Z2762,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3921,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R u37 Z1912 37),Z2792⟩,⟨⟨(R u71 Z370 71),Z3993,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1225,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,(R u30 Z1509 30),Z2380,Z3322⟩,⟨⟨Z779,Z4153,Z779,Z779⟩,Z1712,(R (R Z2641 u113 113) u116 116),Z3633⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R u30 Z1094 30),(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨Z452,Z4011,Z452,Z452⟩,Z1288,Z2251,(R u121 Z3149 121)⟩,⟨⟨(R (R Z674 u46 46) u142 142),Z4096,(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,(R u30 Z1526 30),Z2415,Z3388⟩,⟨(R u1 Z827 1),(R Z1763 u66 66),Z2658,Z3691⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3957,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1148 7),Z2055,Z2875⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4029,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2269,Z3263⟩,⟨⟨(R u7 Z713 7),Z4115,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u27 Z1571 27),(R u57 Z2490 57),Z3470⟩,⟨Z884,(R (R Z1840 u44 44) u164 164),(R u37 Z2716 37),Z3820⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3976,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,(R u30 Z1450 30),Z2359,(R u128 Z3306 128)⟩,⟨⟨Z759,Z4135,Z759,Z759⟩,(R u30 Z1620 30),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3525⟩,⟨(R (R Z969 u81 81) u91 91),(R u37 Z1883 37),Z2767,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3925,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1044 u5 5),(R u101 Z1934 101),Z2796⟩,⟨⟨(R u1 Z395 1),Z3998,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1235,Z2188,(R u57 Z3116 57)⟩,⟨⟨(R Z620 u5 5),Z4084,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1513 30),Z2385,Z3327⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,Z1727,(R Z2645 u116 116),Z3644⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,Z1112,(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),Z2256,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z683,Z4100,Z683,Z683⟩,Z1556,Z2434,Z3415⟩,⟨Z868,Z1788,Z2662,Z3706⟩⟩,⟨⟨⟨Z287,Z3962,Z287,Z287⟩,(R u71 Z1174 71),Z2060,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u27 Z496 27),Z4033,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1434,Z2274,(R u128 Z3294 128)⟩,⟨⟨(R u7 Z722 7),Z4120,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,(R u57 Z2503 57),Z3475⟩,⟨Z917,Z1846,(R u101 Z2742 101),Z3825⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3980,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4066,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1495 u94 94),Z2367,(R u128 Z3310 128)⟩,⟨⟨Z765,Z4140,Z765,Z765⟩,(R u128 Z1642 128),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3551⟩,⟨Z976,(R u101 Z1891 101),Z2771,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1901 101),Z2781⟩,⟨⟨(R u7 Z341 7),Z3986,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1213,Z2154,(R u121 Z3036 121)⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,(R u30 Z1502 30),Z2373,(R u128 Z3315 128)⟩,⟨⟨Z772,Z4145,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),Z2606,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,(R u101 Z1939 101),Z2802⟩,⟨⟨Z441,Z4004,Z441,Z441⟩,(R u57 (R u27 Z1248 27) 57),Z2217,(R u121 Z3132 121)⟩,⟨⟨Z635,Z4089,Z635,Z635⟩,(R u30 Z1518 30),Z2394,Z3359⟩,⟨⟨Z801,Z4163,Z801,Z801⟩,Z1734,Z2651,Z3663⟩⟩,⟨⟨⟨Z163,Z3949,Z163,Z163⟩,(R (R Z1127 u82 82) u94 94),Z2028,Z2855⟩,⟨⟨Z461,Z4021,Z461,Z461⟩,(R u27 Z1352 27),Z2261,Z3231⟩,⟨⟨(R Z699 u94 94),Z4107,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨Z876,Z1817,Z2667,Z3756⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3968,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1187,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R u27 Z512 27),Z4054,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1439,(R (R Z2299 u46 46) u173 173),(R u128 Z3299 128)⟩,⟨⟨(R u71 Z739 71),Z4125,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1595,Z2551,Z3500⟩,⟨Z924,(R Z1867 u116 116),Z2757,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3918,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1020 u82 82) u116 116),(R u37 Z1908 37),Z2788⟩,⟨⟨(R Z360 u136 136),Z3990,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1222,(R Z2164 u122 122),(R u128 Z3097 128)⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,(R u30 Z1506 30),Z2377,Z3319⟩,⟨⟨Z776,Z4150,Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u59 59) u179 179),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨Z447,Z4008,Z447,Z447⟩,(R u57 Z1254 57),Z2221,(R u121 Z3142 121)⟩,⟨⟨Z653,Z4093,Z653,Z653⟩,(R u30 Z1523 30),Z2406,Z3384⟩,⟨Z809,Z1755,Z2655,Z3670⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R u7 Z1139 7),Z2033,Z2862⟩,⟨⟨Z482,Z4026,Z482,Z482⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2265,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z704 u94 94),Z4111,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u27 Z1566 27),(R u128 Z2473 128),Z3446⟩,⟨Z880,Z1825,(R u37 Z2708 37),Z3810⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3973,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2086,(R u57 Z2928 57)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4058,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R Z1444 u91 91),(R u101 Z2311 101),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z749 71),Z4132,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1606,(R (R Z2565 u58 58) u178 178),Z3519⟩,⟨(R u27 Z935 27),(R u37 Z1874 37),Z2764,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R (R Z1931 u46 46) u166 166),Z2793⟩,⟨⟨Z386,Z3994,Z386,Z386⟩,Z1226,(R Z2169 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z597,Z4080,Z597,Z597⟩,(R u30 Z1510 30),Z2381,Z3323⟩,⟨⟨Z780,Z4154,Z780,Z780⟩,Z1723,(R (R Z2642 u113 113) u116 116),Z3635⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,(R Z1099 u150 150),(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨Z453,Z4012,Z453,Z453⟩,(R u30 Z1293 30),Z2252,(R u121 Z3150 121)⟩,⟨⟨Z679,Z4097,Z679,Z679⟩,Z1553,Z2420,Z3390⟩,⟨(R Z833 u145 145),Z1765,Z2659,Z3696⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,(R u7 Z1149 7),Z2056,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4030,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1431,Z2270,(R u128 Z3291 128)⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1572 27),(R u57 Z2493 57),Z3471⟩,⟨Z885,(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181),Z3821⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3977,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2117,(R u121 Z2938 121)⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R Z1473 u157 157),Z2361,(R u128 Z3307 128)⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3545⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z2768,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),(R u101 Z1935 101),Z2797⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R Z621 u5 5),Z4085,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1514 30),Z2386,Z3328⟩,⟨⟨Z796,Z4158,Z796,Z796⟩,Z1728,(R Z2646 u113 113),Z3645⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R (R Z1123 u82 82) u94 94),Z2011,Z2830⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,(R (R Z1337 u94 94) u122 122),Z2257,(R u128 Z3198 128)⟩,⟨⟨Z685,Z4102,Z685,Z685⟩,Z1557,Z2435,Z3417⟩,⟨Z869,Z1791,Z2663,Z3750⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,Z1182,Z2061,(R u128 Z2887 128)⟩,⟨⟨(R u27 Z499 27),Z4050,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1435,Z2275,(R u128 Z3295 128)⟩,⟨⟨(R u7 Z723 7),Z4121,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2511,Z3488⟩,⟨Z918,Z1848,(R Z2748 u113 113),Z3854⟩⟩,⟨⟨⟨Z334,Z3981,Z334,Z334⟩,Z1203,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4067,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1496 u94 94),Z2368,(R u128 Z3311 128)⟩,⟨⟨Z768,Z4141,Z768,Z768⟩,(R u128 Z1650 128),Z2594,Z3598⟩,⟨Z982,(R u101 Z1892 101),Z2772,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
