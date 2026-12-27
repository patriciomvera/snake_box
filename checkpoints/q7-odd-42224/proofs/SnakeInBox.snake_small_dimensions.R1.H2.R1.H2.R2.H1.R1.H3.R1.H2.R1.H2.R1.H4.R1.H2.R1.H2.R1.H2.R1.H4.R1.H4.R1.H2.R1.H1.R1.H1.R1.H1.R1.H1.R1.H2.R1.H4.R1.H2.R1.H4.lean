import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449543) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 35738356162593) (lf 59380608024612)) (node (node (lf 9887797112474236461060) (lf 13893025846) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 468400752277372964) (lf 7315529805) (lf 8523735143)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 4353854988144777773126) (lf 16980599019)) (node (lf 102815008776339) (lf 12953526441) (lf 105181121517887267174711324) (lf 3195163))) (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 15235080355) (lf 811075) (lf 1908841)) (node (node (lf 1433745) (lf 138550948364346) (lf 1433745) (lf 1433745)) (lf 10994520702001000833058) (lf 663631) (lf 7449747505)) (node (lf 47832447049751) (lf 106114751783081) (lf 53332287348761) (lf 16980484317)) (node (lf 8117414157133615939724) (lf 9224227824150620029082) (lf 69825498701915) (lf 3227975))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 94569275629730) (lf 12027664488512300269574) (lf 16040960235)) (node (node (lf 9731940489) (lf 14362001475) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 1728595) (lf 811059)) (node (lf 13745439023113) (lf 12282388643) (lf 1777817) (lf 2089213)) (node (lf 14966595743) (lf 35738356244511) (lf 9371950412022486253726) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 139649252048936) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 630851) (lf 892973)) (node (node (lf 14161191059) (lf 15436734566) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 396363501956268052) (lf 1908953)) (node (lf 7969822190145161576596) (lf 105015777091735) (lf 68725987057755) (lf 3211529)) (node (lf 53330676293661) (lf 106115691405487) (lf 15101206689) (lf 12482723847)))) (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 4362469408) (lf 1892455)) (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 6241755149) (lf 110621361574202983892762670)) (node (lf 117108257235077) (lf 35737416605737) (lf 119311441748167) (lf 17114816731)) (node (lf 1286173) (lf 1531963) (lf 139103053766813) (lf 3211559))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 2751766563) (lf 1859779) (lf 860201)) (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 1712335) (lf 60480388137008)) (node (lf 100615582834835) (lf 106114751733905) (lf 119311441764505) (lf 2089087)) (node (lf 2214846487) (lf 106115557187757) (lf 69825364451415) (lf 3244363))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 1368103) (lf 15637995717) (lf 16846282987)) (node (node (lf 11879456905) (lf 15435874371) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 6107619411) (lf 2056403)) (node (lf 144128933447761928) (lf 837769598262853778) (lf 8255168603) (lf 2072769)) (node (lf 12819095703) (lf 69823350956087) (lf 53332689952801) (lf 3187075))) (node (node (node (lf 10268778629) (lf 11543371820) (lf 10268778629) (lf 10268778629)) (lf 127005338427555) (lf 1679555) (lf 8389501005)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 121510330785989) (lf 2056315)) (node (lf 1269787) (lf 855785096552530086) (lf 53332555767885) (lf 3195149)) (node (lf 53330676293649) (lf 106115691372703) (lf 876643) (lf 1105987)))) (node (node (node (node (lf 1106053) (lf 102264782405656) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 12953559217) (lf 4353927054535982366758)) (node (node (lf 112710479093893) (lf 12482797626) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 15906513101) (lf 140203773452463)) (node (lf 954848892909928580) (lf 4362477613) (lf 999917878962176198) (lf 2072701)) (node (lf 88521223397525) (lf 105016045559987) (lf 139103053717709) (lf 3244331))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 24741763391493) (lf 5704818693) (lf 1908905)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 1712209) (lf 1007735)) (node (lf 100615985488019) (lf 450611) (lf 14564384921) (lf 572024230805094462)) (node (lf 4228112411) (lf 139100906021021) (lf 105785658223678075989245982) (lf 3178833))) (node (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 15637995657) (lf 1941613)) (node (node (lf 14027202705) (lf 17047249022) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 14698602707) (lf 1728691)) (node (lf 396334361072533512) (lf 65425170161687) (lf 14832853203) (lf 3187075)) (node (lf 18144022470681) (lf 69823216705591) (lf 436900847076180000) (lf 10201653272))) (node (node (node (lf 11342585993) (lf 123156845821996) (lf 11342585993) (lf 11342585993)) (lf 8486285992611741450374) (lf 1925327) (lf 139104127639725)) (node (node (lf 1946361877) (lf 138552693194836) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 121510330671253) (lf 8389615675)) (node (lf 50031738724379) (lf 855784546461073558) (lf 53332555702301) (lf 3211535)) (node (lf 106113677910173) (lf 140200551866551) (lf 15772475619) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 7121298999747529801888) (lf 1071984270166999206)) (node (node (lf 385041) (lf 116560715481146) (lf 385041) (lf 385041)) (lf 1400875) (lf 14832738445) (lf 1144045712428351662)) (node (lf 30238650343447) (lf 3288670225) (lf 999917328870719638) (lf 8389492828)) (node (lf 121506572230805) (lf 102816351084699) (lf 9298167940976811344076) (lf 3350935))) (node (node (node (lf 11074117765) (lf 13892812828) (lf 11074117765) (lf 11074117765)) (lf 368677) (lf 14295801989) (lf 7449960547)) (node (node (lf 3288473609) (lf 1695811) (lf 3288473609) (lf 3288473609)) (lf 216197523944275980) (lf 15101206733) (lf 1007715)) (node (lf 7895918115861830975622) (lf 3959873587) (lf 14564368537) (lf 17114718431)) (node (lf 3468267126628559306774) (lf 1135012671898730668) (lf 140202699579551) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 7315742765)) (node (node (lf 3025491222364862709779) (lf 14362992726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 1744981) (lf 8523800631)) (node (lf 119307280507017) (lf 531454995955236886) (lf 14967070875) (lf 3285391)) (node (lf 53330676293663) (lf 69823216672799) (lf 15101321437) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (lf 22542605918217) (lf 1053962173398220994) (lf 130307833036972)) (node (node (lf 5704458261) (lf 138552827412566) (lf 5704458261) (lf 5704458261)) (lf 16040452263) (lf 990909030104334484) (lf 8255266875)) (node (lf 102815008792731) (lf 101717107875993) (lf 68725718556701) (lf 3326223)) (node (lf 88521223381137) (lf 140200551833759) (lf 7315726405) (lf 15033171975))))) (node (node (node (node (node (lf 286725) (lf 16912539772) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 4362584112) (lf 57181181870116)) (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 468400752277372936) (lf 6241755205) (lf 7449927727)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 4353854988144777773078) (lf 16980599003)) (node (lf 120409073868947) (lf 12953526425) (lf 123709890977949) (lf 3326235))) (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235113123) (lf 1614019) (lf 860263)) (node (node (lf 1695889) (lf 139650460008506) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 647239) (lf 7315529777)) (node (lf 84023517438318590189256710) (lf 106114751766697) (lf 53332287332377) (lf 16980484285)) (node (lf 8117414155484147122316) (lf 9224227824150619963546) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 138548935098396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92370051022980) (lf 12027736546106338197510) (lf 15906726115)) (node (node (lf 10805715085) (lf 14362894422) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 5839167571) (lf 679987)) (node (lf 18143619768329) (lf 12282388627) (lf 1794139) (lf 2089185)) (node (lf 10671579287) (lf 69823350956091) (lf 1843297) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 100067101294636) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 876621) (lf 8389501005)) (node (node (lf 10403111059) (lf 16912449615) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 414377900465750036) (lf 1908921)) (node (lf 7969822186296669536392) (lf 101717107859607) (lf 53332555816989) (lf 3227913)) (node (lf 35736342700049) (lf 106115691405471) (lf 8302034753247350751392) (lf 12483354682)))) (node (node (node (node (lf 548883) (lf 92369177608216) (lf 548883) (lf 548883)) (lf 8265006124671624741008) (lf 12953575601) (lf 4353927054535982596166)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 128104447385737) (lf 7315496973) (lf 140203773485287)) (node (lf 117108525670533) (lf 26941055115281) (lf 122610110881943) (lf 17114816699)) (node (lf 144131132739452940) (lf 549473243359494186) (lf 139103322218709) (lf 3227943))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (lf 3020202019) (lf 1613893) (lf 1908967)) (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 1695943) (lf 60480387940400)) (node (lf 118207768879251) (lf 864788446912544912) (lf 15101272279) (lf 69827243663423)) (node (lf 4228128799) (lf 106115557187741) (lf 69825364418591) (lf 3260747))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 13356277897) (lf 16040943787)) (node (node (lf 14026940553) (lf 16912449603) (lf 14026940553) (lf 14026940553)) (lf 130304007577765) (lf 14430150867) (lf 2056371)) (node (lf 396334361072549908) (lf 1499191) (lf 6376087579) (lf 1843393)) (node (lf 14966579351) (lf 69823350956079) (lf 53332555735073) (lf 3219847))) (node (node (node (lf 11342520453) (lf 13892943916) (lf 11342520453) (lf 11342520453)) (lf 127005875298467) (lf 1794253) (lf 8389500973)) (node (node (lf 1677893651) (lf 117661971955796) (lf 1677893651) (lf 1677893651)) (lf 11879702695) (lf 121510330785941) (lf 8523849851)) (node (lf 32437673631771) (lf 855785096552530070) (lf 68725987057749) (lf 3244301)) (node (lf 87045020344130017658339344) (lf 140200686117047) (lf 811043) (lf 1597575)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 6644129827) (lf 12953559201) (lf 131407277777095)) (node (node (lf 112711552966797) (lf 13087752250) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 14832738501) (lf 1144045712696983758)) (node (lf 1237015) (lf 3288702993) (lf 999917878962176150) (lf 68727664902236)) (node (lf 88521223397517) (lf 105015911276699) (lf 121510330736797) (lf 3309867))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 3020234789) (lf 11953868503918561476612) (lf 1925227)) (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 6510223437) (lf 974947)) (node (lf 118209782145171) (lf 483379) (lf 15101272277) (lf 572024230804963390)) (node (lf 4228112407) (lf 106115557073053) (lf 123710025195735) (lf 3342673))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 15637979273) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 14227767375) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 14430134419) (lf 137454121795762)) (node (lf 101715094462613) (lf 279253416822489110) (lf 16846135515) (lf 3195139)) (node (lf 35736342749213) (lf 69823216705583) (lf 436900847076114464) (lf 10469212167))) (node (node (node (lf 11342651529) (lf 138550008840236) (lf 11342651529) (lf 11342651529)) (lf 8486322021408760414342) (lf 1794243) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 990910679573217476) (lf 8523833451)) (node (lf 50029859659795) (lf 106115288719529) (lf 68725987057693) (lf 3244303)) (node (lf 123705863954589) (lf 140200551866543) (lf 15504007331) (lf 14227767303)))) (node (node (node (node (lf 1335431) (lf 13892780056) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 565315) (lf 1044962122311188646)) (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 15906480269) (lf 7449976881)) (node (lf 47830836387863) (lf 4362477585) (lf 1777753) (lf 16980599021)) (node (lf 121508719763613) (lf 138001260044443) (lf 9298167940976811278492) (lf 3178821))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 303109) (lf 117111747289221) (lf 7449960491)) (node (node (lf 5435957257) (lf 1695939) (lf 5435957257) (lf 5435957257)) (lf 486415151055323172) (lf 14027432081) (lf 1007699)) (node (lf 7896026205551422750854) (lf 3691405347) (lf 14564368537) (lf 17114718399)) (node (lf 10805829787) (lf 1564735) (lf 8265145767599913156766) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 1044953874094915720) (lf 68726792478765)) (node (node (lf 10134659219) (lf 15033172047) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 51133264076869) (lf 7986798679)) (node (lf 101715094446217) (lf 531458844581478422) (lf 9224371956933029675162) (lf 3326211)) (node (lf 35736342732825) (lf 96114251527134608856825886) (lf 15101321425) (lf 11543085063))) (node (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663433) (lf 1679437) (lf 138554371571884)) (node (node (lf 5704491029) (lf 139652339056726) (lf 5704491029) (lf 5704491029)) (lf 16040583343) (lf 990910679573102740) (lf 8255135803)) (node (lf 120407194837147) (lf 12416639145) (lf 68725718491165) (lf 3211543)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 7046996005) (lf 15033491552))))) (node (node (node (node (node (lf 548869) (lf 17046683655) (lf 548869) (lf 548869)) (lf 106113677861009) (lf 4362584096) (lf 59380205125668)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277356552) (lf 5167947789) (lf 8523735087)) (node (node (lf 86321931657349) (lf 139653412798566) (lf 86321931657349) (lf 86321931657349)) (lf 3288719401) (lf 4353827965996922093590) (lf 16980598971)) (node (lf 981871590655615122) (lf 12416524441) (lf 139103053766869) (lf 3178785))) (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 1630403) (lf 7047274537)) (node (node (lf 1302663) (lf 12885450816) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 778319) (lf 7047094321)) (node (lf 84023517546408279781031942) (lf 97318390276241) (lf 14564384981) (lf 16980353213)) (node (lf 8117414157133615890572) (lf 9224218816401005428890) (lf 53332690001951) (lf 3162443))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (lf 94569074278532) (lf 15503909063) (lf 15906726059)) (node (node (lf 14026940557) (lf 15033172035) (lf 14026940557) (lf 14026940557)) (lf 103915460059301) (lf 6107603027) (lf 549504032302579762)) (node (lf 48930482233367) (lf 12550824099) (lf 6376104027) (lf 2089153)) (node (lf 12819095707) (lf 35738356211759) (lf 53332690051105) (lf 3342703))) (node (node (node (lf 9731907717) (lf 105564659515436) (lf 9731907717) (lf 9731907717)) (lf 127005875314855) (lf 12175328519692063703106) (lf 8389500973)) (node (node (lf 14161207443) (lf 16913129596) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 414379549934518292) (lf 1777849)) (node (lf 7969822190145161576584) (lf 100617327796375) (lf 68725718605909) (lf 3326217)) (node (lf 53328528744465) (lf 140200686117051) (lf 1859683) (lf 12885426183)))) (node (node (node (node (lf 548899) (lf 94568200896536) (lf 548899) (lf 548899)) (lf 1335331) (lf 12953575585) (lf 4353927054535982596134)) (node (node (lf 112711552868493) (lf 139650191573046) (lf 112711552868493) (lf 112711552868493)) (lf 6789194545579406164104) (lf 14027432133) (lf 131407411994799)) (node (lf 702645114753925252) (lf 3288703017) (lf 119311441649815) (lf 16846250171)) (node (lf 414348759850500116) (lf 549473243359494170) (lf 123709890928797) (lf 3309863))) (node (node (node (lf 4630618117) (lf 100066027552796) (lf 4630618117) (lf 4630618117)) (lf 303139) (lf 5704884293) (lf 15638257833)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 1827023) (lf 60480119504944)) (node (lf 100615985504407) (lf 864788446912512144) (lf 1777879) (lf 69826438225983)) (node (lf 6375612447) (lf 103916399599773) (lf 105784551419033653416149022) (lf 3293515))) (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 15638077639) (lf 15772442795)) (node (node (lf 11879587985) (lf 16913031292) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 14698586323) (lf 1859795)) (node (lf 396330512580509704) (lf 34638307581975) (lf 4501428942933745877018) (lf 139654889996480)) (node (lf 14966841503) (lf 69823350956063) (lf 53332287299617) (lf 3277179))) (node (node (node (lf 92919001391241) (lf 116559775957036) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 1925325) (lf 7315497005)) (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 117112149942421) (lf 8389615723)) (node (lf 32437539397651) (lf 828762948696850582) (lf 53332555767837) (lf 3326221)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 7181492323) (lf 1695751)))) (node (node (node (node (lf 1335429) (lf 10201096216) (lf 1335429) (lf 1335429)) (lf 3615787041520735256611) (lf 12953526433) (lf 131407143526599)) (node (node (lf 918820095555379332) (lf 12482895930) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 15906480325) (lf 1076488969238724782)) (node (lf 30238247673875) (lf 35737416572945) (lf 972895731106496662) (lf 8389607532)) (node (lf 121506840682651) (lf 105015911211163) (lf 139103053717661) (lf 3277119))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 335909) (lf 14295867589) (lf 7449976939)) (node (node (lf 2214731789) (lf 138551351017536) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 6510223377) (lf 974931)) (node (lf 118209782210711) (lf 417827) (lf 15101272277) (lf 572024230268092478)) (node (lf 6375596055) (lf 139101174472877) (lf 123710025162911) (lf 3178845))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 1044953874766020804) (lf 8389501035)) (node (node (lf 1204243) (lf 14228774996) (lf 1204243) (lf 1204243)) (lf 8707709974640019669132) (lf 14698569875) (lf 8523800679)) (node (lf 88520954929289) (lf 531458844581576742) (lf 14832853147) (lf 3227907)) (node (lf 35736342749209) (lf 69823216705567) (lf 436900846807679008) (lf 10470088732))) (node (node (node (lf 6198790635083801870468) (lf 139649520484396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707362447494) (lf 1925315) (lf 138554371817676)) (node (node (lf 1677893637) (lf 123159664394326) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 990910679573217428) (lf 8523833435)) (node (lf 10404368998033204142098) (lf 106115288719513) (lf 68725718556749) (lf 3260687)) (node (lf 106113677910169) (lf 140200551866527) (lf 15772442787) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 581699) (lf 1071984270166769830)) (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 8707854109071898083468) (lf 7449944145)) (node (lf 47832447000599) (lf 97318524526761) (lf 53332287348821) (lf 16980599005)) (node (lf 6936696433977169445004) (lf 7010609527555859234970) (lf 1826911) (lf 3227973))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 954875284410613892) (lf 7181459499)) (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 486415151055323148) (lf 15101206673) (lf 1007667)) (node (lf 1253401) (lf 3959840803) (lf 1843417) (lf 17114587327)) (node (lf 10805829783) (lf 35738356244535) (lf 9371954918371161129118) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 126455112319016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218610196643) (lf 1044953874766020744) (lf 1024109)) (node (node (lf 10403094675) (lf 15034081376) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 414379549934633028) (lf 7986798647)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 1810525) (lf 3350935)) (node (lf 53328528777241) (lf 96114251522628260181950494) (lf 15101321377) (lf 12214255623))) (node (node (node (lf 42334217674757) (lf 13087719478) (lf 42334217674757) (lf 42334217674757)) (lf 57727649128487) (lf 5436448837) (lf 1957999)) (node (node (lf 5704425477) (lf 126458870415456) (lf 5704425477) (lf 5704425477)) (lf 8781505959783715651750) (lf 1761367) (lf 114248139091603012690067514)) (node (lf 102814874558611) (lf 12416639129) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 7315431461) (lf 15435874311))))) (node (node (node (node (node (lf 286727) (lf 17046757502) (lf 286727) (lf 286727)) (lf 123705863905425) (lf 35738289045536) (lf 59380607778852)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222823) (lf 7315628109) (lf 69826438324327)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 4362477615) (lf 4353854988144777674774) (lf 17114816747)) (node (lf 981886983952621714) (lf 864792845495894168) (lf 121510733455517) (lf 3277089))) (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 1728707) (lf 7047274537)) (node (node (lf 1433735) (lf 13087801408) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 909391) (lf 60480388137040)) (node (lf 87421443301523) (lf 106114751766673) (lf 14564384981) (lf 1139548160517701820)) (node (lf 1302559) (lf 9224227823600260169882) (lf 69825498701855) (lf 3195211))) (node (node (node (lf 73735) (lf 94569274638376) (lf 73735) (lf 73735)) (lf 94569275629700) (lf 8486466157489704943750) (lf 16040943843)) (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 5704933395) (lf 2056419)) (node (lf 48930482233353) (lf 12550824083) (lf 6241869851) (lf 2072801)) (node (lf 14966579355) (lf 35738356211743) (lf 53332690018337) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 11543273516) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 1695949) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 17046683727) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 119311307530437) (lf 15571026104)) (node (lf 7969822190145161560200) (lf 7010591510958326464662) (lf 68725718605853) (lf 3178765)) (node (lf 53330676293657) (lf 106115691372719) (lf 843875) (lf 12886007872)))) (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2885984291) (lf 12953559225) (lf 4353900032388126785574)) (node (node (lf 95118293049477) (lf 105565599039546) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 14832771277) (lf 140203773485231)) (node (lf 954846693886673028) (lf 35737416605713) (lf 122609976533143) (lf 16846119099)) (node (lf 414348759850450956) (lf 549471593488007194) (lf 123709890863261) (lf 3195179))) (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (lf 3020234789) (lf 5167947781) (lf 15638257833)) (node (node (lf 927837191354318982) (lf 117660629778496) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 1958095) (lf 59380607877168)) (node (lf 118209782161559) (lf 1466419) (lf 14564384921) (lf 572024230805094494)) (node (lf 2080595991) (lf 139100906021037) (lf 105785658228184424664121374) (lf 3342667))) (node (node (node (lf 1122439) (lf 11274838056) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 14564253833) (lf 9224444023324234498218)) (node (node (lf 14027071633) (lf 17046683715) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 14295916691) (lf 1859763)) (node (lf 396334361072549896) (lf 65425170161703) (lf 14967087323) (lf 3162371)) (node (lf 1318945) (lf 34638576148511) (lf 436900847076180048) (lf 10200743943))) (node (node (node (lf 10268844169) (lf 117659287601196) (lf 10268844169) (lf 10268844169)) (lf 6715398561535624495238) (lf 1794255) (lf 68726792233005)) (node (node (lf 5704425491) (lf 126458065109076) (lf 5704425491) (lf 5704425491)) (lf 16040468655) (lf 121510599237781) (lf 8389615707)) (node (lf 50029725442067) (lf 855785096552431766) (lf 68725987057741) (lf 3162383)) (node (lf 88521357631641) (lf 105015911309471) (lf 6913024035) (lf 1105999)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 12953460897) (lf 1071984270166999238)) (node (node (lf 918828891648401540) (lf 13893058618) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 15906611405) (lf 1144045712696787118)) (node (lf 47830433718291) (lf 4362477609) (lf 999917878962077846) (lf 8389607516)) (node (lf 86322065875085) (lf 138001528610971) (lf 139103053652125) (lf 3326271))) (node (node (node (lf 10000375941) (lf 10469629980) (lf 10000375941) (lf 10000375941)) (lf 2751766533) (lf 13758931077) (lf 7315742763)) (node (node (lf 2214731785) (lf 139650862661696) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 12396644407632502292496) (lf 974899)) (node (lf 6715326495144419672198) (lf 417811) (lf 1777877) (lf 572022031244836926)) (node (lf 6375858207) (lf 139100905906333) (lf 140202699612375) (lf 3277149))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 972891882010476680) (lf 7315742765)) (node (node (lf 1812127763) (lf 14362001487) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 8523800663)) (node (lf 101715094462601) (lf 531458844581576726) (lf 14967070931) (lf 3252619)) (node (lf 53328528793625) (lf 69823216672815) (lf 436899747296051232) (lf 11274616839))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 1925339) (lf 138554371817644)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 972894631594852500) (lf 8523833403)) (node (lf 10404369013426501148690) (lf 12953526455) (lf 51132995575837) (lf 3293455)) (node (lf 123705863954585) (lf 140200551833775) (lf 1053968771877191842) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 680003) (lf 1071983720075411622)) (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (lf 58826892337187) (lf 1695823) (lf 7449944113)) (node (lf 30238650327059) (lf 106114751783085) (lf 48934106603545) (lf 16980598973)) (node (lf 8117414157133615939732) (lf 9224227824150620029098) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 1630279) (lf 4501501009324950700074)) (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 486415151055273996) (lf 1008921229322190992) (lf 811091)) (node (lf 18143619768341) (lf 12550856883) (lf 15101272217) (lf 1148555359906676926)) (node (lf 12819112095) (lf 35738356244527) (lf 9371954918370892693662) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 138549740404776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100616656707747) (lf 1044953874766004360) (lf 893005)) (node (node (lf 12013707411) (lf 15435874383) (lf 12013707411) (lf 12013707411)) (lf 4228243499) (lf 414379549934632980) (lf 7986667575)) (node (lf 7969714099905612644488) (lf 105015777091751) (lf 53332555817045) (lf 3178761)) (node (lf 35736342732817) (lf 106115691405495) (lf 15101305041) (lf 12214919222))) (node (node (node (lf 42334217805837) (lf 12214460470) (lf 42334217805837) (lf 42334217805837)) (lf 216195324652584968) (lf 6241787981) (lf 8523735147)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 47834326425623) (lf 17114833147)) (node (lf 120409073885339) (lf 106115288604825) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 106113677893777) (lf 1581121) (lf 59380608024644) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc543c70d05560e7a542c235101516ae22288b28b5316ac2d489408f0b1e1404d41eb813607ac3c2c76f0f921e123e0c24906a91dd6222851687471f043ba439d87461b2c1ce4a838cfa1872540c33113bd154e2a98555074129fe44e88a30b46226a53ec089033910f6211843c94f711142884a79811e08fc16a4a778256144a53ac4c309bd29ce25784ab0c39260e1b58369025a260a538c6eb0e2d29be01e8110944f0eac5134a6d8aa2153c2884a6b8926123c22a43e787d20f9c057495380a6015430e43f98652254a1fbc3f707f202ba534c12f02c9299e26185048fc71f8c0574a65822616742894a638c960aca530c23d05520b3a52fc2a904492976038829494b713242cf850094b31bac3994a57811207e40d2474f8f921d3c007479d8f8e1e7252ac1cf0bad1d8e3e3876294a71504318807308bd29462f986d292bf0dcc4af4a4f81e20522526c5150a2e13442de4a4b920a1b744464a4991f61b7c4464a478a56144a522c6f1148715cc38b47af8f5e1192520c2350c520a1251fc52301f2054251ec3870dcd28ee19883589473165427a4a378996149427a495986da0dac17b8958848f1c341234a35896a02e43574a338a8218c4039845a946315ac26f4a2f8d76137a516c119022a1d5a515c25f127928a608e86df06ad289e1f1817907392896193831f015d263632e87148ee31dc404d49178dfe054c47988d111d2263421a86ff11a223a40a988f30e02245c3648a238a6e13ca510c5e70c15272637f815311e614e44e44a1f83ce240250ec1c7030d286e04982d4943304bc0b14a1784ca0da250ac1dd01e615b42eb84df0d461afc3004a138e8e24023d4c7a908c9283e0ed84048e3704bc28a41538e36054a4fdc5c50295054e37f870511462344474898d06661b2c3a488b70e3e1d1c4808153141e102420181e707760ef441389fb1119283e37482ff062e0c444308875141e0e2c202829903c20b4c0498844941f1b2c1dd83bd111a282e1bd836a93ff08d418b862913e7015c142415382261bfc3a488b714161d1c4808a0f0dce054c413871d81f228420a9c7050e06279c37f871d0e3e228c1c289ff02a621840cf831713e62112508c5231419283e28d8541104e03e4506c1e70295282e36586210c5618c4371890510c208d418b828113ae100c12489f71119279e07189e6941314c43734a0786121022502c60314071afc2704a0193ea21824ffc1cf06fa27f644683bd080927ee1be836a93f304bc1b549f787760da24fac317081127ce3a3840903c224024f8c37906d527be07c84e082ab055414649c98dfe2344474898d0e021b244e449ed84be0da2118c23105091eae3db875988ca1d643d549eb81260b5a4f4c2f1043e0ad24f3c1c3030d279635c860093c70ebc15582d493c304bc1b649bd8c5626f24efc6dd04a60d524eec6651225276e024804b06b1276630086b90e29275e31282530501274e1cf839d0e1e070c0c247958b0a274a123c33f07be0e82120c241002a091a3a8c09b0ede1d443d884b687bb026c1ee87750f821e524eac0cd015d274e26684f88b6716cc268851093a304b405749cf839e10124e6c3c90805192632486d29397042427b49c9922e10d427947a58ea21e9423249c78d02168c39a49c58f961d4a4e1c62f088d27063758714937f190434b82fb05ea0e7a4dec44512fa1b3430d49bb838e15642de47378986140a39ac7370d621cd24dcc6f7071526de35b86bd0e6526d635c860293670be4177829492e306f44b849b18db20f441ab49ab935602bc4d7c17907de0e824d5c2a713551e9e3d38464935b0ce41de838c93570fb41cf49a987e60fd405749a787a222da4d2c2a90749268e08385951343132c27a499f8e0a1c2c483499d867e0fbc1b5499b8d021ab24b0c3e112c126662d18732932f06ec4c0c3a1074a06fc4c04995863a02ba4c9c3f106d5264629c810702bd263e15c82bf0c6e0a924c6c7010e0611e24c5c54b0a8e174a4c4c295042e0a5a4c3c56b0bad26161ef836a9307098c057498185e602ba4bfc70b074d25f6222851492f71bac4bcc66b0e2925de10f83a692eb1bc438b496792ce253a4b9c38512ad25c62f0820892df14dc373496d870a25ae2a089698c621b9a4b3c45d08b610d425f49658046258e211842508b525861f180ae92bf098c4aec3e706dd256e1768959837e02ba4abc5410dcd255625484ab08b9254e19080ae92a3133427a494f88ba116c246843c929b0e0c373494b898613824a4c4450c35251e3bd87818f961e023c7c7cb0f1d22fe45f8022928b1fd446a80ae9127224c3f18022928723b43a188f29283026c23287710f961e9a49fc4770b3524f61b4836d039204e249dc58d09e924e629d86e6926f132c28a49358ada07842e849338e0a1b4a498c1c301c604da497c6810d5124b62d185d09257076c20449298b2a1c9a493c4cd0da5249626585108bf31c642fc84dc924715e438b49218136017c3b787c90ebd247e04482d68ef31e8c3aec09b0eba1de248ec05701a5246e0f38404923308cc3004757801e026c3a987cb0ee11d5600787570ea9245e2c2859108f1245600784650eaa1f1c3d449138de21c52488c3ad072a0b4a487c20103e602ba23ac4750045243636f811d0a4214122b8c4b30ae2175a485c5630b3e1742484c3110805) (q (ReplayFast.packedGroup 6 0x194c584499b86662c0c37b8ad30a461d2445488a50fca03e411a8629160e29045028057085610b44cd88af09861b5c59486c509be0f4c1ea85e90abe25024cdc52d08b6117c22284b1133622ca126c7410e8e03e418b8a1f0fc2224444a889d1146148c59c8a7f1136284426181170dae079c18b82350c52290402c805b167a1ddc3aa8281049a110c2804b4183ce102259cc1e7112a1f8418b84fd16721884520805b0c56227c2f386810daa2cf459fc7770882182a59ec40716770f2c1e6875a967303e418b85231482015c11a852d0c520a041248a11140a044c21589bd08be227c258899a943f100c20483c3143d2cde2f386250c012cd637b83c313312cce1b4836d0392036c09c4b3183ce076c41f4b2f9102008400b801f0f9104d609a85bd0a212cb629180f30ada137a595c2f704e12ca637b8998964f1bdc57b4b258d8e1b2430d83630a292c8e30b861b05f21a5a58ecb1d10212c862af85690f5d2c7e33e86a8963b1d243a08813104e2c6e1e18af4963319fc3b949998dae266258bc52d161f18ac3734af78daa1a043984af195e22bdc4128b0f11412c563ad8777088527ee08e84c30a4627ea589c6dd04a6179c30749fb8fea27ec26f4b118b3a1cca587c8b50e8a241c1e886d9067228a44ef89b106aa23e4566890295ef2bc457b8749111d224e00b8892961b1aa4585c67d15d92c262d085a712812c1e02d81e502a12bf60a8814b00b628b257bcaf115ee2bf41e88b0280f30c2c03c82be960b131c26f4b038e922c063a088b695ff008400f80170f8d2bf619c87490e8222dc36c8a2913be26c41aa88af159a22ca57dc5690bad2be636c824f06a92bde3a4881295e32bc457b88a095e32bdc578881095ef0ef457ac31708052bce18b89cc95df145c28a873915dd2bc63a38741113a228c0f383c915bd2bbe366861695db18ac30c4aeb89662502574c1e7080d251e0ba894702452b9e222861715cb1b342884ae394520d541ab8acd11352b860f38adf862e101a56ec30908052b6e1e886d9067226c4567835495b314b447c4ad7888a115a449c021003e224a56ac021003e1eb2567c24f159d2b4e3a4874711612b4614d8756959f092c5164acd822609244de4acb8db20d52564c68b0c2d2b1e429884f0ead2b160e180e302752b0e1d68089059d2b0636484f4957f0c1c32a8940923f0eb448f4abd8d1617c43274abb864a0c741b34ab987be0ea41ba8419144a04b45544ab785522a540104a87868e2a1c00f4ab5868e154c2c9817d003e1c341d04ab3897a034a558c70f0ab525fe19f83f112fd0cde1a3834508e50cd619a83370ea92abe38788c307412ab60bc83ef07392aae19f83f1142b1c2c1cf432780c6034a18fc3a9063e0c9c4e241818bd61b12093c347099e049c0c080e6938b258405781790739233646689c3868a0e924d5c6d109f1265e198835691a30cc41aa48cd8e1e11cc46188c7868e0e92461c18308e522fe46a82a90556005c00f87d49177108c27c48a7854e0aa43cc80ae90fb22ac155801711560aa4155801f0f8d21461d689aa906b02944cb47f58dbe2712011c7fb00451f3640187cc8f971f443e547c98fbe1f223e3c7e70f8d1f563fa88be8f7b1fdc3de47ad8faa1eb23d3c8070f4d1e863ec87a0902f12ac4e144798fe211e2212c05508491fae17d8a14888f12ac22347998fe21e62221c4a3088511062518440888710742214441883a110223cc7eb08f100860108478802f005c23c401f803e11e2011c8c700451f3646680228f97205c01147c990fa008a3e3c8a700451ef646180228f5b20d401147a791a2008a3d0c85100451e6645d802288e711cc0114425884a008a213c427004511a623480228847108c01144298852008a007c799001d1e5e3cc87968f071e643c1476d8f321db23b2c7990ec911963de846481371ef404d478b8f8e1e2a3bec7c70ef91dde3e387a08ee71f2c3d347538f961d4a3b4c7cb0ed11dbe3e4876e8dfb1f3437e44658f5a119204dc77701351dbe3b7809a8eb71dcc04d400f8eb6003a50ac73b0c821a5a4b3c5231429258e4b1896693070de44c14a2d809228b24d5c33f135526fe25789be932f02ac4cb494f92c6253a490c0471241271628f89c495530cfc1b549bd8a5a26f24f1c67113c5270e21289c292e3033c4b849b1867226c212dc04b04b5096602582588d13129c34445b1894a16c22d6c4a50b5916be25285ae8867106c219405f808e017a02ec04700b9110e02684428883013422044b7894212da092c0490249048e024812295430fc45504075809e01d225fc4a9097d04e602881388277014409d413780a204da13ac05304e909c602982708d2b12bc34a426f80a609ba2dec4ad0b79135e21384d68d2712bc3494697895e1a5a34cc4af0d3117de21485f68b8312b42e045bb895a16ea2dfc4ad0b7d111e212844684e7014c1394a6385ea298a4ddc4ad137524c60288930954f1a042f3860c954b28bc38b4aa3888a185a4e2c4c3023a140a1d1c3a301351dee00789c50ef52a86385873e953f037401e810e8ea71d4c0074a9d856a0b3a4adc0cd12b52a6e099836a95330c940574a9785520e7a54ac70d073d2a4e2ce8510952304d41b54a8f892e12641694a8d825e145a1b3c7e3015e0cfc028805306cd1f8e44b87e295170cfc1d68a869513) (ReplayFast.packedGroup 6 0x30163408af70e6a1bcc5844c038e92223c3a087470dce228c6018c04980f1bd44a04c059146227439a85a70b460c5c31087e1112a18ac44f86d50bce1ab425a877898071a043c14bff8226145a5a1c7411146146c3738b4310ee2ffc44f86810db21884318884b1803179c129860c97ff146c5874bfb8be21b4a5fbc10909ee00d40b14b438e8e1d2444787410a361b9c5a18bfb114622743158bf697fb161427a4bf7913e1a0436a8bf917ee167439a4bfb914618ac44f8681114622741e488770c56227c36a83cb079a18843f08891112a2fe45fb859d0e5e1bcc37a8aeb0d5a0c5c5e84bf9913e188421f8a2097ef146c28b8bbb025e2264291881097eb10e42794b438c42228c44e87e11122225444d8a7f0c5618c444f884b062e271c1e683cb1685272e21c89ca95d712d45754b438d021b5c3568b43096a12cc4a08bf38dea1cba5f8c3c9138d2fbe08e852114521b0c2814bed85be0f725f5c651166f08d459b4be9887e141a5f3c6610d512f960f0840897c714b44e84be195aa22725efc37d168220425eec55d09bd2f6e1dd8ae897b314dc44c4bd781f227ea5eac31117a7073c2044a0381f2280a5e8c63110952f3e1298bb0979b04745d64bcb84a60d625e4c4cb0da52f1e0ee814a978b1b4427a4bc3878e2f060ec8404822305940b181f902212efe0e78166977b079c51f4bbb8a4e24925dcc79f08812ece1788bb2976f03d40a8802909c12a5e1a28a96976b0d1c0be83a09767087c1594bad86620f241ab4985867e2612501ca0317592ec611a828093ef09244fb4baf88821ddc3d44bad846a180a3bcc60d0c1609443bc49d1829629942e847798ef2110232cc37507ce0da41b5826d13a117a632c85e897570ac41124ba98dd62d425d3c2350c012e963a2874b114622745d1c56b14e12e0e32e8b828f0718ac44f46378dae168c39742f98c36185c17c826e82eb0e3406b838b071a18dc0ba87830f5d2e862b58712973f03e426f4b9d8266134c4be494b8a3e252a5cdc31712552e6628f8a74972f148c25a81e5130d2e5622286170c3604d417c84770d2d2e4e1e88b289723148c5184b7d91b62df25c7c44511e90506125814106b12e0e18b8b830d5117a62f48918971b167452c4b8b835206d42e84b898bd217fa1e7c33902320f3a5c3c3030796100a5c2c5f304d618625c1c7ab0e2a1c6420484030dda1bbc2ba81d505ce25025c0c3d10e612dfe40288cf12812df63fc88c512811eae18a8ace8afb1eac2be41af835e0e325bdc5750cc61c4a5bcc4a1094a173a4edc9db0fb908a62f58228849b09345b1894096ef21a43ed886712812b3e0f184088463016411846fb86aa2b3c1ab423780b208dc14246f98d761be437d84830f5d2dd60ea8404879f0f3c1ab41a79692069c32f877296e723940108017003e1f325b8c7010e06266a185c30b05092dbe186831710c92db61ec83d70ee108a6114860096331abc58c84b50ee12dae0f084048aff151426f84830afd2da62af85d08bdf17bc3074b678092011c0a74b65884e10a436945fd860a0b8c17382810bfa1aa23dbc4a1094a1752241c4df090613822bfc7590f6e15fa5b1c41f083613825b0c1d5078210125afc303077e100a2a2c4c50a8a137a3bdc4c3098e1dec09241ad835606b43994b5d894e12943974b5b883e10843624b3d8dee169c59e4b198d5e1aa42598b1896b31bdc1e986850e61069e5a48607085a1dca08bc117034e217a578c85515e12d562968858967319f430c41a79096069c4054af1802e008400f87a0834f1d240d3884c940b0f0c59341a78e8e1d0442d8b4f10c1045e5788117034d18e629e8b0e834f20940d389070e8a1d0c45a8ad511fd069e45081a7163622d20d3c8a1104a23c43a58b55060a0c6447f85230e520ccc07c88e511c6232c40082350c5218e45a28a05169223e421687a90f5e14b459c875d1206069c0eb84450296044c5264b5591422094478874b11fe148c4458377066603e447188cb100218a45aa865f0ca62c1c5a286390f5223e459c852d161e240a5abc52d0dcd18e65a286f709861b5c59485a309be1b1439783d507a615a431c894096ab08d43148281168a28145a486010d5210b43d485e70bd61a145a9c78b04b52d4634086d50e5d2d3e0f38966969b070c0d04b4b8baa1a8439a4b498ca617a43004b478226052a5a2c4c50abe137a2e4c6ad0b921cd25a1c67f0ca61aa259ec3d50e6524be313892e95ff180414085e504921862054c0a9013e0cb208bc11715fe207258ec92b10752bfe3a48747115a23b456ac3171681045e5788116943f075c0a54117822e2c724cdc8ab15fd259e1e184048eaf005c56a424d8092011c0a641178e9203e41268ad3160621e43f288a51152223c29186f713360c1418c81170c4208d4502842d0c5622cc2f386810daa287a09ac1350a29045e3a4899b061a219418c830506662c0c37b8ad30a4622a445287e501f208d43148967140a20c42158431076e2cf445784c30dae168c59485030d8a0f5408b85eb0ead2cf63a48b030dee22a43f2874709fa14b43738b3d11662bdc59c83d50eb52cf6222845b164a115406587270ce612fa59cc5e70d021b5459f499b96061bdc56985230e9222a445287e501f2266c310823505022c1c502842d0c5622cc2f386810daa094450fc6010e5e))) (q (ReplayFast.packedGroup 6 0x2e94198887680b30ffc13b8c5f027a2e943c18059147a226202ccc5f174a1e0c43b8ae90792228c3a1889d03ce1724450852300b21b7c36e83511136227c2968445029e015c22e84b1130d01663f08895174a21dc57483c7078a1b0c3ae87a3112217244508c5f0792228c3a1889d0ee20cec2918059023a0d64129844314cd01663f08895174a21dc57483c7078a1b0c3ae87a3112217244508c5f0f060f244518743113a079c3b8833b0a46226c220852d172e01640768a1115fa044c1a685ee81db05040764b978a5a317c5d288770fc222440a7815102260d3407685ef95de227c31385ee95df111457746c398be2e9443b8ae90792228c3a1889d0b922e5c450433b8d860cec0768b9095d3317c18b8c7111461d0c574889c98e331d444c8c71087e317c5d288770b9222843758af7113e111444d851f0db231de08e8a6698eb1e0c1ff8c5f174a09dc09e8a3d8a6e28f2639c92f0bb213d2638cc7111361e0c1ff8277174a317c09e852d147931c65d2887718be047436f87830b9222841ad824904a6227c30e867d0cba18a418b86a898df172445086eb13322272635c2f704dd03de2658527177624dc49781cb09ea153c2de40ed81da03dc3a9478398d61e0a636c565128131ae18b8ba518c621da634c24911a13186358898c98bf317c630884b0b9222843148c67846a2762632c10709f5318e11a89d698c318c44b9881098bf172432e88a098bb18b43734c5b8ade3166331871898af1b6437587170b8a296262ac3170501314e32e860698a3100c2048bc3078a07a44a04c4f862a07a42044c4d8b4a167c4a04c4b81e2076c0a84c498cca1c62623c56b1549311635c8712954b03e45524b838c522e0a621c5c917be2282620c65d0c012fe644f86d50b92228437586810e5e2fe45494c3f846a181a5d8c62917612e965d28c299852227261ec37b185d30ee2b08c338dde1c5a617c63112dd2f8632a8be0983b0c1c55f894117c31bb438a4bd98d0a19fc4a04ba5983a20445d28377111e1b8c3728c32974b17244508ba517b225bc44c8c1d10222f8461c4bd98c422f6442585c9114218ac6174bd986f618c43738ba5183a20445f085c911422f6461cc4c3186f03e45184c19899e14dc27a4bcd8c5a18721fdc73b05f60fea5d2cbcd174a22625e6c89b179a223c1bb85270dce18842e488a1111e0ddc61a8c18974b226c5e6888f0b922e944504c358a5a25a25e6cbcd183a2044614889d0a5a30ce0f386e706f630ca614c5c9114219746144bcd983a20445e688a30e8622740f38631186727d44254bcd8dc617241ff8729179a1d3260ec54118391cf6097871b0a2e1b4439e836a983b0df460e4c318a260db417b81cd07f5288631186d50d022882553c623154d2f362e488a10c7218c444f884b0cba2f3260cc62b183130be5ef889e985b17244508c2b8ad6307e32e8718896f102435781e3096d2f865f08c1e98531d0c4e088a297c30dec1bb837d1096223c4088c2711461d0c5f04c278b922284612c6eb1319308e27a8c218aba1c5a60fc51b183b172445086e70c4218ac3188c19913e212c5efc5e7174f19745d34bcd862e1884354868116971d0c4514ae38ad61c6256fc34104d60dc2497c5150a22072c06d81368b9324bc56f884b06f621dc198874111461d2444783c90db20e1440885c90c462b8c44f4adf8c5217265e6892f0e82228c3a4888f0e8e22745a5831717be1d244478bcd16960c5c49786e30e821d1c44e85c906fa2ba440845c9862e228c3f0889510ee1b641988adf03b207a460c8c1d113e172433e87c10c39307636c84fd0d022bdc35c8778983311144ef889e969724bc3a088a30e92223c3a3889d10960e141bd881110ee306444c85230792079c2038bd106362d2a60cc74111461d24447892f06f621dc1e48747070a1b9460d86d91831306e26585151776072c2de81370b0a036c27a4c19887e111444f8c0f8d022bdc35c860a96971b643f08891112a2d2c2ce85a70b4230642eb8c1b0d0219fc44f8b09088a15a46074c1b8e621a9c3798487161130663508aeb0de61cc25e6c92f0e82228c3a4888f11361b5c60c831710960e141bd8811179a21da60cc89b0e8e1d0453f8c19114624bc3a4888f113a306c5efc3c917be21da60dc74111461d244478747113a1f844488895182d30663a088a30e92223c4978747113a1484408837d139a21da60bc4070e6a26640ec81e90d0a19fc37a894116322bac24385ce982b0cc41e48a28982708bc1424c0f97762262526c5170a2a293436881cd1521302e1b483bb0e691d9e3b7876701012d0e18d8408925f24bc5a187470e92223c3a088a3113a302c60781e70a822042607c5d50a5a226c36b85371132150440884b3096a1f844488895181e1cdc08d8c1108861a044e386370796301e3798c0698231e8c3bb875d16761a1439a4c0f8a5a14dc44d88990dae30362618500981724bc3a387410a5a29fa5e8c3cb060e101a497c7470e92223c3a088a3113a1f8444a86e70c422f443158631113e212c3408317125e168c601cc03096a1ab2601c6d50d02179c1e68778925f1d2444787410e8e1b9c318884b062e228c315889f0d022f441e583cd0c4222743f08891112a300c6058aeb0ca624ba605c6d517e5300e3a4888f062e1ab25e8c6e718062f42604c4cb09e5) (q (ReplayFast.packedGroup 6 0x241a062c37b0c6203145ab88fa818b03e419f837b0582099440384fd088e0dec65d813d100e13f451588e90b86130c28f80f909b218c459689ef1872137c422842b120e267c2ae83b10e4e031403580710f4e02bc098899c818b116424884bf018a034406781a1052e2a7c0d242c186da31fc0898a11116d072628885170d9a1b4436484d3026e24c45518b23039230b2043c0870026010401982c505820b1c1d080d3093a06540c2450b8a1e142c22b4557839a155c2de418383060d1c00e801308ee2abc64083a4817b02fc05e86aa98ff0f7c19f8368929318bc13284451292186c194832119792526132862f18fe25225d7c5a30b422eba63fc6cf04ca18bc63f4cbd8d9e32f249ecc9f127932f61f38a91015d32ee19f826307da0da265cc4f309ea00fc06d8428996f0da465ac6d10a2132ce3308c78996317cc130861894570074515450d8a1a1b9a657c3ad02fa068a656c36d03920da2655c3b710c932a626b86d2994f198411c8c78994b0144029836e99470d0c09c4085810a0672650c6b10e29327e028805306d932761478033052928ae1a08a2a99170c94031823f052d27b61a089ec985b192c1d340e381c630b263fcc7f06d20a5403883e6848f0cfc1ef83ab06d60da4131825f19160c8c19480af138a070c12382b299371a0432e86230d5132663408636992f124425f4c958dd62bda649c495087932466478311160622d2647c8730e8221d2605c5a310721a041248c0a991b22b4188886c99170eac2e4841890731a0436b8c6e81cb18c43738265052a113c30e80e510713226222845a990f106417e85c8990b22b43a488f099072b4c47f4c8185e60aca63fc04f00a60a5263ec65d18f131ee36c8b6d0ee2169c3994c798bce188c3004c758daa2a9a638cc710dcd30ee1a183e7187531c629e874c987730ec0574c6f8bce188c3064c5f8a3e22ba621cc4318be23b429088ea98bf148c28f88f498872074410851d103d2a6623384a909562a6422a4c3b82620daa619c63100e60a5a350caeb0d4218fa616c1c3027130a6083853909f5309e0b0803102c92a6601a843c948b215c42d851d10b1290e1a0842487f7004c00e82428657099431686e70a362c5c5218a9907f60da41b786cf06820cfc30d842500b2113c2a08c2f0c720a4c14a89b3027208fc04f832b0e92291441e8809107e20ec61c8842948b2fe46118a4511e223e42b68a74984703ec078881c97f321c44ee88fe87f718b43738a9904ca0bec5fc861b00aa113c2a08293052a0fec49e4bf984ca2fe254cc2650c5a18644a986cf0a8224f2521c62d0dce09945398013003200741a1836d06d207245218bcd089e0a4c14a824505da2a62521c26501c919263758a4281cb0d0c1b482fb0e760db40728bf90c921a5a1fdc341067e102c21283fb047e027c1954bf98d9e17c41b4873b0d2d1436132862d179a186428686cf06d920e602782650c5a29cc5e6861b0d8e1b3c2f9836d06d22d940e482fb00c602ba3abc8390ead275635d872e837706ec4ea4b118c5e111430e455b89821aec588855a972f1c143878b72971b0bcc17b8224869300841a44b4b89aa03742ad4349803e005c23c834916c909e613c8358945f28bc3894ae989c21afc2ff4abf8ac616842e84a7f86fe0ca419083e7015e04b41b7489b825e14a449b479b8ace30ca3a7c74f0f3610ca44ac379025a0592448c4f30fc310ac30145c983fe07c405740bb817202ec35740b7817602dc2ea41438286101202cc5c91142197402c45ef8a4e1b9a02cc5c91142270445180590e8a223a02cc5ef112a22443f085c911422e9443b889b00b202e4417891b18bd299e4178404948f132c2938c22905f0f1c4174a3f8dda196c38a489b98be2d042f7c7431139016644d8b4b174a21dc02c85ef139a223a44dc5ef111e016462f8b41113917be61385ee91330e046174059985230b402c47838ad6148c552414d8a3e047407c814c80b322643c1889d0e86228c44e874b111e2e9443b8c5f1132227451f8059182a226a02cc53500b2212c26586e70c5a2fe251fcba510ee1b6444c889d00b2212c62f85c911420e0444783c9130e226c265899702262e345234987866228a23c1c9870f06016442585c911420e0444787e11122225418d882f860e28fc61d882e947f1c5438c8be10dde15bc4a04a3d8aba307a4d0c31b105f198c55f478380b2212c5d288770f06227441783811786223a417c987105e22624c3c059185e212a417cc5f0f0622740eb8a3e8f071e0c44d8c5f105e07543a5888e905f2e9443b8c5f023214ac62f8149149e03a407c882f113216344d04783974a21dc1988ba510ee317c51483c707b2223c2f7c745114503d62b0856f0ee503b60f2814e80b31e0c62f8059111e1d2c44e8521174a21dc08e86df09fa03b43f08891112a1d144518a7f18de17bc07a80eb06b2092c3a98b6d096a07942ea45ef974a21dc62f8059111e17bc3a587830e8a228c63783d907ae13f453f889d0a42047436f87e1112a261c02d875b0eee110c28349878f06317c02c888f0e9622742908ba510ee04740a6427984f2053244fc1cb026d1e0e44d85ef113e01644478c5f174a04f42e488a1088a1d2c3a2889d114603dc37588990d8719745d045ef8c4e310a19dc42b00ae116a0a0c3590c1e044c21f851481db) (ReplayFast.packedGroup 6 0x2bdc39a82510dd21bcc2ce839f10a2193c4ad80b101a2008423d85a9161223e447f852b0b1e178a681c90305fe0bbc34c8cff9556275c4454cfb875a0b3415482d5003600544d2828705a6087410b8345003a33e631586190c360bbc22284d70da633de386870b0d2d33be5d68ced94ca1cca674c2ef0d2d1cee1d687050e4e0eb4154801b059a0b4c18f870505aa08f41a2839f05da0cb406880c9043a0a1c00a89a5003a165c21e80210c9e1cec34c86d309ae2b5e2968ad699c70df44f04c958502180412485e50449247616982cf0ca2089c357828509622472166c01b002a26941d68093059a2ada52fc26114bd265600d8a61064a26525e5c2d3059e1944113860087cb325457a88b6850f006c1a282a9075a14dc67186c9073e1b34166828719f6085c67783a5038a33fc169844d07ca06540c884fb0856338432882270c0d113631587eb0c310f96226805705520d141d6853719c61b241cf82cd19f6089c366828719d233845e583e507e230a46758cf9132130a642f8c7d10b92f2e00d8015134a0d146748cef0a6e338c36482a9075a0e7c1d281c5059a1b341438cfb044e33fc16984e9089a30a41dd85c11a062f2c42d885910be33c44304bcb8a6e006c00a89a5068a33a46778ce30d920aa41d6839f074a071416686cd050e33ec1138cff05a613a42268c290b82340c02b83bb19da0f7c4b0806f179533b667b8cec9a0716342f14c2999c2032c6144cf799c20eec67b88ff1a0e241a67bccf719f30c5c1424cf7916233c445b499196fe22ca226c3ad0a6e338c1a282a90d920e7c16684e9003633bc1d281c519fe0b4c3288cfb042e089c3668287002a26941dd8ce919fa12c424880210c82113422d861f0c4230a4559899115560f7c6768cf919ee22c445b89c71165264611383bb158a26445e583e51a12340c42c4d0999d62dfc4598cf7862e1aba675c8b5062e33da5e5c22719f233ac5e588ff11f2341e4e389029a0b1a0439a4ceb911a23ec41389050dbe094c08e8a3a979733ac678882111fa221c08e8331179533e642d885910be218442e8ba98b462ea2614c4b10ca20eec4b089a9192e2144676858d185233e435783171a0721244c3880a9a03218464a885c889b113430c844699ff14dc4ad82ed015e032406884e919fb117c22b862b088d33ee1d6853719c61b341a282a90d920e7c1668287074a0714677801b059e2e34112895b063e02bc06480d119f625bc315844708ae13a627684e9034933ee1af8ac513220e1a143c2a9068a30bc11e8a61050e089267cc8b5116e32544594cf790be222c4eb890299eb07144ad82ed015e03240af816706c22b12679c31710b533c6375899899df132c2938ce2859b0aa400d8015134a0eb41a28093011200844b089a90bea270c38681c510a20ff45c682fb059a193a676c8f919d731f447b4ce9803600544d283ad0e0a16543938ce78ce619c40104ce5862e275a671c01b002a26941a28cdd004217d438686d299bf0bb466f4ce18c52188c42e4cdf863e0ff20ccc4f3033213da66ec4350b2613ca134c217043e09a456183aa99b710e408584f699b31d0c43a4cd7900a1d0c3fc4cd5916e1d0c4584cd3911a1d0c4434cd187a22b2a49fc46d127d26961d6817f0e1e0cdc4d24ccf86320c1458447898f12096a666c2610c5e089414786190642192c34b4a1587ca2852665c4c109bd33261c1810e998f05fc0d04cc5811e0b5a4e1c70d1385330e2c98587165d330615382ce952b1c3c0bf83a08c8b191454a4a7789a629da65fc3c9078621dc382888b0e1a1c3c59786c9197e15742b58883086a288a65fc3c9078621dc382888b0dd21c5a3bfc3a30efe049265ec56f0e3132e63758be113821c5c640c6690ac2250262ac37506d51e163c281ec936f26dc4ef4a5f868a17cc11e8a5e8523031c1484b138c4a2c4a5d6c6d917592ce61248b38989b05fc0d14c1b8ada03ec261851d09bd2a7e0bf8ab081db016c076457f96c615fa079c0f3153d2ebe2938c1a975710745d7477b883e1dea286c62d0a19060e00c81828e0f17d45d5467b8e161c1c38488928cef19dc236867a982f168c60b4c1d86363072160c4a1058115fe252857e8bfb18a42fe455b8d6a156a5ecc4a717b12bae2508aea987712946264bef8dbe2fba5e5c6d9179516a625285a896131294584496392aa258a4a4c37312912ebe2528bae98731b3465c424786e6091a5efc01918752dfe3138bde8e9f106c3a7477b80921dea4e2c8e716fd0eae1d589c4958f1f5c5634ab7868a2ada4accc9f12b114361bd850c9867148c61c41838e1e060a54cca9912a930b61bd8c5c86570dec1954bbf870a30ca5d5c345175520d604f8834957b1c1c55e4ac98be22b22449c8971125049e0808126972f1c345cb481780aa205a223c055088d2e961d681a5033e023c0be87a6858b23a400b82c4956702245594b57843e09c2557c62718a92a7e2bc84de9457102402b8bbe933b0aac1d24971877a265a350c07302ce11744b88162893b0e14318807302ce258c067845c88b304742908bc6858f027c036813b02c90b164748021003e1e9a160c6a30d410316062888d17ae30d447d40c58a4603e41bd80c5174a04c445b81e702a2052c08988e704ee10142048b6107760b7405c89ed06d624841a180250f4d04c62918749188e)))) (q (q (ReplayFast.packedGroup 6 0x209213ac3810c5a1d1437385f304c2186c30c8a73068a006c2278ccd131226cc10c8329075509a62f983450d921c9c2a8859700420ac44e1864f0d1a0e7c0bc83fc842f18ac55140c9819203420adc1b3029503460c883ad01a20eec54b86e9131903461d682cd0552085c55689951556034423681910d26056c13482351a0109a63888c2915ea09a20adc3df02b509a61f288b2842f03442368287075a006c00a82a9059a0d1400e8269063e28541698a8f09221a4c0ad896103fe034c0d2806f021d056e15483ad059a006c18f82cf042e03441698491151e0a1c00a801d190e0bf41d585c901a606940ad810e84d303440c883ad00360aa41668269065a09d44ad82cb047a265416a817919f50b2e19682cd032209a442683ad04ea0bfc165427585522984167821d04e90cb61348191075a0aa41668a97073a1c2c0bc8995109a212443083c91a0109a611a819104ee3384101c65d13b103460c883ad003600544d282a9059a2adc1dd820305a60c7c13480d115ea2642068c20305520eb400d8015134a00844e18179065a0342134c2a9075a006c00a89a50042270c0bc82cd132a17d455b85a90321080e1d682cd0552006c00a89a50042270c0bc8995156e0eec0c8834507c209a44268a1504063402134c629046a0f840c8826901922642134c01b002a26940108651075a0b341548ab7077618cc1438345063e285410183df12c207fc0588c791796181c46f888911de23243fe89050d821acc35c8431085a1bec48e87331046333c13488fc87c3006c00a89a500420eb416682a9138605e44ca8ab70bea06441f085a9819209d642e8275044e31f213ac3bb05520d141128b8d04ea2aac68043e1803600544d283ad156e0d6e1dd8af486a70d6c35b835281930f8411a819107c20324328862913b1032616682a9075a0b5410b80c887c3080c52f832d050e0eb40c88857109a212452f87d7109e214c1548345003619744e088610e160e7c1dd89a90162100c20287150e322f8465083070dde15d44cb81a912810cb62f98287003600544d28345003a09ac67c83ad055217cc13582cd05a62ab455581910e220cb2134c06f1565080e3a5820300360a1c00a82a9075a0b3418f89a503221c441f082d304d217cc22685a887c32a3c2cc4203875a006c00a82a9063e297c166828705a6324c3288269068a28540c881cf040607ec2e481ff192e01d41f082fd152e0e7433e86e915ae038c1b8899f174223cc31b88ea933f310c4768887104223d407c85c1823a052a2d4c015003a06946648418865b0e5c00e862b0c32186c32084450d2e0bec6388adf06fa04e2064c3ad059a064406482a91556087416982ff065a33a43158b84865b18a432e870d163e193a064c23d05520b341d682d300360c7c05480c901a10b2e1dd840281a30aa416683ad05a6006c00a89a500422adc55e8cde81930aa416683ad05a6087423680c90e160b2a064c345075a0aa41438191044e006c00a89a5059a0b4c18f8629047a00741cf82ed065a03240688c5308562b5c26b8a50859733a45764191850e0eb400d8015134a0aa41668345003a16a467388f105962984167885f042e08740c88a15144e241c1cb888b0db219444cf838303f610643f585c0933f222c4128137166e240c31589bd0c3623e421f851f18ed0e5e1bb8c7e8323006c00a89a50b52339c1d682cd0596298442f865103222cdc4814191832216a415483ad059a0b2c167821d042e0d141cb8aab137e2bb21cbc3ad068a0aa40c88397073e006c00a89a50b52339c16682cb059e087410b8287192623c44458aed0c8226fc34880211352243c24881f9018e23fc4128bd715ae23e21cbc3ad0552006c00a89a50b52339c16682cb14c20b3c10e82170ca20e5c54780210c82217c2e0cb3715da240a1cbc3ad068a0aa40c882cd05960b3c10e8217044e298400d8015134a16a4673828711e200740d2810f072e1d0c4df85c119c632a22e0cd0b10bd0e5e1cf83bb10be22d418b8629059e089c1cb891d13510e5e42f88b5120e26fc1cb88f919c6342a1cbc8ff062e18a446588e31002147460b4191803600544d285a919ce22d415483ad059a0b2c1678217050e0074374870b172e267c5478491167e05e40c881a5021e0e5c3a6853f0bc50e5e1a2859d0b82338c4458c950db21cca0c8c3ad059a0a1c00d8015134a16a467382a905960b3c3858b97151e2cfc1cb817909221c34530885f116a087410b8227192623c43288345032233fc67b890f040214f417e807508ae33f4222869299ef217c45a88ff0416028467b8d0906e2342e5768cea9a132094683c0f91a07044c5084cff862e18a400d8a57015e2c7c17e4b3f802a00740d081a3021e07f43a642cb802a0eb400d89a505520b342d48ce70ca20d141658b3f10be26540bc839d074a256c5cb8cfb892e068259fc2ff167d32561dd83c9133e2a5a59fc62905520d1411a8c948e7709245d845a9875a006c15482cd068a007416a82d3044e085c11e82ff063e1cec40088e310be22d43148cfb1206340c67f89070d02275c4458aad0b520eec1b4837106fa209409c84fd167d2a4e5108b51087e2a4a59fc6d50bce0a1402d8b3f167516a61d682cd05520b5411382d305fe006c00a89a5047a217c1a28cff120e275c44586d50d02232c400821d18de) (q (ReplayFast.packedGroup 6 0x119e3828726875723c442185930b0e2dca196c5950b0a16443ab414f8226045e19f836c815b17cc36684450a4a25f4492813500a2153c61c40a381460eac36a86d909d22382051c0a3022e2372055c62d070a24e2051c0ad0156238423380a3095612bc5e682490aa102ae05580ad1156028c25584a90c620cb440d81e70d26148446a853708ba178c02b8881023a053a349c693075602b445580ab065a206c346888101460dec28e84c30b460eec1e18897067e0dac08985028d270eac4e380aa8d1b168c3fa45e386f61b9a196c0a30c62150419640ab8146236405584ad870a30d2055c8d90146097c46c852d095612b405540ad815a1d24472455191020eac18788aa875702b41d588e48a3307a45a140ad815a22ac612874511d1028e051885489d3119c440449f8a8e2682056c0ad112e1276378898c88e30eec4e742fb8ac22682056c2fb0159119e051885504ca18b453942fb895612b42578aa11102119c17d840508e21b7c46c874309a6237428c81e70256206a238c4af095a2a8444082fb080a154445c87ed093e265c0d48c1f0e862374237c56f0ac2307217dc2fb1101119e25784ad154222042a8831110d60bfc38884af095a2a84440846708e20bec3a188dd0cea119c2378471080a07843ab83ad0146215424e823f09d1154617d84028a2f023c0d1444f8cc60f962bd871887c3094c55340a3814622041f088e50e921d044558af311d10f860518277089e0f84455874511d21a0437580a31102094c36e811711ba0cc425584ad06b218dc08988d90a2e14c42a8881a87c31c4408b80a311020ffc3a682fb15e9045e3a3874311ca02b661288e8814722e43f684ab093e12b40518bbb0d26235440d80ad11ba1d1c3a588e5170622aa056c0a3095612b45dd88d5015a22ac3a488e507c22e8405688ab0e92197447240ad81461a4c40d84ab095a2eec46a80f90a5a340c28b40a391b202b434c855d0d1a09dc05184a90bc60f9431482350dc618ac08b88e10fc233f427d810b00e91f862f387e08fe31aec5a843e587ca2a622f1c0ad04ee1b9437083e5022f178c056881b0d32157413b88d501f215ac472874911560c5c508811702260cfc5ed836a8bc71a6446e853d11ba1d2c45583170aba12a42568bd30bc51a663f8869911ba1d1c41a46998fe21a6441ac8e507c21c4a34cc0ad10361a6447485a30a421d2445581e70ba11fc6056881b0cba23943a387490e82237445588e90a42079c49646998e8a2b5445540ad8a8202b4474874111ca0f844c640ad86fa1a3413b80ad0d3223943a486e711562bd41dd83c300b20ec4382833f073e0da43158b568f332ec4114825a8d6f041403481668d330df4373823518fa18ac4704693895612b42988a8c8d1b1a3447282038c5208d4101468d88ce11bc23887570e8e1d2446e88ab0cf707844fa45c98ec601722d4c4cf084d02ae05585108aa32204296853711b22f5c46a44ed843e09ba055c4ab015612b427645098cce0a42227c8e10c56113a276c51709a604da17dc4ad08ce12bc17d44e98fe211bc05580a308e2119c201840505fe078416882d70eae023c45344e783d21d721a9c25306a5135e11f8cc4893b1fc405580a30f32229c11e82d089370ce4668444f895602b4257861714e617cc13743e58956028c254853708aa255421c807487c311bc23884ad08ce12bc37886eb11262a84474432d80e62552187c33107922b2a17dc3bb077a19ec39f42cb8ee60c04187877085230c2411782ba851f0dec14742698b2e1624010409784d20b2c04b82910e9222aa148c749116603246538864812f0b2c13480970659065e6498455129e032c64b40978e521c141d88747068a025c393859705220f842fa82b10c9e065c1cf42918e520ffc1a280ab015a238446e829107fa329c54b886a812f1d1c04b88e10e0a0ec43a388dd015a02ac23884670e520ffc17d83fd152e19e217dc34505230dec12f8c0b11b1065e17d8698812f0d1438283b107fe0a441f082b1073e270c0bc85f50da611dc0648729002a00740cb84d71926025c12f83fd0142325c3188a530a5a1c841f240978e520ffc00a809701420ff412fc37b1869065e1ff829107c20ac41d889c302f20d14382839f0bea1b4c23b80c90e52005400e85950996113c04b80c10326065c05083fd06f6097c49e853b02cd113e2658447089e325c03880cf0c6214dc274845a889f132c22383ff002a113c27684e909ce18c422e849d00e2082a148c3b10e0a0d1423585970e8e1c9c24d84950922113c3698221043a088c1cf83a502f2288c1ff801b002a00743188a53021e0694105895b0521113e00e844f185e30d426b444f87fe0e1437186e507ca132c223845487cb0d1400a801d021e069441a820b018e117a1f0c0c907621c1401085890cf21c9a196c2cb0756032419643ab8e8223a2196c2cb04d20cb43a08904865b0b2c3a082cd994e21d2165c8e5019221cc1348ca7120509d661a88f884d317cc52f82610c5a29cc30c827505960dec1c2826910e622d4445882506222d0447f8743139a241a134c5f3068a1c14369874107621c141a28268859709d42f982610c5a186c30c8a73068a0074165870507621b9c36985410a121d0449e8269937e09a2165c62d059614f437342cb84ea22d452f8873062223fc62e85411682) (ReplayFast.packedGroup 6 0x2184480874b170622da3fac99f1426241a2a8c0e5128625bc310862b0aa21fd43a1885b139a270a2a8c551133f1d0444bc74311fd1ad635a8a2501f2148c5188a2509b2225c3a08745133e22d2513c0e30741225e0728861120e225c5814a25832e318451247f581ca1fd44304a2581ca288c4b786210c5615443a08745116a2b5442f455181ca21844838905160608d436d8b9b11f621142ca8550944723cc3a088f08ed72d4c3b54a1592061b7444549f381f21ad40f38523177a28445db84050a3210240d982dd124126962c8899a915722ac4d249cd8d6208d46108550938723f436d88f491571b7445549a591121b7c47b44a9895223e2455c6db110912a636d890284d308e411a8846832f09a435887410e8a1b94371874311560dec2548197131a26924d9c1e7135314645338b40934b222c25d88ff11e21b74481871d02262bba254cc610951227e44f8510895322ac1bd82690dc61b943a0813d111612ec36e86df1206132c26c8445095224bc56485b709ea29ac5b9499f95aa267a0cbc0e50d6a335445a81971159267e42f878310ad22ae13487450e821ac44558995931a22d2455c2690e821ac4455898d10bd22ae13487430e822b5463088fe86a3079c0e4426981ca22e40728269070222dc1bd888d0e8e24040f388ab11e603e4291835091570394134874706f6223436e89050dbe23ec09e8445175d0d460a58351080909a645580e50d621d244c689068147028c13440c981460322068c0a301a12526051894887f3028c1fc49918146339a4c4c0a319e906460518190850f028c14341bb814606ea4c1c0a314fd0d260518348848f028c123498181462f7a4b0c0a3149919660518658802f028c00b401f8146007a4adc0a3156925660518a8692ab028c512493d81462aea18fc0a3063d00860518020923b028c55c43e781460f9a487c0a312b50fde05183f691d3028c4d448e58146260a1b3c0a306cd2386051895891bb028c4c048518146214246cc0a312c102be05180ae91ab028c48748ab81ca22ac45ccc61120d22ae07288b710c2225e072874715aa2402440c307080521ae03584371911215643c86df115d0b1633882c4903706740d28555030d1fb64dd85128aa7024c1678a8f007a06920ccc4cb033112ee44586df11f1019603284370976117a21dc10b087613ea1b1c0a30aa6007c00b847916c90d860518a89150e005c5b2433b8b2a0cb4155882a806300c427d419781f22e42072c0e50db2065c36b852d1109039636a80e5032e1b5c29688f681cb065c29e833b01ca065c29680f9032e146c36b86b511ea28c447c433b8676065c1bd862d0dae25bc1b1433b81ca065c28d833b0dae1ad442c885b10be149c61b885681cb065c29680a30dae0d841bd874904ca23d445780e503ce259c0e4805910de0cfc65d8325193e32b405743638a5a23aa1b0c33b032e1b5c5aa41978db20d840cb874704db309444541978db209b41b0888301f21ad444381971722222a0cbc6d904da0d8444188870daa222419d88490c5a1b5c4428729027a1d2443c81e706c6259c2ae856d00b220b438283b1032e1c9a0e4c3110811065e1d88445039226ec0cb806b08b600fc01d81a286c31b541b0833b10ba0dec36b8c3511ed0d8636a86d90dae0cec3f6835d06c10d8e29186b5173d0d86315833b185a216c36a86d90dae1fb439486e706ee21343a681e712ce212c382833f088a206c36685f112fa14441b18361137618741d382f50d2d206e222833f042e2c8c30d864b06c60d7c1d389bb0ee909b636c86b11036157413688550b161c5c445485584da1b6419d86d50dae1fb44448729027a191a136c6d50db21b5c19d87ed0e5209b240dc6d50db21b5c19d87ed0e5204f440d8a36906b0ebc233481b899609b44448445125d09b641a862b103609b42f74835987a217240dc62b095617ba3f6c85911ee30b444245518a4e132c3598890895702b441a433b8fea1b5436c86d70676154440d87290956170c3a387ec9037206c45944ab8c5625bc255874906ee222a255c879115e132c29384aa906b111449b83630c35191e22280f68aa31b542a886470fea206e3a489028c8f154436c864711060ddc36b8b1711d5191e2a886d70db2191c3a487ed0feb1acc11a862918811fb647f88f906ba222a323c0f90aa21b5c36c86b517221d2447c862b0e9214b444583770dcd154619d86d70db21b5435a86b3116621e445788ad01f208d4314862b0a5a11141ae86e7164a22c45c88b2d0aa2180429188b5106221943288b9f076e157439345b589a22a7a2a8c6b30aa116ce31486008aa31984314891886bb18ac29586e704db14ac5ce835d0c5609b21aec0a30a5611142d9862b0c3a26f430d864700a217cc2148017086e12e422a426d814611145928b9d00a609ac1ae826d06c62d943ba85b50bb602bc032845c8677318456a86d70daa1acc2a888f912061a4c18b8235088a18ac3148a410676180a2a8c6d50aa22b543a388fc8fc32c6c02c455195aa09dc36b85510fc21d1c6798b8f046a18a431589f308b51f86296853d11e9154621586b30aa11a664fb8af48d2723fc29588f88aa308d4314860289d3222c4418595105912be3868477137616f40e683a1073a0cfc1558862895702b45ca44a991f2240c4788445177511fe2e8847f0ba9))) (q (q (ReplayFast.packedGroup 6 0x232446f88ef11ee2cd428e83170b46016449a870510820ec455c83bb182d2af61be8b2b164a0cfc6058705107a07845038adf157a21ba595ca0500b12c96382837d07622ae41dd833f1656041407f8add164a302c4374b2b86fa0cfc64f8705155b0ec44d78ab907da2ab4057445186fa1b9c097811112c201642288165039e259a4b0c37d025e2582592c33f0e0a032464f8b64964722e427a89a58b0a2692577c1b30a052b2e26c88b915de13d22abc55707412a860bc8aa084cf11fc4858940844304bc265871b18620daa08bc705067e04bc2658117193e2d94110893282230cfc0978c9f1596045c1b5801d002a099c1f780af15560442063c12f12c2031c0b180691485031e097816302c2031c4704b1f8b2a0edc5608726889704bc49b84cb0a2613d427b854f089616f40e0815e962b10e40214aef865a20ea138c33f04e12b7e0f083bb08092b5e2d08b688e371b44521871a91bb2e5c46e48bb884e22ea358c1ef0d612b2e19f811716560daa564c96700b12af61d78ab9867e0e7c1b48ab585e22d5a52bca57015d2ace05f81ea954307bc0ce4271954209c2555c04f157129f600c817d14fa02ba550c371043e0e7a138c371073e0bc41384a998b4623e2526c56d01f629d20a7c8af0b46099452686bb0dee140c0a7888e949b168c13289990e5e0eec33e83690d9e205a525c4a3142b168c60644a389462c52504c8f9166a22820d7c107035d273607f81050f9925ce0898736835f03fc08287d482eb06bc0ba47ed8686134c09987ed01cd22e63808bfa84d717cc13548ab82fa039a42ac8730766210a045c08b03490d7600b802106b91c26082806103f2057a1b0c47906c11b6e13289828977199c03f82be895309944c1829484131c242db873e83eb1c2c5da40e5840a07d405740c5841203143a28749095212ec55080e514961b6c42a8881893a016236dc9070daa240a25dc0c504121d1425486db162e12ea36dc2090db603143a284a9162d215609789848db71d143a485b5018a12a436d473d92021b5c47a46db94921b9c61686210db61b5c52688608db7293442c45b5920e1b5c47c44bb8a822a62254c38306ee2aca17dc5b70b69082610484a905f6031425d84ad115512ee40786dd10450bee2548209018a18b417d8813070a282442a435d803e1f2a17dc35d041212a425d8741018a1d0c58b8385103220543e7880f104a0bec41046c3878a220225dc62d018a25cc25d46b183f202ba25dc80f0dbe207a17dc6b109762f0c38a82fb0e2d12ee358840903b207a420187150e2e2f841e28c80869319c41a444a9841212a425d8c61142912ee3a0835c89530d7410484a909761ac43a086db0d86265236dc4450c5614c430d861d0d9a1ce428846c386ba1d041248ab518c2217a25dc74118c212ea350c59518c909ae135861a84130d74104825f0d410fde05783f715211a863a186c3018a1b6c2a086c3018a1b6c1bd8631088e24e40398a3308ba253c01f84370d422ab425f46c3954612a60628741155508261ae874306ba22e4104884d11661d045bf88b484131d0425486c306fa04bc29886e70e7a11440b18165039e10141dd836b06de1b441a08a430a2609c408285b901420822361c0c50d62202c4108823104a18944e686c3103912a63a084a88db7207c36d8822917318ac45c4aad80de2ab255cc06f015d2ab60fc816691730d743a08aad06fa255a1aec35d149629240628ab30a6222e41c28c5c91732b245258abd15721d1c45c4ac98db2292c55e8ab90e8e31844454a4b94961b5436c8888957b22dc36c8878957318ac55c80c51566292429886e7100e259455c8861062e1cea55cc62b157203145598a490a621b9c36c87df12cb14c422289bd0c3a186c09581570be217cc4b2845d08b61a5c21b8abb814212fa55cc2490db2212455ac3171761292652486d90dae2212559c8270db2203a1aec35d018a2acc55a8531156f18c42f14ab5818a2acc29680c5185a2a82559c0e515322a8e2a08c2c950707844b346b3849210fc541435d8d66170c1ae8c610fe90d7655186d506ba3184481435d8d662a8c36b835d18c223e2556c0c5155731844124aa38e8e1aca54cc8270dae207a359c6b3018a2a6455080e50a6204bc373896108a205940e78aa30daa280445b4aa390ba27d44594a998d662a642a08b0e95331acc54c40e581ca1b5436b88f69543209c36a88229533031441386d7162e207a359c0c506fa209c36b881f0daa208c409880b0dc61b943598317150a18a4520860300ae10ac64448178c3e205c30c4a8f8b12165c597424786e6091c0298c7e951b1b3c132861b193a290a543c92f09ed29fe1f8833f06e10eae26c832d0755030e0cf81a3037a030c1054a7387620e82535c4cb0a4a3372521c3431485299e00f80170042008a528c01f0042108a526c6b3174d28c621c84228877164c21d4993867e264a512c43909f5284e385833f0da527ce21c810b09f5270e02880550a2912a663084a8933f0a2422e46b5803a04da2a8c63110c1065e4cf8cd481cb1ad448240c598c203944e18a23032e154406287450e8222d43fa88e304ee27ca062c0e5018a1fd24e1c197185e15424cfc74b0e8a240235ac6db11f515460cb80e50d6a335c2a887f5133e1d143a18cd510b6236c4628b82933f1fd466b88cf11ce) (ReplayFast.packedGroup 6 0x10dc1e48add0f3211ec01d87e088f70f245b5403b9346132c4158841088600ec08081090f5900ee2658443146e13dc565832d068e1eb401d804113c5110e2f98156886f268c12bc67b105909565b5882c82af0d14499412b84aa04ac45a8ba3115904ae12a88ad02ae22bc28e8257018e21e4426813d149a18a41ec83d707a2223c21b851d0e0a1f9445288a910620ec4095855d0abe1c9c3288a1516320c64251412b8a3a168c1eb83d9025510de2d1844282af095412b83bb018e21e41e8888f109a1f9c2a0815707c222ca0abc7050c56259458b8445086e055c034877512fa26ec36884d312ee109a221c2530c4e0c3e34088f684af09540638541061e110c4578879115a213454088b30c56095a221c255018e1f9c4268879150222cc6348964861f213443c859d0b4622bc4ef879f1165095e28e86b284ab031c257884907922dac257885704aa2e8c42f4255895e20a40638541088616742d188591092215c09e847b0f3e21742e285c703d2169c5d6830f04ae095452b447b909216742d1885914ee11ec3cfc62b162e11143cf877488f7217442c8bad061e044c12b851309a221741e48a0500b211ec18d840688f70f243eb884f10a6301423d8af107622424203884705fe032415586710f42023c1694a4597b2301c3984443895e031c4248857151e217452581d903d2291442e87d710a62abc42c8a151822110a559c7350e661bd45ec4a4b895e2a3c42e8857018e21245258a45948a2abe5d68acd061d292e424885d07921f5c5d6830f022609244de88590242101c5e8831b14952a3e25780c70e5a212253ac4c3098e048a52bc7d710a61d6c3be80ef158e048c07e8a7481df03bc58244af8cf612ba51cc1c50309277e57b86bd13bd12be57984ae93ef3094481479f8a22055c366894f002a0be23ccc3c9150110de4a7845d08b6005421b8abb04dd1cb61e48d048d67234450a86b30e6906fe38283b101fe0d1c0be8bb5074a0aac15381bf033a067c0498589003d180e1a3817d133a007a257c0c7110620b42a084af018e2abc2d188850b3a29dc2d0887f0fba180c1dd84530e5a0c5c31489f710c603243e48105147232d42228c031111180e3f0888514ee1f7c43f887b15ba218c06487c9046a18a408281a715661e7c51c8441144222246358964895f15040638799155e147444286030776114c08883b113ee218c06487c9020a28e455989bb095e2a3c28b4965962e18ac4b24a398e0a0ec43ef839f14e60aac1538179151e295a4fbc629062e198459b86a91232222433e85e5042d180e43f887b0fba08d418b862916921ccc39a86b90dea1a143018407085a27da3ccc541018e28e4557845307621c14314831707960f3443f887b0fba1e642ae855f0e4e194458c4ab3996a296621f8445144222223ccc453062e0f2c43f87dd0ba22acc0f4886316761e2c3148661194e1e6251cca590fbe2b7451c886300b20edc06487051566157439386730ce22cbc0bf85170f920cdc07f8bb5074a067c17981be95671c1406483b70ba22acc0e787c901fe0d1c0be83a5033e0aac5474ab3811e04141db85d10b9e073c25881a500d22a3c0b389e300821b8c22f4aaf9746222a52cca59111528e637b873293ff10fc5ff49f789ce1eba455c94f0082116a2abc77512fa26ec36885568a2f041428b411181fe0442273c1d909cd04ae2e88ab30b9d04461a3812b022106fe0df83fc89bb02fc3c2445387920f0c43b411189a622aa063c111018e137422949c984ee154226ec27706f2154449c40f581ea1dc2229c0c706fa24e43158111120222dc430816302222414063837d127221842a084dd0e9a114c35044dd818e041c2a08111116e0df40b3874d0b2a272426e4961854e2d5a063c5410222031c1be82770a0b154437340c7818e044443089ff116d031e2a0837d161e04444798861116e24042a080c702c719ec42240c786fa21844828901018e23ec28e81630aba15ac4838153062e13740b281130812171439b44dd839e1374503887489bb0edc5f5872682c723ec28e84c302c603a426f416391f6147447d84c302c61372063c37d025e031c0b2810503f21c6c47041638856058c0b38113039e14142eb843f0962115a47bc60d0d722d42088c54102220de44b447f18fe2140a40bc67d102d112e08487c686b7041c51c411786661b12088c74d0222216c458837d0a821b9c31588fd140a329c44e88710e0a0d6a088c74d06fa1504373862b089615040888117115e168c1be88b311ee223c37b8b5091ef23dc45941118a820df4373844b0222223c37b862b0a8222cc34089610c6e22ba4b0c96108a310fc5104111889615041be86e70c560cfc1be88b30222302c457444b8e9a0df422889390c5611442258541022e21644fb8aad966a01624fbc85d06fa150408b885911ef0cfc47b444b88a2150408b844b06fa18ac49c48f78d0231bc4fb89c68897112c02c83c31652281447b444b86fa112c556833f06fa0c5c5578be510812abe11a89c707760da41248aae955b0cfc64f8705020e2ab2225c70506fa23dc653886f06b70ebc1ad8ab88443041c58f411786fa04bc265844b17ee040408b822088a31d341be85410dce1144315837d10ba2af442c8c0b067e2caa55ec85d06fa044459544518a820df4587837d0dce18842288abd0ffa)) (q (ReplayFast.packedGroup 6 0xeec1d0817f176a26bc0c4839f05321f3c40c8191004a043c3e58a0700360ac415681cf01460d7404580ae832314640b1c22f06220f2c1e682b90a121d9a06bc315006a035c1db83af10122a0c40840d7806a058c4088a830dee2cd458d881f1016035c226880e82c700d42258035062a11c40b189cf032111c657a880a81af2cd406b444d95ee1cc4411867d0a190c5601a831488972dac404441f84be202a18ac90910190c0e2cb86730e4d0646382871103221c9c339867106ba05fc0d0808f0592231c3e542cb97b21cc2143c0ef0249058e38881910e0a165c2c4860306ba1f2c33882ab14f1055e20f841b117a27bc40a40c780921fcc38e87ce806b058c01a8907018e223445b8901050e307c2b9815710890a1e47388cf100a28fc60f856f0ac206fe5e182ca82af00d443a8163120e22dc0ab81bf0aba041c29d84f5050e12744514287900e0a1c19d8471174906fe60f890682af00d4479890102ae147447d80c702c6241c480888d116e2f0c2b588e7119e201438b87190dda1bbc3348c51037e12b4430415782c600d448388f3120222dc063888d178615ac0ab80ef11ce233c4028be10e2e1c6435d86ef0cd2137c2fc87af18a203a4007822d136a10ac2a081bf10c20e145298073096229540b341bf862a06fa165c2cb18a106fe18189c482c700d4063854102c609dc1c2850482c722dc48088610896058c44688b70e22239c402813d062e100c1e383c5077a228c5208519037e06443b787a70ebe009402e444b90c2223445b890110ea0c2447388051762146448486290cc22f0c361824b01360ef42f482910f260a92084c62d0be6042221bc385185d0d4e2668bfc869307042de4269838a0ff210fcc35115d05be61a883c81af1bdc19883c9175a0e3459e873301ae152c4a3415781fa10c4272412b8b46147449a40358a8200d2084c2610c3500d601a838512d100ee18e8cc0806b00d445880c7110e0f246798402806b00ec01a807f984a22d201ac07f006a00ec06388790256150408483d1111e055c221816f0202112a0b7c4f5164616142c8816f1335055e01d80c710f21504095803500fe042419888af109a22cc1298b13069213fc1ac4109915e213443c8157043e040408487c7088609a210fc879109a055c45784f5164616142c8899b04d205be088834713961f1a0abca81116501fe09584cf0d92130436886cd007600d445785a3109a031c43c84d90a82055c1dd83d107b20f5c4478437020e042427588310f8e08341a9807f073e1c9c4df821f15d901fe31482350fca229445483af10ca2dbc33082bf1632181c4f2807f00f6158c2a6816f0e9d0d4e1a988b2886f21e41e8888f0776133436486d1109a08d41a988b30c5210dc27d842b089a0ebc43286610c0d113639384950c8a266a21bc4cd0d921b443668591133618ac392839f0c960abc276861886a70cc426083498c4a179c362872b1801055e063803b006a22bc2d1884d02ae21e2134cb29111d055e54088b3024f1b34468873504922c2a01ac12b0076213406388790a82132c01a83bb07a2223c3828127020204243e3834502ae110c11188b3074e2c4c4dd843f1775049e2658a370b0a16444cd811113961f1c09385bd14ed00d601d884d018e150409584cb10f200d408081090f8e09a4265844306a622ca01ac03b109a031c2a0812b099621e401a8269911e1bdc12bcced132d00d651b8585006904462fa8156806b132c27b80c710f20d4c4cb88b302262c8c2218513068e16f43e381c1006a057a01dc0c7022221241e4803b10be04ac12b8cf110b1095e42f86eb018e21242a08221899610da088c03b018e044411083c9018e00ec088822116d609a44214221911619244164111807604ac2a080c7022208841dd83c908a6222c12b87df020e0eb4143833b09ea13dc661895b0556108c1ce8035158a06540af433b850e0eb436886c9099a133c213839f08760aac00b425792f6218a110c111025600ec2a080c704ae0882196c8cb0dd62d6a12bc26904ae2822134cc570809095e1348287075a041c401825709ea13dc2c98587172e180c196425790060a1c1d681070d9a1b4436484cd099e109c21d808f002e0aac1cf83a5038a262448883fd059e0bdc113844d19d508864458cf11109044609581070076031c51b855d02220f2411041118256041c51b8541099600ec063825704d2044402c86f7086d044608384cb09ee270c0888287065b336c211426995ba101462b887284af1574110ca71111500ee063803b109204ac2a0822110b221241e4825716d620a212bc84907922ab41348909108d08864d1847b105100ee01d812b0a82031c11087e104ae0f2456e834916d620f42d1872d10820cec221832d09ea2fd408087ac865b0cec221832d11720d1c4e587ac86770ebc38286d1099a133c1ad833b05561c9c339875686b70e7c51c83a486930f2456e8b6b1055095e38286a10b2a0ec421587270ca2095c134c6a10e0a0ec42ca8727092a0d6c26684af0ce211e212bc2690c52181a110c12b0a82031c11083bb08a6095c38287df06b61a842ca84af07621b443938645092a19e2110c7df0e22136456e886316d620b4274810706b608842578ac1099a19cc1a444af86b61a8414381bf0872109a1a9c9b714ca0d4a21bc3c919dd00ee06385410256) (ReplayFast.packedGroup 6 0x496388881301f222c43828bb5012e119c3e3865118f222cc316806b024a21e44fd88af0a5a11142ab845b126200fc06141258e0a0cfc1cf864503c20dec65d82b28147002c458800f006a22b4409852301f2137c5cc84c1115e028c42682cb07761c4412f888f0e0a0ec45da8097024a1f1a12fcb99115e0f4412f8878814700d440980a31161087e5cc821e856b099465388b2824b148c2728b99085622bc318806b0a5a116c08ac43f088a288445940a381f2148c5838629140617f429180f90fca22944548b4509be2e6426088af0a5a069c4e881d70ee1003e01a800b1162028c40988ad046a2134007888f06660b22007c84d024a15b4418855d0e221c141d880970e4e1944116823b0472219418186711336045411c8865047608b42b688310762148c07c87e5114a22a435d86f313de2c842fd8765001e03543e3808f018e073c0a88a3500bd049607c812485630dec43c41158fca22944548731056219fc43c8b21132e045400741bb8fce1c9c38187011336024c50d89eb05d20ad400e8015021e06940dd81a285a31c1411385970b120b4411c886513c6180c04787c685970b2c41842d18b2e16244cd40a38016028c45642cb83ba2f8a051c8b10146213416586bd06620ac443c42cb814621344588035102603e4092856d10621574164888f0762119c32882d110f2265c5eb8355022622bc12482ca85a31944291814f86f6053a164c6f716520ac445788790f820b22051c8b1006a204c07c81250ada20c42b4855d0a462d143f288a5160e028c35c86f7111e0ec423386510b650b2e63c89bd11650b2637b8b270e6222cc33e8b10829f31e44598c35029d04962918124856326643988af7115e19f428688b281471cc40518732824b137c5cc84c10d7622bc3998af70a5a167453d88b2801704940058035103a23b4478891b07960f3446988bd0fe62d0418d8cb8851f2a54533412b8dd61cc42028b870f56270453881d50ee2121c31a85650ee5049600580350256016437b83c3024a259c48d81e303aa236c46287f911fe25d45ac8b7b0aca2912095c00b0256309447f42879382198c32a87ab12821594538427f8dd610240f18a7116f62f84636412b801604ac1dd83c904fe1e0c445833f15aa217c1bd8d0706d509fe01a81248257002c01a8125123623fc375873108061a6c4e0412590422e8c412400b801623b401a881d03ce049456483af0762323458e4125801623b401a8125107604ac5418058825720ec476881d0e0a09fc1dd83c911060cfc1d08b9b025509fe5b5883a824b002c092827f07760f241e1888303c2016213fc00b11da00d448d881c82570a3c42b4125806a002c40e886d01170d44476400b806a002c410808b02560ebc1db889d07860492095c871062204ac0b1c05907620512095c3c31211022e01a800b1042022c1dd83c90786221c02c833f0256078441f8b3102c6146c55b8cf31255058e07c8409029633cc0a3c113141504ae438831102560516495883e825721c418883bb0792221c1e180590e0a0cfc1cf829907961fe446d81890256146c55b885b045e281c0f181471676058c3c58003046209fc313825a82570f0c02c870507760f24443833f074205fc438839f053203e40958bb314ce0da42cb837b0e4e216c328829082571c141cf86450c9a119c369855d1995022e01a800b104203e43fc88c511b60494045889d080a1bdc19981e303aa0e345ac87330a961d7452287bf0b5a10b44a5412596621012045c08b080a04940a28997110d022e0c48909011621c2092c51b156e04aa045c83f0e0a0c0c3fd808b110e0cc45d681190562073c0f182870b1205fc06381250e4d0a1e38280c90ff6231446d8a670c060a1c23a885b004a1bea158c70501f21fe446288db17a2101c679831b050e150c2c4817f0ab6120c52242878e0a03243fd8a670c060a1c11f8474811720fc3828303019203e43fd87f9118a1c4419f88510162022404581cf03aa031c5338603050e18cc23a823f10b618a4501842d156615fc2a286bb05950a1e38280c90ff6299c30189e3011e11d20c8c67105560b42095c85b19e6101c0a38a40824b023c16488cc818f1624663408b880e052c679811306f60db41248265154e23f2005c0350116079c4b380590322002c1d783b1079a0f240f3852301f214641a880c714221edc59d882b0efa0492005c191079a0f241dd808b03ce259c02c852301f200d40058b410a32031c50887b7062e2cec089877d024a20b4414833f14150496095856d050d002e0c883cb079a0f241dd808b03ce259c02c87050a4603e401a8bb5168214641a880c71422054456b87b7062e2cec089877d00160ac406481e10f920094490400b883a002c50a81248563148c431833f06d60dc41cf837b1766211c319805b16ee2bac57d428f86f60dac61a80e283c31c1418180c9067e2a2c539817f06c1064648d808a82d310b427240d78c5a099414740a38b4e2f62045c03501ae0f2440783c300b2022c1d783b1101a20240f0812b140e107c40f408b8792203c1e18059067e1c141dd83a102d2022c54480a30e0a0c0c0bf835c81170f0c02c87050792203c19f83bb074205a404580a39012308c0f0856d0319022e40683bb0792203c1e18059067e022c405837b06d20994653882281171c141e4880f067e))))) (q (q (q (ReplayFast.packedGroup 6 0xffc0938c2505a203143948035095e12de3a3885e895f2bcc3a3888a85a3031439483ff006a0df43a382d110bd12b609380c501a21ca41ff80350e8e114661288f086bb031401a4127895e202c2568c25096e20942288823018a034440e87471042168c27e8ab7101e0f2426a835306ba049c27a435d879216441ae85f103be092440b873489ab0f2406280d1103a2cd45b588111012025c25544b7984a209425684af10160314068881d156e114441187470e52191c40f4451818a034440e8ab7101e1d1c410845117e2207a228cab70e52114407b42218dd6031411044af895a309441284af15e6203a257c74710420314068881d062e12bc2ca8be5101112be2578b1b10221c1419f83170e8e208406280d1103a1ca43158be510120ec439389bf170a254c25584fb09ea10e42d444af8e8e208406280d1103a208c25785950cf62022257c277150a329c58d8c79101a20443288834895b03140688537103912ae081810b0f9512a64c887268187030c2c982878b0e0a1a251c8f9025e209224dc64d044617da241c01700422d92235c3b1075e20aa043c46b010d02c602380b0880f1b7420342678f6e099a240cb41096d049e062812684af031412b4087813e021a23dc525095511c61b984a8889b0f5c57c444b89421372187c6d5061d02ce36a8c0e816302cc0584421875a29f220fc0c9174907861d881e0880f189460043e18c5e21aa1eac6d507c10d860628970866b031451d4303876e0c0a0c8c3af0321013602684a2862b0cfc4d742cb8a72272a143c3ad07a908de3828a72843f03144cb41df818a23420a7c1df0811034611b80d08257190c2fb40d181a201641e186f70256053c1438c25140a240c10f831511150a1e095814f050e209429f8385140a317448142878dee2632068c12b029e034461282870596240c316821f11160cc429e8639066a1cd42ce898711f21dd40898996866b19f451488f9088a2b9c58885db133d0c56095862d029e14f419887310e6619f42ce8ae7145223e2165c2870256053c340825f11161cd41988623029e170c2ce89870d2623e460789ff06ad0a1e095814f0792222c12fc53d156d04960ea812481a304ac0688385184a2092068c12b029e309440088cb11c6209429f8c5d1206329c439828701a20b2c42140d181a227340fe83ad02ce019c12f87cc859703ec57b86bb0de61bd4201840506360c1c0e98941085a15dc27142878256053c29f83c9156e222a141c829108e096e188892a825704ac11bc747029d060619f836915720e743868961176504ae612885f15ea0a0c612885f0256238c46588010c1208d431483cd07960f2418b87ab16761dc43c581a7176208dc37a84c504b60cd40c04283984a217c4128af5062e0eec1e183c900b2222c1be827f867e1cec1b4425f82fa107c0cf412b859604ac42f880111c6240c3cc888b06fa209418b84030d02189c18b86a90d5a12040a785c3062e189c34083cb079a08d4141412b85961bac09587d7109e214c42e825f15ee1bac1e6827f038226844e0425f8dd6202c1be8407109104ae165836106fa097c3fe88df1192208c143812a84ff0f2c1e6827e84bf0b2c1b0837d04bd0a0e14286ad00b61d4212fc6eb16ba0c5418b86270d020a0c12f84208507011c025828288432bd4143c3cd07960a1a18ac6270d021f3c40c8314883f160c2c783d58c061c3400f42cb85960f5442f89030f32222a1eac2cb0dd60f54424885d080f0f2457b43d585960d861b08af311110d8618b87990fba21fc43d8af507960f3413f879910fe1f743408627062b0c5c164814f0b86102418a80bf0d590c5618b8b8715ea10241e6878485970b2c612885e85970b2c48182d19636016419f8699154d0b2e4fb831719350b263758922856b01b40b342b186222f9a12fc41d0842182a10fc53d185907062b28716837708cc659414f8e5213641ff800a824b078c3b840e789362ce439840c382fa030c65780e701261b2426a8602818f01243bf40b1804e1d9a007c42108361812005c00b006a204c45888ad001e148c62388b481472d144a0400f8146003c01a800b116222b4409852301f202c411a8125106207742b680c6824b223c1e883d307aa08d437b8227102622b411c8865076e04942ae81bb0ca2157c2b487e5114a22a40a781e50b8a2f64397414f847608b429180f9029605443bd89ef0bf6248405c8b18824b0f4443c884d06f603e410f40b19162204c456852301f202c441881dd0ada08d4063c23b109a22a40a581510ba2175c0d985a3096a22bc4908c3507ae0ac2058c70511620eec3888813115a148c07c88a511520ec45da8235109a025c16887c7045a08ec11c846710ca19c433981e1011e266c43c817f018e0f5c1d081cf0da22a7c0e0820b016228b40a540d98ce6266a051c00f077600d400588b1115a204c29180a30aba15b441880d9109a049444783d110f20dec0a786510cc232ac393825f0d96219415a8368824b0ec409240d9806a002c40988ad1162028c2b688310abe15a42ae800f0a4603e43f288a511522c1c06c888f07a60f543b88629034d036601a881301f222c42918b070fca229445483b108ce194431485b314062d2411486c10d7e10c42fe824d0f521d540d881b301b1097e4f6872703761b2c381823f06d61f1c4f380db0185) (q (ReplayFast.packedGroup 6 0x9763a1825d078e0f143c188db118a1fe45f08163028a30745678b7c84bb1e0c44342558dde1bb4110423783c62d0a0e0cbe1154a07042ba822084472f840b1822192823074567402b857a0aec015808082ef336443841638aea31620a2c6ef0381049e19e829d1371034612e822481971c344ce40b38346067c049808911b902b6064886280eb006400887ca801714844964001824e02cc2578127027a01d4000852d00162adc05687470e5203dc222814511f902ce093813d00ea0004296800b156e02b43a3872914b203da056c16300ea0004005852d156e049c09e84dd087e111413683c9044202cc481400b87fe11443a3800a8003088c3a3812700020f24257898711e9000611187470196049c443891b019602b411180010e8e221c43d87dd00ea14dc44287110e52292406881270776114c65f8177105a13a45da809713e61f220bbc3cb079a168c29081e716820c6c0bb867f04cd088e0938075019602b411184af0ab6309425b4223819609b20bbc3cb079a168c31b86f304cd05160008747110e0f24388853700ea049c29a8b2715ee329c2ca80590dd221c42338097060619c426f835314cd02b639480cb14920344093888311d60f2405687470a1a168c5f740cb80ea0dec617825f0abd01d6093813d0e5205dc12a80cb028a03dc21f844500ea288442e40758196049c09e817704aa1ca40a280f700ea14dc1ff826b070e17bc2248c090b2a0c5c57083c9125620b20a2c255019601d429b817700021ca4138823710ba132c093813d0e5205141118b2700b109c623d8b16846f049c0bb8075019609542658001028a2b8414142238996270c19f893304461654535846707de190c064867884470cfc38282370bee007400a8223021a0d4c1ad4237867e11dc326835b074a03743f6414587760f0c02c8705067e24cc24d839e8197095429b8127027a0ffc0a28387161e01d412a8127028a05dc13d84d900020fb406287110792114c44388850fba21ec44482350c4a179c06584e908ce194463c4145846e05140bb885b1236049a11bc14502ee216c42c85a3024e14840f3807504aa09c4304884f0fae0314000813d07760f0c1e683cb00b21c1419f8237073e20a414c8b410636013452d850108fe175413386bb0d7e2f64351863e828b11ac168825504e218ac4b7817700ea14dc0008127027a1fec0a285951636016411b84670fd60d7c5c28aed0d9a0fba235c12702ee095403a813d07760f0c02c823715aa0516679814484e305dc03a8255000209c41f6885b10b2271c42e43ed85060b4657081268507049c67988fd194e2cdc4388651163624ac02c883f0b2a20d2138c127027a0eec1e180590e0a0cfc1d080e304e109ee42c8c15109109ae579888684ab157c0bbc74700eb1ca42a58c25018a0344478885f00ea0b42018c52d0996270c315844512fa00c426e826b026628c20b1c3ff0e521d32065c3cb079a168c29081e7189624ac02d827b0c1a1a1c1334075862e2004471853d024e08d43148b1b1256016442183ed10e619843d58b8708060f343b787b10902181c23e86ae8063116c22a80cb00ea177c01840ad984a155a000c127027a1ca41ff85390a9a000429680ad0c62178c38f8725001628dc60484cb01ee10e421f844502c6079c56483b1021a00741a380dd01b61b4c28985f708ee19342de81cd074d058e44388fd079202ce31180b2815b0004296854d0a72049c09e872907fe002c056838701ee17bc3928449181102b62a6800107fe14e40058163024e02b45a78058815b132c0938729075e0ec419f8933015a151414140018a9a14e4093846b04ee15dc2ad81e70afe2cd429084af00b22d9c43f83af0762218c12a882d079a0f2c0788c4b125602e44908771000201ec3c0890b02ee062a2bfc4af110915de2358539156e14dc2af446b8a9a049c0b1846b10b22cd402c83af07620a0a235c1270fc2079c18b892b140e11aa2a2c3b10a89058e2a68539024e216c6798b1b02c5157e39483ff09a91436394850c8ab723d460a888688f718ac23d45578e5223c42da80d08a9b1ca429c854b87fe1d32168c2d110bd14e63a385388a8b0c5c495846b194e210229ccc2508a212dc0938c2511c6200442f8629062e2c6c495805910860eb4439866115ea1eac5c383cd0eba1ecc61f86af08fa120229aca0f107d095612a8987141e20f212ac255110d002e06287290015143639e80d111d908de0f0833f0e0a16541d882370e4e0e7c071864517660dc2284c5610a0b19bc32d87ae83030cfc0c0836a89bb14d42658c731775039e36c80e689ab0314005418181c6060225bc535024e12dc02c83c30dee0ccc26a888b145223e412bc4cb04ad135629a8c2d15ee240a25bc535100612dc44583c9066213744218a2911f2132c04b84d489bb0f2450744b78a6a0cfc1bd8c2d1206329c43983ed1086283c1dd8369049231d21f7c4b709e90fb62c6880309ba03241d683ef07da135446a80af099e02243e684ff82160692276c85b11fa0dec50b44dd8676137226fc1030216008a26ec0c909ab163449d84b789e62fd40818422895f0f2448d4451818a034422844ad8082108a168caf31115049e09384ad086e049c61280c50e520ffc01a82d109aa12dc1ff80c50e5212bc01a44d5818a1ca41ff803506fa1d1c31c890285a3) (ReplayFast.packedGroup 6 0x4de02f813d01d2308c41d874311da04dc1dd891a826f0eb4064870b176a1f5411f808f007604dc0d886e10dca322c4a28179147a068a09bc931026e06f40ce41b181921c2c1d68bb50faa08fc047803b0172062c4a285b902f2144c36883a08317023c11f8325123e018c5618495117d04ce02f88f110ae22f43f988d301160adc0d8837b026623ac0c581e70a42083c02c8b471325097e385833f07e2264c1d68a26841f083c20241338116017c42b88bd0fe6234c3a188ed03ce097c1bd8059067e0fc465d8993152227b41b381330faa18c4645425f880a0f040f141b180be06c4478418b80be062a0d8c05f110622f43f988d31366062e3a188ec8237062c08d8409060e0c6c1ee418b878225d4204857b0ace3072041c30706360f740d8818b004e020a12ac5210295088e19986f112ea0e34201849f0e29083e1df83c106661bc4062897508120c6c04d8be10e2a1e4c4d084c90a8e045c1c782130545078e4ba846f0811051e50783c708121e6c4d083e5183904e60358b148117022c02f8139108e30f4436408b81161d0c1a8885a811704e461e805f0e86022a09cc741027209b409c81e7080a051c439813910d2219c3ed81e196821464417414786a204e609c814700b21d0c5fc41478e521fd43948cd3028e1d0c438414787121d0c48487f911b623140f181d5078a10043b8878f147e199438c871504aa122415e82bf041e0a9209cc743039221c205cc4d10b6e144a031c063047e010a02fc1390002017c05c891b120102e609c80010172051c43040b9800204e402f80b911f6261c12f888c817304e4000805f01722bd443040b9817204e4000852b1392178a05cc1390002223405c8747120d02e602f821f023204e400088cf11ce201405c41398e8204e20b4c56902d1054e198833310ed04e602f81390e86246c47f414780be2bd209cc7430f061fe446d88c500be101420181d50119045e378811681731b0c111408d82c6051460e405f8172000404687f50ada017c28f80f389862e7a05cc1470002211402f851f098613f4046890702a6239c1dd813d01e61c8c3fa81e7018a2f5c133888d0272228c1df8409177a2edc05c8317124104e65da8315067e078409c8371073e19145d940f380be147c2618001011a051c48381530fea079c07c828f17ba1c9a02fc001011a1fd4079808d0002051c3fa80f9077a017a079c52303ce00040a388cf11ce20145a082dd01e50a3e1db81c910e9017e1e383c50a46079c00088e7100a017a0a3c741028d09b61a8886281e703e40a8814b02b6031415083330812072405c87710eba031c07986f90f1e002426382a30c7a1b120a3c08d028e079c44b4147828e0234147888b06820d0c3e68025067e22841df80f90522056c47188971682146418b826c8543000428c83dc828f023444b81e7051e222c14880f9011a0eec204831710be051c0a542918a46225a147c08d112e148c0468001051e2f5c3fa428f878e0f141de8001011a238c40080f9112e079c02fcbbd081202e40e4831700bd03ce0f380f900020c5c0794283913a0ef4443427b896a175a105c0cd041509b6490815084d70ef44454237860608da12ec64b05ea1a5211bc479003e120a110c629038308cc14041778416206a02fc09b0f261d6c3b1815101e60a84001805e81e70e8c3dd8b4502a22d8c2d885d5124200a427086bb0d7e0b02046c08d00021e0c48088cf11ce2014079825f17062182079c001011a233c4738805111a0f141e38222811b1d0c046870b0f06236c46287f902ee2272046c743011a130c28f80c50f06236c46287f904ce03cc37883bf038103ce3a1825d018a0234261851f04ce1e0c3fc88c50ff6236c27e834b0776227419f8221154a0b642bc883f01e6216c11b8871151621441d6809f152a299c2dd826b0e7d03ce19f813d06f603cc4f689930e7e038c0e5897f074216ec1d68477056503ce19f813d06f627b44c980e301e625fc1d0883f075a298a046c7430f06236c46287f9011a05de1df83c1044502363a1825d0f061fe446d834b0776000402c833f011a05dc11b887113ea2cc41d68a8b051d05de02c833f11ea216c276837b197618c44f68a9106d60d9c099865d0c46008c6458177024b08e44ec408d8e861e0c046851b04ba016447a87f9118a236c1dd812504f508de3328236824b0cfc1bd8a91024908de0008a07052207540f18bec824b0cfc1bd8cbb0c6227b41b5836700ca04cc011408d8e8601643c188f5154a15742bc883f024a023417d8a66811b1d0c3c18aa50af220fc3fc88c511b608dc12e8059067e23d43fd80f906960eec000826b0e7e16e4136887110a203241d68bb50046056c1ee82dd0812073c046827b9706216a046c08d06f624f426b8491064d09b63a187830ff2236c11b825d06960eec00083110cca10240ea83dd05be0a4465384ec824b1d0c3c18aa50af220fc2ba85650ff2231446d823704ba01641dd80010c662a2c3d7877302ee1db418886650812049416f802a84d71d0c3c18aa50af220fc12e8059067e1fe446287fb11b60eec236826b10e2214405086950c122e0c276426b8e861e0c3fc88db046e09741a583bb00020c44332840903aa0f7416c82df0d2a0a4430484ec844308845524267836e2bba111c1450445056e0d5815a844305142ba8be10441))) (q (ReplayFast.packedGroup 6 0x1540288527126d0a8e3ef80a7014a0274029801b0022014400c87e3067e29fc403837107be00043e3428f851e23f43a5874305450a46039812f05c2257c072428f85b20a3c17d8902851f0a3c148882285b30a3c4b68822851f0b64477828f0e92240c44c82fa864f12d418c86ae85f7197417d428f851e22ca15ec383072e26141ef833f123a0ea455a812903f6274a046cbc3011a0af2148c0c50b860a4218ac56b12e90c06062829085f721746708c6685eb0edc4944237876e08dc338892881eb0f041df80f512e9070e0cf841903860fe2170c52f14d10b6602f88b30e921e0c48142918e920a42147cad5051d0b461ef837715510b06265852909e90af65f08163028a3142159c6ef0ac21c4a118c30d04610a8e482800111650a8604784fe830f1d240c342918e8200d2147c00100c62412143c56b18910a0e38b85090e2909c633086291232179c45985e50cc218a418681e304922c32136c0730c5e0a4a0d9c559143905b637b838d137205ac0b68ad0816705fc0d180b3011e0cda091c35906aa06cc0914267846a33920a7cbe10f36113c4a08c1d029d097e21c843514a1008606c8864803f11e40108017003e108c21384f284b319b415f84850c0d095636b87f08483170c3948537041d088e34182510c21088637b8b80806300c4138421d86fa04bc4c9421b8e8e1d0410740d98ce2036209ac1351061083e26a88b6841b2e4c43c41d386320c144a0410981922032070c31b060e1e1206fc79b080610140e98c1c81870324061810b0f8d036e00088f300be209a054c3d307160b84398403d807a02a43e382450206036c41840a981be02a41c2881304ee031407487e51152083411e886506f621e41988ca71166042422288af023a261c1ac82e304b21e3410d85210296056c0f2809a81b7037c054803d01d2089c11e87c701b6038408088130a6e0dec43c820f116625f4457845904372b4c03f8196841f179c3118c7d112222d42c581151601082e59b84070d36275a0c3c7410e8e00d206fcc2f0151037606e80df019504562ca84f1022a20c2054c03d0482090c1fd8219043a086c10781070192088437489950e021c0c4c885951336024c3a382d30152061c10581a08443223c369892709d612a4110420f821a083c369892709d60d6c254888f0443127445a420f818a1ba44ca87470dfe00d20fac5030a02048402641e3861a08820f0cc7514422bdc5a88249087e0eec2ce8cb683b71cbc39a82dd180d0756085813582061f1a08ac8b10e520d7440981dd0aba002c45784eb09de157445881dd022a07542e94115915e12c4394874d0b0a0454318862b109a22cc1ea8a2110f210fc09a4115822a11520eac59d022a2eea061c103018506d6000874910c906663828703030d054e1f883df120e000445a41438a52066209cc1b5043d04de10380e50069046e39f87430b75022e1e38b7481070f14180840280c71d0409b885f110204dc42f87d7109e214c031808b056e1ca409e838902720d2c0a188590cba054c41481db01e22f8438c879b0af61ebc3b684050812046c041814882a70fc419f80c904be0eb454581f5152a1e8457886e50875050e09c83f10e1604dc42f87d900c6022c29384cb0e86216c32e81431052051e2b9871882870cfc06483ad15160fbc2c98362827304dc42f87d7109e214c42487431366216a09bc063187a02e605c813900b2054c3a18143026e221a0a1c3bd06c2012408e811911f2235c4608222827304e405c87431662051c0a180f1108620cc3e98837135220b20a1c143105a082444541438286148441e820911f1050e0a1814b023a23e20a3c729028d04e603185370271030e1d68347018506c62c38c4c8273018c05c808b01921d0c0ea81b10c62078411f808f0271078606481e3099e109c21281e083c7032427b84f509260a1c212842303c3013c04e89628363042c0d841d5875a032444387fb11ea047410f83bb03ea0cec66d80228287079c0a58151009204740a188d7118207820d8c1e701d2040c3de87c90267047412a40b98e521d0c05c805902a604cc09bc1e7018a276c2028b61077a21ec43f81e3111504ce3fa88c511b61fe4141840503aa088a05cc13d0e52018c3a185270996031404581371662051c05c892f036210fc22288e31116210c48185e70c46283c1e283c70c16183c20485190d360d3463c8a4f0476248205cc70b0996149c4e18a3709ee24fc24984390b3616dc05c8555066e249c5dd8133088a0fd435a85f68363246c0d882098ae6307a0d8c8330fa620dc0f0882c82671c2c0998208828f2cc43fa8887118a236c3fc8147107d04de2658527138603241f78593050e336c2118425150d04ce36983a70c2a0a9c34a406380be23c4099806301d204f4611813d00be215c1bd808b107604dc440418b86862a6a09bc70b067e0fc465d825f01920eb464f8a9507ee2ed40c587d480c704cc074805f10ae022c09e8883026e23ac611883b00c6016409fc3bd130d018e394805f00c6079c4a14063875a0324385805f11e223ac45e87f30e5204f43a18943080a310c1dd83c5176a1f5411f808f0076018c4a28179034615742eb85d117c212d42598c3a80c7023c11f8325123e2b0c03182ab092a19d209bc05f110604cc478885701160314198813700b20ef4202813f06ad) (q (ReplayFast.packedGroup 6 0x27c10788b7018a00d419288310186219401083af0b0a09041a98bf5003a04342118b4b07420e9417980388187030c10740d9841e002c43284811062030e29b80b3818a00d44098325041e09c411c8661109a02cc4578c3506f631e42d580f68167148407881dd0b822adc43c400b841e0ebc17a800a813f0c9445b80c5006a083c40984c10996133445785210b46027c41881dd018602cc2ae85d08167168c409883510ca090405940c38b46008429b80b38a420314281811d10f202b61388ab71099027e19288b7041e133426787110b2a08dc0da824104e2213404b81d5144a1f1a01ec0c5006a083c432809500b2165419288b700420bd436586c90e022dc4120809309ea00f408189eb14360ba44f4809f015a06844f381b3038a02ca056c325116e0d2405681bd0167144c1b8820d115d027e0cc8087019a068204ac5950e22030c23380b301b100e60e683fd0b7e0fb4095893280171c1410788b7064a20d42c88585134a090443e800b03220b4c01c80950142027c0888347068a1f1a088c35b073e090c55b83fc8017083c19280c5006a22dc12088350b0a16444d2855d102620c40ee8115001622bc26584f7022210e416c834712b21fb406582ed04d1039e1e880e6803b007400a810c864b125442d820308d506be1d481af059d0be61e682f9003a006a18ec325063a021a0aac0e504c605544af449589621254394819689632404612846a895f0f344974495892a20841c2863112ae208215ac205056912b610283f689530d9c373449f92f6065a22fc493091e117a24dc5790e3105760b3815d039614c409d449580022404248c27700c5121629283d289070efc1a086d289030ec44944475813a0e82239c05d01021da43b041c1861a0702235c7f50002320a156c6310bdd03461a282ad01a10d6e00e82a901920d6a148c2b70ced00460088290851f004414741c38022070a09bc011026d02ce00880b284bf004412f446980221ac2229c01109590fbe00883ee8677004419d443d802211aa072c01101c910a600884528803004420043f980220fe2213c01113050fde00883f688470044461433780220cda1f3c01112a90c7e00888a685b3004421142bd802210a2151c01108e50a4e008847484cf004421341af80220c7a0d6c011123902be00883e6815b004448740a7802223a2052c01111c9027600888d8810f004405740758e3604bc1ba8c2680ab00441d6848f092e023c0bc819512aa154c16b8911054e0e6c1cc8087015d014e43b80ad105901462d381ad0ba1013e2928510808b03c45e340238022136423a87ad075606bc45d401f803e1f3400087410f4d007e02f87d50a6e004402280010f4e017c3ea813d084e10a4234842308e611d421284f7003e03a4086855d0b1a008c0f389751126284c0a587c9003604743de4045802200043d3805f0faa04f4213842908d2108c2398475084a146c27b801f021a15742c680230a421ef44ba892f1426224a00dc89f0a2900662bc80fb145d00460278631009e014c02782770036004400c826700461f1c02282930f95013e133809d00aa013c00880510a6e01d41b3896280eb0a8c008801b00321e84129807500a20b6441c87bc80eb004400d801904ce0a8c3d087a70e8a1f1c03a831718c60d9a028c26700a2027402a804f0036004400c80a50f96150421e82bc814b006c00c8011014a1ef404e826700a20154027843d0a5a0af2052c01b0032004404e80a7014a2514133802317ae0a8a15ec4bf08ad0a3e30482bc84bb182412e403180620a3a136c26d051d0606304818081cf039c147447d99620a3a23dcaa3051d04ae304812a88f3285c147447198ba0a3a06bc0d7051d110e221828e88df182455c446b8db60a3a22cca8d051d114e238828e87c30f841474217842e0a3a055c0ab051d11463048ab4888f1dd41474445985a0a3a21dc60919c110064a4828e87f7297c147432b86560a3a17cc2f9051d0fde32c828e87db2e7414743eb970a0a3a1f2caff051d0f4e4be828e84c3098414743cd888a0a3a1e5c691051d0f0e345828e877f17cc147426584ca0a3a1c7c613051d0dae317828e86cf18ac14743638c121a521b0c61f051d0d7e30e828e86bb186414743598c360a3a1aac617051d09ce2f8828e848b1824223408d8c1209ca028c01b0022006402887d904ce008c12287c705261f443188045870a006c00c80110f8e00043d382a30fd21fbc02289390e821f5404688028527006c00880190002018c3d34075813a0154027801b002200644b1853700e9091602887d90c62014e029804f07020a5419182930036004412242678036004400c874b0f8e00043a187a680a3006c008801906aa1f1c00087a70e86006c00c80110f8e01443e88541013a015402789630c560a3c13382a280a3006c00880190546029c052809d00aa013c028805f128a10d429b8457126e123c25c87f709f6008c08e852101d228321aac74506b20d5431587fe86b3029c236869700aa014c30e828f06ab201c1ea82a280eb1f542a0805f00e90bee0ca839c85471f7c00d801100320bec1ac87df00a2014c17d82a306ee0dbc1dd836d0d9e1bdc062805506a90bee00d801100321f1c000801b002200643d3874105f50d663d383eb06ee32921aac7310cfa187c593828e85f7200c24e82a285b3) (ReplayFast.packedGroup 6 0x94c19a416b82da05ac0da4263986a21ba0b6c80d02da06d6423820310e606d4647416d8c6205b40e6c741036a21d20b6c873070a056449c8c2b10d9056601e807702b105ae000849110e904be09785291136132c5fb8513148627e44f0813705ee0734555415990ea000443241278672049a06bc37307d202bc1fc8a5c807f00fc0b3406d82e205ac16b401180da035c1bc8073002218c46178541048a22aa093c12702d904b6039809702c904ae61788f080db04b4036826301ca01cc5df889507f101b61bc8427051a01b4057812b014904b61bc812d015e102c0368296825b0de4145812d02b20fe414bc6e1052d0a2e09589f082ab153c0bb412b86f201cc095828d052e05541b286e102c904ae3a2832301ae0b3436a842704922a9c06bc43d01ae10f41bc812b00da0a2c22c83f682570dac2144111825604440434423899e099a210c70b075a03fc5da80a707e60fd40fc842087fb133c21c8266803f0efc130801e87db2b9400f8447049207ae0898334817f02fc0f585d08213204440481090955071605f84c3038902fe05f85d086bf09241a68be906bd02fe05f85ce824b19ac09243eb86e6099463f42e188321b4437284f6826f0b84097813711c10f7608280ff0f4d0f0622e848d08b50ede04f808686e30dc465e43b1813a0e7a1d7c3c1178109c62c082710f69086610c8452874701bc05789f886ff075c126404f8996013a1bac4330f3a0882141c001062e0c440318874802b005414140f5802a03d2070c01501c1074e00a81d283b700540ed416d802a05b20a7c015029d037e00a80de86e300542824359802a2452051c015014506fe00a81be818f005406340b1802a02c21a4c015180d0cee00a84e683d700540f54325802a1e1218dc01516410c1e00a8c7a860700543b34301802a31420bac01502e90be600a877885eb005437d42e9802a2db216bc01512810b1600a857c834f00540d3424d802a093215ac01508c909c600a87a484d300543ac425b802a1dca121c0150f5d090600a875c846f00541d14223802a1dc204dc0150135088600a87a8843700543ad420f802a2bf2106c01515b5081e00a89a08403005451641fd802a0f720fbc015124107d60578c5483e71d2410d404f879a013a0eac36705f1071636f81f481531bdc0544117818a045a0aac37f02a906ce313822280171c4400541b186fe0ad20d1c6d9044100461ba8010826f028409b41998b861d320c8c5c30b31063e2e184be82f7170c2de41778b8616ea095c207064904560f98324822307dc192410d8b060c9207bc5e1064903ae25e832481b3177419240cd8bb60c92061c5d9064902e62c78324816f12e419240b38b1a0c92056c1fd0649027e1008324812f14fc19240778e960c9201ec743064900d62998324803f0f341ac4015806a005400f40398a7a0c9200fc8e3003e080c429401f8072007a005c7410e921d1c005403984ee1c4401c838507020dec40c88a9000202e44734039807a00e440c8035064a025c469852300ed025e1b5896e80ef00d4192856b16f100e601e836b00721b9a01ec01f094e128432e86230d4d00e625284a10a3614ec29f88d3064a15ac2e740358e861d2c4738001115100c63a38300803f238c00f80218e8e0c9200fc8e30b8600563a4874100161c443a64013879a29b2005c00b0002241c01080c5006a036c19288270026211400a84cb0a4e245c018825b191e00e400f8527079a0fb407b403981e2079c5fa855d0e421c940c7867b168201dc43082ff047e0b5a00ac001104e079c47d8521108a03c42e0888d06562802009c00b0002241c01080c5006a036c41383250b2a00e448b803d002600541a88c8f076e0bd4338808f012a0a840d881a30f2a05ec22981770142033454e409585ea0c0c162403d8002036c4838595104e00f460c801e807b241c2ca8917007a14dc4a8403d920e209c1a88c8f13220bd201cc001120e079c48b810b02061e9c01886d1099a08dc6488408806300040f38443090627f402c402f81920cec1f7402180160004062803501b614dc192882703ce233c40288e70e9a1c4448b8b4119220c6c18b830710c22adc44680210c46179c2ff8c79011600bc116877112421d4c51680eb02910086183831b03ce194432f86530d460bd442280f1141e0f1c4e2898b0ac6063200ec203120d002e3a68325116e002c36386e90e0a016400e8271109a329c1b5802106f6039c43c4021848211c200ec325018a00d4107800b0e0a0164010870310ca0edc01e400b864a22dc0628035041e002c02c86f70042165401884cb0a4e0fbc00e8a93090500c62ca88af041a14dc01880e909ea0d4c3688237015a2192018c8af102600c40eb81e50b46148410685950dee03145ac863716a20d9c33e804d07d6140426083ee806322bc2d188130a421bdc45287e5018a054459e8b590c6e2d442ea80b70cfe2bac0268a5a804320c429b8813114a1f9445b801d006222bc2658020806303140788b3d03ba1bdc29085a30c6e054455f847f016e2f62010c8b70dee2a4c2228030803b1bdc43c820d07a2095c457400b864a083c45b801d0da20d1c1a287c7004220c429b80b317ea21944d28671001500862ca824107dd007638880c5006a0c9410788b7013e00742ca83b1048202541f78865012e09c4426401d81b2)))) (q (q (ReplayFast.packedGroup 6 0xa413b8317070e1b9c5e7836680530074413802f0082079c09888f3012e00a41a88907104e0b741a5809501c604cc47d402985ba04c4479802f003a209c02086c3012e241c0f380c5100a179c65380951682146448d80c10116090429087a30f8a1104307860b069a1a6c10c8149005207da060c01d104e010401782dd1236079c09888f3066217040a588fb09960d340604095922e03a40788353012a05ba04bc02f00820ffc3888198808304c447988b705b62264430401d808200744304041826210dc479402f85ba233c40287f5032e00bc0b786c3089e053c1e380de806b283c1e383c5029d00be09888f30fea00d402088a3024a00ba020c13111e602cc0c481970fea00d416e88cf100a1bc41de804109ea041c4ba821f104e04644d684031226151c1034041826223cc3fa819705ba132c47d813f012d00be05980c9036e00bc1f784230216023c15084fb022a010415b40e183b205ba04bc16f104e0b7404b80e1078e06a410f4097815a0ffc04b82dd0812101418b83110776050443088a3070a03240db83dd05a6059c05c810d00ce0b1c3d340e185ba1b0c40280e108961974357413186161fd40988827040625b4430430b8262209c18587110cba049410189d910c2089c5df824703310c2e185890683bf093c1e281de861704c401888268263017c45b813100be065a05dc1e50176054216ec2dd061e066418542dd861e241c18582dd111a2184008882706e630bc3c188f2861f1d2416e8031104e218444688b700be30f4479430b8616209c44682dd10c20dec04b86e705ba1542185c2dd10c222341bd813d00ee22dc61780da86131aec38a42c58cca25e437786ed057e1c6424482c4803b00c400e42dd8016007216dcb03003908be186822f097505c60b886a905b60b740ef4023858e008a151c4cb090905be0b788430e921d044228001106105be388816f1052080c421416f82de0e141c0880910621244000884482df05bc4188001108a12444b5880882df01dc0b7832b052e20b441d8c350e8a25ac42282a3101105be184816f0e8a2ea442243098e92210a0d6c1ad067e12b2180c38305e7150425442df8b5e1402151c68d10790886334842d0aea3114302412182420882041c083002b0cec00a415982fe05640db80c905be0a8a002c22f0612001414242ed904a017c47841b5836a13d215bc2f305da05b2141c2b705050566210815885f30d6c0ac4095812a05620d7c1af02b10bde18e815885cf0fec0ac428f851e0562150c2a102b1015602a815881bb03740ac403b80760562065c0cb02b10b7e28b815885ab154c0ac40c981920562169c41f02b10b3e54b815883070adc0c142c792b20562161c3e702b10af618f8158835b06b40ac42ab94c20562154ca8902b10a9e4f18158811302240ac429585860562131c2ab02b1023e047815884a30aa40ac42478646056211fc2d502b108f616981588127024c0ac4205847e05620fec23d02b107661d98158836f0eb40ac41b3856e0ee20d8c05b0615063e1ef846e831b0a9c0ac417185ca0b9c0ef4139836e04e20b6c2cf02b100be017815882830ef44d3402f816600ba087c7410e92209c000881282030c345f340f585ae158c0b8818c81e7189c34084b50966098c079830f0e6a1cbc12886b90d761bcc1a4860b04b60a345dc40f38c4e1a0425a84b30b46169c17c85ed16122eac0d940ed88a626ac27c86c90761038e292816c808f19244ba856106621bac1e88975122626c42b78174802b28fc00a4027877e0af2002c00506122d04627840317ca0b7c11780e2800b0c24627822f0002100c20481d9008e088c3c7800506762f9451f802703fa03b400ac0150dde0dc418040ed84461e3c00684610606263a013c0c50de20ccc5ad80f4800b011c0028003004e263c51f80f481c70ae415d8027091611ca060c6dd0281013642f8537009a222c1bb81bb0951013647c8077130e0f5c1ec885f0a42168c08e87290b6a329c076804d0a0d02be27e824500ee1d144838631018223c4057854100e600fc22e83c1031d02be057888b104a0ce45c98058818302bc27e80c105ee2092060c5370c6228cc039843508ba063c10282c7020206c2057c631015e210c03b896f183623c2057c24700b202bc3a28077120e1bdc64c40af86d602bc208845901ae11e2057c26506d6004441284fd015e01dc205841706520c84290836f130225bc08788f10aba03ca057c01106d6099422c836916660a541b6840d015e038c060819c86730ce4346888a86730fac19f8c0a85ef18c429b82970bde2adc47c888b00ee0956290811d0b460952031c06310150b36249845f071e115a146c5a515dd0a2e38580a70e7d033e1d48158807f11744a7845b019e00fa13dc3b502b1098e2d08bf2822b04541db40e78dee039a0b6c4cb095e0d4c0b641c78ab2071c0bb4221878e0d5a0f4c1e904f508662ff8b890bce1a220e6c6ed0dde08820e1c52f1431043e20c801103860fe408780371699035e132836b01ad05b6265852502d906d61fe84fa803f0dac00f416d879a0f4c146892482d713d456084fb099e08641cf415982d605641c081b482b30a2c42381cd10e605b40ac8c2f10da30cc131428b839a21cc145886d16fe0a5e29b84a8851b072c0bd416b82d62192145c1cd10e605643c1816c84a7) (q (ReplayFast.packedGroup 6 0x874014404b84f62152024c067190900b63a280288057019c45640158d86018c1888909057e10241e380b5002a0c92004c331018a0ef43788975135a244c1ab85470cc605d2001c067050e2004001888a800f0004002c7410039000e48483bd000200743a0831100ce012420483c5078e146400a8be50482088c3b4804b02de0164000805f006200140018239078a0f1c28c831117ca102412082230ed2012c3c7898f000e03f403e802d09ca138c2e684c5005606fa003c2230f1e263c03a830308c60a92001c3c5078e086c3be833106222f941dd801d0e16031402f8003001208ac03a829904220a7c10983a7066a048c53a84fd0a3a1b140e380070e7e071433e8c6e80eb0aec15c86670605012e2b4831b0b9600ae32b86ab0c7600aa024c001003a1d0414388ca801b012402583350fb9001e00680070a921bf411b82690ad207a2036c1b702dd019e031881d00ce080c4b6885680cf000451140638002007409e849100c6080c56a87f480cb08cc2f5829d067a08a410a827d057501560d2816e807b033c1cf40378b0e05ba01ac2ed116900ce1c5838d053601b2018c825062220542018409035619940008be10e32058c0a2849b04d20ad42b587870f8607b404c80bd194e1a22002c347068a001416c8425006228cc3d04031840600141a2834700621f3200bcc1310bd001600b8075020a0d1c19f802900621d14019803500aa022c0148055007a1b3c01b806900521ce401e815d0dca1b8c0af8113039604ec287835504a6189c002888a80ab019c1c2815c806f217c1438856806b1b2c0828075005200d439f867d0062005c3a2803d067e0cbc2a080370dce0e1404580c513b60c440e480551092213c041885e80ab18a415840378dc61ada01ac0a707220e4c0424017806600c400b40338da20b2a00bc1b7011e04145508075033a0e64046833f068a005c043803500660d1c22981a50aaa0e4c01b806103220b5402a82ff10f2213463183670a820192030c03d005100de000801d007a021c0478105034a06742aa819108da123c01b8363091e1504166404383be080c2018801078e086c2e48a40806f000400e86cb0e7e046c298850b0e11005e01a8033068a0d1c22981b7011e041403a81a5033a15541cc8aa1014200dc00b80b905aa123c177802905160554298850b02bd00de0db8105011e2a8403a81a5033a0d141a3803508a600a423680a10732155436586cf0d1e00dc030864f02aa1c840a18190806b06dc047810500ea06940ce855507321b4411f8497002e0a9c0218091006a018605080c3006d010e082808f036e2a840438061008601d40ce8399011a0cfc1a2826f047e06942aa8497002e19040b682ff035e1b3c04b8879109a318c1b0844906b9025e082808f036e01d40ce8399047e06942aa8497002e0a9c36880910002025601e801c81230b2c0c8408d85ee08140b6407588d201d404a81fb006202b43688bd5116a0a1c16588ac80eb00c40fd80750117014445a407583f211a40e78097014e07240c6807502b2025c0458105002e0244056846903de07e41a280a7067e073c0e4818d00ea06dc36586cf015e046c16089f51092217c32e808d042d02be17783cb02da089c204831718fa217a04bc001003902560db808f0075022e04a86cf011611dc0fc80ad03de00a4145821702ed025604a801d0e8211a415781f9012a00740538075020a02b40f7847701160a2c0bb82c10d961b3c3278651068a0cfc04b8291036e023c046803b840a00ea046c08d05fa0bfc0578c6310bd02be38c856b0406215a04bc33f111625b41018848812b1ca4014408b88d21a3c014407583360bea01bc68f051500a601484d9003a00040f9803680e7147439b40378052007401a8ba3003a000445a8383006e329c1794037803a00dc2a086310002253445a4037803a000445a838312ae007401b805906ce217c00088b50d020a3c203888a806f007401480350dc2217c00088b50706031426c86f706ce1a04203888b193204f447c84a300e60d0c38d807500d203940fd8413082e070c4ae82f114de00dc0b64073874604da028c203109900d600e8c25003a000403b88b4805f014405f4029806a00a400e802f0002031414b838300e501063148100805f0074340801d000200a401783d5018a0104039c187116901060178277018a00d4014801d07061d24445812f00ee23e40dd828f00b21bdc31b4035805200740008c84805f00a4017803111e100be014801d000200bc01888b4805f1d24014885f01560e0c01480af04e900a6612801c803f041c0b7401d8016241c00f88f3006a0074017802900160b741c28bbf04da0bac124804107fe066408881eb02590106014801d005e2efc00f88f30016241c45b8197050e091a00ec623003900be00f88f30016241c0178035904e036c3c18196805f0074005890705ba0cc4113801f11e6088432e80290c420314467854100e622ac5f087150e32051421f83cd0d721aec2b5825b11f618140cb87b909b6048416f401f89b200a40058907003a0b744678805185e14dc1c28381104e22dc0cc803502de02cc31189f3005e007c11381fd05060b12017c42307dd007e014801d0c420b741df8261003e11f447d813f11461c1c0688696805300743148860803b04c4479853705ba0d2c00e804107fe) (ReplayFast.packedGroup 6 0x60c00d401581660e72007c3830702202a004cb0702d22d14126820104f22d22003c629061a198413b8239018a209403282bf0576096400b81e3046206c414d80b101020f3c3b540058a36006460d8ad8800702440108005012a000c1888be4800700840038021000a000c0318009001e25b461e880e801f001400a81b300060254004802100c600ac0188385001e00a419f809708f2029412286310a8200fa00ac003012a0014004802b0042018c018801500b2329c4ee847b111500561c2808b001e00a419f8097003a11e2007c66115c6222a004c2390042018c330834b001a003c00a8008800b002c002401d813e0072002c02100c6000c002800992da2092002c0210006025400f8623000a30ac0158209187a203c40a80090a6e19741c482e7021202dc0da40098012016200fc0950412025432e89d9045a08ec03980051226016408480cd0a6e1f3c40a865d05661c6462d8be106b2157406a84fb08721f2a002c96d0007001400180630041000e011809510be19740a3802310be1974001880b0042007c11c802506fa32cc14b40258fae213c00a8848803f000c011880b10be1974489884b00da14ec00f865d019a0094368834709ee10e43d04025803e00d403f8089016e0152011c0210006080c04a8023104a19ec18b862906fa14ec11a801f14560a12011c88b046a2094400853b1786313c57a8629062e19ec6728b490d8609041dd80a70812007c05e87c50116073c3448041008601b405680bf004a008a001c003012a217c039cc2b005500d606d807e8007000c0e789f50041000e015800301960252001c003004200ac04a80c5046a080c01a880111960df43148317015601641408af50a322d7c1d782490776088c1b781a70226128c2cf807281570df40a9827e8007025401580cb012a00ac0108af501a6032404580c901960c5c0018be50155032e615885e815702b40368203062e222c05580af0f9a009462780428193016418a80a681570eec05380ab0192032c07940c9819203943e682030f4103661b48ca306dd02662f3843b0c0101fe036809900fe021a069c4d9040600d2066c08b0159032e03680ff074212640478337032101f629b807c8187091c1b9841880af02d402b40ad868a02b205fc0bf01260152050c0df010d02660458099018501fe04580a100fd030e03680b5074102ae44583bb014e0f2404582ce814f09ac450406782c2309c033407f831a0e7a033c0c90f99012e0258089011e027416787cd068e02bc23a4051815e1f32009c013009d00ce1e88127085e00ca027c2a300a2013a02bc0fd052a0e72010c0cb004200ac03380a7001622d402b88a509e6302426088af0cba080c42680ab088a204c43c811d043e0cd4612807f12261c6438a82e3032e158406140a7804200ac053825f00ae032c00588b50cba150c03388a504060c2442680ab088a204c43c806b115e047419a821f184a01fc489871505c6065c061c0c31219032e0058a3d116902de2ae8718814f032c2ae806700ae002c45a802100560d9c21c8203109a3094053819708fa15cc05b40cb8016307c45a40b7884602da05ec03712a101fe3318c5b1382065a00ec097003a09741cf406780fe00840cb800b116a19742f38623056602f437680cb18fa17fc11d80668197002c45a807f18b6065a061c6ed0d7603140e682430eee1e5c2208521130e0a341ed40bd8016265203fc00b00fd02de09a84f4815b01b4128805f017a0e9204fc1c70741007604580970039020e34081a280e3031408e85a30a4201c4281867d13a901c608e85a3130e020c19a406b8a6e132c2578a3680af008429b802a80a3072c056402189b2015c010805080d301a4072816680c308d4105405783e622d201cc66115d10086010810509b207ca010c0390c622adc43c8061004202dc02b80af00d607f410287c680d702d417b80bd015e01b401c86310dce01ac038805f0f8e023c01d8087013e03ac0694071817a01b4386839b1336024c0b6406b80d601c414487c7057a017c1a286c7044902de26c81f3032e0b2445a40218042127c45a4061911e01842f285e701ce065a030c88f09b207cc45a865d0612045a02bc039156e21e403088130c62030c45784c30a3e27bc21580b7048a116c02b814c816f030c45784c300c2204c01c8ab710f2147c5cf855d13de10ac0368631018a0b9c065810308b6115403580b701ee03343e380f3156203744cd40cb86621b4436483a1077628a2061c06d00722adc03084d903e6065c45a80d905ce030c36884d309a2099c06583e11335030e1e684af0186144206cc6eb15261b4436483a107762bda061c0c301b203ca082c8b512da1e0c4094103879a317c21f83cd18ee22ba080c189030903fe0ce816e81fb06840b740f3833e05ba04fc09f02dd03a60f8816e811302240b7408f811e05ba072c10502dd038e085816e81bf07fc0b740db83f205ba068c1fb02dd032607f816e8183040c0b74093812605ba05fc59302dd02f60bf816e817306540b740b582f205ba059c19302dd02be0be816e815b1ca40bd401d8e7e0072053c3c3003902861f9801c81330fd400e409787e20072048c7450039022e385801c810b1b540794083869e0d7a03ecbc502d500fe037803e80eb14b40ea401180220a3a033c41b06e9017e1a282f88053))) (q (q (ReplayFast.packedGroup 6 0x217c001801706ee2004328800f00b214dc37b801d0a42078447c401d8ca6197c00b8003010a000c3408629002e173c66786ac801f03840a9800f05520eaa00ac00d0036005400c885f046a0264008c00d0002006c008401986ee00040954015801a000400d8003002e121c32982710dea16845a8800100230084478400f82a60384012800f00aa00e40118251047900360018011001a006c445885f003e00540418058802b001412380e1004a0aac011801501d2037c2068087031a00ec028839c802b001412380e105560e0400c841901fe0eac1f180af072a0234149400d800e0044006888b00c2000c00b888b002a1bdc1e88b9311f2149c12b4015911600140708059004a007400a80e901be0b0c04e8087031a05b41ce80b900f90076002888b04ee04f400b800301c603040118027006a0d9c03a807111f10056002802501c200a405f80ff006e0eac5cb80b5015e09cc1318033058605b4229801507760e4c4c38bc911f10056170803c801b0034008400f81c203a406f82c3013a021c0c680150479003600280e1093a01640068053003a307c2ae801901d2037c1618087013a06341ce80b3015e03b40b6400d802e000c32e8629064e08d4198844d183e15842b780030dd600340074019800a14dc01540118002005c00187f3110623c400c86eb0cba08d43148331089a0c9c60f85610ade003e00b8003060e2d2412d4007801e001c008802d104a005c00186eb000a197438989130aba042451b8c99103d004600088f1002e2dfc00c4007800e0044010c377052d004600083011039001e003800f805a043a003c007002e00640078296800f001c01687ce800f00440018009002e011c003830100061bac0028001103a207c0848a46800f00140008009002e0044001804700b20384003851b005a20740848297082a28f40154011805a203a003c009002e000c02385a3000d00260168824800f001419880590006031407083ff0002005c375844d0602207414b81090a6e1054015855d005d000600b84d9007e001c0018001004218a4020856d01f600442918a03083610c45cc8b07008a044c5c5804300b2002c1688008808703145ac820d01de031a008c003000200843a480430082005c01f8003000200844128c1b11f2000c002801100b21bdc1bb854103c20c02008c0110359010600b84d9007e001c3148003046a031400080210e922004465804d0a4603e4501842d0082005c026852309b200fc0038629140610b407c8003000200840258749119620041bb823500b20e5c4c282490226013c5a48281143e074a027c017009a03e42918b44809b000c00080210e9200fc412830100060004010804b0e9200fc41280d106ee1504034804d00ce05941a0806f03e9013601f8825002e000c09484a30f9a0d04605404b8086002c004404196b22cf45838b4516920b5a004c0170a46136401f80070c52280c218842d083603e411a80c51002222c1988009060a0c640204043800600040108749002e136401f800700060004010888b104a0f54180404185ea2d240ad80a2807f30ac00b403981c2015c16140258126009201ac6c9099a017a019c70d00bd00ae56080ad005500c600080208057015427d80f3011e02bc16c402980aa02fc012cb970095008e06080e30f99007606080e30f91006600d800780060004010801d00060014003800100420e04012800b104a23c412380190702002c1b5888b0046099406b8459195a0362012c003000200841c08007001623c40128c1b04e900964128021000a03841c08025111600a402c81531976261406181bd014100a6001868100061bdc1c0863704e90096001838100331a3413a40078036000c000802112da0072002c003184a00940dd8025000a001c001800100420a5c3a483771002232c00c888a804b000c0008021004a00160018c25000a06ec330830d0c520d9c354867d04660f92002c0030002008403b80030002008465380070cc2012400281f310bd00161c0800b000a12a200cc66104660c3415f807b057601e4117862900060cc414089e5187e093c1258a410bd2006415287910f261e3c3b1875501360ad4174805d023e05cc0e881390371001e003801b984a000a003c007002f000c00080770041001e00d800300020084016802904ee06ec14b83770e92103c4128007009a005c02c40298036000c0008021004b329c00fc297070200763a4885e8037012400e801b0a4603e400f80250376280c20d8028804b006c001801d003e148c0008021194e009200fc0f90a4608e40018661069600e420d800d003d00a611c8661168a07041148041034e0b943c440098a46280c21880c506620a04127824b0012075c107401f968a180405d8171034e1ae4183401d8092000c000801b0c46007c3148021003a0096011802900162a6401240298016217a012c0c50702002c44588f904ca035c4b9836e804707cc445840110bd007600d80f900060004311801f0c4204f4330834b13f600340b48157003a1674011800b11f1008e1e6852d07d9007e2918c84803b148c062801d003e1a7425a872f0e6a1bcc1eb83d90145007e2918b450d561754342867f03ca0dfa00ec3130d4a1a7c2ea81d703b5006e0018001003607cc412401b800600040108ca7060100660198002802f132c1e68525009e) (ReplayFast.packedGroup 3 0x3c40ee8235018a0164199815100b602a459e8571169203d2009c0030062001c00b837700161924617885e8023000c0108030801b0004006800f800e000c00b864900910036006800b0036222a006c00d00c2000c01887490006005c0188007001e1924004400f800600c400d800f10be23e41c082ac801f000c12a8016801b000c0188007002e0034324874911150036001803100361d240018031005a005c412853706ce01c447c801300d5001e00180310006001c20e8749001a288400080211179003643d8331018a0cb400140078e92003400d801910be08d40088099002200140068001003623c400380150032)) (q (ReplayFast.packedGroup 2 0x14dc0024007800600c463e8008800b0034001803106ee00b4008801304ee001400b801b1002001c47c8521002a033c0a98180800f006c001803106ee09dc00380590dee0782003c00300620ddc0038005019e054c19f8397031e062c54884510e1e04041ce40118022003200ac00d002618a40018017000e) (ReplayFast.packedGroup 0 0x180310e92000400d88ca80030004007800b002200340098235000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h50 h56 h58 h64 h90 h100 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1614,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R Z269 u5 5),Z4040,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),(R u56 Z2811 56)⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,Z1184,(R Z2191 u171 171),(R u121 Z3136 121)⟩,⟨Z637,(R u124 Z1438 124),Z2354,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z853 65),(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨(R u71 Z321 71),Z4063,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1962 7) 37),(R u56 Z2869 56)⟩,⟨Z512,Z1213,Z2230,(R u128 Z3198 128)⟩,⟨Z702,Z1496,Z2385,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z912 u90 90) u114 114),(R Z1787 u36 36),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z4087,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,Z2064,(R u57 Z2927 57)⟩,⟨Z548,(R u121 Z1276 121),(R u124 (R u100 Z2269 100) 124),(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z740 71),Z1556,Z2434,Z3823⟩⟩,⟨⟨⟨Z178,Z3998,Z178,Z178⟩,Z947,(R u37 Z1874 37),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R u65 Z422 65),Z4123,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1145 7),(R (R Z2141 u58 58) u170 170),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z595,Z1373,Z2332,Z3352⟩,⟨Z774,Z1581,(R u128 Z2481 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2594⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,Z1004,(R u37 Z1914 37),Z2832⟩,⟨Z481,Z1193,Z2198,(R u121 Z3143 121)⟩,⟨Z652,Z1447,Z2365,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z868 50),(R u101 (R u65 Z1704 65) 101),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z522,Z1225,Z2253,Z3211⟩,⟨(R u7 Z710 7),Z1528,Z2394,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,(R u100 Z1847 100),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z366 71),Z4093,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1282 u90 90),(R u37 Z2290 37),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R u71 Z748 71),Z1560,Z2444,Z3866⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4006,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,(R u101 Z1890 101),(R u50 Z2770 50)⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R u71 Z1158 71),Z2148,Z3105⟩,⟨Z599,(R Z1389 u123 123),Z2340,Z3373⟩,⟨Z778,Z1585,(R u57 (R u50 Z2493 50) 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),(R u128 Z1647 128),(R Z2619 u179 179)⟩,⟨⟨Z291,Z4051,Z291,Z291⟩,Z1019,(R u101 Z1934 101),Z2850⟩,⟨(R Z491 u90 90),(R u56 Z1197 56),(R Z2217 u123 123),Z3158⟩,⟨Z679,Z1474,Z2372,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3965,(R u65 Z63 65),(R u65 Z63 65)⟩,Z876,(R u50 Z1732 50),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,Z1067,Z2011,(R u57 Z2919 57)⟩,⟨Z531,(R u57 (R u26 Z1239 26) 57),(R u124 Z2259 124),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1536,Z2408,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u100 Z1854 100),Z2753⟩,⟨⟨(R u71 Z370 71),Z4102,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1360,(R u101 Z2307 101),Z3318⟩,⟨Z759,Z1566,(R (R Z2458 u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4010,(R u100 Z186 100),(R u100 Z186 100)⟩,Z966,(R u101 Z1896 101),Z2788⟩,⟨⟨(R u26 Z452 26),Z4138,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1167 71),Z2161,(R u57 Z3112 57)⟩,⟨Z609,(R Z1393 u123 123),Z2344,Z3384⟩,⟨Z787,Z1592,(R u121 Z2525 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),Z1653,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z305 7),Z4056,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R u101 Z1940 101),(R Z2857 u120 120)⟩,⟨Z499,(R u56 Z1201 56),(R Z2222 u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z685,Z1490,Z2376,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z1753 100),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1097 u30 30) u150 150),(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨Z541,(R u57 Z1248 57),(R u100 Z2264 100),(R u128 Z3245 128)⟩,⟨(R Z728 u143 143),(R Z1548 u90 90),Z2427,Z3752⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z940,(R u100 Z1867 100),(R u50 Z2760 50)⟩,⟨⟨(R Z410 u137 137),Z4117,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1129,Z2117,(R u57 Z3012 57)⟩,⟨Z581,(R (R Z1365 u28 28) u155 155),(R u101 Z2317 101),Z3324⟩,⟨Z768,Z1572,(R u128 Z2464 128),Z3900⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u26 Z456 26),Z4145,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1174 71),(R Z2168 u122 122),(R u57 Z3123 57)⟩,⟨Z628,Z1428,Z2348,Z3390⟩,⟨Z795,Z1598,(R u50 Z2553 50),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),(R u56 Z2813 56)⟩,⟨⟨Z473,Z4160,Z473,Z473⟩,Z1187,(R Z2193 u171 171),(R u121 Z3137 121)⟩,⟨Z644,(R u124 Z1439 124),Z2359,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z856 65),(R u101 (R u65 Z1692 65) 101),(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨(R u71 Z322 71),Z4064,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u56 Z2875 56)⟩,⟨Z515,Z1219,Z2236,(R u128 Z3199 128)⟩,⟨Z703,Z1497,Z2388,Z3651⟩⟩,⟨⟨⟨Z87,Z3978,Z87,Z87⟩,(R (R Z914 u90 90) u114 114),(R Z1788 u36 36),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z362 71),Z4088,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨Z551,(R u121 Z1277 121),Z2276,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z742 71),Z1557,Z2435,Z3824⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,Z948,(R u37 Z1876 37),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z424 65),Z4128,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R (R Z2142 u58 58) u170 170),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z596,Z1375,Z2333,Z3353⟩,⟨Z775,Z1582,Z2483,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,Z809,(R u128 Z1641 128),(R Z2615 u179 179)⟩,⟨⟨Z288,Z4048,Z288,Z288⟩,Z1012,(R u37 Z1915 37),Z2843⟩,⟨Z484,Z1194,Z2203,(R u121 Z3144 121)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1469 u30 30) u157 157),Z2367,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3961,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z869 26),Z1712,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z523,(R Z1232 u120 120),(R u124 Z2255 124),Z3226⟩,⟨(R u7 Z713 7),Z1529,Z2401,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,(R u100 Z1848 100),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z4099,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1115,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨(R (R Z569 u28 28) u140 140),Z1341,(R u37 Z2291 37),(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u71 Z749 71),Z1562,Z2450,Z3868⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4007,(R u100 Z183 100),(R u100 Z183 100)⟩,Z958,(R u101 Z1891 101),(R u50 Z2771 50)⟩,⟨⟨(R u26 Z443 26),Z4132,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1161 71),Z2150,(R u57 Z3106 57)⟩,⟨Z602,(R Z1390 u123 123),Z2341,Z3375⟩,⟨Z779,Z1586,(R u57 (R u50 Z2497 50) 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z830 1),(R u128 Z1648 128),Z2626⟩,⟨⟨Z293,Z4052,Z293,Z293⟩,Z1020,(R u101 Z1936 101),(R Z2853 u120 120)⟩,⟨Z493,(R u56 Z1198 56),(R Z2219 u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z680,Z1485,Z2373,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3966,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z877 50),(R Z1734 u36 36),Z2700⟩,⟨⟨(R u7 Z335 7),Z4074,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),(R u56 Z2025 56),(R u57 Z2920 57)⟩,⟨Z535,(R u57 (R u26 Z1242 26) 57),(R u100 Z2260 100),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1540,Z2409,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u100 Z1860 100),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z386,Z4114,Z386,Z386⟩,Z1126,(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z575,(R (R Z1362 u28 28) u155 155),(R u101 Z2310 101),Z3319⟩,⟨Z761,Z1568,(R (R Z2459 u64 64) u176 176),Z3897⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4015,(R u100 Z187 100),(R u100 Z187 100)⟩,Z967,(R u101 Z1898 101),Z2799⟩,⟨⟨Z453,Z4139,Z453,Z453⟩,(R u71 Z1169 71),(R Z2164 u122 122),(R u57 Z3116 57)⟩,⟨Z612,Z1425,Z2345,Z3385⟩,⟨Z788,Z1594,(R u121 Z2529 121),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4057,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u101 Z1941 101),(R u56 Z2863 56)⟩,⟨Z500,(R u56 Z1202 56),Z2223,(R u128 Z3186 128)⟩,⟨Z694,Z1493,Z2379,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 (R u26 Z884 26) 50),Z1756,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1098 u30 30) u150 150),(R u100 Z2050 100),(R u57 Z2924 57)⟩,⟨Z545,(R u57 Z1250 57),(R u124 Z2265 124),(R u128 Z3246 128)⟩,⟨(R u71 Z733 71),Z1553,Z2430,Z3754⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z943,(R u100 Z1868 100),Z2762⟩,⟨⟨(R u65 Z415 65),Z4118,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z2128,(R u57 Z3013 57)⟩,⟨Z586,(R (R Z1366 u28 28) u155 155),Z2325,Z3327⟩,⟨Z770,Z1577,(R u128 Z2469 128),Z3901⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,Z976,Z1905,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u26 Z459 26),Z4146,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1175 71),(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨Z629,(R u124 Z1429 124),Z2349,Z3424⟩,⟨Z796,Z1603,(R u50 Z2557 50),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3937,(R u1 Z7 1),(R u1 Z7 1)⟩,Z801,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1912 37),(R u56 Z2815 56)⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,(R u56 Z1189 56),(R Z2194 u171 171),(R u121 Z3138 121)⟩,⟨(R Z647 u69 69),(R u124 Z1440 124),Z2361,Z3469⟩⟩,⟨⟨⟨Z35,Z3958,Z35,Z35⟩,Z859,(R u101 (R u65 Z1698 65) 101),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z327 71),Z4065,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),(R u56 Z2878 56)⟩,⟨Z519,Z1220,(R u100 Z2251 100),(R u128 Z3200 128)⟩,⟨Z704,Z1498,Z2389,Z3661⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1799 100),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z364 71),Z4089,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1107,(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z553,(R u121 Z1279 121),(R u37 Z2278 37),(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u71 Z745 71),Z1558,Z2439,Z3825⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4002,(R u100 Z180 100),(R u100 Z180 100)⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z428 65),Z4129,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z597,Z1381,Z2335,Z3359⟩,⟨Z776,Z1583,Z2488,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3941,(R u1 Z17 1),(R u1 Z17 1)⟩,Z811,(R u128 Z1642 128),(R Z2616 u179 179)⟩,⟨⟨Z289,Z4049,Z289,Z289⟩,Z1017,(R u101 Z1932 101),Z2845⟩,⟨(R Z487 u90 90),(R u56 Z1195 56),Z2205,(R u121 Z3149 121)⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1470 u30 30) u157 157),Z2368,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3963,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 (R u26 Z873 26) 50),(R u50 Z1729 50),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z332 71),Z4070,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z525,(R Z1233 u120 120),(R u124 (R u100 Z2257 100) 124),Z3231⟩,⟨(R u7 Z714 7),Z1534,Z2404,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,(R u100 Z1850 100),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z368 71),Z4100,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨(R (R Z570 u28 28) u140 140),Z1358,(R Z2299 u173 173),(R u128 (R Z3314 u120 120) 128)⟩,⟨(R u71 Z751 71),Z1563,Z2453,Z3870⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,Z961,(R u101 Z1892 101),(R u50 Z2772 50)⟩,⟨⟨Z444,Z4133,Z444,Z444⟩,(R u71 Z1163 71),Z2152,(R u57 Z3110 57)⟩,⟨Z605,(R Z1391 u123 123),Z2342,Z3380⟩,⟨Z780,Z1590,(R u57 Z2499 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z833 u145 145),(R u128 Z1651 128),Z2632⟩,⟨⟨(R Z295 u69 69),Z4054,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨Z496,Z1199,(R Z2220 u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z682,Z1487,Z2374,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 (R u26 Z879 26) 50),(R u100 Z1749 100),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z336 7),Z4077,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),(R u56 Z2031 56),(R u57 Z2921 57)⟩,⟨Z538,(R u57 (R u26 Z1244 26) 57),(R u124 Z2261 124),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1541,Z2415,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u100 Z1865 100),(R u56 Z2755 56)⟩,⟨⟨Z387,Z4115,Z387,Z387⟩,Z1127,(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨Z577,(R (R Z1363 u28 28) u155 155),(R u101 Z2311 101),Z3321⟩,⟨Z764,Z1569,(R (R Z2460 u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨Z188,Z4016,Z188,Z188⟩,Z968,(R u101 Z1899 101),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u26 Z454 26),Z4140,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1171 71),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨(R Z621 u5 5),Z1426,Z2346,Z3386⟩,⟨Z790,Z1595,(R u121 Z2532 121),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,Z1957,(R u56 Z2865 56)⟩,⟨Z503,Z1209,Z2224,(R u128 Z3187 128)⟩,⟨Z699,Z1494,Z2382,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R Z1763 u114 114),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1100 u30 30) u150 150),(R u100 Z2055 100),(R u57 Z2925 57)⟩,⟨Z546,(R u57 Z1253 57),(R u124 (R u100 Z2266 100) 124),(R u128 Z3247 128)⟩,⟨(R u71 Z736 71),Z1554,Z2432,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3994,(R Z163 u36 36),(R Z163 u36 36)⟩,Z944,(R u100 Z1869 100),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u65 Z418 65),Z4119,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),(R (R Z2138 u58 58) u170 170),(R u57 Z3014 57)⟩,⟨Z593,Z1369,Z2329,Z3328⟩,⟨Z771,Z1579,(R u128 Z2471 128),Z3905⟩⟩,⟨⟨⟨Z266,Z4037,Z266,Z266⟩,Z977,(R u37 Z1906 37),Z2806⟩,⟨⟨(R u26 Z460 26),Z4148,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1177,Z2170,Z3129⟩,⟨Z631,(R u124 Z1430 124),Z2351,Z3425⟩,⟨Z797,Z1604,(R u50 Z2560 50),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3938,(R u1 Z10 1),(R u1 Z10 1)⟩,Z802,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,Z1001,(R u37 Z1913 37),Z2817⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,(R u56 Z1191 56),(R Z2195 u171 171),(R u121 Z3142 121)⟩,⟨(R Z651 u69 69),(R Z1441 u90 90),Z2362,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,(R u101 (R u65 Z1703 65) 101),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z328 71),Z4066,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z520,Z1222,(R u124 Z2252 124),(R Z3209 u122 122)⟩,⟨Z705,Z1499,Z2392,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z916 u90 90) u114 114),Z1817,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z564,(R u121 Z1280 121),(R u37 Z2285 37),(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u71 Z746 71),Z1559,Z2442,Z3854⟩⟩,⟨⟨⟨Z181,Z4003,Z181,Z181⟩,Z954,(R u101 Z1889 101),(R u56 Z2769 56)⟩,⟨⟨Z436,Z4130,Z436,Z436⟩,(R u7 Z1149 7),Z2145,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z598,Z1388,Z2339,Z3372⟩,⟨Z777,Z1584,(R u57 (R u50 Z2490 50) 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z817 1),(R u128 Z1645 128),(R Z2618 u179 179)⟩,⟨⟨Z290,Z4050,Z290,Z290⟩,Z1018,(R u101 Z1933 101),Z2847⟩,⟨(R Z490 u90 90),Z1196,Z2214,(R u121 Z3150 121)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1472 u30 30) u157 157),Z2370,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z875 26),(R u50 Z1731 50),(R u100 Z2683 100)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4071,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z529,Z1235,(R u100 Z2258 100),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1535,Z2406,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u100 Z1853 100),Z2748⟩,⟨⟨(R u71 Z369 71),Z4101,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨(R (R Z571 u28 28) u140 140),Z1359,(R u101 Z2304 101),Z3317⟩,⟨Z758,Z1565,(R (R Z2456 u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4009,(R u100 Z185 100),(R u100 Z185 100)⟩,Z964,(R u101 Z1895 101),Z2773⟩,⟨⟨(R u26 Z450 26),Z4135,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1165 71),Z2156,(R u57 Z3111 57)⟩,⟨Z606,(R Z1392 u123 123),Z2343,Z3382⟩,⟨Z785,Z1591,(R u57 Z2503 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),(R u128 Z1652 128),(R Z2641 u123 123)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R u101 Z1939 101),(R Z2856 u120 120)⟩,⟨Z497,(R u56 Z1200 56),(R Z2221 u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z683,Z1489,Z2375,Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 Z880 50),(R u100 Z1751 100),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z339 7),Z4078,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,(R Z2033 u36 36),(R u57 Z2922 57)⟩,⟨Z540,(R u57 (R u26 Z1245 26) 57),(R u124 (R u100 Z2263 100) 124),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z725 7),Z1546,Z2420,Z3746⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z935,(R u100 Z1866 100),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1128,Z2112,(R u57 Z3011 57)⟩,⟨Z580,(R (R Z1364 u28 28) u155 155),(R u101 Z2313 101),Z3322⟩,⟨Z765,Z1571,(R (R Z2461 u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,Z970,(R u101 Z1901 101),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u71 Z1172 71),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨(R Z625 u5 5),(R u124 Z1427 124),Z2347,Z3388⟩,⟨Z791,Z1597,(R Z2537 u114 114),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1030,Z1958,(R u56 Z2866 56)⟩,⟨Z505,Z1210,Z2227,(R u128 Z3188 128)⟩,⟨Z701,Z1495,Z2383,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,Z1765,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1102 u30 30) u150 150),(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨Z547,(R u121 Z1274 121),(R u124 Z2268 124),(R Z3263 u123 123)⟩,⟨(R u71 Z739 71),Z1555,Z2433,Z3757⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3997,(R Z164 u36 36),(R Z164 u36 36)⟩,Z945,(R u100 Z1870 100),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u65 Z421 65),Z4122,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1143 7),(R (R Z2140 u58 58) u170 170),(R u57 Z3015 57)⟩,⟨Z594,Z1372,Z2330,Z3351⟩,⟨Z772,Z1580,(R u128 Z2475 128),Z3906⟩⟩,⟨⟨⟨Z267,Z4039,Z267,Z267⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),(R u56 Z2808 56)⟩,⟨⟨Z467,Z4151,Z467,Z467⟩,Z1182,Z2185,(R u121 Z3132 121)⟩,⟨Z635,Z1437,Z2353,Z3427⟩,⟨Z798,Z1606,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
