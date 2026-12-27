import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 128104984289447) (lf 5973385289) (lf 16912842796)) (node (lf 10805715085) (lf 12148170899) (lf 59380406698052) (lf 17047388244)) (node (lf 7896026205551422750854) (lf 9298010295745849426076) (lf 7986798679) (lf 7896026205551422750854)) (node (lf 12013854883) (lf 396360752573235208) (lf 12483354682) (lf 12013854883))) (node (node (lf 11074084997) (lf 102266259726498) (lf 1827037) (lf 12214460470)) (node (lf 1220629) (lf 99517749035156) (lf 531485236082032678) (lf 1220629)) (node (lf 32437539397651) (lf 140200551866543) (lf 3195139) (lf 32437539397651)) (node (lf 29140078338053) (lf 909391) (lf 94568200896536) (lf 29140078338053))) (node (node (lf 22541666164741) (lf 11879702695) (lf 123709890928797) (lf 16912957498)) (node (lf 99516071190675) (lf 855784546461073558) (lf 7315693613) (lf 99516071190675)) (node (lf 10805829787) (lf 680003) (lf 3178785) (lf 10805829787)) (node (lf 99517413499013) (lf 14430134419) (lf 94568469331996) (lf 99517413499013))) (node (node (lf 24740957921293) (lf 106114751766697) (lf 123709890961617) (lf 2080835)) (node (lf 7822230220957683957892) (lf 103916399665325) (lf 60480387940400) (lf 7822230220957683957892)) (node (lf 123705863954585) (lf 116561655931012) (lf 3211601) (lf 123705863954585)) (node (lf 100617059377319) (lf 4353854988144777773126) (lf 102265856147496) (lf 100617059377319)))) (node (node (node (lf 1204359) (lf 1044931881915957412) (lf 119311441764553) (lf 12886376500)) (node (lf 11879587985) (lf 12550824099) (lf 130307497681093) (lf 16913186902)) (node (lf 396330512580509704) (lf 1432179320012783646) (lf 139104127525053) (lf 396330512580509704)) (node (lf 24741763391523) (lf 128107132035269) (lf 647175) (lf 24741763391523))) (node (node (lf 11074183301) (lf 130304007577741) (lf 1826971) (lf 125356540198966)) (node (lf 29139004465171) (lf 279253416822489110) (lf 1044962122311188646) (lf 29139004465171)) (node (lf 837756402579759250) (lf 7084410014100092207262) (lf 3293443) (lf 837756402579759250)) (node (lf 88253503491431971867082756) (lf 12396576851988690042896) (lf 12886147096) (lf 88253503491431971867082756))) (node (node (lf 40134926082057) (lf 12819226795) (lf 15101321431) (lf 1572943)) (node (lf 86321931657349) (lf 549473243359428634) (lf 16913375404) (lf 86321931657349)) (node (lf 10671579287) (lf 55531042054213) (lf 3326247) (lf 10671579287)) (node (lf 8412526040113757855906) (lf 414379549934632980) (lf 12886179868) (lf 8412526040113757855906))) (node (node (lf 94567664820356) (lf 797232803100295312) (lf 1013431976446263456) (lf 15034024008)) (node (lf 30238650343447) (lf 139100906021021) (lf 1007699) (lf 30238650343447)) (node (lf 106113677893777) (lf 56630687899719) (lf 3342703) (lf 106113677893777)) (node (lf 127005875364007) (lf 999917878962176198) (lf 117659019165736) (lf 127005875364007)))) (node (node (node (lf 1089541) (lf 1044931881915941000) (lf 119311441666201) (lf 116560312827956)) (node (lf 1543675923) (lf 3557179412) (lf 1062977070778040516) (lf 2064608)) (node (lf 88520954929289) (lf 140200686117051) (lf 139104060407996) (lf 88520954929289)) (node (lf 55528357404707) (lf 647245) (lf 1835143) (lf 55528357404707))) (node (node (lf 188423) (lf 1433647) (lf 51132995575837) (lf 12886425658)) (node (lf 29139004497941) (lf 531458844581478422) (lf 128108608430249) (lf 29139004497941)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 3211529) (lf 6936696433977169445004)) (node (lf 125905424130211) (lf 1728595) (lf 116558433779736) (lf 125905424130211))) (node (node (lf 92918464454789) (lf 16040583343) (lf 123710025162911) (lf 15302393956)) (node (lf 117108257235077) (lf 855787295844221098) (lf 7449927727) (lf 117108257235077)) (node (lf 14966841503) (lf 55531042021381) (lf 3227973) (lf 14966841503)) (node (lf 30239724216359) (lf 121510599237829) (lf 116558702215196) (lf 30239724216359))) (node (node (lf 1187975) (lf 3557187619) (lf 6778806307) (lf 14227767375)) (node (lf 84023517438318590189256710) (lf 106115557073053) (lf 679987) (lf 84023517438318590189256710)) (node (lf 123705863905425) (lf 127008023060679) (lf 10200743943) (lf 123705863905425)) (node (lf 1384489) (lf 999917328870719638) (lf 98967589650476) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 102816082665643) (lf 123709622395033) (lf 17047126068)) (node (lf 14161191059) (lf 103915996995733) (lf 1892455) (lf 17047535718)) (node (lf 972861642219094152) (lf 140200686117039) (lf 17114579134) (lf 972861642219094152)) (node (lf 55528357437477) (lf 5167947789) (lf 2080775) (lf 55528357437477))) (node (node (lf 1237127) (lf 4228243499) (lf 16980353237) (lf 117660227125306)) (node (lf 46732801155093) (lf 104465887019174) (lf 1941613) (lf 46732801155093)) (node (lf 4228112411) (lf 106115624206496) (lf 3260687) (lf 4228112411)) (node (lf 95119098552453) (lf 14430150867) (lf 126454038577176) (lf 95119098552453))) (node (node (lf 110512261177481) (lf 3288703017) (lf 140202699579551) (lf 647235)) (node (lf 117110136283269) (lf 106115557187765) (lf 16040902830) (lf 117110136283269)) (node (lf 1297054836638056464) (lf 125908377215173) (lf 3342663) (lf 1297054836638056464)) (node (lf 88858040197222780681601030) (lf 972894631594852500) (lf 16912711708) (lf 88858040197222780681601030))) (node (node (lf 1433759) (lf 3691405331) (lf 15369789603) (lf 2080847)) (node (lf 118209782161559) (lf 139100905971885) (lf 15168323762) (lf 118209782161559)) (node (lf 11208532131) (lf 1646665) (lf 11543830572) (lf 11208532131)) (node (lf 26391030824968) (lf 48934106603545) (lf 116559775957036) (lf 26391030824968))))) (node (node (node (node (lf 1106053) (lf 97318121808009) (lf 5973385241) (lf 17047060524)) (node (lf 10805715081) (lf 12550856883) (lf 59380406698020) (lf 15034138710)) (node (lf 1253401) (lf 1564735) (lf 7986798647) (lf 1253401)) (node (lf 12013887651) (lf 396360752573218824) (lf 1572871) (lf 12013887651))) (node (node (lf 13221568645) (lf 1417261) (lf 1810643) (lf 116560447045686)) (node (lf 15944596496403) (lf 846776247694688404) (lf 131407277777063) (lf 15944596496403)) (node (lf 1270031589472165906) (lf 140200551866527) (lf 3227907) (lf 1270031589472165906)) (node (lf 55528894341157) (lf 1712209) (lf 98966247473176) (lf 55528894341157))) (node (node (lf 40134925950981) (lf 12819243183) (lf 139103322218653) (lf 17047175226)) (node (lf 117108257235091) (lf 1531963) (lf 59930162339885) (lf 117108257235091)) (node (lf 10805829783) (lf 811075) (lf 3178789) (lf 10805829783)) (node (lf 125906229502117) (lf 1728659) (lf 98966515908636) (lf 125906229502117))) (node (node (lf 24740957888517) (lf 97318390276241) (lf 1013431976714764496) (lf 13422420040)) (node (lf 1237015) (lf 139100906021045) (lf 974947) (lf 1237015)) (node (lf 123708011454623) (lf 125357748953220) (lf 3318163) (lf 123708011454623)) (node (lf 127005338443943) (lf 4353854988144777773078) (lf 12886278184) (lf 127005338443943)))) (node (node (node (lf 1335431) (lf 8560081976655523119240) (lf 119311441764505) (lf 12080144436)) (node (lf 14027071633) (lf 12550824083) (lf 130307766132933) (lf 17047404630)) (node (lf 396334361072549896) (lf 106115691405495) (lf 16980476124) (lf 396334361072549896)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 14228185172) (lf 29139809902627))) (node (node (lf 13221666949) (lf 130304812884133) (lf 1728667) (lf 126456051843126)) (node (lf 46731190509587) (lf 531458844581576742) (lf 1071983720075411622) (lf 46731190509587)) (node (lf 1286173) (lf 106115691421873) (lf 3326211) (lf 1286173)) (node (lf 88255274414894044026257412) (lf 123709085524113) (lf 10201096216) (lf 88255274414894044026257412))) (node (node (lf 79790579942186610048679940) (lf 16040452267) (lf 17114603743) (lf 14228652116)) (node (lf 99516339658901) (lf 549471593488007194) (lf 1957999) (lf 99516339658901)) (node (lf 12819095707) (lf 46734143692805) (lf 3277119) (lf 12819095707)) (node (lf 8412526040113757855876) (lf 396363501956268052) (lf 10469531676) (lf 8412526040113757855876))) (node (node (lf 94568470126724) (lf 1466419) (lf 1013430876934635680) (lf 125357748158536)) (node (lf 47832447000599) (lf 106115557138605) (lf 1007667) (lf 47832447000599)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 3252619) (lf 123705863938193)) (node (lf 6715398561535624495238) (lf 999917878962176150) (lf 15033761832) (lf 6715398561535624495238)))) (node (node (node (lf 2483101701) (lf 58827026571307) (lf 123709622493385) (lf 117659824472116)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 1062977070778040484) (lf 2080992)) (node (lf 720660063086346376) (lf 106115691372719) (lf 139104060407996) (lf 720660063086346376)) (node (lf 55528894275619) (lf 1486246156383649858) (lf 15301927012) (lf 55528894275619))) (node (node (lf 319495) (lf 3288719399) (lf 15101305045) (lf 109963645616186)) (node (lf 46731190542357) (lf 4353710854812276670486) (lf 128108474212521) (lf 46731190542357)) (node (lf 8117414157133615939732) (lf 106115624304816) (lf 3162383) (lf 8117414157133615939732)) (node (lf 99517413499043) (lf 5839167571) (lf 117657945423896) (lf 99517413499043))) (node (node (lf 92919001325701) (lf 1450033) (lf 140202833862815) (lf 15436611686)) (node (lf 117110136316053) (lf 855787295844221082) (lf 61030076833839) (lf 117110136316053)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 3342661) (lf 1318945)) (node (lf 56628540153895) (lf 121510330671253) (lf 117658213859356) (lf 56628540153895))) (node (node (lf 1302673) (lf 3557187603) (lf 7181492323) (lf 14362001487)) (node (lf 100615582834835) (lf 139101174472877) (lf 1859795) (lf 100615582834835)) (node (lf 123708011454617) (lf 117661167575174) (lf 10201653272) (lf 123708011454617)) (node (lf 26391030841380) (lf 1777753) (lf 100067101294636) (lf 26391030841380)))) (node (node (node (lf 4630814725) (lf 102815948431523) (lf 977398781112287384) (lf 102266795671606)) (node (lf 10403111059) (lf 103915996881045) (lf 531485236082262086) (lf 2081020)) (node (lf 972865490711134344) (lf 140200686117023) (lf 140203706269886) (lf 972865490711134344)) (node (lf 29139809902597) (lf 663631) (lf 2080903) (lf 29139809902597))) (node (node (lf 1368199) (lf 4228243495) (lf 14832803997) (lf 15033909306)) (node (lf 46731190509573) (lf 104465887019158) (lf 7315742821) (lf 46731190509573)) (node (lf 4228112407) (lf 106115489988768) (lf 3326223) (lf 4228112407)) (node (lf 99517145063557) (lf 1745107) (lf 16912678936) (lf 99517145063557))) (node (node (lf 110512261243017) (lf 3288670225) (lf 123710025212121) (lf 14362001475)) (node (lf 6641530511650192507012) (lf 106115557187757) (lf 17047609518) (lf 6641530511650192507012)) (node (lf 106113677910173) (lf 117111478853765) (lf 3195211) (lf 106113677910173)) (node (lf 88859811084653856798556166) (lf 990909030104334484) (lf 17046929436) (lf 88859811084653856798556166))) (node (node (lf 95668115996806) (lf 12282405043) (lf 15504007331) (lf 117661971955796)) (node (lf 118209782145171) (lf 139100905971869) (lf 974951) (lf 118209782145171)) (node (lf 11476967587) (lf 40136939708425) (lf 12080021511) (lf 11476967587)) (node (lf 97318121824421) (lf 5973401673) (lf 117659287601196) (lf 97318121824421))))) (node (node (node (node (lf 1204357) (lf 128104447385737) (lf 5973286937) (lf 100067638165556)) (node (lf 11879456905) (lf 12282388643) (lf 55531914428452) (lf 125358687682646)) (node (lf 13745439023113) (lf 34638576148527) (lf 7986667575) (lf 13745439023113)) (node (lf 8338730055520019054755) (lf 114912455614661) (lf 1572999) (lf 8338730055520019054755))) (node (node (lf 10000375941) (lf 486415151055323148) (lf 1810587) (lf 117659958689846)) (node (lf 29138736029715) (lf 103366241058964) (lf 1071984270166999238) (lf 29138736029715)) (node (lf 102814874558611) (lf 140200551833775) (lf 3252619) (lf 102814874558611)) (node (lf 55528357404677) (lf 5436448841) (lf 100065759117336) (lf 55528357404677))) (node (node (lf 22541666230281) (lf 16040468655) (lf 139103053717661) (lf 1572931)) (node (lf 99516339626131) (lf 279255615845777434) (lf 139104127590573) (lf 99516339626131)) (node (lf 12819112095) (lf 1613893) (lf 3309861) (lf 12819112095)) (node (lf 125905692565637) (lf 1744981) (lf 100066027552796) (lf 125905692565637))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 1013431976714764448) (lf 116561655005256)) (node (lf 30238247673875) (lf 103916399599773) (lf 974931) (lf 30238247673875)) (node (lf 106113677893785) (lf 125358554259588) (lf 3211631) (lf 106113677893785)) (node (lf 127005875314855) (lf 4353827965996922093590) (lf 11274936360) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 1044928033423917192) (lf 123709622509769) (lf 109963242962996)) (node (lf 7674638256168252833928) (lf 1482805) (lf 130307766132901) (lf 15302656100)) (node (lf 396334361072533512) (lf 106115691405487) (lf 16980476092) (lf 396334361072533512)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 14362402902) (lf 55528088969251))) (node (node (lf 13221798021) (lf 6936768500368374268044) (lf 122060556353690) (lf 16912924726)) (node (lf 46732801122323) (lf 531458844581576726) (lf 128108608659657) (lf 46732801122323)) (node (lf 103914654638229) (lf 106115691421857) (lf 3350935) (lf 103914654638229)) (node (lf 95119098552483) (lf 15034097864) (lf 109961363914776) (lf 95119098552483))) (node (node (lf 79791760533807327459983364) (lf 12819226791) (lf 15101321375) (lf 14362869846)) (node (lf 117108525703317) (lf 105016045559987) (lf 7449960551) (lf 117108525703317)) (node (lf 12819095703) (lf 55530236715013) (lf 3350935) (lf 12819095703)) (node (lf 1368103) (lf 414377900465750036) (lf 109961632350236) (lf 1368103))) (node (node (lf 385041) (lf 3691421747) (lf 6913040483) (lf 16913072200)) (node (lf 47832446984211) (lf 106115557138589) (lf 811091) (lf 47832446984211)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 3187075) (lf 123708011454621)) (node (lf 8486285992611741450374) (lf 972895731106496662) (lf 16912810024) (lf 8486285992611741450374)))) (node (node (node (lf 4630585349) (lf 32438613270563) (lf 123709622493337) (lf 15033860148)) (node (lf 10134659219) (lf 29140413874196) (lf 1044961022799544484) (lf 16913301604)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 17114710238) (lf 7969714099905612644488)) (node (lf 29140078370853) (lf 6241755205) (lf 2064391) (lf 29140078370853))) (node (node (lf 581639) (lf 7449485359) (lf 16980386013) (lf 12482895930)) (node (lf 29138736029701) (lf 105015642841255) (lf 128108541542600) (lf 29138736029701)) (node (lf 8117414157133615939724) (lf 106115624304800) (lf 3211535) (lf 8117414157133615939724)) (node (lf 125906229436579) (lf 5704933395) (lf 15033630744) (lf 125906229436579))) (node (node (lf 110512261111941) (lf 26941189365801) (lf 17114587351) (lf 2064576)) (node (lf 99516339626117) (lf 855787295844155546) (lf 13503516619794991923246) (lf 99516339626117)) (node (lf 18144022470681) (lf 97926681079912863791333380) (lf 3211591) (lf 18144022470681)) (node (lf 56628540137507) (lf 990910679573217476) (lf 15033663516) (lf 56628540137507))) (node (node (lf 1433745) (lf 3959873587) (lf 6913024035) (lf 1835087)) (node (lf 100615985504407) (lf 139101174472861) (lf 1859763) (lf 100615985504407)) (node (lf 123708011454609) (lf 126457260597382) (lf 10469212167) (lf 123708011454609)) (node (lf 22542538801160) (lf 48934106603593) (lf 102266124582956) (lf 22542538801160)))) (node (node (node (lf 2508919334607006007301) (lf 95669055742114) (lf 1008925627905540248) (lf 12886392886)) (node (lf 12013756563) (lf 103366241173668) (lf 531485236082262054) (lf 12013756563)) (node (lf 972865490711117960) (lf 105015911309487) (lf 140203706269886) (lf 972865490711117960)) (node (lf 55528894308389) (lf 647239) (lf 85772107743256) (lf 55528894308389))) (node (node (lf 1630343) (lf 7449468967) (lf 16980353181) (lf 125356808634426)) (node (lf 46732801187861) (lf 100617260679318) (lf 59930565189677) (lf 46732801187861)) (node (lf 6375596055) (lf 565315) (lf 3277079) (lf 6375596055)) (node (lf 125906229469349) (lf 14295916691) (lf 17046896664) (lf 125906229469349))) (node (node (lf 6198790635083801870468) (lf 106114751783085) (lf 123710025212065) (lf 1835075)) (node (lf 7822122132367603810436) (lf 106115557187741) (lf 7449976913) (lf 7822122132367603810436)) (node (lf 123705863954589) (lf 125907571875973) (lf 3244363) (lf 123705863954589)) (node (lf 88859811120685952352403462) (lf 990910679573102740) (lf 98967321215016) (lf 88859811120685952352403462))) (node (node (lf 1187857) (lf 12550840499) (lf 1876069) (lf 15034122324)) (node (lf 6715326495144419672198) (lf 139100905906333) (lf 974935) (lf 6715326495144419672198)) (node (lf 12013838499) (lf 396360752573235268) (lf 12080701492) (lf 12013838499)) (node (lf 92919941079177) (lf 48934106505241) (lf 15033794604) (lf 92919941079177))))) (node (node (node (node (lf 1335429) (lf 792726454291169416) (lf 123709622509781) (lf 102266661453876)) (node (lf 14026940553) (lf 12282388627) (lf 59380406452260) (lf 126458199326806)) (node (lf 396334361072549908) (lf 34638576148511) (lf 8255266875) (lf 396334361072549908)) (node (lf 1351717) (lf 119311039013061) (lf 13422878792) (lf 1351717))) (node (node (lf 11074117765) (lf 486415151055273996) (lf 1827027) (lf 15033876534)) (node (lf 46730922074131) (lf 1499191) (lf 1071984270166999206) (lf 46730922074131)) (node (lf 12550643867) (lf 140200551833759) (lf 3260675) (lf 12550643867)) (node (lf 55528894275589) (lf 5436416017) (lf 102264782405656) (lf 55528894275589))) (node (node (lf 40134926016521) (lf 11745452199) (lf 1826911) (lf 13423345736)) (node (lf 117110136283283) (lf 549473243359494186) (lf 15906668716) (lf 117110136283283)) (node (lf 14966595743) (lf 46734412161093) (lf 3211559) (lf 14966595743)) (node (lf 125906229436549) (lf 414379549934633028) (lf 102265050841116) (lf 125906229436549))) (node (node (lf 95118293049477) (lf 106114751733905) (lf 1013431976714698912) (lf 117661166649416)) (node (lf 47830433718291) (lf 139100906021037) (lf 974899) (lf 47830433718291)) (node (lf 123705863938201) (lf 1630279) (lf 3285391) (lf 123705863938201)) (node (lf 127005875298467) (lf 4353854988144777674774) (lf 116559507521576) (lf 127005875298467)))) (node (node (node (lf 89070240841860) (lf 1044931881915957384) (lf 123709622509721) (lf 12080242740)) (node (lf 1204243) (lf 3557179428) (lf 130307497435301) (lf 15436873830)) (node (lf 119307280507029) (lf 106115691405471) (lf 16980345020) (lf 119307280507029)) (node (lf 29140078338083) (lf 8560262138234951729288) (lf 1835015) (lf 29140078338083))) (node (node (lf 73735) (lf 8707709976289488437388) (lf 1810525) (lf 17047142454)) (node (lf 15944596496389) (lf 531454995955236886) (lf 128108608659625) (lf 15944596496389)) (node (lf 121508719730837) (lf 106115557105825) (lf 3178761) (lf 121508719730837)) (node (lf 99517145063587) (lf 14027391120) (lf 10201194520) (lf 99517145063587))) (node (node (lf 84122371432581) (lf 16040452263) (lf 140202833862871) (lf 1835200)) (node (lf 99516071190661) (lf 105016045559963) (lf 7449960495) (lf 99516071190661)) (node (lf 14966579351) (lf 55531042086981) (lf 3178821) (lf 14966579351)) (node (lf 30239321546787) (lf 119311307530437) (lf 10469629980) (lf 30239321546787))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 7181475939) (lf 17047289928)) (node (lf 47832447049751) (lf 139101174472885) (lf 811059) (lf 47832447049751)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 3219847) (lf 106113677861009)) (node (lf 8486322024707295297670) (lf 999917878962077846) (lf 17047027752) (lf 8486322024707295297670)))) (node (node (node (lf 2483200005) (lf 58827831877675) (lf 119311307448473) (lf 16912908340)) (node (lf 10403094675) (lf 3557064724) (lf 1062975421309026468) (lf 17047519332)) (node (lf 972865490711134356) (lf 140200686117047) (lf 17114710206) (lf 972865490711134356)) (node (lf 24741763391493) (lf 7315497029) (lf 2064519) (lf 24741763391493))) (node (node (lf 1122439) (lf 3154468903) (lf 15101304989) (lf 116560715481146)) (node (lf 46730922074117) (lf 105015642742935) (lf 4501501009324950700074) (lf 46730922074117)) (node (lf 8117414157133615890572) (lf 869299194305052832) (lf 3244303) (lf 8117414157133615890572)) (node (lf 99517413531813) (lf 5839151123) (lf 125354526933016) (lf 99517413531813))) (node (node (lf 92919001391241) (lf 3288719401) (lf 17114587295) (lf 2080960)) (node (lf 117108525670533) (lf 846779546229620890) (lf 140203773452463) (lf 117108525670533)) (node (lf 18143888220177) (lf 97926681115943859833552900) (lf 3227975) (lf 18143888220177)) (node (lf 56628540203047) (lf 990910679573217428) (lf 125354795368476) (lf 56628540203047))) (node (node (lf 1302663) (lf 3691405347) (lf 15504023779) (lf 2064463)) (node (lf 118208171548823) (lf 103915996946589) (lf 1728691) (lf 118208171548823)) (node (lf 7084274890716363292816) (lf 126458200121478) (lf 10470088732) (lf 7084274890716363292816)) (node (lf 26391030841352) (lf 5973401685) (lf 12886310956) (lf 26391030841352)))) (node (node (node (lf 10000343173) (lf 102266259734699) (lf 1008925627771322520) (lf 109963377180726)) (node (lf 14161240211) (lf 103366241173652) (lf 531481387455791142) (lf 14161240211)) (node (lf 1269787) (lf 140200551866551) (lf 3162371) (lf 1269787)) (node (lf 55528088969221) (lf 778319) (lf 92369177608216) (lf 55528088969221))) (node (node (lf 1122313) (lf 11879702699) (lf 139103322218709) (lf 126456320278586)) (node (lf 46732801122309) (lf 104465886920854) (lf 7315693645) (lf 46732801122309)) (node (lf 6375858207) (lf 581699) (lf 3244315) (lf 6375858207)) (node (lf 125905424130181) (lf 1761491) (lf 92369446043676) (lf 125905424130181))) (node (node (lf 7379382255801213173892) (lf 106114751783081) (lf 123710025179297) (lf 2064451)) (node (lf 7822230218758660702340) (lf 139101174472891) (lf 7449976881) (lf 7822230218758660702340)) (node (lf 106113677910169) (lf 125908377182341) (lf 3342667) (lf 106113677910169)) (node (lf 127004935774371) (lf 1761367) (lf 100066832859176) (lf 127004935774371))) (node (node (lf 5435957257) (lf 12148170915) (lf 59930162274341) (lf 16913170516)) (node (lf 7895918115861830975622) (lf 7084401006900703232156) (lf 974903) (lf 7895918115861830975622)) (node (lf 11476983971) (lf 396356904081195016) (lf 12214919222) (lf 11476983971)) (node (lf 97318121824393) (lf 5973401625) (lf 125355869110316) (lf 97318121824393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19a234ec35907a9 0x19f41fd83d506b2 0xab234fc3f30d06 0x872350c3e309e2) (w 0x6ec007417b82f6 0xbbc28646a3835e 0x1a9e21f850a8d4b 0xe4c291856b0ab9)) (q (w 0x1d419446a98002 0x9b414846ab80e6 0x1abe1df83f08d5b 0x4291c5250a45) (w 0x14842b785348a4b 0x13e2358c00100de 0x9bc14846b38786 0x1ade0ce828e8d6b))) (q (q (w 0x1ae60b1817500f5 0xa3a35dc1a3051d 0x5bc03d46bd832a 0x14b429d46bf82be) (w 0xaba296c55900de 0x14ee281849d09de 0x1b0623c83610929 0x1b0e06183bd07ad)) (q (w 0x199a362c3b907d1 0x74c24e466787fe 0x1b261dd84f88d8f 0x3a365c287001d) (w 0x3f2366c1b5038e 0x129a367c1490136 0xa7a368c477095e 0xfb2369c281018e)))) (q (q (q (w 0x10fc1eb46d58772 0x1b66222850e8daf 0x125236dc4390a1d 0x125a1e7c4f3079e) (w 0x15bc2ad46dd8992 0x1b7e03783930a6a 0x832370c47909f1 0x143a371c4b3037a)) (q (w 0x160400746e585de 0x1ba6061800e8dcf 0x1432375c4c50a25 0x6dc10346ed898a) (w 0x30414f46ef84c2 0xecc1e546f18502 0x1ba41ec46f387ee 0x1432374c4f308f2))) (q (q (w 0x1bde26286f585e6 0xa7237cc3bb07ad 0xc4416946fb84fe 0x1bfe0d7829c8dfb) (w 0x83a380c25f00f5 0x1ea381c25f03c2 0x90e1218705828a 0x784383c313057d)) (q (w 0xc3e187807a8e13 0x1212385c3170a2d 0x9b4149470d88da 0x1c461ac84948e1f) (w 0x1b6a389c37107d9 0x51c28c471585ce 0x1c6617c829c8e2f 0x1c6238dc1e50419))))) (q (q (q (q (w 0x6cc151471d8366 0x1c86179850e8e3f 0x3a124c24900f5 0x1192391c28b0512) (w 0x78403d47258896 0x1ca618582ba8e4f 0x1cae10781790421 0x1cb618c831b00f5)) (q (w 0x59c327472f866a 0x1cce17a850e8e63 0x13f43414735888a 0x1ce617d850e8e6f) (w 0x92239dc4430a1d 0x92616982d7028a 0xf5a187c30d061d 0x119239ec4450772))) (q (q (w 0xa14365473f889e 0x1d0622785188d97 0xc86190832300f5 0x1a4a191c26f0529) (w 0x5840a381450a32 0x1cc60b287308e87 0xe4a18ec31d05a1 0x544216455b8ab6)) (q (w 0xfc61b883f08e8b 0x1242289c4b90a25 0x86418e474786b2 0x1d2622c807a863b) (w 0xdf23a5c1730675 0xf8a3a6c37f00fe 0x52c094474f8766 0xddc25883728ea3)))) (q (q (q (w 0x1d5623684828ea7 0x1c4a3abc26f051d 0x91403d475981f2 0xc5c28c42458112) (w 0x1d7606883d88eb7 0x12523afc0f500f5 0x12523b0c1bf06be 0x1d8e23b8359095a)) (q (w 0x1d9621c83bb07b5 0x51c3b3c08900f5 0x1da60df820c828f 0x14e629c85670a95) (w 0x152e0b782670671 0x7260e480070395 0x72e141830b05a5 0x7d23b5c0b9052d))) (q (q (w 0x74c0f9476d83a6 0x140c0e982aa8edf 0x1dce07c82bc8ee3 0x83424a802306c1) (w 0x1af23bac761037e 0xd7424a477784de 0x124202810886bb 0x91c0bf82208ef3)) (q (w 0x74418282aa82ff 0x91e0cb81f88443 0x124a3bdc111040d 0x3e415d477d895e) (w 0x1e0627d86988eff 0xf2a3c1c0490219 0x120a3c2c48509da 0x121a3c3c46d0982)))))) (q (q (q (q (q (w 0x3e41f647898692 0x1e3623684808f17 0x18ba2aec55d0725 0x3ec15e478f89fe) (w 0x1e4e0e182a28f23 0xf223cac1bd0539 0x79415c47978766 0x1e6e11f821e8f33)) (q (w 0x1ea29ac53500dd 0xab23cec26504ba 0x1e323cfc0eb0a0a 0x674387478d8692) (w 0x3a407286b08f43 0x1e96136828e8f47 0x1c123d3c4e90791 0x93615e82bb049a))) (q (q (w 0xf5a382c4390859 0x9b415747a9888a 0x1eb60ce81f88f57 0x10721c9c55f0725) (w 0x11141ed83dd0772 0x157e1308332883b 0x422211c4230a1d 0x3ac08447af81ca)) (q (w 0x146418182aa8f63 0x15462b585508f67 0x147e2b6851f0001 0x1e123dac059041d) (w 0x139c14847b78802 0x15602a87688f73 0xf923b4c4210a31 0x15c04647bb8766)))) (q (q (q (w 0x1efe07c811a8f7b 0xc9e192832700f5 0x1f061f584f70579 0x1e92380c2670e01) (w 0xc4c03d47a5832a 0xa407047c3862a 0xae407a87268f8b 0x9b435b47c78576)) (q (w 0xb6c18883368f93 0x13f427f86248f97 0x1f361fb86828c4b 0x16d22ffc19d0bfd) (w 0x14e403747cf8806 0x38c08b43098612 0x1f4605e82908a73 0x15023e9c3110e81))) (q (q (w 0x14ce03785330ada 0x17042a0c0bd0d59 0x1f5618b86928adb 0x4723ebc0b90521) (w 0x166c3e147d980b6 0x3e41f747db862e 0xdc07081128fbb 0x1f7e00480390006)) (q (w 0x48c00085230a7d 0x38c0e682ae8247 0x14fe27782928a47 0xaea3f0c6b50c61) (w 0x13bc24147e381f6 0x1f9e0ff81128fcb 0x1472121c0890485 0x144103451d888e))))) (q (q (q (q (w 0x148629080008fd3 0x1fae1d980eb07c5 0x12723f6c3170671 0xeac03d47ef88da) (w 0x1b3e01c86ce8fe3 0x7ba125c24b0439 0xec0f541ef8076 0x7b601d81ec83d7)) (q (w 0x40207ec03901f9 0xe407f41018072 0x17e01b805e81ff 0x1c7201bc03700b9) (w 0xc4078405d84fe 0xea61cd83a881e3 0xdb21b5c03506d5 0xd41b7436d806a))) (q (q (w 0x12e017804a86df 0xd4a026c02f0099 0xcf41ab4353867a 0x13561d084d486af) (w 0x76a1aac33d06a9 0xcc0ec41db8066 0x77601981dc83b3 0xc72371c05b0dc5)) (q (w 0xeec382431d8506 0x1c7614182ba8e0b 0x1a7a1fcc3f90fd5 0xfdc3cb469f8f9a) (w 0x1e8e01887a28f2f 0x2295c52b0001 0x14a400045278a4e 0x1be29b806e8003)))) (q (q (q (w 0x156a290c56f0a41 0x15ac2ab45298ade 0x149e2b385268a6f 0x1522000c5630001) (w 0x153429545498a9a 0xdae19f836a8a57 0xdba1b6c33f06d9 0xe741b5436f867e)) (q (w 0xdb61ce836c86d7 0x3a1b7c39d06dd 0x161c007454d807a 0x156e2bc800e8aaf) (w 0x3a2b1c59b001d 0x15dc00745678b26 0x15be2c6800e8ad7 0x3a2bbc58b001d))) (q (q (w 0x165c00745798b0a 0x162e2c8800e8b0f 0xaaa1fcc50507f1 0x9b4156458d84da) (w 0x16fc0ce85d68b27 0x1fae27b83da8f9b 0x158a3f9c0510119 0x14923fac78103ce)) (q (w 0x16ca3fbc27104e6 0x16b23fcc3fb080a 0x1c72333c7f90cce 0xb6c198879d01ea) (w 0x15c03d43318616 0x73429c82ae8e3b 0x19d42c786b08a73 0x26c08047f98cba))))))) (q (q (q (q (q (q (w 0x6640fc47fb8292 0x1ffe03982688ffb 0xdba3c3c1990f0d 0x7d21b7c39d0a5a) (w 0x7da296c1cf0312 0x9563d181d104aa 0x1e8a400c1990ea9 0x72401c1d1039e)) (q (w 0x18c1a58043032e 0x1b942fb401d8176 0xa04062829e80c7 0x201613f85868177) (w 0x6ce13f81b30539 0x24a403c0b10521 0x7e2049c3b501ca 0x52c3a248098092))) (q (q (w 0xcec132872e8e8b 0x1bc29b836c9017 0x12a412784da901b 0x9ec14e480f894a) (w 0x204e0cc84829023 0x202240ac44b0a31 0x6542ff4817832a 0xcd418a879c8bff)) (q (w 0x11bc24148198676 0x9bc3eb481b8976 0x20661798818903b 0xa9240fc4bf0ab9) (w 0xd3c29448218382 0x562411c81b090e 0x94c0f941598a66 0x209629085468a67)))) (q (q (q (w 0xe561e483950795 0x1722413c27b053d 0x7d2414c2ef05f6 0x70c34641f58092) (w 0x133c2ae41c38bfa 0x133e29085250a6a 0x4e0f9801303ed 0x17da415c18d0905)) (q (w 0x13fc302482d84b2 0x20c627e874e905f 0x432419c40d0e7d 0xf2a41ac04502ae) (w 0xe4c29583b5014e 0xed625f84bb08fe 0x14a223fc3170575 0x14a640d8823097e))) (q (q (w 0xe4a411c3070559 0x13a62748507072a 0xab20d5c5430355 0x7ca2a1c2ab1006) (w 0x91a41bc189039e 0xefc27c42478082 0x20ee18b87409073 0x20f623b84ad0925)) (q (w 0x162a415c4711055 0x3562ea80c501aa 0x1b7a332c4050cc9 0x1e1241fc5990cc2) (w 0x1492420c351033e 0x6aa421c55d08e2 0x21160fc81ab8a3e 0x208a423c4ed093d))))) (q (q (q (q (w 0x882411c27501d2 0x11bc240422184ea 0x8f411a81f29093 0x8f62a98354846b) (w 0x13e21aac46f1025 0x1ba425c3c30502 0xa82183c307060a 0x314151484d84f6)) (q (w 0xf0438940c585ee 0xbac40542f781f6 0x7ae12781ea9017 0x1b12427c4f307b1) (w 0x213c24a4851889e 0x9e4290484f86b2 0xedc354427784ee 0x215613d82bc90a7))) (q (q (w 0x1d7a1aac4bd06a9 0x1f0c15c82bb03d2 0x104057810c8ebf 0x1c9621987248083) (w 0x119423584530fe1 0xf5c01583628fe3 0x121242bc3d506c7 0x14fe0ce853f033a)) (q (w 0x372394c2830e51 0xb8414e48598052 0xdf2170c1b704fa 0x69c14944dd89ba) (w 0x14842aa836a90b7 0x4ec29e80f090bb 0x3c615782ab0a4e 0xf5a09dc41707b1)))) (q (q (q (w 0x11dc25445278872 0x217e21c850a8a7b 0x14fa430c02b06c1 0x94426c453f8172) (w 0x218e22585190a2a 0x1c82404c2591011 0x10f42874865886a 0x21a6133833a90cf)) (q (w 0xc9426c486b82d2 0x154e2958552864b 0x139627884e50a85 0x4621adc35b0eb9) (w 0x8e06883d90046 0xf52436c4ed0935 0x12ec40f486f8772 0x207e1d983e08977))) (q (q (w 0x21c608e80950201 0xb02439c1b70e31 0xf5a160c28503ce 0xa410648758142) (w 0xd2429f4877803e 0x21e63f2828e8a7f 0x74c3b6837b093d 0x2dc290437b8a06)) (q (w 0x1eea24fc109014e 0x140c075887b86d2 0x21fe27883e490fb 0xda41f284f1055d) (w 0x220628180eb07fa 0x1ac207ec14f01f9 0x12820a7c1d1039e 0x13bc24e46b186d2)))))) (q (q (q (q (q (w 0x201a441c77103a6 0x1c5c122488584da 0x221e18b83350666 0x1b92444c1650675) (w 0x56c03d488b8872 0x13bc242415b82d2 0x10041e54169851e 0xee431b80bd0692)) (q (w 0x113c1f4488d8762 0x1212446c40f111a 0x10fc447c3d5068a 0x4740a181189123) (w 0x225607a811a9127 0xa5a428c37110a1 0x22662f08897833a 0x226e0ce80bd052d))) (q (q (w 0x226c31b83bb1121 0x190420c819d08da 0x1fb4042811c9123 0x28430d826b0ebe) (w 0x160414b87c9051e 0x145a44ec173033a 0x190a44fc4d70632 0x18fc20c8631113a)) (q (w 0x153c1a948919122 0x224431d454f8a3e 0x126c265870a9123 0x18e41bd83690c36) (w 0x18c431d888d0e1a 0x11b427d8633033a 0x22442c0849906ea 0x18e61a487b686f7)))) (q (q (q (w 0x190a386c19d017a 0xce21bdc5e106f6 0xae40b781cd0a66 0x1b5a299c5810ebe) (w 0x34431d8641082a 0x13dc14282870dce 0x186a299c3170a66 0x18fc32185330f92)) (q (w 0x18dc0ce863106f6 0x178444886330e1a 0x169c058889886f7 0x21942fa437b86f6) (w 0x18c405882970346 0xbcc130874a8a67 0x18dc25c86a68b03 0xa5c27780bd0906))) (q (q (w 0x16042fa81a3051e 0x169a1bdc63106f6 0xdee320837b0a66 0x14ce07c840b0da9) (w 0x1ec2c0c0f5057d 0x1786133825f0f86 0x81a237c46f1085 0x9b435d45f5839a)) (q (w 0xdee1bd863a8c67 0xf2c31bc4ed0901 0x1b5605e87968c7f 0x177a373c1d31101) (w 0x25c216470d832a 0xe4357474b8786 0x1abe007856f0a9a 0x1d9a37dc1b50df5))))) (q (q (q (q (w 0x153425441418282 0x1d9e23b81bf0362 0x16c23c8c2870f21 0x8322d8c0bd0162) (w 0x15323dbc209010a 0x7c08d4865850a 0x79c15e488d822e 0x101c36b41e7850a)) (q (w 0x5260a480fe8daf 0x1ec39687170671 0x60414085788e2f 0x224618583328303) (w 0x52237fc27f0dfd 0x211c1f2409b8136 0x35c27983da8293 0x8410740d78ec2))) (q (q (w 0xec15e42098412 0x10ec06b48478072 0xa1c07f40d786be 0xe401d82be8877) (w 0x13040d187548077 0xc9619285149133 0xa540d182fd0bed 0x7ba44ec6090b92)) (q (w 0x84424a824108ee 0x1c00f88770056 0xcd412f815a83df 0x14410848a18666) (w 0xbcc2af405184ce 0x228e17985f08abf 0xa0c0e5809b0575 0x17c106409b85be)))) (q (q (q (w 0xf41b9405f8f6e 0x26e185809a86e7 0x14f20c9c1930769 0x21ac3e1453d895e) (w 0x228c30b47b79142 0x12cc02a486b8982 0x1fa60dc87e880ab 0x228618582830571)) (q (w 0xf92451c1e50a79 0x5ec16b486d90da 0x69c242417b861a 0x40408d41a7869a) (w 0xf621a6c07300ae 0x224c08043d986b2 0x11b41a484849127 0xdd601e8374914b))) (q (q (w 0x1d4a1bbc03d06ed 0x1fd43c74753807a 0xdbe01a836e8feb 0x312418c3f71061) (w 0x98c3f440c58502 0x24e13c809284c7 0x21f23f4c26f100d 0x12bc3b343f587ea)) (q (w 0x1d6620887588ecf 0x93202ac0550ee9 0x19e441f424d908e 0x201e1a088528eeb) (w 0x153a003c0070d81 0x1404436433d867a 0x15761cf855c8a9f 0x1392360c5031105)))))))) (q (q (q (q (q (q (q (w 0xcc0a743418682 0x139628286a0829f 0x133a350c8291139 0xee436b44cf8742) (w 0x24e05380928daf 0x44a41fc07509b1 0x103c232485380ae 0x114085486d889e)) (q (w 0xd24200863e90fb 0x1fae1af87ea9107 0xb42186c30d05a9 0x151c0ee489d8622) (w 0x2dc42048a78a42 0x216c0c982929153 0x9b43cf41938172 0xea62b083a89157))) (q (q (w 0x158627784e30555 0x22b61d980eb07c9 0xaa615884e70551 0x2282158c4c70a19) (w 0x39415748af839a 0x2164413427984f2 0x8ba42cc2ef1022 0xaa2117c1b9004a)) (q (w 0x61c0f948b183a6 0x87610e82d09167 0xa5a45ac2e3053d 0x3cc15e48b7832a) (w 0x5ee0bd82d29173 0xf8245dc14f055d 0x15140d448bd86d2 0x14ac2ac40018002)))) (q (q (q (w 0x1a1426285fa8353 0xf5c01586ca8a8b 0x65412c81f88ab3 0x22fe204869c8bf7) (w 0x139c1eb80a10525 0x1d9c02a805e9183 0xac1eb48c388ee 0x12bc46143d587aa)) (q (w 0xf761a283dc9187 0x231621a843d0ba9 0x4da463c4550a31 0x1a5a098c131084a) (w 0x4de27386ed0d6e 0x4da212c3b9117d 0x3f41f4413785e6 0x22fe17e86d881fb))) (q (q (w 0xfa61dc845507d1 0x1d02376c2fd0dd9 0xc9a192c44f064a 0x113c3a08515107e) (w 0x274216483f807a 0x1a4c22185da9193 0x19f422185d09197 0x221e443870a8887)) (q (w 0xe601c803d07d9 0xfa201ec0b90f71 0x144a204c40906e2 0xf433e451385fa) (w 0x25409680da8f73 0xfac1ea850f08ca 0xee4203843f0dae 0xf741bf412d889e))))) (q (q (q (q (w 0x28405885c90882 0x38c32380490ef2 0x1b141f5836706e2 0x13ec32983b9080e) (w 0xf7627e864d089e 0x195c1ee803d0c95 0x214432343dd8c9e 0x1014329864d0c96)) (q (w 0x195c1ee83f30806 0x178c27e84fb0c9e 0x189c18b88c687bb 0x13fc27e83dd0d06) (w 0xbd443346d78d26 0x1cee17a873a8ef3 0x101c27c855910dd 0x203a2acc43f0772))) (q (q (w 0x13f434584ad06e2 0x180a407c78108ee 0x19bc02481370bf6 0x205209bc69b101e) (w 0x2146312880f862e 0x2336316883b0d11 0x20e4216809d0251 0x18ac23b8435077e)) (q (w 0x1d0418b831b0622 0x13ec39d8851089e 0x13f4466873b89fe 0x230209bc13709fe) (w 0x20e621f83b9080e 0x1a04460c0b90525 0x13f40ce868b1072 0x4dc273869b0d2e)))) (q (q (q (w 0x11a241cc3dd0dae 0x1ec30f83ab081a 0x188c2bf853f0d72 0xc5c18d83190c52) (w 0x2144227812d0e82 0x233427f8103051a 0x4dc41c84fd09fe 0x1c9209bc6d707ba)) (q (w 0xe43a083190d72 0x1b5a01cc3b9080e 0x13fc2ef8317102a 0x4de1ee81370bde) (w 0x1d921eec28710c9 0xf7429e453f868a 0xf7427c45df83ca 0x12bc23b853d01ae))) (q (q (w 0x144c2fe40d783ca 0x35c34681a30902 0xa3c222841d068a 0xa4405080b10baa) (w 0x139c31386910812 0x1a4c09b810309c6 0x1cdc34783b909fe 0x177c27c40d789f6)) (q (w 0x102625784770ec2 0x794254820907b9 0x13f4343420989ea 0xbd43db441d89f6) (w 0x35e06b87b8888b 0x215a289c7d70d01 0x102423d800f05ee 0x101c1dc855907aa)))))) (q (q (q (q (q (w 0x166c06b8137087e 0x144c17bc4fd0d16 0xfc103451389ce 0xa34096864c8ab3) (w 0x187e27e80d70206 0x144c30f87d70c95 0x129a289c65509ce 0x199230fc4ab0ea6)) (q (w 0x4b431646298806 0x40c06b84ff0c4a 0x4b6289878f051a 0x13fc311c7d70c45) (w 0x4b62738513025a 0x35c3c083250839 0x4b427d84ff0c56 0xae4229843a825b))) (q (q (w 0x79418b875b057e 0x1e3c17b8780864b 0xf634d803d0d02 0xe417bc3250c49) (w 0x4b401e80d70206 0x113c3ad8623026e 0x4dc08184e705ee 0x4b406b803d09fe)) (q (w 0x107441d862a8073 0x13ec27f803d0072 0x16d401cc0d7025a 0x90c0148206807b) (w 0x35e029888d0232 0x44a02ac4af00a9 0xaf410488770486 0x14e02981e5057e)))) (q (q (q (w 0x1472096c4e30909 0x1f1a09bc3030996 0xfaa121c847064e 0x113c20782f7877e) (w 0x113c41f83ee864b 0x187a21dc0f9081e 0x90c03d84f509ae 0xb9c286448583ca)) (q (w 0x47407b871c89c7 0x115428a40f7822e 0x144e21a886c8a1b 0x125a28ec0f90e51) (w 0x1d220e2c35f038a 0x188e19c8519010a 0x1782332c45507d5 0xd7c3ae468783ca))) (q (q (w 0x1c760f282be8daf 0xaf2394c40f0d25 0x794029853d07ba 0xf743fa82bc80a7) (w 0x1e3c07c85330186 0x1a6a3a9c4fd0d16 0x166c2fd86031032 0x1a2c07c811b007e)) (q (w 0xe42de878f09fa 0x15c3e145fb8cae 0x46c2fd85ef0e3a 0x13f434580f90b36) (w 0x1e3c01c85bd0cae 0x16f427e868b0e52 0xf543a945fb8072 0xee41f5845d07ae))))) (q (q (q (q (w 0x13f4345878f01f2 0x1d4c3e886808ea7 0x1a4c0b385db09ce 0x59e01c85bd0bf6) (w 0x17ee35f81e90e0d 0x13f4345872902cd 0x16a20b3c0390b7a 0x1adc34247078072)) (q (w 0x113c07c82f68d0b 0x1c1c327864d0c3a 0xbde0b384ff09fa 0x16a2394c4fd0c99) (w 0xbdc394864f081e 0xec44342f78072 0xac24a4753862e 0xa4c07081870bfe))) (q (q (w 0xa1c25180a10816 0xafc089811b09ea 0x9a404280f90576 0xbcc17a86bf0672) (w 0xc5c38587530076 0x227c0f8828d09ce 0x1cdc313816705ee 0x21627f80390b6a)) (q (w 0x38630082f10bb1 0xc040ca80c90ab5 0x1164050879d0526 0xce431185190226) (w 0x17ec14381e9066a 0x147415d82c1057e 0x139c18b803b01f2 0x16d417b8167051a)))) (q (q (q (w 0x13f404286830072 0x1a12042c4ff0c4e 0x13f427383170e82 0xbdc04281670e76) (w 0x5cc21a84648193 0x18942d2844f081e 0x21427f80390192 0x212064c2f702ce)) (q (w 0x21617b8167101e 0x21406484ff0c59 0x21438e85ea810b 0x32601e873701f2) (w 0x177a160c0850bd5 0x15627a81e500aa 0x102c29980230a99 0x68c2fe402381f2))) (q (q (w 0xd24193812d04c6 0x19a42c5868d0006 0x8c0f281670cfa 0x13dc142875900aa) (w 0xb040f28791057a 0xf439b80f90192 0xf63a485188047 0x8e27f80230c4d)) (q (w 0x3261bf874d0095 0x167c2f480f90649 0x2140b384fd0072 0x3d424240858046) (w 0xc5c38e854b0076 0x13f401c85b30e52 0x1c1a096c08502ce 0x8c096844f0eb6))))))) (q (q (q (q (q (q (w 0x103c3e0426382ce 0x4b4227826301f2 0x8c0b3808503ca 0x1cfc21a862c810b) (w 0x169420782f702e6 0x59c01180850c4a 0x1a3a011c4ff0072 0x1e042dc862b0876)) (q (w 0x13ec27f8023083a 0x10f409940238072 0x2161ce880c8073 0x162a096c37b0c79) (w 0x33c2bc41678382 0xd41f342638182 0x1c9c15f42c18062 0x6ec2c542f78076))) (q (q (w 0x2441f2441d835e 0xf743c54091876e 0xe5c19e443b89ee 0x45c041824c867b) (w 0xb8c14e41178232 0x116606687a8872f 0x16c1ac84b3071d 0x12bc3b3871a890b)) (q (w 0x131427144e783ca 0x147613e84f889c7 0x12a4252817903d5 0xe6093803883d7) (w 0x22d20d4c1a906d9 0xcc15444a584fa 0x74c3f742a98062 0xa2e14586b28a67)))) (q (q (q (w 0x13e22adc0cf1041 0x59c15242898512 0x175406a80bb02cf 0xe617480388177) (w 0x21ba056c0ad0521 0x12bc24a436386c6 0x149e1dd85268b73 0xa822efc6f10b15)) (q (w 0x1ba22f4c2810182 0x71c15240d181a2 0x2b613980ac8bf7 0xfaa05dc05d0175) (w 0xe5a2ffc3c101f6 0x6ec2b5439784fa 0xd0c24d41bb8b7e 0x18dc1e6433f867e))) (q (q (w 0xbc01981f6879b 0xce02481f6805f 0x1eea311c26d0fad 0x3042c3462581c6) (w 0x9dc156462b819e 0x18de139829084ef 0x163231ec2ef0dfd 0x8c2c9458d8046)) (q (w 0x1a160b788528b27 0x2121adc41706b5 0x11dc2dc4085806a 0x2ee17c80ba8b73) (w 0x14a0f7c1bf03dd 0xc06b4053895e 0xd0e1a1846e81af 0xf32237c5030a65))))) (q (q (q (q (w 0x15a21e6c34f097e 0x71c15044bf8a92 0xb40074533819e 0x1c44068884e805b) (w 0x1e7a068c3590966 0x126a2a4c0eb10fe 0x1b3c216456988e6 0x1b3e13a879e8d67)) (q (w 0xdc010801f109d 0xd641c7838b010e 0x75c0ea87a28043 0xe5a01bc2ab055a) (w 0xa5a0eac5c70376 0x127205fc0bf0342 0x10ac27c41d783b2 0xe2e21384f883b3))) (q (q (w 0xe3e1ce881f0ce5 0x6640f94427873e 0x1bfe3b4850e893b 0x68c43c47078606) (w 0x1c6e35a86428e17 0xca222bc4570a31 0x14142a4471d828a 0x9b4137861a8a93)) (q (w 0x136624c84d88c37 0x1cfa332c3bf0cc9 0x11543824727880e 0x1cde14387e28e53) (w 0x46239dc27b0571 0x40434241199126 0x1272002c005004a 0x143c32a449d84b2)))) (q (q (q (w 0x10e432a473f8536 0x28414b473f8e7e 0x1cfe39f8609030e 0x205a26fc4df0edd) (w 0xc323a4c5f7105a 0x56e172815b0432 0x15a2186c26f0d75 0x95c36f4569899a)) (q (w 0x9fc38f474d84b6 0x153c09b83e68e3f 0x22ea09bc0eb0a92 0x15521f3c2751046) (w 0x2141b68045093e 0x73c0e981d1027e 0xf941fc82af0f3e 0x17da042c0eb0766))) (q (q (w 0x6540f9413f89c6 0xdb62fb882d03a3 0x121a1fcc25b03ed 0x89e26182270732) (w 0x4a21ccc71b0c31 0x1c143a580db02c2 0x22fc1cc844b0e4a 0x143c26382f905ce)) (q (w 0x1a741ea80a10d4e 0x36e21f84130776 0x178c32988010ca1 0x7240bc861e82c3) (w 0x104c06d85268393 0x1d840d8854c81b7 0x34606884b3090a 0xc3a1ccc61b051d)))))) (q (q (q (q (q (w 0x121619d833302de 0x1aa2028c1bf00a1 0x1df20c4c189032e 0x12c4106419788ee) (w 0x29431b449f80b6 0x13ec1b48136814b 0xf8407381a8826f 0x14b412a40e787c6)) (q (w 0xb940ad81348353 0x1a64431868e82b7 0xcd418a870084ab 0x364152452d8676) (w 0x153613e87948a93 0x153e0748155020d 0x24a2aac15710f9 0x1bc29280938242))) (q (q (w 0x9f444e41218442 0x194e12c82468c6f 0xb2a347c0d30a4d 0x102c1eb42cb84de) (w 0xb7c448440b8772 0x1c6e17a88888d33 0x143a01ec72d0079 0x994187472585be)) (q (w 0x1efa3acc33b066a 0xf4c08e44118822 0x13043f243d187a2 0x1afa0d1c6bb0346) (w 0x1aee1798331063a 0x3e420887090d7d 0x284293441180b6 0xb4c0c1824a8ebb)))) (q (q (q (w 0x145c28c842905aa 0x92e25f84d48307 0x121419a8267061d 0xc5c01d42d585be) (w 0x2400185788077 0xec2b144bf8016 0x2c0018009097e 0x284148403b8afe)) (q (w 0x2d605a885a897f 0x4c22bfc0490ed9 0xc2cb82f500d2 0xc004857900e2) (w 0x8a419d40698016 0x161417881310a22 0x15e2034c59700d2 0x2c001800902da))) (q (q (w 0x165c39c80de8263 0x119c1d784130832 0x1a42b1844b08ca 0x2c00180090262) (w 0x242c5843700e2 0x1642034c00b0006 0x1f7c2b94071902a 0x112c35787051156)) (q (w 0x2400580690076 0xc0c196857d0006 0x143c16f812900e2 0x164403480770012) (w 0xee2cd85850dca 0x2401d84350b15 0x1bf2001c00b0006 0x165a004c27d05b2))))) (q (q (q (q (w 0x12641ba40038006 0xee24c84b48017 0x952034c49906ed 0x12a412a407188ee) (w 0x37e253825480ef 0x7b2098c4ab04a9 0x12b412a41ed8932 0xdd625882548453)) (q (w 0x9521bbc4af04a9 0x11ec12a41e583ca 0x11ee26b825488ef 0x952251c4a304a9) (w 0x77c12a437186e2 0x78e0f1825483bf 0x9520f4c1e904a9 0x1d8c12a44a78e26))) (q (q (w 0x12ae41e82548953 0x952256c75f04a9 0x1d9c12a44af913e 0x12d629e82548963) (w 0x9521f8c3f104a9 0x187c12a44d79186 0x14e02982548a7b 0x952204c40904a9)) (q (w 0x15412a42098412 0x15ce368825480ab 0x9522bec68704a9 0x7ac12a41e783ce) (w 0x139e273825483d7 0x9522c2c5b904a9 0x1e6412a45919146 0x127e24f82548b2f)))) (q (q (q (w 0x9520b0c49902c1 0x72412a4197832e 0x95624c88628393 0xfb2007c003001d) (w 0x6a408440fd81fa 0x1ea0d4c8350092 0xc374407b8006 0xc3e001830e87db)) (q (w 0x92224cc0030e5d 0xc35c42498006 0x51e00181468b37 0x1f1a122c0030489) (w 0xc39645b98006 0xc8600183208c3f 0xcc2193c003064d 0xc39143318006))) (q (q (w 0x1abe001879c8d0f 0x12b235cc0031031 0xc3f844ad8006 0x1ba6001880a8da3) (w 0x1c5a365c0030d95 0xc35146fd8006 0x178600185e08d47 0x1c020a0c0030281)) (q (w 0xc02947018006 0x3de00180f680a7 0x15f235fc0030d7d 0xc242457d8006) (w 0x34600180d0890b 0x1b32016c0030059 0xc0ad46cd8006 0xf6001803c82b7))))))))) (q (q (q (q (q (q (q (q (w 0x1aea389c0030eb1 0xc20846bb8006 0xb5600182d48823 0x14b2222c0030889) (w 0x99c3de40038006 0x50c044807a8a5b 0x60a044c3350482 0x127a0a1c31105be)) (q (w 0x9640e8418383ca 0x1754398803883a3 0x189c38780a1017a 0x18ea01cc2df0ea6) (w 0x1a4c01c82418eae 0xe62da867d0d22 0x65434686f70bf9 0x1a4401c849f833a))) (q (q (w 0x1c3e3ed83388073 0xa52242c2df0909 0x7840888207030e 0xce214ac6bf0e12) (w 0x19f405e82950faa 0x18ec137871b0baa 0x15043134295890a 0x19f438d85d5052a)) (q (w 0x1a4c18d8456852b 0xe42f582950e02 0x50201cc6910b6a 0x72c0018891047e) (w 0x18ec16f830b05a2 0x1f5c11fc26b04de 0xa5601c867d0d22 0x19f414a86230c4d)))) (q (q (q (w 0xc3c16942958072 0x17ac24f869085a3 0x19f405c8297052a 0x175201cc64f0072) (w 0x1c8432742958e6a 0x127e01c86910872 0x1c5e23b828509f1 0x43408481570f45)) (q (w 0x55e35f811a821b 0x16e2068c41701a1 0x97c0a045b98fb6 0x1a6418581cb066a) (w 0x1d4428c414185be 0x90222ac4550e52 0x65421c864f0e4a 0x26c31d42418bfa))) (q (q (w 0x1ab4148862704de 0x109420b87650142 0xeec21c869d06b2 0x9b411f86268137) (w 0x1b2c27c423f8c9e 0x2843b2835f0912 0x109626383bb0522 0x16d435680b10529)) (q (w 0x187c22b807a852b 0x1ac35f852d0d33 0x193c3498735095e 0x2441d286a88d97) (w 0x1b2c1b4856906fa 0x102c1a2835f0d06 0x63c35680a10eca 0x197433a828f0342))))) (q (q (q (q (w 0x19a421c80230b1e 0x26c11f8295075a 0x9042f585fd098e 0x1c9422a40918c9e) (w 0x1a7c22c86c30d26 0x189c14a809107e6 0xeec21c823f084a 0x9042f5864f098e)) (q (w 0xe424f84390a16 0x1d4c34940398d22 0x185434882ef0123 0x10742a4409b8072) (w 0x107211fc6d30b16 0xbbc14f82a50502 0x90601c86150d22 0x206c241808f1085))) (q (q (w 0x197433a8187083a 0x18fc1a8834f0b1e 0xa7e3838692852b 0x42748217058e) (w 0x197433a852b0d52 0x1f3c34880390b1e 0x633e85b50126 0x1bbc130817f0459)) (q (w 0x120c00081910bfa 0x7c01280930686 0x18ec135828101ba 0xd4414a8397053a) (w 0x163c33a863f069e 0x35409580a103e2 0x8fc33e87cf0482 0x18f404d86270b6a)))) (q (q (q (w 0xe430a869105de 0x8bc14080dc8003 0x13042fe826110e6 0xbbc11f80010972) (w 0x18f412080d50256 0x601c86150d22 0x2c07e83f50d05 0xddc2598669083e)) (q (w 0x13dc14080dd03de 0x16d4000868d0f2a 0x19f412080d50256 0x1a44177863d047e) (w 0x26c31380390c2a 0x185406785de8003 0x904000801f8072 0xe430a82ef0c7a))) (q (q (w 0x14ca000c64f0d22 0x108c28e402584f6 0x1c427c409b85c6 0x1a44445864e81ab) (w 0x1a4207ec0390c2a 0x193c01c86150dca 0x59e00f816683df 0x1bec2c5801f0bf5)) (q (w 0xe430a82ef0de2 0x88c158401f8d22 0xe430a82ef045f 0x7e327801f0d22) (w 0x7c2fe805d02cd 0x185432782ef0de2 0x150a00fc6910072 0x9ac27f8835053e)))))) (q (q (q (q (q (w 0x70442c87190c4e 0x162c09580b30022 0x197433a805d0176 0xe430a864f05de) (w 0x3f433e87cf0d22 0x42f5801f0b6a 0xbbc37f86928023 0x1a4401c86150c9e)) (q (w 0x1761e483410606 0x1a42008c0110bf9 0x7ca05dc1ef087a 0x153c40d814f0e9a) (w 0x1e141a78351106a 0x10841f841678166 0x1cdc3c8831303da 0x19a40b3862701f6))) (q (q (w 0x1e1434183490782 0x2ec2ea80b30f2e 0x197433a81870386 0xe430a864f0b1e) (w 0x19f43e781ef085e 0x17ac00f85b501fa 0x44047800d0002 0x1aa411c84b681f7)) (q (w 0xed42a187f9099e 0x59c45483cd031a 0x20d42c7865d0cea 0x13b427887a70a9e) (w 0x1a320b3c4ff0792 0x175405081670dee 0x204406282a30c4e 0x44047828101f6)))) (q (q (q (w 0x185432782ef0bfa 0x7bc21786910072 0x16d407e867d0f9e 0x4600085eb003e) (w 0x18ec11883030439 0xf2409087f90682 0x20d42a78837048e 0x163c32e867509fe)) (q (w 0x189a062c0b30446 0xbbc2ea80c50122 0x7bc21786910c9e 0x16d407e867d0f9e) (w 0x17ac0088259003e 0xa04047800d0002 0x1a4421e80390c2a 0x91c02e409183de))) (q (q (w 0x21640598627106a 0x96404880bb0baa 0x7c2da87cf0022 0x1a4433a81ef085e) (w 0x42f580390c2a 0x607e867d0c9e 0xd6442783cf07b5 0x1a143ed82ba8023)) (q (w 0x5bc30f401f84f6 0x176259835c8073 0xcca048c2871171 0x1c2205dc26105d6) (w 0x31635f81e10ef6 0x1da07dc0570e1d 0x105c1f640fd86ce 0x10fc393412186b2))))) (q (q (q (q (w 0x412a867882cf 0x7062a98356831b 0x70e20280490701 0x192433b817302cd) (w 0x19c433c81678ce6 0x16bc1fd84010002 0x7b61cd839d0386 0xa3c0ce818b0381)) (q (w 0x59c1f084f1076e 0xe741e286790002 0x19641c88589073e 0x164c31041678046) (w 0xc0c19280e301f2 0x109c00086790e82 0xdf402181670ce2 0x70c2d781ed0702))) (q (q (w 0x59e1ce839b0046 0x70600086a70ced 0x1b0c37e87ed0699 0x7b62cd8727082a) (w 0x94c0f687e90b5d 0x173c16f863509c2 0x1cd421f84af0a1e 0x70425c86790cee)) (q (w 0x17940c683a10736 0x59e324800102ce 0x1ad433c87d30c69 0xe7c01180b9071e) (w 0x19c420086490002 0x144c21341c182ce 0x16bc0b984010046 0x19e40b386710382)))) (q (q (q (w 0x59e32480010cee 0x20e0c37100ed 0x36c00041ed886a 0x36e0b386630ce2) (w 0x1b4441983f3084d 0x19e4257859b086a 0x198c00080db0046 0x206dc18d02ce)) (q (w 0x5b400041678826 0x63621f800082db 0x20f7c4150001 0x5ac000421d88b6) (w 0x8c6220800082d7 0x211cc44f0001 0x1134000423f8896 0x91e22980008483))) (q (q (w 0x212ac4510001 0xeac000426b88ba 0xa7e2308000852b 0x2151c4190001) (w 0x103c00042b1881a 0xd062038000864b 0x21a1c45f0001 0x10cc000417382e6)) (q (w 0xe0621b800086af 0x21c7c4490001 0x574000416382c6 0x5d60ba800082bb) (w 0x20b8c1710001 0x118c000439188d6 0xe7623280008737 0x21cfc4670001))))))) (q (q (q (q (q (q (w 0x634221400188d2 0xeae0b7852c8743 0x4da1d6c5011179 0x140c01b413787fa) (w 0xa8c0b98390806f 0xf260f686e4876b 0x143a06dc0db0c1e 0x36c32443cd83da)) (q (w 0xf3e12884d881b7 0x22e1ce808b0735 0xf8611480710e8d 0x17a21b1c3b906c5) (w 0x36c33b43ed837a 0xa540ba800081b7 0xfd60b1807a87e3 0x97c0a384d90a35))) (q (q (w 0x51e1778333066a 0x1672203c0790ffd 0x10362e8840b8fae 0xdca207c2ef1021) (w 0x104e2c881e50f22 0x1ba20ac0db0f45 0x36c401406f81b6 0x107606d85348833)) (q (w 0x14a21c9c0db0725 0x36c36f441f81b6 0x108e06d85428843 0xc1a0acc0db02b1) (w 0x36c184430781b6 0x109606d88068613 0x64a0a7c0db029d 0x36c01b419381b6)))) (q (q (q (w 0x109e06d86a8806f 0xf9a0c4c0db0311 0x36c25d43e781b6 0x6a606d81a88867) (w 0x215206dc0db0219 0x4fc3f0410d81e6 0xa9221ac8b7027f 0x9ec27c443785de)) (q (w 0xeec1ab869c887b 0x11061d0850e887f 0x1c4c1998175061d 0x164105430f85b6) (w 0x58c0ba807a8417 0x11260ba861e8887 0xcca17cc2f90799 0x58c38044498892))) (q (q (w 0xa225c333066a 0xaca226c7db02ea 0x474071829b0bea 0xc0c196832b0236) (w 0xb8e17183cc8567 0x1ea227c1ed0a15 0xf2433f445182d6 0x139a22ac64b08a7)) (q (w 0x158a029c05301e6 0xa5a22cc285050e 0x16e200cc01b0032 0x3cc00f445988b2) (w 0x644213401f8182 0x14ac21883928183 0x11c400b80ab078e 0x220c243884909da))))) (q (q (q (q (w 0x5e20083490902 0x2ae26184bd0181 0xd2424d84dd0f19 0x195a060c36908da) (w 0x1c420c8c69b0792 0x1141fc43938966 0xfe601187aa808b 0x194033868705a1)) (q (w 0xb6c1c0812702b6 0x42c0aa814e80cf 0x73c06d84190146 0x36e26a84e08147) (w 0xcca0adc1e51141 0xc22681630e02 0x1066038849285a3 0x1afa02ec1bf00b9))) (q (q (w 0x3b41f1425f84be 0xa8c3ec43b7876e 0x6ec0678436889b 0x1bc42df863d0ad6) (w 0x63436140cf85de 0xb3c28c41bb83de 0xa541c844378e0a 0xc84128871c88b7)) (q (w 0xc8628a8519064e 0x3a193c17100f5 0x1d0c03d445d877a 0x59c21f445f82e2) (w 0x462598010887f 0x131a1f4c34107d1 0xe3c1f544618446 0x119606280fa88c7)))) (q (q (q (w 0x5cc19c4467840e 0x11ae3ed84698afa 0x14f4234831709b5 0x13d4235807503ca) (w 0x44c014800e88d3 0xa1c142846901f2 0x1a6a142c46b02de 0x14c263829f0a16)) (q (w 0x6e43f9816f023a 0x15f40078029004e 0xaf4079846b02de 0x7941428597062e) (w 0x11dc26d81c8804f 0x1dcc18b8027035a 0x14c0f282850b2e 0x1a8a013c46b00ea))) (q (q (w 0x12b200fc027003e 0x7c02b82050412 0x7942be84670afa 0x11940ff85e0803f) (w 0x1d61338458804f 0x186434b88990c05 0x7c03a802b092a 0x804130827b09ea)) (q (w 0x9c07a81130bc2 0x1c0203ac70102be 0x1c0418a807508ae 0x57e151803a80eb) (w 0x81c06282b50671 0x52203ac02700ea 0x5261fd836909f6 0x152a0b7c8950e01)))))) (q (q (q (q (q (w 0x6b603a8243062e 0x3120b7c16f0671 0x152c03d40c584be 0x16020dcc0f5056e) (w 0xc23387010656 0x7840dc41c9818a 0xa8c08d41b98392 0x13443ba41ff80b6)) (q (w 0x15a42508395027a 0xecc2808149075a 0x2840e6866f06d2 0xfcc15d87db00fa) (w 0x6b40e481130236 0x7fc013801f00ea 0x7bc34080c50372 0x3140d681b90236))) (q (q (w 0xc943454075804e 0x6e4013811b035a 0xafa013c075018a 0x9c0fe80570fb6) (w 0x3160d8803a80eb 0x44a09ec7db02dd 0x55a0a4c7090d7e 0xec00f41578e12)) (q (w 0x3cc0618148835b 0x9c0d881ac8373 0x7260df803a835b 0x3a0fec01f004e) (w 0x6b60dc81fd035a 0xa1c079847f0d01 0x7c06285768373 0x6b40dc81c9004e)))) (q (q (q (w 0x1132062c027003e 0x1a020d6c02902e6 0x15dc14a817d0486 0x7fc15180f3071a) (w 0x10440d6806902e6 0xd9400f8027018a 0x9c06284b3035a 0x5cc1e8839082fb)) (q (w 0x4f20d6c4170712 0x105c1c68173052a 0x6b400f841100d2 0x152a062c0c502fa) (w 0x1c0403d820f056e 0x1afc0ab8895027b 0x16020bec1ef0e06 0x178439541ad862a))) (q (q (w 0x4f20bcc02702f2 0x9c014814901ea 0xce207ac0c50e06 0x6e42bb413d83f6) (w 0x3140bc817d01ea 0x78435f813c818b 0xc8c32140f5804e 0xc2c18b80a1030e)) (q (w 0x18640a4802701ea 0xc5c01381490536 0x78435f800301ea 0x3d415b833881eb) (w 0x9c0f081fb0d7e 0x3c0df815e81eb 0x1c04107801f004e 0x7a09ec0f5035a))))) (q (q (q (q (w 0x6b4380820f02be 0x52601381b101ea 0x3d40a480910279 0x12cc43d85568123) (w 0x1c04107801f09f6 0x3cc07180f5035a 0x3141fb80270052 0xe3414a870e827b)) (q (w 0x4f42b388a50aae 0x3140c3802d0ade 0x1a407a81ad0e02 0xa40ab80f3003e) (w 0x9c0488173023a 0x1f6c097845a8053 0x5cc08e816f0006 0xf1401481af0f8a))) (q (q (w 0x4740ab80f3018a 0xec013809102e6 0x9c00f80290362 0x3d40d68701041e) (w 0x3e419281568007 0x44407d40038006 0x9c001820300ea 0x46a00fc64d0007)) (q (w 0x784193402782e2 0xbda014c0d7028a 0xfac446825502e2 0x1dfc27b83250876) (w 0x2232016c01f01f2 0xc9401680f90052 0x15c0134029803e 0x54400587dc804f)))) (q (q (q (w 0x9c126807b03fe 0x10ec3b981e103ca 0x7c07c83250052 0x13ac164401f805a) (w 0x9ec08b4029858a 0xee0f78526805b 0x1a611f81ed073d 0xc543ed87010f69)) (q (w 0xccc0b6830080eb 0x5d419c40918672 0x3141fa8338818b 0x35e23c8392818b) (w 0x146207ac27b0d91 0x6419e40f9847e 0x5a443c827104e6 0xd0443740fb851e))) (q (q (w 0x45e25f83da8223 0x17dc097c23f0eb5 0x7941ba8074827b 0x4f609e860280eb) (w 0x17c2044c0890665 0x13fc36341458d5a 0x7fc291820c8293 0x76a0a8c4b300b6)) (q (w 0x1e7c09b83f90476 0xe7209bc26d01d6 0x34c0a2415786ae 0x51609e85f30142) (w 0x5141dd81ef07ad 0xe3c35983ea828b 0x1b720afc3bb0682 0x11e4144416980e2)))))))) (q (q (q (q (q (q (q (w 0x45e136811682df 0xabc0ac80af0145 0x42413a88230442 0x10e40a240a38216) (w 0xf5a0a2c8850b42 0x17020acc3b90682 0x17cc2fb8735028a 0xa3a0a2c601027a)) (q (w 0x222c2fb4171830e 0x5160a285f10c02 0x18e30081ed00c5 0x8e446383f10c3d) (w 0x1de42fb41798562 0x5142fc86010ada 0x4f42f980630be2 0x4f612f82d480c7))) (q (q (w 0x5161dc834108c5 0x10140c980b91105 0x64e1a0873c82fb 0xe94082842507c9) (w 0x48a082c37d06fe 0x141c16582c70272 0x195a091c26f042e 0xda42c8861d026e)) (q (w 0xdcc29f8123020a 0x14842a381930c9a 0x68414880a50142 0x178c328828f031e) (w 0x4ac2028777061a 0x9bc322858306f2 0x182401182e90c62 0x18c36c82f505f6)))) (q (q (q (w 0x16a4066803a820b 0xee36c82f5020a 0xec066c7790c95 0x41636c80cc8077) (w 0x9bc09580a10d41 0xbec30482e90c62 0x4e60b3852705ea 0xbd409c843f0ca1)) (q (w 0x33408282f50c8e 0x123c1ed403b8076 0x73402f40cd8e7e 0x16a437388810bc6) (w 0x191c1a081ef0c9a 0x60403b405f8df2 0x2214304407789f2 0x7bc1b985a900ee))) (q (q (w 0x122c244805f0682 0x17241ed86f906be 0xeec1e284c50076 0xbfc34384f880bf) (w 0xee1dd83c50076 0x122401d829909f1 0x33402f84c50056 0x15e2015c5090776)) (q (w 0x31c06c82990dc2 0x14241dd80cd00be 0xec08b86088077 0x10fc1dd85090056) (w 0x574228402b90be 0x17e262844e8077 0x1de29280ef00dd 0x33616d82f30c81))))) (q (q (q (q (w 0xb42077c7e90259 0x416186806305e6 0x4142e1882905a1 0x157c01c833a820b) (w 0x170c186806304c2 0x174201cc1f1019e 0x172c2ba817d0db6 0x3ac0bc85d2819f)) (q (w 0x100c06785cd020e 0xdd410540cf8172 0xaac03e81cd006e 0x173419b83030c3e) (w 0x61c067817d02a6 0x98436d85d11182 0x15d418680b500c6 0x167413a84ff0b96))) (q (q (w 0x4142e285db0072 0xcec18d8700806f 0x9842634039866a 0x170c35280390892) (w 0xde2eb85db006e 0xbcc2e1830d00c5 0x17642eb80371052 0xe61798062806f)) (q (w 0x2d617781730669 0x142a037c53700dd 0x4160f680cf88c2 0x105208bc2db00c5) (w 0x140c363853b08ea 0x79426b412d83a6 0x1ae403141398826 0x59e1c2839a82bb)))) (q (q (q (w 0x63443782390d8a 0x15602a859682fb 0x13220c0c3bb07b1 0x84c25b41938446) (w 0x8dc01441ad89a6 0x35a014c3050b1a 0xef422e83730962 0x1bac03140d78772)) (q (w 0x71c114835c835f 0x18c17383cc8373 0x72617c8062837f 0x7ee17981a300c5) (w 0xa41b481db0f65 0x47c29885470192 0x16cc2d68667068a 0x443b287050a42))) (q (q (w 0x16c4054859f02b2 0x61c0d0818f0142 0x1d5c14887770b4a 0x7ec2db823f0eb6) (w 0x169c031826f0b7a 0xbd416f82f30b3a 0x8c2b885ab079a 0x152008c1ed0b52)) (q (w 0x442d1402980ea 0xf3417785a88023 0x10bc3cb40118022 0x1d600885ba80ab) (w 0x2a6019801310b9 0x19ec34081790c51 0x32620182f30db6 0x195c323817d0c95)))))) (q (q (q (q (q (w 0x10141f980c90c9a 0x95c03740c98806 0xd4054836b01d2 0x524250853b08ea) (w 0x11427f8279067e 0xe94210403583a6 0x95c096801b0706 0x101402480330afe)) (q (w 0xd401880e908e6 0x14ec19f8149008a 0x6e03a81d309fe 0x6c0e980eb0a75) (w 0x1154308401b80ea 0x184c358860c8063 0xd6452867a8067 0x482037c1ef0d1d))) (q (q (w 0x1bd2054c4f306b6 0x18c344864d0a8a 0x1ab4050818081d3 0x11bc34a85410cfe) (w 0x19b407086170546 0x18c00d82f305d6 0x6c0b9833b01c3 0x194208fc25904a6)) (q (w 0x195402fc46f00be 0x47e12c8063023e 0xbcc36d819d0069 0x18c358864d01d2) (w 0x5cc179833a806b 0x48417c86088243 0x1a2201ac063006a 0x96408f80350d62)))) (q (q (q (w 0x6c0e984ff04a6 0xcd4132861e806b 0x1ac407081730676 0x1a2427f81d30446) (w 0x38600d86550d36 0x31208fc1d303a1 0x1e603c831b080e 0x31615186b10cd9)) (q (w 0xd408d803f03ed 0x1a24062865502e6 0x31627f81d30036 0x243208275055d) (w 0x185c06280e30ff6 0x1a6c0708063023e 0x74c27f82a70caa 0x74c45985e88013))) (q (q (w 0x472062c0350036 0x19aa04ac11b012a 0x11bc32380630dee 0xa8c01986b103a2) (w 0x2427f801b03a6 0x182402f836c8067 0xfc019809502e6 0x6c0e980c503ee)) (q (w 0x3c202fc009006a 0x4c0a484ef08ea 0x74c047805f0cb6 0xd4017801b0206) (w 0xc0c05a405f89fe 0x3a40e885610c26 0x6c0e9814908da 0x126205ac64d0012))))) (q (q (q (q (w 0x1e6039807905e6 0x28422980550dc9 0x46c08981ef0066 0x7c415380790202) (w 0xfc02f80090036 0xd40e980b503ee 0xa8c358866e8067 0x15600d81d309fe)) (q (w 0xce419a82f3080d 0x15408d8101029a 0x6c0f882a70066 0x7dc01f805f0012) (w 0xce01a81d3016a 0x156080814d08ad 0x46c15186b10c8d 0xfc019865700aa))) (q (q (w 0x13fc15380b503ee 0x17c01a801b03a6 0xe540c481aa8067 0xabc05080ed086a) (w 0x11cc15186510232 0x191c277846d08ea 0xecc1fb86b10292 0x2427f802f054e)) (q (w 0x4c0f9864500be 0x5cc32681f7007e 0xd40e9801b0066 0x19443e486088027) (w 0x1b6c08c802b01a6 0xfc009864b03de 0x17c019817303ee 0xd400d81d3054e)))) (q (q (q (w 0x38c29d40098012 0x94c0fb803f0236 0x74c36083030672 0x6c0b98009064a) (w 0x38c33240138cae 0x4c46383031162 0x2600d8009064a 0x4e2ed88cb0e65)) (q (w 0x178a00dc6f10b0d 0x18a017c61d003e 0x4f42424033845a 0x15610c8062806b) (w 0xfaa02fc3af0001 0x2cc3cb40798682 0x316192839c816b 0x18a053c0a70f5d))) (q (q (w 0xb9403140d385d6 0x3a6178806281c3 0x18a078c26500c5 0x8ac0314119836e) (w 0x4862628062823f 0x9a2096c223043d 0x984031413d8446 0x5e617e80628293)) (q (w 0x1aa0bec21b00c5 0x974031406b8446 0x19603280628303 0x18a0c4c6ef00c5) (w 0x88c3cd41ab863a 0x74e3e58062836f 0x18a0edc33100c5 0x88c41641f38d5e))))))) (q (q (q (q (q (q (w 0x7f6170806283f7 0x18a100c6e900c5 0x88c0bd42038dee 0x8163c9806282f7) (w 0x18a104c6ed00c5 0x138c031420b917e 0x83e38f8062841b 0x18a109c2230e91)) (q (w 0x6cc03142198d76 0x2ee05d80628367 0x18a10dc55b00c5 0x714031421f8e2a) (w 0x8ae1878062838b 0x5a2033c06700c5 0x33403141698446 0x2461118090819b))) (q (q (w 0x18a0a1c2230285 0x2dc3c240638192 0x13340eb40b786a2 0x178c2c28547035a) (w 0x148421384eb09de 0x1ab421a8187031e 0x2b414b80190522 0xfdc1e58431068a)) (q (w 0x19142c183b30f2e 0x195428581210972 0x10b200cc5c90046 0x8fc1df88c7059e) (w 0x192c05e80188193 0x1724064864d086e 0x195411f83cd05d2 0x3e432b40198cae)))) (q (q (q (w 0xfb43b885e28193 0x1434326879f0b52 0x52c06a832904a2 0xc0c3a8809f013a) (w 0x18c413a82a70192 0x195432b83cd05f6 0x8a41c38494813f 0x1a41ce84d9075e)) (q (w 0x145419086cd04a2 0x27c21684f30786 0x195c11f865503da 0x27e06482a70d56) (w 0x31e14080c70409 0x176a064c2750845 0x175c3c380390ea6 0xc4c0c08332835b))) (q (q (w 0x57601c815d0d7e 0x2600484df0ea9 0x240ce83c90b85 0x262eb81ad0b8a) (w 0xc440a386230b85 0x5042e280350b3a 0xdc2df85db0b8e 0x1c92004c0090b7e)) (q (w 0x20a41e6403783da 0xe0c03e804a828f 0x109c1d183af068e 0x5442e6840100d2) (w 0x61c3eb84fb02e6 0x10343bb85bf0246 0x2fc28f852f078a 0x9bc147818f015a))))) (q (q (q (q (w 0x15d42e580090406 0x171c0a385c30bb6 0xc2df404b806e 0x9bc1e2840d0eee) (w 0x26101800880d3 0x24034804b0b89 0xdc2e381470b86 0x20c42e940098bb2)) (q (w 0x62c138828e8097 0x54617185d88247 0x1b32004c0090b91 0x103c413843d0132) (w 0xf4025409980e2 0xc1c28c807d088e 0x12bc2ba82ad0606 0x1a1434c403d8012))) (q (q (w 0x12bc292803d01c6 0x176c2df818f0142 0x103414880ad017e 0x1a42e287a5051e) (w 0xf142e585750072 0x9bc01183cd0012 0x170a01ec5c90b8e 0xf61e6803d1052)) (q (w 0x7f40ea809702f5 0x9f425283970c7a 0x12e16f85bf0586 0x12c2e1826d0815) (w 0x172401a803d0b92 0x170a01ac5bf007a 0xd401e87a50136 0xf4106800900e2)))) (q (q (q (w 0x54401e404b8bae 0xd43e4804a80d3 0x74201ac0690b86 0x1daa025c219115e) (w 0x16fc025859d0f9a 0x171400485c902b6 0x1a42e1803d006a 0x12c03881d88097)) (q (w 0x172416f81cb0506 0xd42e2803d0012 0xd60b981da8013 0x176201ec24703e5) (w 0xf40e940098012 0x15418884430a32 0x5cc100403d8c6e 0x1560c984188097))) (q (q (w 0x1102034c3a102b1 0xeec06a40978012 0x2b61a085fe8137 0x16740528825026d) (w 0x1a429385d303de 0xa440d0818f0142 0x9bc2e685c50732 0x171c21f812f0eee)) (q (w 0xe8437281430b86 0x17442e585750bb6 0x17642e482030012 0x172401c809680d3) (w 0x1a42eb81a30bb2 0x170c41486da80d3 0x176400485d100d2 0x20ac12581dc8013)))))) (q (q (q (q (q (w 0x66424e823506aa 0x5b400440698982 0x2fe1048008812f 0x13bc3fb84330905) (w 0x19842cc819d0526 0x4de0c886190162 0x63439287770c85 0x22da0a1c1910c32)) (q (w 0x5460c88619017a 0x1a6c0a881430d01 0x4c34d41438cae 0x4da009c1430cae) (w 0x1b6c34b86811082 0x16f4058869b0406 0x19c01a81170012 0x64430c86570026))) (q (q (w 0x1a040ce88c080cf 0x80c36d85bd0d2e 0x64430c803902ba 0x195c009826f0d36) (w 0x1a6a08bc1910c32 0x19c2de83ff00c6 0x195c08b8643006a 0x195a009c62f0026)) (q (w 0x17bc317869b0282 0x1fa42de40358026 0x195c22280030012 0x17bc31781910c32) (w 0x1a6c01a86430026 0xd611880088027 0x1c4204876101ad 0x18e2c8837703ca)))) (q (q (q (w 0x143c17a85410011 0x64430c86810cae 0x149a033c1ed0026 0x9b403381ef097e) (w 0x4e00981910c32 0x34406183bd0275 0x4c34d406786b2 0x30e0f6869a8027)) (q (w 0x190c17a87e90011 0x195c06187250a1e 0x16f434d81910c32 0xe41e640138026) (w 0x34607480088187 0x35e0a480390675 0x25602b80950699 0x22074c7310011))) (q (q (w 0xf4009411790ce 0x8e011882e807b 0x4a07cc0f90025 0x14640094137847e) (w 0x186c386828e8277 0xc9407b41418c0a 0x69405540f788be 0x85410b84268157)) (q (w 0x3161c780c48287 0x4a0a8c2d90669 0x7a406f415987d2 0x155c1c780ac81bf) (w 0x18a41dc83f307aa 0x1c5a056c1030cce 0x2b400983e90016 0x40c33386290772))))) (q (q (q (q (w 0x8e435980788017 0x2c33386290772 0x18a41ab80130206 0x5240bf80328017) (w 0xe0400440338312 0x2b618f801280f3 0x164a025c04b0025 0x384004415d81c6)) (q (w 0x4be097801281c3 0x9ec39d80890575 0x5b610580088113 0xdca01dc03b0011) (w 0x7e00f859107be 0x2a033c0a900cd 0x34c10d400b880a 0x5ee16c854c8153))) (q (q (w 0x6e20bfc505076d 0x10143c1418980e2 0x26617780988317 0x4e2002c0030009) (w 0xaa413b4139803e 0x30628080c0831f 0x39a042c5050109 0xc5c00940e78582)) (q (w 0x68618880128323 0x4a0d2c47b0025 0xc6c00941ad8632 0x72e28d80128373) (w 0x4a0e8c5170025 0x49400440138a2a 0x49e0938008824b 0x22065c0cb0011)))) (q (q (q (w 0xbd400441d385da 0x75e16e800883ab 0x220edc2e90011 0x194004416582ca) (w 0x5ae0b5800880cb 0x220bcc1790011 0x4d400441338266 0x4a609581288013)) (q (w 0x372035c12b00d5 0x4ac0bb40dd8256 0x4d60b582488257 0x5ae00983cf0275) (w 0xb4a046c2950119 0x192a0bbc4f90856 0xeec44741dd887e 0x7f61fe87b083d3))) (q (q (w 0x3840be812705ad 0x5f61ab86f8824f 0x4fa0b5c13702d5 0x19540ce8651032a) (w 0x7bc3ae813f852e 0x5e40d742018caa 0x6be0ce81950ca2 0x5e428884b910f1)) (q (w 0x6432881a3118a 0x6bc147826f0c62 0x192c05e8655118a 0x21e200cc13f0402) (w 0xdc4010413f833a 0xffc114864b0c9a 0x16a41f9800b0806 0xf2c1ca823c8043)))))))))) (q (q (q (q (q (w 0x1f5c0cd84f10a56 0x77405280b90ed6 0x16a4322858306f2 0x4fc32880210246) (w 0x2960f880190972 0x191c00c82130b51 0x66c09086548337 0x29425c813f0ca2)) (q (w 0x18c41068654814b 0x192c3b5881d032a 0x15e2090c0190b52 0x38c30e81e70516) (w 0x42603881090d5a 0x15e409281350265 0xd40708687024e 0x71408480a10162))) (q (q (w 0x2fc32a403580e2 0x66c01a86310fd2 0x4841f086470092 0x7c400c85a90042) (w 0x8cc4534021814a 0x9cc3d681f5034e 0x1243e4812309de 0x16a43228583051e)) (q (w 0x84328819d0032 0x160c1e280fa806b 0x2943b5864a814b 0x84328819d006a) (w 0x2200cc0190b52 0x59419d400980ca 0xd60c8813a8043 0x1ea032c0710879)))) (q (q (q (w 0xcea052c1b9035a 0x220a05fc09703a6 0x16ec34a866d0166 0x3ee1d983c681c3) (w 0x218200cc0190bc5 0x76c287410987a6 0x19040ad862c8243 0x161a091c26f04da)) (q (w 0x14e2092c3ed0312 0x9b427f82910142 0xf0402e800e824f 0x185c0bd86408267) (w 0x4d615783f904ea 0x734253865501c6 0x1c40ef813309fe 0x1a5415881e50c5a))) (q (q (w 0x13fc09a86548267 0x73409ac5bb01d6 0x4fe15181e50c5a 0x49430b845f024d) (w 0x79431681df03c6 0x4cc3448135027e 0x19b40e681e50c5a 0xa3a092c6950bda)) (q (w 0x6f430b86550246 0x1eea091c4a9030e 0xa431680eb01fa 0xffc091867f0caa) (w 0x70434484fd0b76 0x1c42f6866d0966 0xd9c31281148053 0x1ab407484b50142))))) (q (w 0x185c1fb82a30a82 0x14c371867f0c5a 0x13f4014806700b6 0x1c409281c10d12) (w 0x17b433686950966 0x53 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122060287901856),(1,106115154387097),(2,529896673720650313291829190789),(3,8560320691077555454115),(4,66497856775236931906011164),(5,13422501913),(7,10872832132),(8,16979787800),(9,1949918),(11,32644723754743981976821766),(12,105564391391285),(13,9298005789396234870916),(14,3136275280045185146885),(15,8449509606301105332326),(16,869298093987930140),(17,12215287927),(18,1031424932129742981),(19,972870438513459345),(20,1134963187901857832),(21,9335083942722575769655),(22,7969817698090406297748),(23,864775246866464808),(24,14227767348),(25,3914970575181272789438627425878060),(26,14899749047),(27,16980123835),(28,139101174472748),(29,11678261276),(30,869298094726357036),(32,3246811622151735681029),(34,22542538711057),(37,106115020038188),(38,9740205143287027277828),(40,8560320680630114459781),(41,8449433037409784758374),(42,9298203974168252039213),(46,1031448572972048517),(47,999917877955133584),(49,1031441424938508390),(50,1031439775671165030),(52,4095636607054473699369),(53,77524428496925),(55,139102516584601),(56,15369789542),(58,1245208),(59,14456693229382109350876470473903882244),(60,1810460),(61,11678236816),(66,14623272733741162075754414331650056198),(68,869299194305110197),(69,122060556402833),(70,7416383839136319111304),(72,76169447934720285756227629),(73,3136212235147154759699),(74,65289890285401574774874257),(75,12953329692),(76,9335083931726855446630),(77,125908377026662),(79,1031429880267841591),(81,160627900033421716219203444755696082550790),(82,12953575568),(83,3247009793179455217672),(84,869294244153565228),(85,32946955124063851241422854),(86,12819325111),(90,414379000178384921),(91,3726638666388198334469),(93,869299193835233324),(95,106115020226588),(96,3800484191130882842697),(97,16980123692),(98,120960708771993),(99,8449568155845845475372),(100,2393487760056609947770033442783236),(101,99516071190556),(102,106115556130860),(103,139103523536941),(104,106115556016156),(105,106115557138476),(106,125908175700070),(107,1139516819939524652),(109,110620697468896131712155694),(110,7822104116319625445405),(111,8781695138456392818790),(112,76170739251822745168289821),(115,160630226750393618919425751968969289572356),(116,10805780508),(119,1026922973178863641),(120,106114751537196),(122,124259109626037),(123,968369588738924692),(124,190),(125,414379550068875332),(127,963857191877664914),(128,963870386419851410),(130,16980410413),(132,121509458256021),(134,824258248752439443),(136,120960709206212),(139,16980082716),(140,99517145063468),(143,130304812818476),(144,139102986395676),(148,837756402512576541),(149,7084274890716094791709),(150,102266259726381),(151,1581239),(152,1071980969417031782),(155,223),(156,1031434278112927846),(157,1818814),(158,797232802831663149),(160,6863008549519455862829),(161,188186835424319929487716302852),(162,14430150806),(163,16980025372),(164,106114751733804),(167,163424709428498568361369796612),(168,869299194237984928),(171,122060287942816),(172,14430150854),(174,83017289097269),(175,990910129817174168),(176,8412580081106236006445),(177,12953329823),(178,106113677860892),(179,8191345279405808738501),(180,9298190445227428069421),(181,103),(182,139102515462172),(183,125908175773859),(184,11073396786),(185,12953329817),(186,12953329809),(187,1017917982008369330),(188,139100904849436),(190,14497259668),(191,423386749323370515),(192,106114751782956),(193,7416415369282788204646),(196,1031434827734229094),(197,328785314934104084),(198,16980353237),(199,118781315506010375827144708),(200,12953575607),(201,16913375277),(203,1062975417483559014),(208,12953575611),(209,6778429485),(210,16040452198),(212,14622988732959850749964353413442600964),(213,846779546565206060),(217,103366241050668),(219,102266461052973),(220,12953575583),(221,139102516355219),(223,16980074540),(225,360328107062009881),(228,16980025388),(229,15973728446),(232,1949886),(233,106115557138460),(234,139101174472732),(235,106115557187612),(236,15168061595),(237,139100906020892),(241,96218610196582),(242,100616656707686),(243,100616253915238),(244,8117540287056481894436),(245,70126036357782601903415398),(246,2072797),(247,14564368537),(249,106114751643692),(253,105556404969513),(254,3210062261836507676680),(255,905316444572688534),(258,8449455562006669197356),(263,846776246687924268),(265,7083878516217344237593),(270,14967087321),(271,139102516633644),(272,531457195314110505),(275,454905896783683620),(276,128108474212454),(277,106115422879788),(279,139103523274797),(288,1826975),(290,131403519107230),(305,864790645130338453),(309,14967087265),(325,15168135315),(330,14027399313),(335,14832836817),(337,14564270233),(344,14564384969),(345,294036036519497373870237416068615544168498),(369,16980074677),(387,14610105065593773359110),(388,2324550987356571828230),(402,14564384921),(416,14564384981),(417,14967054497),(425,11953868503918762827780),(426,58830650449961),(427,1810645),(433,8412706208291262996680),(439,3763523139640452431888),(440,118210990497894),(441,14362935495),(443,128108473950310),(445,837725059920863261),(453,15168430258),(455,1827031),(456,120960776274080),(458,396363501956341780),(461,122060556402896),(462,122060556402848),(463,122060556337312),(468,1765455589251022864),(469,7674714822310257369228),(474,990906280721260697),(484,16980123829),(486,2072764),(494,109413689352324),(499,19607451722954899014019324377672318980),(504,999917878022512785),(526,1765436344710070278),(527,1769970184598601764),(529,2393487760056462351299445629517828),(543,15369674953),(545,12953436321),(549,106115624304809),(551,2072812),(557,990910678767501457),(559,11678261401),(560,15906668589),(593,131407277252710),(597,1062975419631042662),(600,8449369985366539518054),(602,1031433177661751398),(626,3468384250457521315862),(658,14647012050793696116740),(672,46732935602205),(680,3252549),(682,3246811620502199779345),(684,792726454291169289),(686,1783483732930953282),(697,1071982616738316390),(706,1031432078150107238),(707,138549337931908),(712,1031433178601300070),(756,99516809420947),(781,102266795630643),(789,1135006622772568213),(793,55529028624429),(796,454910296507842580),(809,24741763293189),(853,864796144299327633),(859,55528894382121),(862,29140413947945),(868,15168348338),(870,125906229436562),(871,391847256401567769),(874,414379000178581533),(875,8449581680390569140357),(877,16980287676),(888,103366240968851),(889,47834460618772),(893,125906699329699),(896,106114751733918),(898,139103120826522),(900,869295345141883030),(901,59380406329389),(910,7084410014100092207265),(914,139102986444987),(929,10805829785),(930,120960373481631),(933,122060555853971),(935,4353854988144777797654),(938,59380540940324),(949,46732801245209),(962,3726638666390345908244),(964,486444290798067748),(975,391847256133091353),(976,454893802491289620),(978,30240126902313),(1010,59380406312996),(1011,53501203269633363779174548),(1012,32439150026777),(1013,8449599694786998206597),(1022,454889953663721480),(1024,486445391383207977),(1026,1135006623913361540),(1028,328787514561429529),(1033,486444291670253609),(1038,46733204037657),(1041,531457195313979417),(1044,139100905971740),(1045,59380406231075),(1050,3246811620502199762961),(1051,247724370804678691),(1058,136123913954144765874656359839850557390852),(1061,15168086163),(1062,100617461989524),(1076,869298093518225553),(1077,7121294491744822140980),(1080,534854781217969167059612000392),(1082,990910679573217301),(1090,30240126771225),(1099,55528894308372),(1101,454910295165706269),(1109,391847256133115929),(1110,35666558697448435058401305),(1122,16980353052),(1124,999920077649633427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x74419c81a50279 0x3f602487fc80cf 0x1c0208ac38f0275 0xa0440241238482) (w 0x49e0ba8868824b 0xccc19a81810885 0x4d607880a48267 0x644044413f8676)) (q (w 0x96c0e788448113 0x90409d4045808a 0x113c23080c282b7 0xa8c09b839c82f7) (w 0x66e052813a8303 0x3160f681730189 0x4a208bc179022d 0x19420bcc39d0e86))) (q (q (w 0x25c09f417b82f6 0x4fe068813301a2 0xcd20bdc17b0d29 0x3440b2833b026a) (w 0xce40ad8700826b 0x117a0b2c19102b7 0xe3c07f41a7834a 0x1c2415c8287006a)) (q (w 0xc0b1844303c2 0x143a07fc1650322 0x45c32a41ad9052 0x18240d1817a835f) (w 0x6bc32a88c5035a 0x6be0d185dc835b 0x13f43aa882b01cd 0x6423681e88383)))) (q (q (q (w 0x7b444d864b03de 0x67632a8609033a 0x67400880b1112d 0x4aa058c6090caa) (w 0x36a095c39d0116 0x1594026806d00fe 0x121c00a841f0a62 0x1e2440081f906aa)) (q (w 0x40c00ac4c10332 0x1360e481fb0c8a 0x20d420f83a909c1 0x20043c4808500d2) (w 0x1e141a784c10fca 0x1a620181990166 0xfbc0f6814d0255 0xe3c1b882b10276))) (q (q (w 0x200432380690c9a 0x160c02680110f12 0x13040fd81990c8a 0x1bc325404d8392) (w 0x15442ae4069809a 0x20ac276835301ce 0x204c1aa8487044e 0x13f41ff80fd0ca6)) (q (w 0x664322864d02c2 0xd8a036c17b0982 0x5641a0811102ce 0x1a4008806d071e) (w 0x7ec026864b031a 0x6b405886550392 0x7b41ce404d82f6 0x1ec0f6845a80d3))))) (q (q (q (q (w 0x1b615181a508be 0x1822026c04d0bc5 0x19540e4806f8a82 0x60a03dc655022e) (w 0xf34285811f02d6 0xf2c21783490c8e 0xbc1d983f70daa 0x45c05e807b0c3a)) (q (w 0x18240bd804d03e2 0x3ba017c6550392 0xbc2d48117037e 0x19540e486090c96) (w 0x7bc0dd8178805f 0x3bc2d4404d831a 0x87c09b8705009a 0x724304802f02da))) (q (q (w 0x41432a402f8caa 0x1004060402f805e 0xa8c43881fe809b 0x1d0c034407b80b6) (w 0xa8c09b801300da 0x1b609b839e80d3 0x18b203fc135005d 0x6840a84085825e)) (q (w 0xf6069803c8163 0x222060c443066d 0x294033408981a6 0x36e14a83b480cf) (w 0x7bc073c13702ad 0x44608a8688820b 0x19fa05ec0bd0f41 0x185c03f80bd020a)))) (q (q (q (w 0x17b403a81730096 0x602025c02f02f6 0x5433f407f82e6 0x5ec02582590cbe) (w 0xbc0b981050bda 0x34419b401580ea 0x54042404b812e 0xfc40054015805e)) (q (w 0x6ac060400b87e6 0x2f615883f0810b 0x54c320804107cd 0x12c19c822b0aaa) (w 0x3ac272817f0606 0xe3c0f9868907fe 0x17b432f84470482 0x19fa020c62d09fe))) (q (q (w 0x67c05b80e3028a 0x1e7c3448423055a 0x190403e800b04ea 0x197c18181a1014a) (w 0x104005c13b09fe 0x17b40bd802f0c5a 0x33404240b7802a 0x7cc02587e901de)) (q (w 0x185c0c880150482 0xd401780b70112 0x702042c02f016e 0x194c07e848309da) (w 0xffc0cc82590982 0x197c223838f0d12 0x21400a85ed02f6 0x17b4005862c810b)))))) (q (q (q (q (q (w 0x5ec00a8085006a 0x75c19b400b805e 0x58c1224015812e 0x10b201ac3350666) (w 0xeec0be874b0252 0x10a4004408586ae 0x5d40f780948113 0x3061bd8606816f)) (q (w 0x185c0d181490095 0x3443198616819b 0x6e4380862d017e 0x19fa05fc0a5024e) (w 0x1d405b80fd8a82 0x41631686891156 0x9e192815d004d 0x9c077c0ef0b75))) (q (q (w 0xc0c3168617020a 0x2c05f80a50342 0x1aa013c17b005e 0x842002c3ab000a) (w 0x1e240c382070946 0x1a24260804d0026 0x2dc336867f026e 0x1e7c03a805700f6)) (q (w 0x9d40ba83030d12 0x1c0431681a10c82 0x29409380d30372 0x15c19282b2809b) (w 0x18e202bc62d09fe 0x5ec33680e10156 0x19fc059865f0b2a 0x3940a280bd0b76)))) (q (q (q (w 0x15c2dd82ad01c6 0x9c069804d071e 0x19040938275017e 0x13fc18181a1014a) (w 0x5ec017800b0c5a 0x185c0b980ee804f 0x2ec025822b0672 0x9c017800b0292)) (q (w 0xcd40e980cc809b 0x5cc0ad4057812e 0x19fc1d8887480f7 0xd0c3a783e3020e) (w 0x1c0419c815304d6 0x2ae1ff84470482 0x10bc05a83570cfd 0x130427083a3073e))) (q (q (w 0x72c265833904a6 0x2d627f80eb0156 0x1d540c385590215 0xcbc0d2824f0982) (w 0x72c05a81530886 0x13fc1ff80eb0156 0x1ec2dd81110896 0x18b4013804d00ae)) (q (w 0x3fc0bd802f0016 0xc2005c02f0016 0x184a013c5e70d6e 0x68c026c6050d9e) (w 0x1c2c026860680af 0x48c00a404d8982 0x8bc00540158276 0x2940ba833b01e2))))) (q (q (q (q (w 0xd40e8407b805e 0x1ee017807b006b 0x15ec43580170c19 0x36c013828f0c16) (w 0x9d4008819903da 0x75406080390282 0xe40d782df05de 0x21c08d402785de)) (q (w 0x6340dd83910202 0x314008802703de 0x194c06440278022 0x1fa42ee860b0c0a) (w 0xcb403e8023004e 0xc0c0c881b9014a 0xbbc0ea80c10072 0x2c017807b05be))) (q (q (w 0xd2013c0f902f6 0x1201ac127014a 0xc0b98095053e 0x7540b980d7019e) (w 0xd405281b90022 0x314017800b004e 0x56c005802f0022 0x9c005801102e6)) (q (w 0x2f43064003805e 0x182c2bd8031002e 0x294026838f0346 0xb7c0ea82ef0606) (w 0x56c01a80390982 0x9c0b2800302f6 0x15a002c02f0016 0x75406080390606)))) (q (q (q (w 0xd4177817b05be 0x634013816502be 0x2c00280030206 0x9c017815b005e) (w 0xc19680f88007 0xe0178027006a 0x16184818f0839 0x44a005c6530845)) (q (w 0x52401040178202 0x20c019402181a2 0xcec0d080a50102 0x4640a480d30176) (w 0x34c0d9801a804f 0x2214068401b8152 0xc60768076805f 0xa019c04306fd))) (q (q (w 0x10fc001403588fa 0x560d080148073 0x42c05781550009 0x3ac0fe85550146) (w 0xd5c3f540058092 0xd7c0c984968087 0x8140218586809b 0x10e00180c7041e)) (q (w 0x15e1dd812509f1 0x1c4069804301b2 0xa021c0030c2e 0x26c001405580aa) (w 0x1dc026812480ef 0x15a026c00300e2 0x1c4021804d038e 0x10e32a80030c2e))))))) (q (q (q (q (q (q (w 0xa026c1bd0005 0x12440014057892e 0x1ee0da800280ef 0xa040c1c70005) (w 0x123400140838362 0x26e24a8002812b 0xa003c0070005 0x1bec00140a38962)) (q (w 0x2ae36b80028153 0xa028c0510005 0x161400140af8d9a 0x2de1148002816b) (w 0xa05dc4b50005 0x1c400140bd8956 0x2fe0cb800280e3 0xa060c5910005))) (q (q (w 0xddc00140c78ae6 0x9601280028193 0xa02ec05d0005 0xac001405380a6) (w 0x33606a80028057 0xa067c1690005 0x62400140d582de 0x36609c800281af)) (q (w 0xa04cc0990005 0x27c001406380c6 0x7e00f8002813f 0xa2001c0650005) (w 0xd40224029806a 0x1160ca8808806b 0x4a2032c193017d 0xac30e40bf813a)))) (q (q (q (w 0x19040d081328057 0x1954017813f0fd2 0x192017c5bb0c5a 0xbc02285ed02e2) (w 0x10c13680390cda 0x752017c5bb0c5a 0x52c04e86090252 0x1b2409d8705059a)) (q (w 0x2fa01cc6db026e 0x1b2409d87050296 0xac39281d5026e 0x1c4017818d0db6) (w 0xaa017c12f0057 0x10c017801900c6 0x10e0318018805f 0xbc03880f50071))) (q (q (w 0x4bc021402f8056 0x3a015c02b005e 0xeec14580d50156 0xe63d285ec805f) (w 0x3a2021c1e3018d 0x4dc0178743010a 0xac03881ef01ce 0xdc40f580bc8057)) (q (w 0x10a017c071016e 0x7c40144043834a 0x11605b80548053 0x18e15280810b0d) (w 0x19637880cb0152 0xba042c1a102ed 0xefc066402f8326 0xa61bc8028813b))))) (q (q (q (q (w 0x19fc03a881d0c81 0x2ae00a802b0c2e 0xc0c07187e70121 0x2ec0e682ab055e) (w 0xa4405080f706e6 0x8430b861b0c5a 0xa401180150156 0x5632a80430076)) (q (w 0x12a010c34b0065 0x90404481f3014a 0x25c1ce80d1012e 0x4fc01c862c8053) (w 0x5632a8617002a 0x54316802b01f9 0x74c03240158c2e 0x13402a80268067))) (q (q (w 0x212c00740278192 0x66a01cc07101ae 0x76409b80790012 0x25c038803904fe) (w 0x374107400983a6 0xac06b8039001a 0x9e0138654801b 0xe0c1b7834b0069)) (q (w 0x1240e183df014e 0xa433683a30836 0x25c03c8009073e 0x100c32f8595051a) (w 0x1d411088230082 0x1904015867f0036 0x9c2f684ff007a 0xce2004c62d002a)))) (q (q (q (w 0x53c18181f704a6 0x54c1b780210846 0x19b40c58049000a 0x340598093106a) (w 0x9d441182210012 0xf403a86410806 0x165433f801b01a6 0x17b427f802b0cbe)) (q (w 0x19543168015004e 0x1a241b388ac800b 0x2dc022802f03d6 0x18b427f840300e2) (w 0x212004c02b0cfe 0x4c2006c07104fa 0xcdc1b3813d034a 0x1f41d380a50386))) (q (q (w 0x343208823029e 0x12405381f7039a 0x25c0e980090cda 0x100c12c865f00e2) (w 0x18b433f84ff0ca6 0x3601580270bda 0x2cc0d480090cd9 0x197c2018653001a)) (q (w 0x9c2f6802b0cfe 0x18ac03140098c5a 0x1da006c6f10152 0xfdc07d83450326) (w 0xbc03f8689085e 0xac33f8071016e 0x6e00485bb004e 0x21c08e8109019d)))))) (q (q (q (q (q (w 0xc9402f8001073a 0x13c00b4001871e 0xa84092806700e6 0x6dc19c40178bd2) (w 0xab40e68303030a 0x892010c071055e 0xc407680610286 0xd1402b84b90042)) (q (w 0x18ac14c86f3072a 0x1a241d980170142 0x197c2ca80710002 0x74200800d04ea) (w 0x2c432082210066 0x20dc00485bb02e6 0x19fc27f801b0cda 0x9c2f682590c5a))) (q (q (w 0xc1c15640018056 0x23c089852501c6 0x7e42c3803f008e 0x61c03d80810536) (w 0x19b400e88370002 0x190413a800d0036 0x16ec0b980330162 0x19fc32f85950012)) (q (w 0x17b4015825909fe 0x1432a862d004e 0x7542874001802a 0x20c0034005918a) (w 0x1ac02c808c800f 0x2324066400980ba 0x4dc028800f0786 0x1c04004800703da)))) (q (q (q (w 0x110c07c81b9014a 0xac03880c90086 0x1b2003c0050186 0x2940ba829503da) (w 0x184a004c00101f2 0xab403e8031018a 0x182c07c8303014a 0x177411082750af6)) (q (w 0x1d441b8607000e 0x96413a800b003a 0x182c2ee860d0c0e 0x30c011802b0c22) (w 0x1f41818007000a 0x179a005c0f9014a 0x186c003802b0d7a 0x1400585410186))) (q (q (w 0x1c00480370282 0x482002c0010186 0x1bc3254007918a 0x1e30e80070056) (w 0xe1c00780830169 0xe741e183af00ba 0x9040f68745073e 0x3e419486ab0e3a)) (q (w 0x1e0388043000e 0x1c004c0190c11 0x27a002c001000a 0x4a003c61d05c6) (w 0x7b409b839d034e 0x141e480068017 0x1609780018002 0x1e03881a501bd))))) (q (q (q (q (w 0x1952006c05d07b9 0x16c0294015800a 0x76c0bb4017803e 0x6e0388283015a) (w 0xf0c00780a30309 0x174006812d019a 0x6c00c81e50182 0x1c405b8117000e)) (q (w 0x178a003c0150002 0x191c08b821301b2 0x400a8011000e 0x1dac0c380b4800f) (w 0xec41e583450032 0x1fa43188283019a 0x182420180b9000e 0x400880050c96))) (q (q (w 0x22003c02b002a 0x140008007002e 0x140a38014800b 0x26c42580ae800f) (w 0x100c05983ca8013 0x36015864b0022 0x213401680f3015d 0xd14034800c801f)) (q (w 0x1c405b80070012 0x5400183b10132 0x2ba001c001000a 0xeba003c29d0de2) (w 0xe2c20d839b0116 0x4001827b013a 0x7b403880050056 0x43c005400d802a)))) (q (q (w 0x264426826303ce 0x128c10e80128017 0x254086800f0a16 0x9ec00380af0536) (w 0x941b080090016 0x540028003001a 0x5ac000802b00e2 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h52 h56 h58 h60 h63 h64 h92 h109 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1003,(R u60 Z2237 60),(R Z4015 u62 62)⟩,⟨(R u71 Z362 71),(R u121 Z1271 121),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4139 u63 63)⟩,⟨Z545,Z1551,(R u57 Z3013 57),Z545⟩,⟨(R u65 Z851 65),(R (R Z1843 u52 52) u164 164),Z3908,(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1075 u69 69) u117 117),(R u109 (R u101 Z2304 101) 109),Z4039⟩,⟨Z440,(R (R Z1338 u92 92) u122 122),(R (R Z2619 u52 52) u179 179),Z440⟩,⟨Z605,Z1594,Z3319,Z605⟩,⟨Z881,(R u37 (R u7 Z1974 7) 37),Z3941,Z881⟩⟩,⟨⟨Z155,(R u71 Z1161 71),Z2368,(R Z4063 u62 62)⟩,⟨Z469,(R Z1393 u123 123),(R u56 Z2766 56),Z469⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z3469,(R u71 Z733 71)⟩,⟨Z907,(R u121 Z2106 121),Z3961,Z907⟩⟩,⟨⟨Z261,Z1219,Z2472,(R Z4101 u63 63)⟩,⟨Z491,Z1531,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z491⟩,⟨Z791,(R (R Z1760 u97 97) u102 102),Z3690,Z791⟩,⟨Z948,(R Z2191 u171 171),Z3983,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1018 u92 92),Z2251,(R Z4019 u32 32)⟩,⟨(R u71 Z368 71),(R u121 Z1279 121),Z2573,(R Z4145 u62 62)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1577 u32 32) u63 63),Z3204,(R (R Z570 u28 28) u140 140)⟩,⟨Z865,Z1856,Z3917,Z865⟩⟩,⟨⟨(R u65 Z69 65),Z1118,(R u109 (R u101 Z2317 101) 109),Z4044⟩,⟨Z446,(R (R Z1362 u28 28) u155 155),(R Z2644 u123 123),Z446⟩,⟨(R Z646 u69 69),Z1600,Z3325,(R Z646 u69 69)⟩,⟨Z885,(R Z2033 u48 48),(R Z3945 u32 32),Z885⟩⟩,⟨⟨Z161,(R u71 Z1169 71),(R u109 Z2409 109),(R Z4068 u32 32)⟩,⟨Z477,(R (R Z1471 u30 30) u157 157),(R (R (R Z2803 u102 102) u117 117) u120 120),Z477⟩,⟨(R u71 Z742 71),Z1726,Z3506,(R u71 Z742 71)⟩,⟨Z912,(R (R Z2140 u58 58) u170 170),(R Z3965 u32 32),Z912⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1231 u120 120),(R Z2486 u128 128),(R Z4107 u48 48)⟩,⟨Z499,Z1536,(R u57 Z2924 57),Z499⟩,⟨Z798,Z1773,Z3825,Z798⟩,⟨Z961,(R Z2217 u123 123),Z3991,Z961⟩⟩⟩,⟨⟨⟨Z35,(R Z1022 u92 92),Z2258,Z4025⟩,⟨(R u1 Z389 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2588 u122 122),(R (R Z4151 u48 48) u62 62)⟩,⟨Z577,Z1583,(R (R Z3208 u125 125) u128 128),Z577⟩,⟨Z871,(R u37 Z1873 37),(R Z3926 u48 48),Z871⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1129,Z2347,(R Z4050 u32 32)⟩,⟨Z452,(R (R Z1366 u28 28) u155 155),Z2683,Z452⟩,⟨Z699,(R Z1653 u92 92),Z3352,Z699⟩,⟨Z894,Z2064,Z3951,Z894⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2415,(R Z4073 u32 32)⟩,⟨Z481,(R Z1495 u125 125),(R u56 Z2813 56),Z481⟩,⟨(R u71 Z751 71),Z1732,Z3635,(R u71 Z751 71)⟩,⟨Z922,Z2154,Z3971,Z922⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1244 57),(R u57 Z2497 57),Z4114⟩,⟨Z515,Z1540,(R u57 Z2928 57),Z515⟩,⟨Z802,Z1799,Z3895,Z802⟩,⟨Z970,(R Z2222 u123 123),Z3999,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1051,Z2267,(R Z4033 u63 63)⟩,⟨(R u65 Z422 65),Z1320,Z2594,(R Z4161 u63 63)⟩,⟨(R Z596 u92 92),Z1588,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z596 u92 92)⟩,⟨Z877,(R u37 Z1912 37),(R Z3937 u63 63),Z877⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1143 7),(R u109 Z2361 109),Z4057⟩,⟨Z456,(R (R Z1389 u92 92) u123 123),Z2753,Z456⟩,⟨(R u7 Z719 7),(R (R Z1657 u92 92) u128 128),Z3386,(R u7 Z719 7)⟩,⟨Z902,(R u121 Z2093 121),Z3955,Z902⟩⟩,⟨⟨Z186,(R u56 Z1195 56),Z2427,Z4081⟩,⟨Z486,Z1527,(R (R (R Z2855 u103 103) u117 117) u120 120),Z486⟩,⟨(R (R Z782 u32 32) u48 48),Z1752,Z3651,(R (R Z782 u32 32) u48 48)⟩,⟨Z938,(R Z2167 u122 122),(R Z3978 u62 62),Z938⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R u121 Z2523 121),(R Z4130 u63 63)⟩,⟨Z529,Z1544,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z529⟩,⟨(R u65 Z840 65),Z1818,Z3902,(R u65 Z840 65)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2227,Z4008,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1008,(R u60 Z2239 60),(R Z4016 u63 63)⟩,⟨(R u71 Z365 71),(R u121 Z1274 121),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4140 u48 48)⟩,⟨Z546,Z1553,(R u57 Z3014 57),Z546⟩,⟨(R u65 Z854 65),(R (R Z1844 u52 52) u164 164),(R Z3909 u32 32),(R u65 Z854 65)⟩⟩,⟨⟨(R u65 Z65 65),Z1076,(R u109 (R u101 Z2307 101) 109),Z4041⟩,⟨Z441,(R Z1339 u122 122),Z2627,Z441⟩,⟨(R (R Z621 u5 5) u45 45),Z1595,Z3321,(R (R Z621 u5 5) u45 45)⟩,⟨Z882,Z2011,Z3942,Z882⟩⟩,⟨⟨Z157,(R u71 Z1163 71),Z2371,(R Z4064 u63 63)⟩,⟨Z470,Z1447,Z2772,Z470⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z3488,(R u71 Z736 71)⟩,⟨Z908,(R u121 (R u109 Z2109 109) 121),Z3962,Z908⟩⟩,⟨⟨Z264,Z1220,(R Z2482 u128 128),Z4103⟩,⟨Z493,Z1533,(R u57 Z2920 57),Z493⟩,⟨Z794,(R (R Z1761 u97 97) u102 102),Z3756,Z794⟩,⟨Z950,(R Z2193 u171 171),(R Z3984 u32 32),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1019,Z2253,Z4020⟩,⟨(R u71 Z369 71),(R u121 Z1280 121),Z2579,(R Z4146 u63 63)⟩,⟨(R (R Z571 u28 28) u140 140),Z1580,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z571 u28 28) u140 140)⟩,⟨Z866,Z1865,Z3922,Z866⟩⟩,⟨⟨(R u65 Z70 65),Z1120,(R u109 (R u101 Z2320 101) 109),Z4045⟩,⟨Z447,(R (R Z1363 u28 28) u155 155),(R Z2646 u123 123),Z447⟩,⟨Z652,Z1634,Z3327,Z652⟩,⟨Z889,Z2055,Z3946,Z889⟩⟩,⟨⟨Z162,(R u71 Z1171 71),(R u109 Z2411 109),(R Z4070 u32 32)⟩,⟨Z478,(R (R Z1472 u30 30) u157 157),Z2806,Z478⟩,⟨(R u71 Z745 71),Z1727,Z3610,(R u71 Z745 71)⟩,⟨Z916,(R (R Z2141 u58 58) u170 170),Z3966,Z916⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1235,(R Z2487 u128 128),Z4108⟩,⟨Z503,Z1537,(R u57 Z2925 57),Z503⟩,⟨Z799,Z1787,Z3854,Z799⟩,⟨Z964,(R Z2219 u123 123),(R Z3992 u48 48),Z964⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1027,Z2260,Z4026⟩,⟨(R Z410 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2589 u122 122),(R (R Z4152 u48 48) u63 63)⟩,⟨(R Z593 u92 92),Z1584,(R (R Z3209 u122 122) u125 125),(R Z593 u92 92)⟩,⟨Z873,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3928,Z873⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1135 7),(R u109 Z2356 109),Z4053⟩,⟨Z453,(R Z1367 u155 155),Z2689,Z453⟩,⟨Z701,(R (R Z1654 u92 92) u128 128),Z3382,Z701⟩,⟨Z895,(R u57 Z2067 57),Z3952,Z895⟩⟩,⟨⟨Z181,Z1182,Z2418,(R Z4074 u32 32)⟩,⟨Z482,(R Z1496 u125 125),Z2819,Z482⟩,⟨Z758,Z1734,Z3641,Z758⟩,⟨Z926,Z2161,Z3972,Z926⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),(R u57 Z2499 57),Z4116⟩,⟨Z522,Z1541,(R u121 Z2942 121),Z522⟩,⟨Z803,(R (R Z1813 u97 97) u103 103),Z3896,Z803⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2223,Z4000,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1054,(R Z2273 u124 124),Z4034⟩,⟨(R u65 Z424 65),Z1331,(R (R Z2615 u52 52) u179 179),(R (R Z4167 u62 62) u63 63)⟩,⟨(R Z597 u92 92),Z1589,(R (R Z3262 u123 123) u128 128),(R Z597 u92 92)⟩,⟨Z878,(R u37 (R u7 Z1962 7) 37),(R Z3938 u63 63),Z878⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1146 7),(R u109 Z2362 109),(R Z4058 u48 48)⟩,⟨Z458,(R (R Z1390 u92 92) u123 123),(R u56 Z2754 56),Z458⟩,⟨(R u7 Z722 7),(R (R Z1658 u92 92) u128 128),Z3390,(R u7 Z722 7)⟩,⟨Z904,(R u121 (R u109 Z2096 109) 121),(R Z3958 u62 62),Z904⟩⟩,⟨⟨Z187,(R u56 Z1201 56),Z2462,Z4087⟩,⟨Z487,Z1528,(R (R (R Z2856 u103 103) u117 117) u120 120),Z487⟩,⟨Z787,Z1753,Z3663,Z787⟩,⟨Z940,(R Z2168 u122 122),(R Z3979 u63 63),Z940⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u121 Z1265 121),(R u121 Z2529 121),Z4132⟩,⟨Z535,Z1545,(R u60 (R u57 Z3001 57) 60),Z535⟩,⟨(R u65 Z843 65),Z1822,Z3903,(R u65 Z843 65)⟩,⟨Z997,(R u60 Z2231 60),Z4009,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1012,(R u60 Z2243 60),Z4017⟩,⟨(R u71 Z366 71),(R u121 Z1276 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4141⟩,⟨Z548,Z1564,(R u57 Z3015 57),Z548⟩,⟨Z859,Z1845,(R Z3910 u32 32),Z859⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1100 u30 30) u150 150),(R u109 (R u101 Z2311 101) 109),Z4042⟩,⟨Z443,(R (R Z1340 u92 92) u122 122),(R Z2641 u123 123),Z443⟩,⟨Z631,Z1597,Z3322,Z631⟩,⟨Z883,(R u56 Z2023 56),Z3943,Z883⟩⟩,⟨⟨Z158,(R u71 Z1165 71),Z2374,(R Z4065 u32 32)⟩,⟨Z472,(R (R Z1468 u30 30) u157 157),Z2797,Z472⟩,⟨(R u71 Z739 71),Z1712,Z3495,(R u71 Z739 71)⟩,⟨Z909,Z2117,Z3963,Z909⟩⟩,⟨⟨Z287,Z1222,(R Z2484 u128 128),Z4105⟩,⟨Z496,Z1534,(R u57 Z2921 57),Z496⟩,⟨Z796,(R (R Z1763 u97 97) u102 102),Z3820,Z796⟩,⟨Z952,(R Z2194 u171 171),Z3988,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1020 u92 92),Z2254,Z4022⟩,⟨Z386,Z1288,Z2580,(R Z4147 u48 48)⟩,⟨(R (R Z572 u28 28) u140 140),Z1581,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z572 u28 28) u140 140)⟩,⟨Z868,Z1866,Z3924,Z868⟩⟩,⟨⟨(R u65 Z71 65),Z1123,(R (R u109 Z2325 109) u125 125),(R Z4048 u62 62)⟩,⟨Z450,(R (R Z1364 u28 28) u155 155),Z2676,Z450⟩,⟨Z690,Z1635,Z3328,Z690⟩,⟨Z891,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3948,Z891⟩⟩,⟨⟨Z163,(R u71 Z1172 71),(R u109 Z2412 109),(R Z4071 u32 32)⟩,⟨Z479,Z1474,(R u56 Z2807 56),Z479⟩,⟨(R u71 Z748 71),Z1728,Z3613,(R u71 Z748 71)⟩,⟨Z917,(R (R Z2142 u58 58) u170 170),Z3968,Z917⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1239 57),(R u57 Z2490 57),(R Z4112 u62 62)⟩,⟨Z509,Z1538,(R u57 Z2926 57),Z509⟩,⟨Z800,Z1788,Z3866,Z800⟩,⟨Z966,(R Z2220 u123 123),(R Z3997 u62 62),Z966⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1028,Z2262,(R Z4027 u48 48)⟩,⟨(R u65 Z415 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2591 u122 122),(R Z4156 u62 62)⟩,⟨Z594,Z1585,(R (R (R Z3258 u123 123) u125 125) u128 128),Z594⟩,⟨Z875,(R u37 Z1910 37),(R Z3935 u62 62),Z875⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1139 7),(R u109 Z2358 109),Z4054⟩,⟨Z454,Z1378,(R (R Z2694 u120 120) u124 124),Z454⟩,⟨Z702,(R (R Z1655 u92 92) u128 128),Z3384,Z702⟩,⟨Z899,(R u57 Z2074 57),(R Z3953 u48 48),Z899⟩⟩,⟨⟨Z183,Z1183,(R u109 Z2420 109),(R (R Z4077 u32 32) u62 62)⟩,⟨Z483,(R Z1497 u125 125),(R Z2832 u63 63),Z483⟩,⟨Z759,Z1735,Z3644,Z759⟩,⟨Z932,(R Z2164 u122 122),(R Z3973 u48 48),Z932⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),(R u57 Z2503 57),(R Z4118 u48 48)⟩,⟨Z525,Z1542,(R u121 Z2943 121),Z525⟩,⟨Z804,(R (R Z1814 u97 97) u103 103),Z3897,Z804⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2225,Z4001,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1072 u69 69) u117 117),(R Z2274 u124 124),(R Z4035 u32 32)⟩,⟨(R u65 Z430 65),(R (R Z1336 u92 92) u122 122),(R (R Z2616 u52 52) u179 179),(R u65 Z430 65)⟩,⟨(R Z598 u92 92),Z1590,(R (R Z3263 u123 123) u125 125),(R Z598 u92 92)⟩,⟨Z879,(R u37 (R u7 Z1971 7) 37),Z3939,Z879⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1148 7),(R u109 Z2365 109),Z4059⟩,⟨Z459,(R (R Z1391 u92 92) u123 123),Z2760,Z459⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z3427,(R u7 Z723 7)⟩,⟨Z905,(R u121 Z2100 121),(R Z3959 u63 63),Z905⟩⟩,⟨⟨Z188,Z1210,Z2465,(R Z4089 u48 48)⟩,⟨Z488,Z1529,(R u56 Z2862 56),Z488⟩,⟨Z788,Z1754,Z3665,Z788⟩,⟨Z943,(R Z2169 u122 122),Z3981,Z943⟩⟩,⟨⟨Z334,(R u121 Z1268 121),Z2541,(R Z4133 u48 48)⟩,⟨Z540,Z1546,(R u60 (R u57 Z3002 57) 60),Z540⟩,⟨(R u65 Z845 65),(R (R Z1839 u52 52) u164 164),Z3904,(R u65 Z845 65)⟩,⟨Z999,Z2232,(R Z4010 u48 48),Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1017 u92 92),Z2250,Z4018⟩,⟨(R u71 Z367 71),(R u121 Z1277 121),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4142⟩,⟨(R (R Z569 u28 28) u140 140),Z1565,(R u57 Z3123 57),(R (R Z569 u28 28) u140 140)⟩,⟨Z864,Z1855,Z3916,Z864⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1102 u30 30) u150 150),(R u109 (R u101 Z2313 101) 109),(R Z4043 u48 48)⟩,⟨Z444,Z1341,(R Z2642 u123 123),Z444⟩,⟨(R u109 Z635 109),Z1598,Z3323,(R u109 Z635 109)⟩,⟨Z884,(R u56 Z2030 56),Z3944,Z884⟩⟩,⟨⟨Z160,(R u71 Z1167 71),Z2382,(R Z4067 u32 32)⟩,⟨Z476,(R (R Z1469 u30 30) u157 157),(R (R (R Z2802 u102 102) u117 117) u120 120),Z476⟩,⟨(R u71 Z740 71),Z1723,Z3500,(R u71 Z740 71)⟩,⟨Z910,(R (R Z2138 u58 58) u170 170),Z3964,Z910⟩⟩,⟨⟨Z290,Z1225,(R Z2485 u128 128),Z4106⟩,⟨Z497,Z1535,(R u57 Z2922 57),Z497⟩,⟨Z797,Z1765,Z3823,Z797⟩,⟨Z958,(R Z2195 u171 171),Z3990,Z958⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z1021 u92 92),Z2256,Z4023⟩,⟨Z387,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2586,(R Z4148 u48 48)⟩,⟨Z576,Z1582,(R (R (R Z3207 u122 122) u125 125) u128 128),Z576⟩,⟨Z869,Z1868,(R Z3925 u48 48),Z869⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1128,Z2329,(R Z4049 u63 63)⟩,⟨Z451,(R (R Z1365 u28 28) u155 155),Z2677,Z451⟩,⟨Z697,Z1646,Z3351,Z697⟩,⟨Z892,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3949,Z892⟩⟩,⟨⟨Z178,(R u71 Z1174 71),Z2414,(R (R Z4072 u32 32) u48 48)⟩,⟨Z480,Z1476,(R u56 Z2810 56),Z480⟩,⟨(R u71 Z749 71),Z1729,Z3632,(R u71 Z749 71)⟩,⟨Z919,Z2145,Z3969,Z919⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),(R u57 Z2493 57),(R Z4113 u63 63)⟩,⟨Z512,Z1539,(R u57 Z2927 57),Z512⟩,⟨Z801,Z1791,Z3868,Z801⟩,⟨Z969,(R Z2221 u123 123),(R Z3998 u63 63),Z969⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1032,Z2264,(R Z4032 u62 62)⟩,⟨(R u65 Z418 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2592 u122 122),(R Z4157 u63 63)⟩,⟨(R Z595 u92 92),Z1586,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z595 u92 92)⟩,⟨Z876,(R u37 Z1911 37),(R Z3936 u62 62),Z876⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1141 7),(R u109 Z2359 109),Z4056⟩,⟨Z455,Z1384,(R Z2722 u181 181),Z455⟩,⟨Z704,(R Z1656 u128 128),Z3385,Z704⟩,⟨Z901,(R u57 Z2080 57),Z3954,Z901⟩⟩,⟨⟨Z184,(R u56 Z1189 56),(R u109 Z2424 109),(R (R Z4078 u32 32) u63 63)⟩,⟨Z484,(R Z1498 u125 125),Z2850,Z484⟩,⟨Z769,Z1737,Z3645,Z769⟩,⟨Z935,(R Z2166 u122 122),Z3974,Z935⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1250 57),(R u121 Z2516 121),(R Z4128 u62 62)⟩,⟨Z526,Z1543,(R u121 Z2944 121),Z526⟩,⟨Z805,(R (R Z1817 u97 97) u103 103),Z3898,Z805⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u60 Z2226 60),(R Z4002 u32 32),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1073 u69 69) u117 117),(R Z2275 u124 124),Z4038⟩,⟨(R u65 Z431 65),(R (R Z1337 u92 92) u122 122),(R (R Z2618 u52 52) u179 179),(R u65 Z431 65)⟩,⟨Z599,Z1592,Z3317,Z599⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z3940,Z880⟩⟩,⟨⟨Z141,(R u71 Z1158 71),Z2367,Z4060⟩,⟨Z460,(R (R Z1392 u92 92) u123 123),(R u56 Z2765 56),Z460⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),Z3445,(R u7 Z725 7)⟩,⟨Z906,(R u121 (R u109 Z2102 109) 121),Z3960,Z906⟩⟩,⟨⟨Z189,Z1213,Z2468,(R Z4099 u62 62)⟩,⟨Z490,Z1530,(R u56 Z2863 56),Z490⟩,⟨Z790,Z1758,Z3670,Z790⟩,⟨Z947,Z2170,Z3982,Z947⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1270 121),Z2560,(R Z4138 u62 62)⟩,⟨Z541,Z1547,(R u60 (R u57 Z3003 57) 60),Z541⟩,⟨(R u65 Z849 65),(R (R Z1842 u52 52) u164 164),Z3906,(R u65 Z849 65)⟩,⟨Z1002,(R u60 Z2233 60),Z4011,Z1002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
