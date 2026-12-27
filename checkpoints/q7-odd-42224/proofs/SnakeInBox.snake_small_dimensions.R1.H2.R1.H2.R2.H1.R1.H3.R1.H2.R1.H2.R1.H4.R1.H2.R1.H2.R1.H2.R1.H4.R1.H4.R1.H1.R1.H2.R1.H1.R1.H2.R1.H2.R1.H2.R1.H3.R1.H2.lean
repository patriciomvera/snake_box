import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2401725 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16980074653) (lf 15638257893) (lf 3178833)) (node (lf 3288473609) (lf 5436448781) (lf 8855513644349823500462) (lf 3539327)) (node (lf 4228112407) (lf 8191327264458147414166) (lf 8523833435) (lf 138548935098396)) (node (lf 32438613270563) (lf 140202699612319) (lf 3260687) (lf 15436636262))) (node (node (lf 4630618117) (lf 680003) (lf 16040943787) (lf 3211615)) (node (lf 15944596496389) (lf 909391) (lf 132507192107217) (lf 1695879)) (node (lf 11208532131) (lf 15101272277) (lf 1711438235534458972) (lf 17046683688)) (node (lf 7449468971) (lf 123709823844560) (lf 3440927) (lf 15436734566))) (node (node (lf 1368199) (lf 14295801989) (lf 139104396091627) (lf 3424615)) (node (lf 47830433718291) (lf 1728595) (lf 13651140118577370775602) (lf 17046757502)) (node (lf 6778298373) (lf 68725987057749) (lf 140204511707358) (lf 548918)) (node (lf 483379) (lf 59930162274341) (lf 3522861) (lf 126458199326806))) (node (node (lf 9887797121271134814221) (lf 15637979273) (lf 62129856929895) (lf 3539315)) (node (lf 50031738707987) (lf 12544182333624451366932) (lf 2089207) (lf 16912449560)) (node (lf 95668720124038) (lf 139103322218653) (lf 3449251) (lf 117660227125306)) (node (lf 34638307581975) (lf 108203214755541699262988326) (lf 3440955) (lf 138554572243056)))) (node (node (node (lf 1597573) (lf 16979959965) (lf 1908967) (lf 3391829)) (node (lf 14026940553) (lf 7315628109) (lf 62129856946225) (lf 10469212167)) (node (lf 14966579355) (lf 9076798001593970114710) (lf 17114833147) (lf 12482723880)) (node (lf 10994736881380318601250) (lf 70925010313249) (lf 3211543) (lf 16913031292))) (node (node (lf 11074084997) (lf 1728707) (lf 68726792478821) (lf 3440993)) (node (lf 46730922074117) (lf 1958095) (lf 132507124957392) (lf 14362402902)) (node (lf 1351717) (lf 6376104027) (lf 70927023726655) (lf 13087637548)) (node (lf 16040452267) (lf 6778806307) (lf 3211559) (lf 16913129596))) (node (node (lf 22541666230281) (lf 1630279) (lf 139104396091621) (lf 3178857)) (node (lf 47832447049751) (lf 6107619411) (lf 2056419) (lf 442392)) (node (lf 125355869642914) (lf 68725718556749) (lf 70927023743073) (lf 14362001462)) (node (lf 3691405347) (lf 13134568224772871192612) (lf 3391797) (lf 125359358771296))) (node (node (lf 1187975) (lf 1044953874094915720) (lf 69826572574767) (lf 3219847)) (node (lf 51129505521691) (lf 990910679573217476) (lf 17114783959) (lf 10469425180)) (node (lf 26940786663433) (lf 53332690034775) (lf 3547567) (lf 131953878499386)) (node (lf 11437512784544503578646) (lf 9076870068535266394278) (lf 3547567) (lf 11437512784544503578646)))) (node (node (node (lf 1597587) (lf 69823216705583) (lf 1974505) (lf 3539285)) (node (lf 82814444134824463330082835) (lf 15906513101) (lf 70926084186161) (lf 11543085063)) (node (lf 18143888220177) (lf 53332287348761) (lf 17114816747) (lf 1695784)) (node (lf 11068532859376786292772) (lf 106390194929471084095537184) (lf 3490073) (lf 14228774996))) (node (node (lf 13221666949) (lf 46734412128261) (lf 62129722662989) (lf 3375461)) (node (lf 5704491029) (lf 12396644407632502292496) (lf 974931) (lf 15301927012)) (node (lf 6778298403) (lf 1810525) (lf 115457138711704186634747966) (lf 117659287601196)) (node (lf 26941055115281) (lf 15772459235) (lf 3457321) (lf 123159530176596))) (node (node (lf 79174032212100) (lf 8486466157489704943750) (lf 132507057627309) (lf 3375473)) (node (lf 10330573015638421454868) (lf 14295916691) (lf 1126035161941164210) (lf 647192)) (node (lf 30239321546787) (lf 139103322218715) (lf 3187075) (lf 16107044918)) (node (lf 12550824099) (lf 1044961022799544484) (lf 3522869) (lf 139653010145376))) (node (node (lf 1433735) (lf 1794253) (lf 110621361574202983892762670) (lf 3441021)) (node (lf 10478164980977407000588) (lf 1761367) (lf 1908953) (lf 10469629980)) (node (lf 57727112224777) (lf 69825498701855) (lf 3227913) (lf 14228676692)) (node (lf 11585104751532957909034) (lf 9076870067985174806694) (lf 3227975) (lf 11585104751532957909034)))) (node (node (node (lf 872488965) (lf 11732412989545260630046) (lf 7449960491) (lf 3473751)) (node (lf 46730922074131) (lf 8707854109071898083468) (lf 111225344864161882050265136) (lf 12482723847)) (node (lf 1335331) (lf 14564384981) (lf 14020102025499227553884) (lf 15301640232)) (node (lf 3288719399) (lf 123709890961617) (lf 3326235) (lf 15034081376))) (node (node (lf 319495) (lf 11953940561512599404548) (lf 62129722466349) (lf 3506533)) (node (lf 116558702747794) (lf 16175079633) (lf 1007667) (lf 16107233392)) (node (lf 2751766533) (lf 68725718605909) (lf 115457101795695841518534718) (lf 131952938975276)) (node (lf 11215841098488869093392) (lf 57731139264581) (lf 3244331) (lf 138552693194836))) (node (node (lf 42333143932933) (lf 15638077639) (lf 139104127393965) (lf 3482023)) (node (lf 32437673631771) (lf 51133264076869) (lf 8523800631) (lf 15033171992)) (node (lf 56628540137507) (lf 139103322218709) (lf 3293443) (lf 13087752250)) (node (lf 169328146415636) (lf 57731273252903) (lf 3473719) (lf 139653278580836))) (node (node (lf 1140957193) (lf 1053962173398220994) (lf 140203907735727) (lf 3359103)) (node (lf 6375612447) (lf 103367511405016791359471638) (lf 8389615723) (lf 123155772080156)) (node (lf 10920940892388331929608) (lf 140202833862875) (lf 3326221) (lf 15033983072)) (node (lf 1532077) (lf 62129454243881) (lf 3244363) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 1417373) (lf 15638257893) (lf 3244369)) (node (lf 5435957257) (lf 6241755205) (lf 9372026984762365821102) (lf 3211649)) (node (lf 6375596055) (lf 9076798002144061571222) (lf 8523833403) (lf 139648446742556)) (node (lf 58826892337187) (lf 8265145767599913156766) (lf 3293455) (lf 16107044931))) (node (node (lf 2483200005) (lf 811075) (lf 1941613) (lf 3318163)) (node (lf 1946361877) (lf 1712335) (lf 132507057856721) (lf 14227767303)) (node (lf 12013838499) (lf 15101272277) (lf 16980484317) (lf 11543167020)) (node (lf 4228243495) (lf 1859683) (lf 3178785) (lf 16107044943))) (node (node (lf 1630343) (lf 15369543813) (lf 139104127639781) (lf 3457383)) (node (lf 30238650343447) (lf 5839167571) (lf 2056439) (lf 10469212184)) (node (lf 125905692565667) (lf 53332555767837) (lf 140204243271902) (lf 647222)) (node (lf 417827) (lf 13134568226422340206660) (lf 3178801) (lf 131955757547606))) (node (node (lf 918828892453707908) (lf 1044953874766020804) (lf 69826572574827) (lf 3252619)) (node (lf 10404368998033204142098) (lf 12544200348022960848916) (lf 2023655) (lf 17046683672)) (node (lf 126455515504774) (lf 139103053717709) (lf 3457285) (lf 123157785346106)) (node (lf 65425170161703) (lf 108203214782563847118569510) (lf 3277119) (lf 139654083887216)))) (node (node (node (lf 1204359) (lf 34638576148527) (lf 16175145189) (lf 3424597)) (node (lf 114358941221000) (lf 100344827939109294114897932) (lf 62129856913489) (lf 10470088732)) (node (lf 14966579351) (lf 1777753) (lf 16980599019) (lf 548904)) (node (lf 129205167022243) (lf 70925010280481) (lf 3277079) (lf 17046683715))) (node (node (lf 13221568645) (lf 1859779) (lf 59930565189677) (lf 3490145)) (node (lf 5704458261) (lf 1712209) (lf 132506990739664) (lf 15033171975)) (node (lf 24741763391523) (lf 104576584825608357357961242) (lf 69827243532351) (lf 11543371820)) (node (lf 16040452263) (lf 7181492323) (lf 3227943) (lf 17046683727))) (node (node (lf 9739988966106397196292) (lf 12027664488512300269574) (lf 132507057823949) (lf 3211631)) (node (lf 84023517546408279781031942) (lf 5839151123) (lf 2056403) (lf 12482723864)) (node (lf 125355399856260) (lf 68725718556701) (lf 70926889525345) (lf 15033172022)) (node (lf 3691405331) (lf 13134568226422339960868) (lf 3424565) (lf 126458870415456))) (node (node (lf 1433745) (lf 1044953874766020744) (lf 69826438291503) (lf 3375485)) (node (lf 51129505521685) (lf 990910679573217428) (lf 16577781975) (lf 102265050841116)) (node (lf 57727649128487) (lf 69825498701915) (lf 3383707) (lf 138550948364346)) (node (lf 11437512780695877238806) (lf 8781695141208057757862) (lf 3178821) (lf 11437512780695877238806)))) (node (node (node (lf 1597603) (lf 69823216705567) (lf 1925227) (lf 3359063)) (node (lf 10134659219) (lf 14832738501) (lf 62129454063665) (lf 11543830572)) (node (lf 53328528777241) (lf 53332287332377) (lf 17114816731) (lf 14227767336)) (node (lf 11068532859376786243596) (lf 106390194929471083827036192) (lf 3522841) (lf 14362001487))) (node (node (lf 13221798021) (lf 55530505150469) (lf 62129722662957) (lf 3391845)) (node (lf 5704425477) (lf 12396716465226540220432) (lf 974899) (lf 15435874311)) (node (lf 3020234789) (lf 53332555817045) (lf 115457138711704186634616894) (lf 123156845821996)) (node (lf 62125695672361) (lf 15504007331) (lf 3506473) (lf 125358553464916))) (node (node (lf 1155085) (lf 14564253893) (lf 139104127590605) (lf 3408241)) (node (lf 10330573011789929414664) (lf 14430134419) (lf 2023543) (lf 1695768)) (node (lf 56627600613411) (lf 123709890977949) (lf 3195139) (lf 16912449590)) (node (lf 12550824083) (lf 1062977070777794724) (lf 3359031) (lf 126459138850916))) (node (node (lf 1695903) (lf 1925325) (lf 132507192090855) (lf 3473789)) (node (lf 10478164982626875768844) (lf 47834326425623) (lf 16510681304) (lf 13892812828)) (node (lf 10920940892388331929636) (lf 69825364451415) (lf 3178765) (lf 14362001475)) (node (lf 11585104751532957909018) (lf 1908841) (lf 3342663) (lf 11585104751532957909018)))) (node (node (node (lf 1409359877) (lf 11732696719070832476190) (lf 16040960235) (lf 3490135)) (node (lf 1946329107) (lf 663631) (lf 111225898279995991998988336) (lf 12483354682)) (node (lf 2617548835) (lf 15101272279) (lf 1711438235534573676) (lf 15435874344)) (node (lf 4228259887) (lf 1013431976714764496) (lf 3440925) (lf 15301640271))) (node (node (lf 581639) (lf 14295867589) (lf 68726792429645) (lf 3539301)) (node (lf 116558702747780) (lf 15101206673) (lf 811091) (lf 16912449543)) (node (lf 6778331173) (lf 51133398294557) (lf 1148555360443678942) (lf 138550008840236)) (node (lf 11216124826914795126800) (lf 59930162520133) (lf 3309867) (lf 139652204838996))) (node (node (lf 42334217805837) (lf 14564253833) (lf 8855504637150434525356) (lf 3359091)) (node (lf 32437539397651) (lf 51132995510293) (lf 7986798679) (lf 15301640216)) (node (lf 56628540203047) (lf 123709890928797) (lf 3326211) (lf 12482895930)) (node (lf 169328146415636) (lf 61029808136231) (lf 3506487) (lf 131956831289446))) (node (node (lf 2214731789) (lf 1679437) (lf 140203773485287) (lf 3383707)) (node (lf 2080595991) (lf 103367511432038939215052822) (lf 8389615707) (lf 125354795368476)) (node (lf 10920940892388331913224) (lf 140202833862871) (lf 3162383) (lf 15301640259)) (node (lf 1532061) (lf 62129454227497) (lf 3293515) (lf 1532061))))) (node (node (node (node (lf 1204357) (lf 2072749) (lf 16175145191) (lf 3342673)) (node (lf 5436088337) (lf 7315497029) (lf 9372022478413690945710) (lf 196615)) (node (lf 6375858207) (lf 9076770979996205891734) (lf 8255266875) (lf 11543085096)) (node (lf 58827831877675) (lf 1843297) (lf 3326223) (lf 16107724912))) (node (node (lf 78582687194285503361908741) (lf 1614019) (lf 62129722712165) (lf 3375457)) (node (lf 46731190542357) (lf 1695943) (lf 1085498367919587536) (lf 14228185172)) (node (lf 11476983971) (lf 1777877) (lf 139105000063196) (lf 102266124582956)) (node (lf 7449468967) (lf 6913040483) (lf 3211553) (lf 16107823216))) (node (node (lf 1122313) (lf 125908377182341) (lf 130307900350637) (lf 3506535)) (node (lf 47832447000599) (lf 6107603027) (lf 2023651) (lf 327704)) (node (lf 125905692565637) (lf 68725987057741) (lf 70927023841393) (lf 1695798)) (node (lf 417811) (lf 13134568226422340206628) (lf 3309873) (lf 138552827412566))) (node (node (lf 385041) (lf 972891882010476680) (lf 69826572574823) (lf 3449251)) (node (lf 981871590655615122) (lf 12544200349672429617172) (lf 2023639) (lf 10469310492)) (node (lf 22542605918217) (lf 139103053717661) (lf 3482023) (lf 125356808634426)) (node (lf 11437260579116744491030) (lf 108203214782563297027211302) (lf 3326271) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 34638576148511) (lf 16175145189) (lf 3473749)) (node (lf 1543675923) (lf 14027432133) (lf 62129856913457) (lf 327687)) (node (lf 18144022470681) (lf 53332287348821) (lf 16980599003) (lf 1597480)) (node (lf 1417261) (lf 106390194929471084095537232) (lf 3375385) (lf 17047249022))) (node (node (lf 11074117765) (lf 1613893) (lf 68726792478765) (lf 3514795)) (node (lf 1946329093) (lf 62128917192781) (lf 1007735) (lf 15033491552)) (node (lf 2751766563) (lf 14967087323) (lf 69826438225983) (lf 13892943916)) (node (lf 62125695688749) (lf 6913024035) (lf 3375401) (lf 17047347326))) (node (node (lf 9740061023700435124228) (lf 12027736546106338197510) (lf 132507057823917) (lf 3285391)) (node (lf 86871553228934) (lf 14430150867) (lf 1859795) (lf 548888)) (node (lf 125355869642884) (lf 68725718491165) (lf 1729453183866896480) (lf 15301640246)) (node (lf 3959840803) (lf 1062977070778040516) (lf 3473717) (lf 131956428636256))) (node (node (lf 1695889) (lf 1044953874766004360) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 51129505521677) (lf 972894631594852500) (lf 2023657) (lf 10469531676)) (node (lf 57727112241161) (lf 69825498701911) (lf 3178761) (lf 139650460008506)) (node (lf 11437512784544503480342) (lf 9076843046387410583718) (lf 3227973) (lf 11437512784544503480342)))) (node (node (node (lf 873787397950718084) (lf 69823216672815) (lf 7449976939) (lf 3408215)) (node (lf 1220629) (lf 15906480325) (lf 111225898279995991999184976) (lf 442375)) (node (lf 53328528744465) (lf 123709622509781) (lf 17114816699) (lf 14362001448)) (node (lf 130303739076749) (lf 106390194929469984315408416) (lf 3195163) (lf 14362992726))) (node (node (lf 73735) (lf 55531042021381) (lf 68727060930637) (lf 3424613)) (node (lf 117108525670547) (lf 15101206733) (lf 1007715) (lf 15436144742)) (node (lf 24741763391493) (lf 68725987057755) (lf 115457138711704186097745982) (lf 125355869110316)) (node (lf 62125695672337) (lf 15772442787) (lf 3522857) (lf 126458065109076))) (node (node (lf 24740957921293) (lf 15637995717) (lf 139104127590573) (lf 3441009)) (node (lf 10330573015638421454856) (lf 1744981) (lf 8523800679) (lf 14227767320)) (node (lf 30239724216359) (lf 139103053766869) (lf 3227907) (lf 17046683702)) (node (lf 20669939748) (lf 1892455) (lf 3408183) (lf 131956697071716))) (node (node (lf 1695919) (lf 1794255) (lf 140203907735787) (lf 3506557)) (node (lf 2214846487) (lf 103367511432038939215151174) (lf 2056315) (lf 116558702215196)) (node (lf 89464347790445215167578120) (lf 69825364418591) (lf 3195149) (lf 14362894422)) (node (lf 11585104749883086422042) (lf 62129454243941) (lf 3162443) (lf 11585104749883086422042)))) (node (node (node (lf 2483101701) (lf 565315) (lf 15906726115) (lf 3539287)) (node (lf 46731190509587) (lf 647239) (lf 111225898279995991730552880) (lf 1597575)) (node (lf 6644097059) (lf 15101272279) (lf 1711438235534573660) (lf 16107044904)) (node (lf 7449485359) (lf 123709958095064) (lf 3490077) (lf 15302516836))) (node (node (lf 1122439) (lf 15369609413) (lf 68726792429613) (lf 3359079)) (node (lf 1237015) (lf 16174948497) (lf 811059) (lf 16912539772)) (node (lf 55528088969221) (lf 68725718605853) (lf 140204511772910) (lf 139649520484396)) (node (lf 1466419) (lf 59930430971973) (lf 3440941) (lf 123159664394326))) (node (node (lf 9887797112474236461060) (lf 14564335813) (lf 9298240007368015970476) (lf 3391859)) (node (lf 50031738724379) (lf 12544200349672429731908) (lf 7986798647) (lf 15435874328)) (node (lf 88858040197222780681601030) (lf 139103322218701) (lf 3350935) (lf 13893058618)) (node (lf 20669825044) (lf 108203214782563847118798918) (lf 3522871) (lf 138553901154406))) (node (node (lf 5435957261) (lf 5436448837) (lf 140203773485231) (lf 3408255)) (node (lf 4228112411) (lf 103367511432038389123694614) (lf 8389615675) (lf 126454307012636)) (node (lf 32438747504683) (lf 140202833862815) (lf 3211535) (lf 15302418532)) (node (lf 2072763) (lf 1621357445551800420) (lf 3342667) (lf 2072763))))) (node (node (node (node (lf 1335429) (lf 2072733) (lf 16175145191) (lf 3375445)) (node (lf 5436219409) (lf 5167947789) (lf 1974385) (lf 1105944)) (node (lf 86441664369572614550798358) (lf 9076798002144061472918) (lf 8255135803) (lf 442408)) (node (lf 10994736874783114616866) (lf 53332690051105) (lf 3358995) (lf 16912449603))) (node (node (lf 10000343173) (lf 1630403) (lf 68727060930667) (lf 3408225)) (node (lf 1677893637) (lf 1827023) (lf 132507124990184) (lf 14362001415)) (node (lf 8338730055520019054755) (lf 1843417) (lf 2089087) (lf 11543273516)) (node (lf 7449600047) (lf 7181475939) (lf 3359011) (lf 16912449615))) (node (node (lf 22541666164741) (lf 8412670172895966150788) (lf 139104127639725) (lf 3539303)) (node (lf 30238650327059) (lf 5704933395) (lf 2023635) (lf 11543085080)) (node (lf 94569074278532) (lf 68725987057693) (lf 70927023841377) (lf 14227767350)) (node (lf 3959873587) (lf 13134550210374361710628) (lf 3375413) (lf 139652339056726))) (node (node (lf 9961593105864873607174) (lf 1044949476048404616) (lf 62129856897071) (lf 3187075)) (node (lf 1286173) (lf 121510330785989) (lf 17114783975) (lf 94568469331996)) (node (lf 57727112241189) (lf 1826911) (lf 3514795) (lf 126456320278586)) (node (lf 11437512784544503578662) (lf 9076870068535266394310) (lf 3350935) (lf 11437512784544503578662)))) (node (node (node (lf 1335443) (lf 69823216705591) (lf 1908965) (lf 3490133)) (node (lf 1812127763) (lf 14832771277) (lf 62129856716849) (lf 1105960)) (node (lf 53328528793625) (lf 48934106603545) (lf 16980598971) (lf 647208)) (node (lf 59926672416811) (lf 106389051217826615441096736) (lf 3408153) (lf 14227767375))) (node (node (lf 11074183301) (lf 55531042086981) (lf 68727060930661) (lf 3539297)) (node (lf 46731190509573) (lf 62128917192721) (lf 974947) (lf 15301640199)) (node (lf 55528088969251) (lf 14967070875) (lf 115457138711704186634747998) (lf 116559775957036)) (node (lf 62125695688745) (lf 15504023779) (lf 3408169) (lf 117661971955796))) (node (node (lf 9731907717) (lf 15503909063) (lf 139104396091597) (lf 3309935)) (node (lf 13745439023113) (lf 14698586323) (lf 1728691) (lf 1597464)) (node (lf 1368103) (lf 123709890978005) (lf 3162371) (lf 15435874358)) (node (lf 3959840787) (lf 1062977070778040484) (lf 3506485) (lf 138553498501216))) (node (node (lf 1302663) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 3416479)) (node (lf 10478164982626875818004) (lf 990910679573102740) (lf 2023641) (lf 13087506460)) (node (lf 26940786647049) (lf 53332690001951) (lf 3211529) (lf 14227767363)) (node (lf 1531963) (lf 9076870068535266164902) (lf 3211591) (lf 1531963)))) (node (node (node (lf 1089541) (lf 69823216672799) (lf 7315742763) (lf 3424599)) (node (lf 1677893651) (lf 15906611405) (lf 111225898279995991999184944) (lf 1105974)) (node (lf 10625756950164884652048) (lf 14564384981) (lf 2072701) (lf 15033172008)) (node (lf 1433647) (lf 123710025212113) (lf 3244315) (lf 15033172047))) (node (node (lf 188423) (lf 11953868503918561476612) (lf 68727060930605) (lf 3457381)) (node (lf 85771907383428) (lf 16174948557) (lf 1007699) (lf 16107044871)) (node (lf 55528357437477) (lf 53332555816989) (lf 115457138711701987074490430) (lf 126455380754476)) (node (lf 62125695639569) (lf 1876069) (lf 3195179) (lf 131955623329876))) (node (node (lf 24740957888517) (lf 14564335815) (lf 130307497500845) (lf 3457393)) (node (lf 10330573015638421438472) (lf 46734814781461) (lf 8523800663) (lf 14362001432)) (node (lf 56628540153895) (lf 123709890928845) (lf 3252619) (lf 12482797626)) (node (lf 20669939732) (lf 61029942616135) (lf 3424567) (lf 138553766936676))) (node (node (lf 927837191354318982) (lf 1925339) (lf 140203907735783) (lf 3539325)) (node (lf 4228128799) (lf 103367511432038939215151126) (lf 8523849851) (lf 117658213859356)) (node (lf 10920940888539839889416) (lf 105785658228184424664121374) (lf 3244301) (lf 15033172035)) (node (lf 1126002723126591642) (lf 57731273498665) (lf 3195211) (lf 1126002723126591642)))) (node (node (node (lf 4630585349) (lf 581699) (lf 16040943843) (lf 3359067)) (node (lf 5704425491) (lf 778319) (lf 111225898279994892218925104) (lf 1105999)) (node (lf 87650737709102135901454371) (lf 1777879) (lf 1711436586065690716) (lf 16912449576)) (node (lf 4228243499) (lf 123709958062288) (lf 3522845) (lf 15435874383))) (node (node (lf 1237127) (lf 15369674949) (lf 59930162339885) (lf 3408231)) (node (lf 30238247673875) (lf 8855446076609906966672) (lf 679987) (lf 17046683655)) (node (lf 6778363941) (lf 53332555767885) (lf 140204511772894) (lf 12482723894)) (node (lf 450611) (lf 57731139018789) (lf 3457325) (lf 125358687682646))) (node (node (lf 9887797121270329483268) (lf 15638077637) (lf 1957999) (lf 3424627)) (node (lf 50029859659795) (lf 12544200349672429731860) (lf 7986667575) (lf 16107044888)) (node (lf 88859811120685952352403462) (lf 123709890863261) (lf 3416479) (lf 116560715481146)) (node (lf 34638307680279) (lf 108203214782563847118798886) (lf 3359035) (lf 139653412798566))) (node (node (lf 2214731785) (lf 7315529805) (lf 140203773452463) (lf 3441023)) (node (lf 6375596059) (lf 9076798002144061571270) (lf 8523833451) (lf 131951865233436)) (node (lf 58827026571307) (lf 140202699612375) (lf 3244303) (lf 15435874371)) (node (lf 16980074669) (lf 132506789404901) (lf 3539277) (lf 16980074669))))))
set_option maxRecDepth 524288 in
private def p2401725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f247dc6c502761b6a47cc13b0fa923de22683d28b47019c2bd86670b45237e05888de91eb0a9c151839e860f055c23283e286030c04263830691e713ac12783068c9b086c2f1c5e300cd1606326858091e304ec39a48ef837e22c22a1c7630eda0db43b042938a860a4a123c225048d0c6e274837b0636220c29f45cb83b216c62d8817285af12ec16b83c680c70b0c16f402d805a018a14bc4f70b950a4e25484ab052e106c13c428f85260a3c13148ed83f61ba2475c8cf116e0752474c13f02661c62473c1bf1031150e112822704c515062a184c30a81239615482a30951238e16182f891c310341e648df8b96075a44dc69b00ed172e2e5889b0a390c0e05e8367060523761d783b109090da60e081da85930b241b482f48a9f199c2a780008bdb198c2f645718cc615c2427c3910c2f213c30b48db83ae236632d82de91af0d1c28e45fd8bfa09ba46ac3130156235240dc13b07f605ea2e4c31301560d0406b881b0b9111661d283f7115211641e248d581ae20740eb48d3837e07aa468c8cb11221472467c4b9097a147c466c63707890eae1d583ad0fe5232e1a082de919312dc16f48c7837e075245fc0c3017e200245cc13b0c1306fc0ec45c98b92182443dc1d910b312fc16f45b190b216c2435c51f10c7224416f47f78a3620ac24f45c3818a137c0f441b98372170c033463d82260e5231bc8630c6d164e217851a8ad315a42c9457d8afa019a14cc50905321eec3c687ad10f608ec284878d0f5a0a643dd850b0fee132c19282e88c27207406b460f874a0f722fcc7fd03b50a3626583a1051a0ba22cdc40909e515962b285b08ad7019c30086670af5159e15b84aa8ac317e4137455f9036182222cc6330b5d0a66284878d0f5a21ec26182990846114c22c88bf0fb21cf42e385c90b9a173c09f856b0abe15942b386130b1e18dc307856109e60c2c18f83270f8e1f4437187550586137c05580c505be0bdc1c3c38701a115861f98409078a0e943ef450f878e12ec17042998a12143c3b6878d0f5a21ec0e084cb0986081c38180b103ae171c2e485cf0ad6157c316863d0b1e183c371829906620d743e8831302260b7c06884b109760b0c05e87c7063e13cc435830507e61f7c124872111721d5214cc5090a1e1db43c687ad10f6081c38180b10382075c2e7862d0c1e1b8c2e585610b3617242af86270b1e132c26188c70fa20d0c189811305ca0b7c07980d1045a0b0c02980bd05321f1c155831f06060d9c1c748c7864e21f2462c22d05c9230e19388c1881e13ca45fc50f0a121db40e0878d0f5a21ec22984590fb2205c39e48bd81560b8209ac13502f522ee0aa820b03cd22e60ab83e08b2318b42c848b78b9617342b085650ce218dc28f84b5078922d60e0881891670ebc275824f08060fb229bc4e3081214da458c4dd02ae079a457c3f3079604fc09d8704915b00dc01c81ea91570f1425a851a91530fdc0ab8172829b02ac0ee41498cf6184a003c149000e05322f1c5810c9a178a453c475114b1104252486d899214f22fac50910d915462a885f504dd228e232836d095922861d283c4913f19a42a9489d89ee146a44dc6650ce114de127886b099a0fb229ac2c305ed12b629b84ad0a69226628181f0912f12cc25c8532912b12d425c83c711271ff40ea48918ce2182e332860a911f136410781e8911b12e428e488b847e0f32444c46509290c261278308910f17dc137459d8ace1672442c37b09d214fa441c4cb060522061b6853290ff1044279487d856a0e8243dc50b0a1a09e241dc83b0c7921e632d82e090ef138427948758cb6076a439c3af079921c614a82930a4921be284852490db11dc29e486b849e13ac182486989ee10f428d486789fa1472432c4e309ca094242ac19310aa146a431c6590ce5218611f83d090bf0894113826890bb076442dc7fd078d21662b285cc90af0a8c152826a8b3f15a42cf48558ce616fe32c85be90a7194c319c66f0c6521461358269051a091a427c5610c5121361a380f290970b0c17045958cd21652424c5cb0cca16f2417c82f0c1116de33485b68ee31dc400a4847847e0f3426682e8908b1a943c8807690870ae41d046358cca18d23acc7590d360052420c4e3080213ca41fc1eb107b200c2d641098212039241dc67b0ca120e610785328ba7174c33d858c906f019c137857d0cd217da41ac22d05d920ce20584f290630c8c1ac82ea8c5718b4315466d872219b4417c66f0c4d20b616683049057202432946418cca19022eec5690bb919e633d867890530db41c84827859a0c0a412c67f0baf19942eb48238cfe208633286168ba315a42e843d983d60f6417c481f81a620762e4881b8cde163a32dc80d0b9d15b632d84c0809b019c026857b0cce15b22c2c4dd07be12f40f5455d80ce15742c248198266075240bc13f03a9205611682e0902704ec0ea48118382147c0eb880f8fde19c2406c5670c1d202e0e081d6901319bc33648078c62201633d863c900719ec2e948018002019c2a986690af9155e00085558aae15523ffc3c50ffb17343fdc6590c6d1fe60df81d68fef0d541b182788feb19bc30447f3800209bc2aa86630bf11fc61ac85248fdf15842e547ed89fa146a3f5c66f0b91170e2bd86670b851fa626f80c506220be2233c15b08ce0f7a3f3c23f05d1) (ReplayFast.packedGroup 6 0x17044bb895b106d06ee2be80670aa617140dd898293271afc3c588369323043c06180d4931f118c298498d81f607ca4c5c349086a14624c4c29b053e0e32456c8ad0d2925ce1d48972930f24ec4b38836861313ac184446188c20f7209ac04702692616095815102e507a60f3872903d1141e023813d02f5141625b85050a0e25a42fe498382f6046c0bc4981841a07a24acc94f12b210c42e043c1886210941e085fd0ab60b1c04c82e08f53125c24f81a50ad715ac15846438f52004c00480110c8519863c8866092ff1124292497d836205ea4bdc0490222035a4bcc1c1117d25de10b82150af925d6102814d02661c924b9c12f078925c64af81c70e810eb61d683e0893b0a6c150849c845708a411584d092df0a6c14f839292db0a14172496b855a0cfc1c6496985be0a0c170496784420874170492189d6100c4904965858a0ca416f458985860b1c2c480ca92c7158c2be85eb0aa60b1c16f82e1050608e207cc0f701f214ca2d1c5a3022d2586150829f0a5d257e11082230ad92576281821112b711a42984959929e0f2c11785c092af117c1f44955886215824a9c5ab02bd254623284d50a5d253e21283a707892536162833305bd252e2318425092d238611e88e0929308f420183cc928f0f140b983a3029e0fa2330c0090cc125161e3863b0c72174440681d9097e22f24a1c0db03e9250621183bb0a4a13d414c84d7098124fe3e587c1058624a230dc0090c3524f6270875491e304cc478493b806e00d40694939917a0084143805c926f092422f83e6926b17a4337824b03b20f74499c5830b9924c61d283f7078924be09b83c4925b05242c6492b90a6125a494c313014a0d0c16f49278a062202200c3af08020f3a492c3e707da06ac2414923845a0f1a490c24f075e22cc1f381ab0906058420d8121079d247e297882305e9220626b8880923b1354232853085f3031426f81c70b8e173c40181490b22170c0f582f901a6083410581570092246e2ac85e90499246626e815707ee24621c3c0c505860c4c2e385cf02921644406838692330e941f043878cbe0e1c16f4917863e230245ac7eb11691d660048758922b0dac1b888369227012408a80d682d3035c068804910bd03b626f830f018a03b40f580d302d2064a488c181075a047a487c04702ed03b618782c3018a0b7c07680d0921b0b1c05f8090921706c402a81928bcf00242f34909858e0b7a483c4d902aa11a40f388250a61239620483e8917f02ac0eb489f8812221e18f84f290cb0ab441b44198832000600085bb030d1e36271859a8bcf004400985e68f13133417f47858846127a3c0c8b1107a05ca3bec20f09b2071c447872903cd1d6600980110eb1186e00980110c35198600986608e530554394477989c214fa3bac65f06ce14fa3b8c17d10011ca60a8885e8e1b04dc45046ef89c613943e046cf89c6101427946ad89b2079a352c70f0e162002350c4cb05d51a7615d808a8d2706fc331868b83ae19ee3f585d48cdf070c0e285568cd31c64217871c8ccf132c17646658dca04ec37d4663837e07a21f7c1bf03cd0fae1f584c507dd1986008865c8cbf137c44f40158d72005232bc6ad0cad190e35e86428c5b1a1c316465d8d4a1dc2311c6a90c45187e35a861e8c371a2c30d45ff8d6217fa2fdc6c10bf517c634785f08bcf1a4c2f342798d4209e2113c043044d1966152886484a30a94128424d853a0932125c29d0495093610f824c8497087c12542798d3a09e2009c01304f1002600482788023004413c40158f0a005232bc7790029190e3c480148c5b1b3c00a46238eea005230fc7810029186e37780148bff1df400a45fb8f1a00522f8c70d0029179e3948014844f089c00a422984520052112c225002908ae11580148ab7179c2ad45e58bce17922ccc5e70b3115e62f3857884df188c13740678c46019a000c623000116ae33185aa8bd3198c2f845c18cd2221a2a9c6690aa515d633485748ac7199c2b145b58bd216d22d3c5e90b8115fe332857e8af719bc2bd45a18c5a186a012c6590049161e32c86568b071964321432b8cf60caa08fc67b023d024633d809089831984260457f8cbe13022bdc65d09810cae30f832a851717fc145426f8bf609ba08fc5a7023d041e2d081068123161c04840678b06019a2b1c57b00cd15662bf8066804b158c01240018ab200022adc55b00010a4e472829290bf00dc45f446d854211b21d5c2230755214642f8850809b00d4026489f861e227a146c3570519228e2a488a288cf13742334537863e14da447c1c7111d057e01c815e82bb00e40ae446f854211ba159c29b056508e610e823888e30a842384377853e0dda11bc21d046d012e01a804a849b00ec126424b8076092a158c29b0561032e01b80ca91bb0aa446e4865844e2192028c03d00a10afe15182be819b00fc06641638082058a240c2a909010586020816089070aa42414383854e0e0a128c22704a112161548484920b0aec03b490388ca24061d283de91ff232428e48df89d6093c1f3489f8586031417b45818b02019a2c4c001113e16222f1c34b11bd08662f182188bef03140f545538aa600022efc67b0bbd165e25e83c48adb19ec2b6455581c600042aa859688db09bc23685f70cd2192a42cc85903ad218e431851c91371d7444d48fd88ea)) (q (ReplayFast.packedGroup 6 0x1cfc076876b0d321d6c0df81bb0ed21a6c508875f059a211c04a80a305d60bb43758331047e0d6c3b28763085e22842a589fd0c6218d40db81af100619c450384f70a31211e34d84e503761da439f80ed108e1daa508c69b09ca06ec3b4873f0d9603b43b580ab108f211c48b8764908f22e43fe88a08d3706ec3b4873f037e055c26e83d50d9603b43b5869b0ec2094406281eb0baa1fd431988a10eca103c423875f058602ac18782e10e1a283e116804504d1211e39f81bf02ae13740f585d5101206ec3b480ed0ed613cc270876d0a8a211a0ddc73f037e055c26e86cb01da1dac20889750ec2031419681eb0ec6175418887f513d206ec3af4a0d900620140f583e1017a09241824a0b837e1cfa504c5450a5d281e0ab84dd03d622c4061864c940b0dec17f84cb0a7d268e0ab8a0512390cb619382b913460e7c1968292940b20940f64a03813202a42a94a01839207aa4ffc37b063a0c024fec13b08b127ee27d851c93f30c9443f49f7885e04ec40d85af0fd618cc2cbc59703a92286217813b114127d625a851891b302ac46c86770ce21744305885891b302ac446851d117e12dc46c49f386620b7a4f8c545113927be1fd813b02e5211e27b851d113a0cc4211842f108e1d924f6c42709f2146a4f5c46908c620da468c2c3068223424f4c2c30156232a336c66d0a39183e1fa84d508ca183a481c3f51205279e20889d290cb08b41e14093860a0bfc08580930199123e247886509fe14c24a0c5db0bae168433f894093cb04cc0bd482f905e0e424f1c31f04a115ce2b1857300b9140627f850092ab0b0c17a4425884a25524f0c2cd05d1277e232891d095a13fc48a45018a0220da4eec2f509760f724edc35505d5271e280852e90cb0abc43249b9818a0c442e184bf05ed25d6208868a926304ec498494185ee12dc440488984920bea443c1bf01562502409c433092d1d760df88128b37138c192859a81db03b438447578c7617440ee40ed8d96081c37580a301da1cfa235c4b7136902ee2a48888817302e400280ba81db03b41f984090ece13740ab840f08221d943b483a5138d03b6235876709c613cc076831f0ec103b6235876709c61c2436584f30e7e25d40df80ed0ec602ac1c381d911721d743b2446b8d161d8423587088d171394443446b8d9603b439f868b03761d7c05581bf0ec60e1c0ec8133040a1c920ddc15709ba06fc3b1869b0d321d5c3ad832509e6138427286590eda150c3b08311018a07ac2ea85d90bb618cc2c185a105ee12ec16589d107be11ac0dd804504d208b411f876502760f1a0ddc1bf03d6176c2c885d90aca1c340bb80d5014e04cc087811503751c360f585d301a51a2e386873f037e03b43b186cb0d160c9418f875f0ec225061c388be8d171cfc38681bf12821d9c26e84f309ca1c243b08157018a1a2c0f5470d8e1a1d9404a86cb0156028c3af86eb064a08fc1b282ee92831c343b288410d9625040558975864a1d7a4a0c70d0eca1c243ae873f037e1b2c42080ed0ec60764271889f064a1d841c3875e8ebb04a4099840108aa1c92386c73f01da1d8c386876709c613cc3658709113e0c943b0875f0eb302ac1c388b88e1b0fdc38445f7837e128e0ab85ca851b16842e740ed851a1d7c36587090e7e25d42e38803037e0c9c0768765081e210446189a70ece134c3b081570bed03b638482050e4a04cc10386eb051a1d7c365873f12ea17343fd85bf0b9e20342c885c7100617440df80ab0946269c3b082c31096267407683311281128e392870d082210cc3b4428d8eba0c8c251850d0a160a343ac44a38646276c27983f306b20814392870902661cfc36581bf0a4a081c37583a10146128c3b481b30b96055c4dc49db840a1c9438481330e7e1b2c0df84c709a6138c27288310ece1d8404a8157018a27660ee867b03d5275e40685da8d2702ac349470d8e4a0fcc20487090e1a1d9a4a2c0ab128927562b685c693a70c9c27949d187f2055c23281eb13860f7a4e7c11301a1273620783cc81cb07dc0fd80e493970c4c0df80ab1196196c0eb49c98282076200fc01d003e272a4d0c5c31342197a4e2c71f138a272420487dc928b04ec4a284bd0976272e43c81d8939310443f080a507e60e943a984dd02ae271e4e483df0276271c45c84890ffd272632385d11171271e09d81bf0b95251609d89448607164431580d106060e424e2c40f0fad270e2c185d8920b0e741d0837d120927061a783790739028602380a101ad26fe25c8530930710ac4c1418b8316049a4dec137036610cc22c41c98392072c2a949bb847e0f4426682ec909f0c4c427865e88fb11f429e482b913a20ac24b49b988121d9a4dbc9ad087a1fec339851a936b135c1b6852e936710bc09d89b18a36203c0ea493789ae052433c82f5126e14ba4d7c979101e219a4d6c43d125d26ae27183ed07ce26a60d58160934f139418e84f2934b0b842af80d293470ae419383a08b3307cc04781f103e6105c07185990bf91fde21b81b30fed26862d085da8df31ccc10186f890970c3c425499f89c2230a4cbc3130682265c28c499d861e018a4cdc0d9021a03ba493c20f038e249c41285c293330c4c46549978ce2182c1724995849e1ef24c1c3a7125d03d607a8103072122ee0e388ba9303071c061898092b715841d485568b8b) (ReplayFast.packedGroup 6 0x1b6a51fc13b0fa507b61fd813d046a27aa0f2c1ed09660792455c5cd0fde1fec33888aa91cb138c472487b81560d0418985190cee19c42e8860b10f528d640e80d091f323e438e425984b20fa41224a3384da09942048244910313dc4404a25837e170a4fbc9f714161f4c1fc87d494170fdc1fd87da93ef1c6438e83f50e3527ae21783ca8d5b083c356488d8fd6202444681d68cdf02b433749e9903a07724f1c3250fcd242605582de8133026448449df8b52057a4ecc4651255274627089f8935f0d044d749b989520a442534855887a04dc42a49a58a66069c2974993822a012406a464f80ce193a47ec51111f9162e00389f88b031fd443d40cb8b02162c065497f88760d142904963827204b42ab494987ee25224abc5dd0c7525261d284dd02ae22e449983e0927b053c4ab491f868602c4161830d11b5245e26683cc922b001c279448f8536123a2e2c4d90b89127601c849c88d71524235491187f627da2c4c54514490ed6110858883a302640e8418b876a062a486c2a505520faa300c3410a8e13dc28e866b0cf226d418681490586135c1b682f50ce2182c16e86750c5622040d3853502020a8401b8391071a02142ac85e9049a09f42b1860108ca0aca247c549091d1ea64b389628b8b25842e2449d893a1ea2482c54913bd11ae26d846a91eb0a844f543d780720f5a470c4df1371234626c89d0803f02cc00f48c591ea2412415c5451055228626b891e913f0a7c48a48618a8a28d242dc30d11a120d61fc88a08f17087442d4589806e1622396c7ab13251a9634686a48d7f0c4c4f4432d88220cb232cc1cd122107460e5890c831707440c545e7875e2522225c44b11c1156e272891689df1cb42f344618086278a128c0430cb1091602182508233130c262897f08920cc446283cc805f0b14163855b0be617f41258460800f138439084e10232001c3dd84e50f8e00bc49e80c509c61f7c269815702b706fc05589d88233138408c87210276103c3ec4119805e138400387bb127a13943e384e30fbe1eac269811902b608b4270802f000e1eec49e84e50f8e1b0432c8245008a06ea122c4ef04d1056e05581bf061e031416189a5117a00743038611100605242b485c303d6197c068815b020a052e03f804c823300bc27080070f7602ac49e81bf025213943e380c509c61f7c26984c502ae04ec0f587d90baa0f443fa8a32805f1384371400789c21c8427086e309c224f427187df09ca1f1c1928157005e1f640df800709a6131c06281eb0baa09043f582ed012a22e2017c007098e091408c802f016b0c94176400789c202d43ec8007023313142768860816b138437184e109c61f7c39083f7074a24f40ab84e50f8e134c26380c5064a06fc09d81eb0baa1fac31988b9078e025441a400789c2138c3ef893d0e42055c16a84e50f8e134c00387d9074a0fdc37180c50e421f6409486bf0f16052c0df811903d617543f586331172282c1e383c5014e227a003c00709c2290426381430bf602d41928a3e800f13843608659000e0c94207823f04c609a40448050948f152c2904a45818a0c444e74a4189c21c8449e84e30fbe13943e38157037e134c52085c7100607ac06286e2948710bc45b4a4189c21c0c49e81bf03ae028c371486590ca0ba251fc23f05d928f61b689a0902b0e8c25d881507a1214e102872e8c5f174431740bb886628ec42980ba947704fc2198a28890b12ac24284a89473201c1ee45f9886604fc2fc8a28946f1ba41018722907720ec24b4a35885e20aa519c22d109528c623c853c945f10bc5144a2d89b225dc2be8a2b86e214ca514c3a507ea0f12512c42f09ee2892513c4d51205289628c8a2189aa2882242c41b09092886232866b100a2882235c36d08ca288432286410b4219fc23582f69447138c37783110f9528861d283f507bd287e50f8a210f620c443d74a2186260c3c3de4a1f8daa1b6418686d6943b0de450dc5130a7d2866015824691ff173c3f7880d0ce223fa50bc34b13390016002800f0295285605880a30da919b61a3866c91af13dc46b46f38fd620240ea84b90a3d186e379861a942712dc2974a1182661c1a0b2c16503d5282e09d81c5012e0762503c4f90852146a4fdc2e109760f0a4ebc33706d60e424adc3a712b5274e19e89fa913f0a1442dc54f0bd608da423c2eb05d20254116885b03b916ae2d58558903f06740cc83de8beb139c2fa48018136075a3b5c13b0795127e0408083093d1d8623b84e70a791c26041807f07251bae25a851e81db03b4384469b82360752310c2cd06320baa216c4f9085a146a0ddc30f018a06fc055881f117d03b60dd8767081203b21bbc62106ed1a6606285690bba035407b85c281db06ec3b380ed0b361d7a1ebc15502a22002076c73f0d961a6450581bb0ece138c076876b0d361d941eb88c30ec50f5e055830f0586031426f88cb07ae0e1c30881d90ad205960b280d28d371a640dd876709c61b2c39f875913a61d8a085c10b01991a663b081bb0ece150e271889e83771b2c39f80ed0ed613740ab81bb06160c9c192831f0ec61d7c3b083d7818a06fc4f489d703d506ee39f815709ba1b2c076876b03760fcc1fb83f90eca1da4460868b09c21d843b6832d018a13dc3b18543037e0c442a381eb0bb6175c2d0867f05f60f5c29741bb8d96))) (q (q (ReplayFast.packedGroup 6 0xbe161802e8ad70a6c2b5498983662762336c5470cd9209626c8824922f00d4539490189ba2402031c30d00c512c6186891685672624159402f896200ba49ac4a91269295e5308a56825b00d409649a389aa268a2b5c0350ad527661fb89d8920f08544834825841e2092539c07914e5256e111895a81770fd405d490187ee240246bc54711ad245e26b89168547137c151424389aa090a0adc4a902b5240e01d890280db103c03648818a8e2202331c4a90cc50fbe25483ee8e230d6438848a389c2228a171c4bb05c507160e281d6950306fc45f44ef88a613ba53fc21d04460f0a53ec80f03b929ee25d83de8ad701242b54a79843e088c1ee4a7786721472430c46507ea218253ac43708ca20aa4ecc1370866276249ec3a507ee24ba44bc8030cf21ab449e8530819700dc06548239046225a537c0a914dd24b6471892d01a529ce00c857294d3088c10e83c90ef5278e428824700a2022413145c981560c4c1a085810c4e04544f185c88c0b20dc10c8a6912990ace2ae889f0c0a0aca538c40f079d1c26406899c81ab1c2406a4a6f808e035a536c2c70ad929ae16282c701c529a63088a678ba21822532c22f05c916063f58580825b0074055813b009204b43d44a55838a2952531c221043a1dbc45e86cc85130a0c14483ca93b7238c2f7824c90d3205c407886893930b3c4ed4879816608d443c89c88cb702cc11a89c90cb60b9252ac09f14a9272605989c894c30a8414f84ac925711944954a5f8baa18cc1e34637885e0fec28c86370ed5297640787f885e70bcc0f54a5b8f0e13dc4af4a59881e222a52bc8f50a0214c2412c5030d5a20942994a55858e236a480c1571201294e0ab86ac937f26fc0f349a1827a26824f1c08307291c461aa8710935302c43fc412187da0f9c09089a8934308d41e34953827e0772066c0cd05ed1b4e25c84b50da5200608082f682c305840e28800836306c44a9498d874a0fdc4d6415d8aa616a40ae48638696218a42dc0b1123e12e442d48598fd61fd442c49538e1205ea48dc36d0f89018e1a180b100c505864b18160922f0db44aa4903853a246a0b0c16103a911b64d2846d0a5d19b627b866c90c702c427b85e3097e218a46cc65b03b916664c68598887300240098902824b00e4092405b8872016c0c948cd919a146a254c4a9122e150c25488d892831f9426b87c4922f1b2426e86dc9207004431648d98d92137c36b48cb88162452455c0090022004c2ff48a38a1214f2388c3630e2122461ab8857864221f23ffc0090022004c31147a18696236a388c0110012004c32b46938012051a159c2b3071919be13c861f8022004c11245ab8022004c004861e89670d8c229886e894b22ac0ea440788ee101c25240738682152c03944a989520c2c25884b30b5602ac45f85cf101a1a4c465866e8d271c44254466f8b5612a425988bf0b9e203425884f112521a2c33782070d251c4618f83270e2116ae25484f10b561d1c26f879d8d161eba3ccc9530aed1d1623b83e8895312a448a87450e0e1374204871a8e8b12a448a83f30b5612bc259879d0f32215c3d088bf027617343fd8411078a1d14219842f0ffd215e3a384dd0f6916ae19287990b561c6c26e87068b571e642d584a9122a10443a245ab8f321e54254891507e612cc3ce88570f4204ec21781d50b560cc445b485d885e293a42bc7990f3a12cc3d0813b03aa17343fd83b30fff1ffc26e881d8ea6081439147ff8fba1eb610287368f431f4c26e874c8f3b134c460479589b61e523ccc4a908122452317c62f071d136e26e84da8f2b1d3c26f87c08f231d4426f87c28e8b1d4426e87da89b7136c3a447118f7a137c3a542ff91d223c4382410b82160bfa036c23f122e278a004c06d001100460368010802701b4009407780da01da369c7ff03a91a4e37484df0ded19be3a984df0f8917163ef85430f8d00c6174803105d501ce0398998852f0a5c0ea45ab86320b3425784b30c420ba404a822d10b912a626c84d50e9e136426b85430e910ece25783b2884f0fec1e243b388660fec49742d38f8218843da42a986da2502153c4270b890a961a088d885470314349406d80da1c4213ac435069a1482121c1571205058633781dc824b16ac0af40cd896e2542039c8910a3101b6369806d00e60c9c3cc40738e8a0c7c1928795110e1e42036c2d309520a9403682a30e8a06fc03984e309ca1e843ca80c511a20e943ce840f04c6215c121805080e70b4c3a281bf00e60a9415382ff0f2a228c3d08409076501d6069881d117101ce3d682d3054a09d403a80730552133426784c709961d140df820f01da03343ca88a30f420fc40b08125001e0392451c0c5095223441d288c10f3904960928160819b0a9403982a701991eb61528073054e1eb427288a3019a0bfa451c31f0f5b1b4c3ca87ad0f320b4c3a2836d095206fc2e189a10bae1e4433f859b11461e823d6c2a3054e0c9c1cf42d3854e0aa42a087ac819b0c0416980cc805700ac0284a0582660772486c04b0ae215620f2c15703c91ab60e386ac8f4b13a450243b3854a01d415484e307ce24341d98160895312a43d24a51827605da254c2a3055210442544a4f8276224c498492b886624aa526c323122924ae51d83f51255292e20488de9493040406849d993b228a2520c7b30156) (ReplayFast.packedGroup 6 0x184a072c0970389030606089da803b031405581bf0952181c30888030ba215a451281eb03b2034c0688a030346059400e814a816f04cc0d981db1092064a046c15707f20f82029c3470a961482027c50303e6226406c80db0ee1005e0d08023041e223c35688990a62023408d8418800b08fc1908005012a2744270899f0b36005c1ad89c111220e84114804f0d721ac435e86970d1e1ad445c87fd1069005e11f8005012a27444cf859b00a60c8425481bf002e1b843eb871f0fba22e40ab89490b8e092440187a5146a07aa00bc99f095229341f9859b09c2025419080170e321c7438d8669074a1fe42e687ef0ff619c451d83c30e0a08b405b82e9099e0b0426582d1055214fc29e810901da06a40fb40b78662147c27e81f901d9005e0df84a9012a0c8405b813b1172005c2e385cd0d6e1f6c36f8803100a15943fd815703d624044548a511262030c20a819d010211ba05bc1bf09521f4c36d81570ff2171c40181eb017a031418d87be802f025416a842f027622e42e687ef0ff619c441a876b14fe0f144a7879f0dfa08b425a851f06620cf414482e90aa20b442f580b7002e08da029c7510e9a1d3c383875302761d5c41a404f8a2214fc13c8397118900164e8823f133e29342cd80050d721ac435e86970d1e1ad421781bf149d00162708a1d0b36267c190823b0826144413c88850a7a14fc0b1879508be107c1be88c500ee0cc41ad8397009e08b4120826105ce13440de800500a6062c0e9405381da039447c866511f61a74051805303ae171c2e787ef100620142ce8671115a111c07884fd0a3e036c06e89710cd210bc21a89630f361582072c9f7067e171c2e687ef100a1fec338844709fa219c28f866901ca1f543a687d30db61bec24881570146172a072c9eb078e0e943ed4005800a048c019404f8b36138429e81a908be0bb451984cf05a2011402780e5045603b40938129067e171c2e687ef100a15943388357088f1f5c3a9871f12021f721abc9f709fa219c28f866902f612443ea875112021f6a19fc73f03a908ee190823b05de199c1768357099e276211dc2410476187a13cc51108f9039626882d101c909de33d875d0f820cfc2e3423f86420a641ac827705d60bbc26784c70476233411f87f1083614f211fc2990fe20c841ac827705de0bac42187e3053208ec26788cd047e0b04223873d0fb208b425481fd027e1db40e0878d0fbe0e9451d83f50c6222542b6427790860d641908299012a09dc13c87e30fe2116c0fe820504521db439e844303821f6409f81db0b9a1fec51d878d0fbd116e1ac885684f30d643f8832109c2224429e841b045109de1ac8321059e1f9c13b827110860a643f8820508b508a613c801300120044112822905d1210e1908359108523364e482eb098e2762143c43f03260a1c1e540cd89ae052433c80cc894b129436984bd119905e60db817882e704cc0b94a65901a0b9251cc45f093126662a38868909f028c522411d8a8e0472242c4a9074a0fdc51c893080d701ac15e848480a318a402847f594ca1d1208ec34109b213dc1b682c300620314427865f042e085408a861d0c2a15f42ee87f5133202a408e466d822619b254dc1b7035e20da301c4f9085214622d8c5ed0c0514ce1b682fa842704cc0df81570b62075207fc21303e603fc2994a998382205a152c31305491d160528a4484230c9401382511181068610881f1034214c222bc4e70e89111622b844500212a5e4808a87891222a24bdc1db0c6a12f421345858632278217ac31513c1032617b82f50192240a29ac1b3150d0dd619183590fe2132c1744373900a200c23283f902ae1612153c0a50696136427b8545061e031450b86070c22182c0a486790ad219c429a897b131614641ba8373054d281e0df85e2822f14bc256819b0a0103de161830f037e02ac54182a30376236c07b807f0696045a327c4e7024110b6503842d0e69040e081866288df0a84327846e93bb187432389dc952b149c4654a35818a1f120e9c1d3044920a6433880f1015186626e861d0c3217742c181eb097a0f9219fc80314490cce51a87f885b70cfc19982db105127d64fa83c4952704a43044a918a3212d42134a8f85561252532c58f0fea285e0528a1693870cfc532473f837e070439f42a989fa0aa21c0c3810a7d246645889c3123115561e482350aa92a360e088da8eeb21c4229887288432a042e38149000e1dd20d4c421035212024ecc27913b12a2e16282de93b300444ec4a89929a261a543c3fb026e05ca095c12b02a619621afc70106be1f3a542c34301dd292614f832e940703dc524411d9406072408e857a950702ac540830f146b031451a44af8b8e052432f432f853a25543c94109865e042208ec4af023a07aa53bc3670cbd275627d8a769377258427b87a69053256c1e3466f839a060444c42a98382275440540898016000c3164051862220a2018c0c506220db41544027864a103c013402980620ba411d866e804f08fc1348263011201440148027137529f602286331247248c13448e191ae028c53e482389ee164a154c2a90b86208c47046138146184c0ee4a7389ca20b244bc4d9112d00ce01982248cf71d7433d88ee8a4310dc2904a61807600e41f0408f81f6023c06549d98012004c11549bf8cf2200c2348155137d)) (q (ReplayFast.packedGroup 6 0x15638d80550f9601b419687da80db03f43da806d0fba03843a787f90fde19c436e80550f961e7c3bf848702121f7c27b85451316275405c89ed0b821f4c2d288c301ee1bba084c0550f960c9c08486b509c2231450e827910fa16aa07ec06d0fba03843a787f90fde19c402a87cb01fa08443ed87d3085e27c400287de821301543e5812306b61ed436e824100aa1f2c091835b0f6a0cc4070806d0fba1b742e787ef101a19c44ce87c10296156c28f81090846104415c84aa82470cc4070806d0fba03f43ed81230f6a1d3c3fc82110fa627dc51f8a42824703f43ed86fd066201b43ee810900da1f7436e80550f961dfc35988c30dde001c153874e82131f6c36e87d313ee28fc21788b7029903f602a832d0f95038636e80ab0f6a025402a87cb01461bf41ad832305d6131c27982ef04be0e82036c0550f961b7403687b50e9e07f43b380e1098e1bbc0038831018a223c04a82050baa1cdc3f5823a81c301b402a87cb0f6a0d6419184f301c20bc4122871b03fa1d9c3a786dd047e009c10782770fa5038602a87cb0f6a0c8c3e082d305ea0b3412a406d81c21bbc03640e18e9e1c6c36e80ab0f3e1acc18782c303fa1d9c17c87f880db03843ef80550f960cb43ed83270e9e1c6c46184f30fa627dc51f82050dba02ac45c85cd0ff6253c2c385650b9e16442e38803037e0154254879f0efe1acc39b806d086614d40d9822f046a24bc4b9815502f612d425d804903d204242b5849d0a521262070c0550f96149c07087ac80db1cdc21988ae80ab1b740e287db00aa152c3ee806d02460cc43cf877f0d6607dc07e87b514aa21642d7871b0552173c2e6880d0ff625344ce890905ca1f0425d855b0fa628fc4fb874f046a08bc4a784270fe612440a889ee85531ed4120ca810e9d03f60e287db00aa01b42a587dd0246081439b80fd04770774099871a81fb01540e287db0a92152c3ee806d040a1cdc1b286fd0226048c19885c70b9e1734401859d0aca03bc003879f0efe1acc19288c109e61f4c3a783f30e3606cc07e41f7838a1f6c02a8549000e01b42a587dd02460cc43cf877f0d660c2c189838b09e61ed43a783f3081e0d9438d87d30dfa1d7410285c70b9e173439b88030b3a15940d980fd01dd07d633a86391521074e40688c880ab01543ee82a50f6a071405c81d280ab01b402a8123814602ac0fa405580aa081c37e405582261d3c0df806d066207dc02a87b50626048c54088db09ca173c160830280ab044c3a7871b00da0cc40e287db0f3e1dfc359836306aa08442d587d3147e27dc209875d0b8e173c2e688030cf216742b285bf01de03cc102873703662614219853500aa015c0c880fd0da605543be81890b6e28b207ec1bf0952206c4f78507009205540f480fd0c9a036c1eb41f58f6a0d9437e406d8e3607d43ee823b0ece13f40e0806d0dba07143ed854b054a1ed431082451366009c3e9423b80da1b740e287db03ea1f742a582a505a609040fd86fd0146044c11d40b98fb610bc05c41f5855207d419287b483eb1b7405581fd0ece25e40fa83870e9d07d60fa82a98dba09040e287db09521e7c3bf86b305521ed405581fd0ece1d3c4bc88870b8e173c2e686ef1006164440687fb09e626044a683f30e36244c45d857d081e1f4c51f8958855301b416a82ef0d420bac16984cf098e0b443ef853d10e20aa429242d18dba07143ed854903fa1d9c493874e8553106c466426191fe1fe2120c6dd00da0c4c18882d281730edc38d89f7147e1292036c06d0172090403687b50dba07143ed854b054901b6036830b070a1b741888a230f8213cc16682550b0901b60e287db00da152c2a487dd000e081c36e86fd0226098418c82cd0b0a095448a42618dba025411d87c080db01b43e08585059a0c6437784f304ab0954049406d84c21d9c04a81c50fb61b7415487dd09fa202c3f786710a36164c211806d0fa50aa63a782070dfa044c19942618e9e07e439b81fd0fba07143ed809504c207ec37e426194ba014a11dc3330e9d08ae0e081d4838b071438d813b04561d9c0e0823b0dfa07542e7859112ea1b743e0884f0e9d08ee11d8241840e1f7211dc23b0f6a08ac3b381c1038a1c6c09d84a90f3e13f41a081d50b8e173c3f788030b222034338851f087610a43a788bb0dba0c4c055898112262a2211dc22b0ece07040e2871b027607542e3880313f21b7437780070e9e083c512422b83f6071437e81fd03f21f7439b843d068e071438d813b0e9e1b743ae80a311c2173c3f787df101a19c44e8851f0f6a0c4c46441f7863e0c943e08a830f6907163e981c50dfa074c3da82070fba1b74152854711961d3c44381f5863e1f020e9c2110fa507460e081f4838b1f4c2ad874f0f8206fc48f82110f6906f6206888a826b06cc09a41a9842a26fa0d0c5031071067640188bb0ab2155c06d81d08317093448185ef02aa28020b1c0c3021a03420a5c4f509ee22143ef41278a9200c2091c3850f8224fc2af874482370d0c31e40518c160142070c00713ce1c6c3ef899f0fa604dc36e879f0efe1acc3ed89f7036610cc3a78005095206fc3da80ab03b2172c2e385cf0b9a05440aa88030b2215943fd881b026a109c4a7876b009207a425a84bb045e04241eb88370c9a03840e8410981fa280c08281d105b20cac3f940f18226) (q (ReplayFast.packedGroup 6 0x6fc1ea81d50b8e17343f781490b7e19c44f88717036606440c9819f081e1b6403a87970d5624542ad821106161ef43d8800d0cbe2a0c082807b0b450f5609987168247048c0e2840086071ccc1ef83030f9206fc1ea85cd0ff601d438b898d0db2289417487bc860706fc1f7814f0e2e22c413c8273038a090436c8a2506050f7e39981bf0baa1fac1eac8190e2d0bce1d281bf0952055c45c89490b8e200c179856c876322dc0ed4381870201ba014c71100510eb6337804e8223035c069811110bd0996221886e82e706cc0b942258252205203ac7cf04ca1b6403a87b10e961aac3cb82050e661c5c099855b07621f2203ac7cf04ca01d43e886d905321ec43de84210e9501d61d687c9040a1ccc09f87b1075a1b6405587c909521aac3bb87970e9608940df87170b8e200c0a483b10f7a287c16180c50b8621e40ad807511c6085c0ab804903150ec64ba82e907be04221d6c2690f62156c3de86d90e960c1610782a2847b08f44e642658f9e099410887c90e2e0c1438881fd01da081439981c10706293c21184330a4a1f3426189f8860b0e0c3a583050f920b5c38b430588860ec452c42d78cf60afe107826983fa03b2132c7cf040a1f443e781fd01da1ccc0e082110f92205c2e388050e961c5c451845f12020e0a123c00713f21f3205bc6d9027e10bc3bb87970156091c2e785cd101a15942df874b0e2e06fc1fd8427036602e405b83cb130612ec40d828706720d2c16c85fd009215e449c4247829a1b62112c74b11721c5a085c3b711f21c743d186b707be042438e83df074a0edc47c87a30d6e042c30485c70b9a200c2b287fb13420202085c71d0eba171c08585cc8103055c0df84a903d623bc08088a914a2066c040890c82171c7440188ef100a24040d38157037e12a40f5810107be0e941db88f90f461adc3c185650ff622a45288931078e0b5c0408415050a15b4280846e8213055c1d281bf095202ac0ad86091292172c06280c30b8e173412588050aca17cc40f8a510092157207cc36d0cd900ce06287c28007000c019407780060892037c00300ed01a60e2827307a1010e12583ac80830dc407c8390807f028c4e7403d81461fe200ac10b060900361a580b1000a076c2e787ef101a19c4005c8c90a3d001625c84bf10d5000e03783830d2e06fc001800d001617c40ab804100de0c9401f862309be001432b8043007a18b401380c5062217fc0f583a507ee11ac09d85d5002a18cc2088922808301bc006800300160c9434b803f0c46137c2f88005008201a4021803d0bf618b401380c50bfe0e0c4e88157074a0fdc15f8265045a06fc09d807194be07aa01fc043007e0c64539406f801a000c005862d001a002c001806f0c4601a40028041008600f40388247063e042442840718016000c006806f0ab6188a037c00d0016000c034807100de21140028657110e1a5a084c26508220afa002c327001a000c0058005065a0052070c1b304250016001800d001617c40208043000a17ec08485ff01c209dc1c189e282131a5c001800d001600f4316807100de01a4021869f0ab6009c2078623108a09a418782c3045a007445e4005801a002c001803d0c5a17c434b807100de01a402185270212267c31180050bfe031409d884510a2056c0ab827680d70f5403540558c9e0152200c45700a90ffe3ba805487e3225c02a43ed8f1a0152090c12100a90fae203805487d3292c02a43e791e601521f0c8e500a90f7e1ea8a0a87b70f544fb4309861201521d7c3d508c10e5e46f80548717249402a438590e601521c1c59b00a90d962fa805486c71d8402a4357926e01521aac9ab00a90c0e4ca805485eb100402a42ef928e0152176c6cf00a90bae490805485d3150c02a42e791660152169c84100a9093e127805485a311fc02a42b588f60152154c47300a90a9e2738054852313ac02a427989c6015213bc40900a909ce201805484bf0fc402a425587d60152122c3e900a909061f6805484770f9c02a41f788ee01520e2c3af00a9052e1ea824482470ffc02a4089880a0152020c08900820a4414a8043007a0c9c132408980820a4414a8697008600f400680030016195c343826504ce0c9418f840f0cba1aa434787590d610106347868701121384091827300e2010435885e7081e08f4240886d0799010604484e10a4e048c139827100e201bc0348043007e0104422859b064a20b4240800507061502020c1230d720fec0448273007a0104354814b061e0c9c15a8a33045a25120a5c2730246022434b80410d520034001800b0eb2195a020c4e100e2010c020803f063e14dc1828481099614f2044c1230d7202240a584090d69052e36080e1081e1ac2044c071024609cc241804300820fac02a86c10d72022435880e18d2e055c513863f0c66191c2ee807100de01a4356889b03fa20d435e40898d2e01c409182730906010c02083eb00aa055c36086b908ca052c26c803d001a000c005823d079a099c13483a3056a0c2c18f83df0cae1aa404486470c8a19042a485690bba168433f80e08297010c02083f307f20fac35a41238822159a084c043007e27fa07ec8170ffa28ea07bc3391515035608a80d481c31a5c062836d006214cc17b8215042e12fc25b81eb136a0f6c48189930d1d02e621e88b7119e2062036c34b10b1) (ReplayFast.packedGroup 6 0xfc60468916825b023409643eb811a14021f1c08d12b508660468218805f023401741b9811a06e21efc08d14590f76046890487af02341eb43d9811a15ca1eac08d0b310f1e0468504878302341e043bd811a168a0f4c08d03d10ec604687a8875702344bb43a1811a20da1cfc08d12b10e76046898684df0234137439b811a17021ccc08d0bf90df6046855c86f702342be4067811a019a1bcc08d0ac50be604682f886eb02343944361811a15821aec08d0ab105a6046816886b702343be4359811a0eaa1aac08d10bd0136046804c86a3071c10781570f01051e03b850d0a16114c004801308aa051a03bc50d0a1613241aa84530022004c004807706a10d562648a7086a7004c3494351881e0f421a7c24f04ca098a084c3f70211003e13b800e8193137c06440b9826602e20fac42f03e903fe28180fe867f13f44d941a989b206a20aec03902b9049e26c81268063137c018432f89ae14ca0d0c4d903410cb62a288228053091c014400d873e0032193c39d00190c8e1cd800c86430e84006431d86a6003218dc35100190c561a7800c85fb0c5400642fb8732003215dc2bb00190ae615c800c85e70df400642bf86f20032154c37b00190a861ae800c853f0d6c006429d86c2003214dc3590019099618e800c848f0c84006423f85522292014c4cb0a16143401441bd8522093c120408d8e861b44387808d04f20a7c14e84a907061e3c05582e90f2606f41878955001a187446185d111721e6a0dec6d1062602ac0df870f09521e4c52480c5070e18740ec85690bba0592075c327001902563ae89331201023604a808d0e1e003425480eb05420a74208840f0f461e6c217848481d71b440758311053503ae38786d10e86055c14d829f05420a74062861905f5023619386d1012a145c150829d09521d0c0df80eb011a269c1f9870f02ae0f8c320867f1376151419687a2811b1b443c980c5053e0a8414e870f02ae18640f582fd0bb20cb425d8583011a1e8a075c74305420a743d5891507e61c3c0ab83e30c8e17740f580bd018a0c6c3c9409581d60c2c3d386d1037a025448a868b0f260c3c3a1878f0e1e0844123879a812b0a8414e84a907e61044207870f0f461e6c1d284850276025421184330c8e18fc39585d10c6607fc1e3875b045a07041ba81d901561e3a0dec0eb0f4e0a8414e84a9001a0c443c9868b0ab625d438783f30f361e8c1d284850276025421986470e5617440ff822b0eb503ae3d380eb0f1e1c3c254829f037a0cbc30e85d10da207f44bc875a837b0a742ad87430da21e6c055894881d71e9c07581bd000e1c3c11f8793063224541f984a90ab61e6c1d2813b012a191c0fe85d1067d08fe14f82a1053a12a44fc83250f4623041fc879b13ba121409d85b5092222a43a141bd8f4e03ac11f800d0a921e8c19287430e1e091c3cd8449106613140de4247837e0a7415f8918847f0a7c15084a9047e07f43ad87430a06083c29c86810bba23bc38740eb8f4e0a8414e80eb001a0d6412387ab000e21bc21182650f361214387426586b20c8c2598265143a08a2123c29f03fa1d6c3a1882502ae1c3a075c7a7095203ac31288050cf2091c2548325000e24541f98095074a23043cd429b8d161e4a075c7a7053603ac0e0826885370a7c150829d0952171c2e888050cf20a6c04a89dd074a1e4c2ad879a85371e9c25483f3064a2454123c96103fa091a075c29f05360e344b780eb040e1bc2075c0eb03ad091e281875a816b1ce44e8872e812b0a7415083dc80f71ce454a873480eb083c1f84071940628aa006c00d0761005615b83ea801b0d543e483a50e2e0fdc03a80150f9a00344fc824712ea131c26984f70f7a04ec3a582f3037e055c04a86d9016a03141168070802b01d438b807b06aa1f2409d83b1106a18ec2e8822b00290ec61c1800c86ab08440064055838a09cc02a418b949e0e0a036c42f07f604ec252400d80f6003400ac1f90ec5003600687cd0f621c5c03a86d912f217343fd801500da1f2441a82e880db156c00ac74b0f621b6405589790e2e1e5c35587bd143e0b0c17c400d80f6063437c8411001a1a2c50f400f89ca093c1aa800f002900361d8800d0f6202c403a806d0c7e1b6403d84a90e2e0ef4226874b094e06fc0ab845f14f6062a1dec7b10e2e1e5c35587c9027604243a543b18f6202c403a86d90e2e01ec04483d50f9204ec0ee85cf05d2203450b87bc801b1ec4058807500da18542ea834b0db21c5c03d83f307620f543e4813b03ba00342e783bd14c90f5622682d3070a097612e84aa876312a438b83f70f92156c3a587bd037e0f521c0c8cf07610c0e289838081270a441278092802f070427e84a910ce20a414b866b1006177c33c8016856309f411b85b1056102de22f825e80f71d2c3998303016e01ea1eac2c3018a0f620c5c0b10f4102de05b83b70db206fc3cb86ab0e2e04cc47385cf0b22203410887b10156156c3de8a1f018a0b0c0dd8a0302b6007c02481a302a21ea205bc1bf00ea1f2440b85cd0ff61c5c4c683830f9206fc36c8075102e17343fd8717131a173c2c885c70292200c3d882ed015606fc25487770d560c2c18f8a030f7a031416188e3066606ec43c807f031501ee18181bf00ea1ccc3e6843700f61f2409f88170b9a1fec05b8a2907061ec203dc075086e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c12e89750e610976189825c84871cbc36382430e6204e439c807b0e7600a44e8873d0a8e03e439186e7124e07ec0764243827225d439c413980f61cec01486c70e4e1a442a587050e4612a417887310ab60ba439a82ff07ea055c41a842f03a61164318863b0e5e06bc0db88050ba2090c09c804285e301ec39d872300521b1c18880c504861cbc12ec01d0d7d090e391870500f61cec10883830e6a055c41a8957081904b60ab840c816b09cc1c2407b8e46115c363807b0e6a00a4051870505fe22e42e385cf0b9a20142c885650ff6213c39882e912ea2404454893109121ce203dc6c70e46081c3738029014608441a7855b06260d0c398801d133900a622380eb0e4601ec014873480f701ec39d8723025a130c00384e50e62090c36380b503fa1c9410782a3059e1cba121c07b0e761b1c19981fd0e5e0c14392412d8e4613cc014840f0e6902d622184ee80531c1409d83b700f61cec363869102121cbc014844d066501ee0758723037e1c1403d80b5081e09dc42e8734816b1c8c0df84a90e0a01ec36383ed02ae02d42ad8211122a1cc439784f70a8a031418780ab1346241c0ad870d003a085c09640b587da1c8c382807b0e6a090c48a407b8e7201ec39884e504ca21fa03dc70505e21ce405a8735081603ac15c83ed00f6052c01540b58e721c8c20882f10d8e03ac15c80b507061cbc19080ab05860c3c00e89f2816b0edc17f87390d8e1a440a58109016a00aa121c157085e0fec27b85450486162440286410662194433f825c88ab203c523435785860c341b68356889b1c1439a8523084623c422d845708aa07f439286c70146118413b822d0b9a1fec2e7880d0b2209e439a869109e61c8c185846b078a12ec22682f90e5e1614398446b87f61ce44ba89f901d61cc43a2872e88c31b1c2e687fb04f21a4445783c909e61c8c25d830b05d20be4398445b8e6a108c498863b0ba2115222bc2070dcd115613488f104551136494844781d60fb2027c32d0cd619dc33885a70c6a013a046c1c7011910d6510832c81f30c4407c43d38b9e173440687fb13f50dde4b4896507360dda06cc0dd01b20e82133c26707a60aac3c2441f838217e215dc7c30f8e289c3df406f857601ba1f3c789037a0f9c0a780bd08190e461d287d4810b02141c84255829e07844448254871b12fc0ef82f6810b02141c6407f81a201fc06942e3887a107a09cc139014e1822061c4710931010e06280c306ba0d542f48042815f02bc11a82e31341109645b875c8843152c0e941f586260d04055887b097221d446441d386260d04055813b085e07d40e9887a875b1c843f281fd040e08143b687030e7a070405183ad026607742e785910842245434580eb0f8e29143aa4421881e09dc07e87d8827b04f4487441f827e129220ac273038a0912206c4a911a505e6024817887b3104448a436385720a4a199c29b0a4909ae2a5806c84bb11944a8849501ff0d9c155832280fb0a84292404f8cf2177c27b8545086604dc0d983fb0fee26dc42a83b3130625cc14383cb105612f425d807d12ba008407f88f507b2013c06d833d0a5a0caa06dc0db01ba101203ac4a90daa1d1c38981bf00ea055c12e85c7100607ac06289750f5d09763898747037e09ac27881d5025204cc09d872f0f6623dc226825c84d709ac43f874700ea1b5438984e50f5e0d8c0628311037e055c25481eb0bb6164401f86f50bae19fc3dd83331102081c3dc4333841e07ec3af426b80ea0d8c075833304a213b4035c2b90057098c135806b00550cce389874710661d743d9407585da01d4075420184ca13ca03ac3630f760804281808904f21d1c0df871306661ee42a3840d0e5e04cc0ea88690b8e1ecc0e28074881b151c1078503037e1a8c3b7818d002e0d1c19a8345081a171c3f788030bbe19c444783d50fd910360df81d50eba04a43d9844d05e90cce429874706c61eec100820f0e261b5417487af144a22d42ea42018e8e1b543af841505da0c2c20687b904021bd450a81130666106617487ae881b0bb420a875f06c61eec20681fb0de910560448279079d104e0df84a9107e2942206c30b0daa19b41b6831f0f5d0c562a3831486c710441b185130a2219844dc83630a22144c33084c90e8e1c4c22f81f7012a112c3d943638e8e06fc38984a909c210341b1853d08be02543d9834f08261bd42ea87eb0406239c39744138daa156c3a387af018a07ac0a781570245103620883cf81d613ca1e6c4fd10210d3e20787470f3a1b540898a1506220cca18ac347052d0a3e15c808904ca093c1a7832104d60a3c50c42cf859e0c543f343ad8fc604cc1d687bb015625d420887c7122a1d5407583bd870e18221d6c58b0fc50d4e087839c846f08dc140c5ed06c1017e140805e847b03ac460420b848e13ca0ebc55706b9051e25481c103ae171c4018981070e170c54181bb041601fe03f83bc80ef0f341e7822d02522364172400380ee0d4c0a1814700ee143428584c9081e08f41e6801100050d4e03b850d0a160d4c11ec147099208f2046c08d075904460468110810302340404109811a04220cec08d03390476046811c824b0234092401d811a0072204c08d0849101e0468a9a822f023408b404f811a013a16dc08d05b5101604687f2811f02340474403811a1812065c08d0195) (ReplayFast.packedGroup 6 0x1d4438e85c704221d743ea420387da08441c8409d858e027416f405180a22672017c235005d02a611a80a90a1d06360c6842c83cf06344574029841200a20f0c4510051077e1018028838701244be41a78f8604743a840b7834e1f8405b86de834f1b7c50b818e832b18442e88a810ea1063e2ad87c2816f028c28b86b70ab61f0c3a8871d061e0b0c05b82f9150105e621e87e1040e1bfc21e87e103fa03b40e0843f08561e0c35b871d15321b7c3a885c70b9a083c40185df0aca1ab41c682f10012063c283416d86860db422b4167834a069c1f74103820a040a0a2c4ff131d034e36180c50ded02de3f081fd0ed1006e0ab89010276191c2e885dd0b6a22e400d8080816b20240e140a7900619e43568531029e02da030c1b31025009610280290d92009436f86c5088e00b60ab83f902e616bc3f588e6804b009415c80eb06410096030802505360a74361802d0dc607f410286cb0052285405386c502660da42e3880314a61b22053c089047d018614d86d5053a1b0c01686e305f607f417686c50d961b2410788ef0baa1fac4d4402d882200b401288a705f621da016c86f089e110421c82bf005a03ac191402d889e110421c82bf0a12149c25080070a75009618d82a10871003618e835e801302d4053815704f200241f9800d028a0094055819500ea1dbc169813905d20c2c124802d0f5d00960ab802505a60c2c0a78279082a117c1db8145001a02d4053816d02ce055401c86090b8e173c33c8591101a035c06989911226298c0f080c5017e0f5c20c83790c9212a44a6806104620ff42a48a5680c312a445e82e5096e0e242984025828a02d4053816d02ce055c30485cf0b2200943d9817905d21efa012c1670c1217343fd85cf101a164405a80a702da055401c83fb02460c4c4a680d701a6270c53189911226044c05f839d06f60f5c1d38575046a0f24012842b00c1065652080ab07f6048a0bcc0c5061e034a0a2c0eb02ae09e41f984f2824701d43db400d816a029c004816702ae1eec05586090b8e052409181430fb20fec3f182b9051e03ac0068a770f8d048e05a80090f76029c0ab83870b8900b60df816d018a0cbc30e85690d3200b2053c0a7016b055c1c140a7814e1b7c09180a702ae00240a783fb028a1b6c13c841508be09cc12485490daa0bac36b82c3016a0db418686e104d222820a2c6db028703ac169412380121b8a053c157014e1b8417680eb070601d44ba83730dad029e0ab83f304f2029c27940b5858613dc2a3836d061a2282053c00902ae1b8c0df8167070603ac03a854706820a5a04bc4f7087a147a045c1bf0629004621b89b0801305e40088008805b05b40698993014e025a009c5150ef100461f98157054e053c0e2824105a603ac1c1812302ce0b9c12980b5084600443e187af0dae152c0fa401182ae0a9c0a783f3038a09041698253016a01a412b825b01d60c2c1c1824505a20ad41248123002206540a18145044e111404583028023145c0b6816700521174463827b0b8e173c3f781490b2220343388a6300221edc36a854b13da079a008c4a903be0d0416486de8013055c1f982a7029e071412282b5048209241c182710a120ffc0168013001200441134271895205b40ab814f0f721b840ef82e70f8900b615381c5048a0b441818241040a09c416981c504b6094c12b83d1040e00b4045437383fa03b4103844d0d850b2621b8455118d0aee28982bf0a7d079e06284df02da055401c831113220b244c983a083bf0314055830f125905e60a7815707e605e41fd81df03ce1a2c3e141e7829e055c1f9817903be0fec1c184470dbe1d643db41df854e10040fb886c82f3059c1f9815707061ecc223868b0f7e1b6c52083bc82ef213c05189e8825f0fec062877302ae077c2d685c702f204f40f38355025e05dc06788b883cf077c2d68157035e27ba0efc15709ba031440182bb0f8a06fc0ef81e685772014480845f02ae121c1db88a30575077e0ef885c83cb137450641c98fae1d4c38f81c90fc206cc2a48433070611941fd81e4839325d4066c753064a149c4a087c50e3e1e1c35d80c504220e0c3eb814b02ae04dc1fb83a5019a1f84208802b0572072406ac41314fa1752066c15706e616b429a40318062085410b80c506da1194186865f019a20842c686250cfe25ac06a83eb0651115e4178062889b070448f4395836629d21afc39505420d7a1cac643053a186a1b7c36f10010e360e3820f11310e2e4d2808506f50806272820084e709e41398138870b0d0428c42698a0609a202ac05500d10d3e0d981f983f200a207fc4f70ce2195433f8519092a14bc19880fe83ff10cc0ff802883cb20ec48041c987ee0db418880c502ae07ac0f2838d0c3a15a42da8993027a07241d543298a9226d2183c20501fa00a2182c205005100be1d2822f005d0bfe051895285e70bcc1ca42fd86d6271a179c32907250bc628181f30cde036a167c13f079509d64a6840480df0c9c19082f300dd090e12382ce804713e427d83608037006c0118176810f125c04384948397072c53641b9869225b2043c0870371070e13a89d302c227b41b0415d85fa2782072c0e502ba070c34d423b87f20c1a04bc09707ad04e60e2823b0716048420d82f480f7055c41a8807144d00a612186c7005201ec39d81390e72)) (q (ReplayFast.packedGroup 6 0xac38082e9088e01d437b402b8d861ba438186e500161bfc2a284470212074c12782730df5005e1b38013895e2a02005c00b0b16005c0ef8487002601ac00580170056011c4ba80e7011e02cc2548133019a13dc2a3899903aa1b6c3bd87bf052e171c3f780c506da0d1419a88030cf219c4096818d08d9033600b800b040e25d406686e0808f039c04786c90eaa1d3451b820713320722015c2110015005e0058211001602cc0358013008e10441928383122a00ac00b86db11f60b5c06a4043841e19ea00bc0b300160e0c0158157037e1044192891512ea12a403580a302321a9c3b987bf02760e941fb88b911c2005c2e585c70b9a1f144028565060a207c09e81c300850466062884f0ba604b2015c01300160c9420889750706052c01582ab13f2131c48a80b300d61b243a687490226028c09d83a507ee0c441b6884703ba0cc431740d58dc6022c370404792ea1ba437d866501a6005e00580b308220c941c183a502ae04b40a583f701a9002e059806b0026121c09180470232005c361800b0df61d640f082e90ded002e0098047002e1c0c361800b090e01ac091811903fa1c042ad810881c7156c3e3401783f6002e243801300d602cc09180470232023c076814700161b8c34286cd040e1b841a08547002e04cc14b400b81da051c243801300d602cc09180470232023c25480ab06262a042e385cf1006177c2c8880d115a22ec4c08913129a298c1bd837d0b2a0f1c005820f111e07cc05f80e2801701ac18980ab1502173c406894d0952171c40189810fde19c42ef8013040e1f941a089cb001629ac0dc81d1082e1cb20a3c01300d6121c0918047011e04643618703041e28f44ba86f682331b243aa86e903f6081c07687530a8e26ba047c1bf11da1cfa023c01300d6121c0918047011e04643aa80f10ea504660358013090e048c023808f016604643fa80f10f8e156c17481e10fb10466243812300d6004c023808f062625d43e2801d00c503c62a382a4811f1b8c36486e1037e13dc2a385e2808f121c091806b008e1b240df891f12ea1b5a023ca15090e048c03580f103fa03b4226806b02260c4c1a180b3095203b439f8979151a235442c85c70b9e12dc25d8035008e01242c7859d01a203bc4cd8119060a177c474818103e2047c0a881a3011d0466110819d076903c60358113090e048c1898a15068602cc00983b708160c142248133140a07f42c080f100ee171c2e780ed094e163c01a80470092071446e859d101a1134068819701de266c53183b1011e0dd432c40b38166051c20887070d8a01ac243855b0422230438a8123061e02ac037801d023102ce38381bf0d8a004c390806b0e3202cc4ba871502a6266406688e9040e05dc37241538d8a004c390806b060a1c7c07c81df0dc902ce383806b090e02cc09141478e0e1b140358487064a0c7c044812280d71044075844700d60944279406b802603ac035411d8156051a084c6f70d121bb408e4075840e221c374401b887608bc1a486eb079100560ac81530e0d004e00d8509002a004c2938074802b149c00a807581d60f6200ac01b0a2a03b428985110a1213244e8897500ea01bc0b086a70dae1f143ff80ab0682112c1e6805f0846042400a4161803614244ba89d100ea01bc29383d90616145407681c10952144c28884f509920b0c44386e108720d0422586db02c2171c2e787ef0ada203433882dd0776147a037c7150d8a097438f40138a4e121c00987528037274403a84e1146201bc00d870701671b144ba8089910e1c5200dc97509c228c4037801b13a201d42088527090e1d2400980890ea501be20884e101d601bc15d8362811321dc10381fd01d61ba422680ec803713844e88075082207ac0fb847508be28c42938157037e006c04488cb061603ac05980ab037e221c45f85cf0fde203433882270956108c22487c50682002a113c2bd056e0c0c3ff40b38d9a1b5c34282c3123e1b0c0fd820703be03b43708133103213f41a085c70b9e1fbc52a88db0cb2203433880b30a9e0b7428f85eb050a08e200dc3f703c21a1400d41eb89c214f20f0c0ab129200ec084c13b0211022638c86db01121f5c1b2830511d21d340ab89d112ea01d43df80c502b502263a6871903d6274403a86db0952138447e8227115602240ab8411056e0a4c4dc84ab08be11e421181e1052a01bc474826306821bcc4e582490c7e12ec1f241eb89c227e427088fd0db601d43a682271156022403a86db03d613c40f08566811307dc04489b8844f286c15f837f04ba1efa0f5c71902ae23a40ad80c5063e1efa0b0c7f90eba13844fc8a4080bf1efc44386da8027004c3a6800700be1b24383813b029a173c40686bf02c1004e00388cb0eaa004c02fc9f90245004e36480ab06820c2c02f80130e7e236c161816192ea1d2202fc6c901560d0434a87070e820c2c1b389750e922674308860b0ba215a42cf86291016244c07681fb0dd2044c0b08a05109a29bc1c7857700bd063e2a587510a9607ac091818f0faa042c36f825d04130ba43e1420584ba1f0a0c7c54b0dbe152c0f5812304ba063a0f5c3250a9608143e186df0e3a1d443c881bf018a0fb410881570faa07ac2ea87eb0eb908162a58547000e0c6410289150ea20fcc0df8203859a0c6438e83ed0406055c0f242058a96) (ReplayFast.packedGroup 6 0xf43a6405f800e002c3ea871901c21f5c12880bd068e094c3bd86af0e9a06fc02d858f0db6017c051803d148a0a942e387ef0f7e1ecc3388319059a0ba428e8157096a079205ec74d0e32074407087d709ee0944254877b0d5e002c3ea8545140e016c3d985d50c7e19f436d8383025a067405e80c5049203dc3df41d183a209543d941d18e9a1c6412886db007a171c40181d084ab001c3a6871901c21f5c128834b1352171c40180eb0db608fc3df817105d204b405e8883002d07461c1812d017a03140e887be84a3094406a874d037e03843eb871902b20952128c74d01aa094407087d70db6094c00587d5054a1ecc38c805f0366095a128c0d504a21c6400580070faa082c0d983f304af084c1c1425181aa002c3ea871911d206cc128425580161f52129c0e1031e1f5a120c41d08360e5a11fc0ab047d03863a680e10e320c1400587d503661b6c474805f04a61ecc120820680bf002c1ed838305d2017c3d9424180161f540b585cd0aca09041c14253837e1c6436d805f0156172c0ab82e881c31d3438c830500161f540d988e904a207f43b2844701c20f6c1a84251837e002c38c8a41088e0f6c251424584b2097a120c15702e508fe00e899c81c30c943a6838300161f5448a83f301c21c6211ec171002d0236107808d0466036211bc7ef046d08ee33b86710ba208de31a8596846304fc4754161879a05820e8c1df02e20742115c367017a0c22113c13b11261daa10dc13b0849008e27c84b70952008c1cc85e90bca092c1888a2506de086a0e6c2c110c9021e232866b0ce6201433c858708ce2544043891c824f19e40a48549095203141b68311024e0bdc22f8a12824f052440180c506da049c0e6840c81270c9416680930c4108962b287fb05dd03de132830106ce05c423284f71411030618780ab02760fec25485c70b9e17340a4880d0ff603dc4988427073e03041f1407f86aa198c501807e809b10cc09f83d30c1100ae051804c805300a40154207840e00aa0fdc5270905005e29f801683ef14f400b41eb856a005a0f1c2a7002d077e274801683a7145400b41d1862e209a020c041071503fe2a280fe810304ec04041cf92ce0dda03fc93b00fd07360f18254801f0c7c00741598a8a05620e4c3f9072905b6186816c803b0c3c00e41b983820cfa004c4df0011068e10e823680c30fec0304179886605e20cec4d50475046e189811a831f002c0c7419780161ada0c6c00b0dbd03ce005878281df03bc079805701b5025e09f88c7101e025a01bc0370072103434a418784fa09fc1e541718552005a0b5c0a31409047e09b83a9030207344b9811f02d606420b3c35d0742155c0c281cf1285058e36d83fb0dbd00260df800901560314187815b02e21c3205bc00b040e00ac0ca80b682c307e4076415989ee00460998010801b003401540a7898e133428180a682a703ac22388c1083e1d320a3c6c9014628440ee85cd0ff61c1c0058751028e082c223840f106a1d320a3c7470e921d44364834b086e00120a1c7b90e3e1f143708753015604cc32f828d0c1104f60518a05012a171c401812d018a08f43df40dd80161b7c36281430daa1b6c1fd8068819b07c40f9818701ba033209cc3490876147a08ec7af018a1d1a073c3a708560f1206cc1f103e605f406c400581560c3c161800511b50036073800c8233279438f4105820a1d4a088c1e50b59042638e871f145e1c62082c9fd0e3d038e005871c81af12ec1dc82e0819b09bc2dd40b3838203f2043c105010d005e00b800b0fc61c841fc8383002e002c3f1872107f20fec3ec800707e604e412787c70f7613cc3aa80eb110e1b8a00bc0170f760c9406686e3000e1c8405987e501ae23043ec40d780161f8c0c7806c819b005c3dd8007048e13cc06b8211019a1f6206bc3ad0dc503560ef802a819b002c3f1842f0eaa06fc3908a4f04ed005e371801701a60eb200bc0cd0056005c10387e4802f1d5454085cd0ff6171c055800b0fc61c8406a87d9085e20d409d838106620ba407587c7002e0c9a06ac72110061d540a1812d018a038a066c0ab0eaa03343ec83ad06962a042e7880d133a038a069c00b031e0a92066c00b0fc602cc3f2842f00d204ec390404d82c600c4088849f009902d608a849f01ad02ce28b83ac80eb0a7c015406b838213f40084069869602c41c0405b8fd602d202ac1b30266016a023c0ed027608aa018c167092e06640cd83ee805700c401583830de900ae372800b0dfe011c37d83fb00621ba401585270d861bb405586651172171c2e785cd05d2200c0a48591101a1fec37b8a250cbe253c161830f0eb2280c1bb404780621ba401586c305a60e0c37a81430156011c2ad82530dee01a41c38a92808f0e0c37a80ab05a60c2c37480550ab608b437b801d109500c6374803101da06fc03580470df501ae372800b0dfe0c1c527842f0e01011e36186890422156c37a811d0ded00c600586ff0dca0fe40fc834f042500ae37287030dd200ac00586ff008e1c0403d86fb0062002c37f86e5008e1c0403d86fb081e055c0df86c30402084437b80d30dea0c3c00e88d102b602ac11240478dca055c36180470df608442ad83050dea034c099815a808f06fc00583070dfd00c600586ff0a921b0c37686890422156c37a80310ded00ae36183830dea))) (q (q (ReplayFast.packedGroup 6 0xfec09d88b90b96171c2e688050ff6240424484268067008400487b9000a0d0c02f871f0dc21d4c0f0823f00650026004830480730d0c05883f7117225242e385cf0b9a00ec401880d0aca1fec0578080801b00343db403385d21f12010c00901a9006e18983f5074a18242e785cd070e20343fd89c3129a253c054893506c1005e00587e08013006c002805f00660174004806507f606cc219813f047608dc02985bd0d761e1c370805503260bfc02b85cf0b9a0e0c40687fb0f7225cc4c183130041002614c805d0066017c09f84a90036078c0028069086606cc1fd82370da616f402a890b0326064402b81fd01da011c0e08181030a05f42e385cd12be15943fd8535084e00e425d80170012036c092815f020216a4041855280d3002c0c682ff0b9e0e0c174880d0246018c3e14017886604fc47385cd0ff6109c25d85650a6a05541fd8983036626142e381bf046e16f40c9805700aa242c2f086d30012036c106801702ce0d9c19b832a80bb00cc02f801b03c60014103805d01da074c00b836700ca09ac1c182e90285017602f8005003600cc103806500ba063c0dc405d87f606cc219813f09521b8454c82370b8e17342de88030aca1fec08f819303220a1c08c8535026a070c0be83f100ba26043cc4065801606343f080d307061eda019c01b00661c7c002818f0d8a0a941c187128067081c00d86c5000a017c09f870702ee01fa010c343014a027413a401b800a017c00d802107ee001c0198a3b137a18d432a80b301da074c0fb845f0ea6063c030403380161f840c782e28043006c002805f0532081c0108a3b137a18ec2e8816b0d91008600583f7074a1b7c079819702d6044c05185c70b9e17342ce87fb130624bc211843f03fa14940768331025603ba00dc05f027e0014071843307ea006c38f818f0949006e02f80e30d8a081c0fe80a3083e03b200ac1d5112a173c0d1859d015a0084426400d82161d42002c007002a0014012800b040e07f407680a3001a054c3a8400d800a07f402f820701da0a640fb845f001a002c22380a3027a107c38e4015860a0012006c1df047900262198137046e1b4c2f085bd03e201540c280d8800b017c006871f000a002407080a30ea622e42e685650276002c3f0801507062a1c04a401581c2028c3a988b90b9a1fec4988382801b017c002800704160fcc0058009001a028c00d8669002a08c40b0401580be0014004800d000e006c383803d0b9a1fec2e388030ba206fc00586690d1a12a410583f3048e0b54198833d069a00cc38a80c5081a09dc1d28109002a0f0c0a081a30f1613e416584c0806705c4193401b801a028c02f800704160fcc16a813b03ba17342b287fb003610f40f380b9130608b41418331067a05740a38065026a068a00dc00d0146017c09d81dd0b9a1fec005801b0ea220d41c1401b801a028c003805f027607742e3880304160fcc00581bf00360e0c101803302590196079813b094a086c1e2854d067a0d341d3839b0d05003602f86c9031a1b140df842f031500160038009000a1ee407089c5079d0016006800900be019402f843d027e002c0df8069007a17342b285bf0ff601e438981090696001403fc2e90e2901e602f843d027e293c03c812307f604d402a89eb0172039c19e81a280f3002c02f834b0092001410440698d8a06fc02f843d027e293c06e400d801200343dc8753001202c435d871f00be22e437081e103f203b417487c505860c3c17c400d80be0034032c70700161d443a3804982760fec2178068801b001c005800d0e2619a41a580b10d8a00141e6871501da05c40e98016801b002c02f875d0b9e2034006801b0f6e042c1748a170f85006e3ae85c7100600dc2e687fb027612a41fd842f11d629fc4a7828903f20cf4076839b117626041bd840700922442006c00b0dbe017c3ae85cd0ff604ec2178a2f01b9002602f80d5001200343838753011e006a006c009000e082c06a800b00be06fc006871d01fa09da006c1bf0016006c00687e0803710f40c5400d937a0e0a004c0090e0e00243a3800d001203543a9800b00be04fc21e814d0b9a1fbc3fd867114d2263400d86950ea20ba40f6809a801b002406a805f0032038436a86c507f6003200cc00b0ea100360d9843d027e08ec48882370da604e42de819300f2006402e85770ae2012a004c1bf00be035409f800b00ca002438f87b9017a1f8405581b31172172c07585cd029e1fec2c3800c8013019400381bf00be035409f843d102e17342b287fb0b0e00243898123149e0fec0d9813504ee0b3c0e182ef056228e2004c0eb00be035421e813f037e205c2e687fb14d2002c004810907d9002605581bf102e17343fd85cf101a171c401843d001604fc52782e900fe1f0c00482c3061e004c0738103039d01fe05581bf102e17343fd85650b9e16442e38803087a04fc1fd8535026a08c416789730386055416c807e80cb0354070800b037e017c09f843d0d8a1b340c686d511ce058c10d81b3137a089c11b85cd0672244411a86550ff60e7c4c18064813703043a4408381360242032c56f0c96012c03280830185038601286e0817b0f6c223400d88660fec09d83c512620e8c0f1800d06420c9c15581710932117c122400d801a07ac1f0405f84a203843eb80bd00be235c33b85d10db6) (ReplayFast.packedGroup 6 0x10601a871e807b002406a4021807a010400c804301da00841c14043801207e2020c05f007a0104002854500d90106004800b00822074070803d00be04ec2238053025a0174272812e80830c143f0400180be04ec4a780050a0612a4004820f111e1ab41c688bb017e054400080cd086208cc144818700b20a2a01ec0e300be0024182871f085e001427b86c5048e111c38384a9012a0e9423281bf006603fc03a8635039a15fa019c05f000a00f4407832c805f001402f801b09ee151c071870b0d1a1c4c362842f070a0c4c05584a90cd619dc33981f5132e01cc33c85690b0e050409883bf045e0b141638071016a101435281450336252a015c3130682151c27b85c90b02163c313867d00e20aca00dc0050012017c071870b0d1a1c7c38986c50a9200a4089816d0e2a0ba438384650686029408983f5062606fc00d865b02620d0c019892905ca25341e0802f0c8e20142b485dd0ca200aa019c3f5074a181c308860d0c1620142b485870c52119c019403580120c1200ac17f0306075a004c005002a017c0268009002a017c02080350086038451d87fd05fd00d61c180348087001400a85491312017a020c035002a017c1c1871f03fa02cc07640358012017c00a8433000a010c27b85450b2619ac33b86710ce619d433c85a70b6a18d42c3862b00ae09dc025813703660fec3fb890b076626b44b9898300c20644534828707960aac1d1845f08d208b41f0814f02ea00d4022804f04da062418580eb0b6e0d1c44f804080af001427b801500be15142c986710c6a28ea021c043088e010c00a805f00960024219893d0c7617440b580e08087012c00480570ede1a8c36a80a300861d1a02bc009000a00542a4804b00be262421981b307f609dc13c81370162021432a849708be015c1f6830b0e8202345024057826e239c11285cc8097002400a805f00961c4c223813f147602c43838a670c75012e383804b0012017c09f81bf142a076c2e78713101a018c03f404b81021c1a021c05f002a10cc09b81b3010a16f40c980570322242c02a85e107f6001447381bf0b961b4c11385c70b9a05540a888030aca1fec40d8983008606242dc85bb0b6e15c42ab806704de0eac02580c701be04340818106810b1fbc4bd4081802a06fc07e805e8013001400a805f0012013627b8545027e164c33b85d1118e01b438340098012081c223801500be1c7c0d98433020900c61cb8241037a06ac0fd40098012001400a854900be00c44c483828063002400284a9002a152402f8383017611941d283f5125628ec15782ad035a18c4402867914c2183c53c82fd07ba0204125836d022e085c3834009810a00243a38015000a017c0df80fd102e09dc17485c7024e1eba004c009002a0014042805f027e12a42a48433062602ac018804d1312251410e822f011a076425c84bd084e18c431d86390c6a19e42b4880d0caa01c4489893b129a23d4030404d810a0024383803181560c4c02f813f000a00542a484330c1201342e385cf0b9a087440186790b2220343fd8587006e00c2046c13f0866173c2e6880d0aca1fec2c3894d02e625cc030839f034a277a03cc313128a08d425481bf1172172c2e385cf0b9a05540a888030b2220343fd8079021e05a2018c94d078a02d4018839f096a0f7a004c01500be0fec389805f002a0fec38380850156001402f801507ea025c1fd83f3027e10cc30485c70b9e17341c388030cf21644406862b0ff6161c01b89c301ae2534531800903de02341b3871504f2093c18f83e6812f0c2c1f6408d862612a42a4808d012e122c157852f095a13fc10a82170805025e189894d0a92126c1c9846908c604541a9408d8a9206d4249848d0726043c08b4085802a017c04680970d8a1a1436686d507da0ba418586c90dae0b0c002836d002a06cc02f813f0a9206fc43c8099013e021440d89850aa617bc2b7824d009612c430b81b0810b0b0c002836d0a92017c2d685af0b6605240d486330c56032416d8084813306fc09f88b90b96171c2e785cd02aa052431585650362032204bc005002a152402f89890d8902361fd86c4810315242f785f307360df427f837112a101a633c8803041e068444780a70455010e002808d00bd0086002804300bd005600a805f000a002c0718179031a05ac2e687fb127a01a4223401580be038c00a843d0042048c0408247011e293c1f6408180be00140478998804300540718081000a0084005805f0032239c04b85c7066205240c680eb05d20c9c53b87c28103002c16a800d00bd008600280f10319005610380168013177c40181bf00be04fc254800501da140c107888f03e60f540e5866f13021552002c00900420204002805f013209ac04080210012001402f80990276028c0ee87ef0ce2044c1a38019031e034c09181bf0706274c28e860312fe0fdc00a4099868e038c2178a470cee174401e8706812b017c1fa83828107202431989f481031b1402f8009000a09ac0c640799226270c4a6839d06aa05944a74065814a0c4c1fd86110c7602bc04c89c307c6109a019c0d1017e0d542ab80b5055e0bcc204400980660024370805f0e3e005c0038753070601760df83fb02760e940ab803b00a604b4067812f14a20b3418c811080a70e942ea85d90c6615942c18a97084d00ee0ab83a5037e)) (q (ReplayFast.packedGroup 6 0x143a3802d0e25002e00280070036052c18280270002002c008813303660fe40078a15068600540b5800d0b9e1c243a440118016006c01186c4801b17dc002400b800a001c00d814b004e000418286d50e8e0474389815707f204b441e81728003001c005812300021b7a001c007001a000c01a824705360064199400f840e001e0028007001e002410080eb122a00a450a8011002e1f1438f86e10ea61ee418780c5037e00740ab8020802313dc00885450056281c43186c9061e1d22015c0050daa1a8c3b787130e8e047402d85d5025900460058123031a1d443e1801d142d003e003800f0dc200a43dc83430ea608fc015400f800e0d1c0c780090052285400d800f00222454185885b111a1b542c7811d007d004607c86010da9003e3d780d30dad001e0028009000e080407589150052003c00886e10ea61c7c3e287b9037e055c187801d018a02ac010c8d102b604a40104011800a002410080eb0052003c48a854501aa10dc0e4889d0e0e1b140238712801f001426d814b0012002c09180e3031a1d4404787c30156055c187801d018a1c34507884a800f001400484a9001e001c279801b06160c941d78011005e005c37087530f8a1ee41fc81bf02ae007411f80c5058602ac206815b117a1c342ec85db025208b4022816f0b0e164401c838901a100be002800f000e002427983250036004401783f901aa06cc10986c901a61d1a017c00b024606341028750801f03540078005002e1d4c016871e801f001406a801b0296009c00284f70076003c23284370a3619ac33c83290dae0a943d7402b80361f12008c71300de1c1a007c00b0246063435b8783034d001613c8277001e13cc18583050706111c017820705d2285400883430066216452a84230baa163c01b80150002044c01f8023026606cc50289130142173c2e6859d101a16fc5428a6305ca253402a819101f60012011c0890e0d005636486d7037e247a008c00f060a081c1748383088e1b543d787130e8e04cc0bb4005800a0054140400f80220e0c50a802f088e008c1a1802b0ea61b840df88870626236c3e282c1001d00ae22383430706285413c8277031e13cc1858261054a1b22011c44700220e0c005876f0d461d1c3dc86d50f6e1c4c0c7805b0b1e213c20c4011888e00ac17480d50022008c3a986e10e3e1f1405581330779008e0c78341054a063436486c502660b22008c38300161dbc3a387b90daa1edc38987af037e063c21b88e7026606cc00885c70b9a0b2403584b709f6200c0a485bf068a170c3f48191033e008a015c03b00160e0c06a8031005600f4370818d0d921b140df8158807b0a9448d81428063002c1c187470f721edc0df81590e250036001800d00f900ae015802f04ee00c2015c291005e09dc1278121005500ee0c78549002d006600c8228800302dc000403984ce0002001c003000100d61218000806701dc000402f838a0002015c2f5000100a61088000804f009c0004021902a000200dc55b000100662218000800b001411c400d88a60002004c40f000100161db800180120c14000802101e500060068019007a00140048747000200bc02f813b0116010a00cc0050002017c1c180290d9200642a480350ea601b402f803d0002001446b801b11c100a61c1800900520c1401e80050002017c09d808b002e1b84051803a80530024182805f01c60fd400280010a920e9401e800900521b8434284f711ae10bc043402981c600f4019871e80431d040df805f09521b3400280010a9200343b78223043a088410f878714b613dc21786310cd615ec28c83c30c2a0cc41fa87e901261dca00dc43510c219dc0a081990ba20392006c02105aa0004004805f0016006c3f08029031a065403187c3001a0ba200dc05f00020b54010801b027600142a483fb007a0d0c0588039062625140898581043a08d402885d50b1e189c33e8913007e03d4024804100550126254895d06b629540654041800a0b5402f800100720c4c010801b07f62514117803d0a92044c09d83430162160431389d7043a163c489893b007e03d447a811b0cfa194c25480ed03fe019424b85d1035e123c45c821880730b5401e80b10002017c010801b0d9200e445c82e90b9e1b5c40680628057017c000831305aa008400d83fb128a08d4117821d015600142a4813b09521aec3a9875903c206fc03c88b90f8a06bc0db85c70b9e173412788030b221fec03481e9129e280c2014021800a000402f84f70a8e0d0401084a9027601241898421015617240fa858101e6065c02084290baa19f401589a506d60e6c00c83ab02aa0fba024c05f004204ec0058001068200142a384f7031a058c2178637070a020c116866b0ce2194c31a8835084e09e413b83a306ae1b5c18f83e9049e117c5478262808f19dc2e88a8080830004002854709ee017c21d822f132d008616a802f0003002401080010082010e42987b880830004010871300420004091800500be1d1c03d84468003002406a800903f2017c076804100020d2c0588049008e0f3407985c7085210ec00c81c7000a083c26c85030012200c2ef88bb0d5a0544066400181da0104002850300be002407084a9008e07042e385cd0ba2200c2ef895f0ff60c140e0805f002e1aec1fd80010ea5010602f8041069602c41e6842f01c5) (q (ReplayFast.packedGroup 2 0x2c0128207000603ac0518001001e004409981b307f205ac00685cf0b9a1d244068565061e0b0c1708a0f02f50046002800700120c140058003000203ac48a800f040e0094051801b09b61c1c3468715037e26a41878a83018a0b0c11f81bb00260a8c00e85c701d225a419d801f0a5615b40488358801f) (ReplayFast.packedGroup 0 0x5000e006c0a583050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401725 : (runProg 6 (evenMask 217) (s2401725,get4 s2401725 0) p2401725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h58 h60 h92 h94 h96 h100 h122 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401725 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 Z1536 94),(R u124 Z2675 124),Z3689⟩,⟨(R u7 Z340 7),(R u37 Z1909 37),Z2855,Z3886⟩,⟨(R u7 Z722 7),Z2218,(R u57 Z3117 57),Z3978⟩,⟨Z1028,Z2424,Z3386,Z4094⟩⟩,⟨⟨(R u1 Z42 1),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3752⟩,⟨Z451,(R u37 (R u7 Z1974 7) 37),Z2888,Z3920⟩,⟨(R u65 Z840 65),(R u100 Z2260 100),(R (R Z3184 u30 30) u58 58),(R Z3998 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z2487 u80 80) u128 128),Z3463,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u100 Z1753 100),Z2781,Z3787⟩,⟨Z497,Z2064,(R (R u57 Z2929 57) u58 58),Z3938⟩,⟨(R u26 Z884 26),Z2341,(R (R Z3261 u95 95) u128 128),(R Z4036 u91 91)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2560,Z3534,Z4142⟩⟩,⟨⟨(R Z271 u5 5),(R u100 Z1860 100),Z2807,Z3841⟩,⟨Z618,(R Z2141 u58 58),(R u124 (R u121 Z3026 121) 124),(R Z3958 u76 76)⟩,⟨(R (R Z964 u84 84) u91 91),Z2371,Z3333,Z4057⟩,⟨Z1358,Z2618,Z3593,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u94 Z1546 94),(R u124 (R u100 Z2681 100) 124),Z3708⟩,⟨(R u71 Z367 71),(R u37 Z1913 37),Z2863,Z3897⟩,⟨(R u71 Z746 71),Z2222,(R u121 Z3132 121),(R Z3983 u84 84)⟩,⟨(R Z1049 u5 5),Z2451,Z3424,Z4100⟩⟩,⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1703 65) 101),Z2758,Z3760⟩,⟨Z455,(R u101 (R u71 Z2000 71) 101),(R (R Z2910 u88 88) u128 128),Z3924⟩,⟨Z864,(R u37 Z2278 37),Z3220,Z4004⟩,⟨(R u71 Z1171 71),(R u57 Z2497 57),Z3500,Z4129⟩⟩,⟨⟨Z158,Z1765,Z2790,Z3793⟩,⟨Z512,(R u57 Z2076 57),(R u121 Z2939 121),(R (R Z3943 u76 76) u91 91)⟩,⟨(R (R Z912 u84 84) u90 90),Z2346,Z3272,(R Z4042 u91 91)⟩,⟨(R u57 Z1250 57),(R Z2566 u58 58),Z3564,Z4147⟩⟩,⟨⟨(R u71 Z319 71),(R u100 Z1868 100),Z2815,Z3868⟩,⟨Z656,(R Z2164 u122 122),(R u121 Z3037 121),(R Z3963 u91 91)⟩,⟨Z976,Z2383,Z3339,Z4061⟩,⟨(R Z1364 u28 28),Z2642,Z3620,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1568,(R u124 (R u100 Z2690 100) 124),Z3715⟩,⟨Z410,(R u101 Z1934 101),Z2874,Z3901⟩,⟨Z769,Z2230,(R u121 Z3142 121),(R Z3989 u84 84)⟩,⟨(R Z1098 u30 30),Z2458,Z3437,Z4115⟩⟩,⟨⟨(R u65 Z70 65),Z1730,Z2765,Z3775⟩,⟨(R u26 Z459 26),(R Z2033 u36 36),(R u57 Z2921 57),Z3928⟩,⟨(R u26 Z873 26),Z2329,Z3233,Z4009⟩,⟨Z1194,(R u121 Z2519 121),Z3512,Z4133⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1817,Z2795,Z3826⟩,⟨(R Z569 u28 28),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122),(R Z3949 u76 76)⟩,⟨Z919,Z2358,Z3318,(R Z4046 u91 91)⟩,⟨(R u121 Z1279 121),(R Z2591 u122 122),Z3570,Z4152⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1891 101),Z2832,Z3876⟩,⟨(R Z677 u30 30),Z2170,(R u124 (R u92 Z3098 92) 124),Z3969⟩,⟨Z986,Z2392,Z3353,Z4086⟩,⟨(R Z1469 u30 30),Z2646,Z3645,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1574 u32 32),(R u37 Z2716 37),Z3721⟩,⟨Z444,Z1957,Z2882,Z3907⟩,⟨Z811,(R u124 Z2252 124),(R Z3179 u58 58),(R Z3993 u84 84)⟩,⟨(R u7 Z1135 7),Z2472,Z3449,Z4119⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1735 u36 36),Z2769,Z3782⟩,⟨(R (R Z489 u76 76) u90 90),(R u100 Z2054 100),(R u57 Z2925 57),Z3932⟩,⟨(R u26 Z878 26),Z2335,Z3237,Z4013⟩,⟨(R Z1203 u32 32),Z2544,Z3521,Z4138⟩⟩,⟨⟨Z265,(R u100 Z1850 100),Z2799,Z3830⟩,⟨Z602,Z2128,(R u57 Z3012 57),(R Z3953 u76 76)⟩,⟨Z932,Z2367,Z3325,Z4052⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2604,Z3577,Z4157⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R Z1904 u69 69) 101),Z2841,Z3880⟩,⟨(R u7 Z714 7),Z2194,(R u57 Z3110 57),Z3973⟩,⟨(R Z995 u28 28),Z2411,Z3380,Z4090⟩,⟨(R u96 (R u94 Z1528 94) 96),Z2654,Z3665,(R u96 (R u94 Z1528 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u94 Z1540 94) 96),(R u100 Z2676 100),Z3691⟩,⟨(R u7 Z341 7),(R u37 Z1910 37),Z2856,Z3888⟩,⟨(R u7 Z723 7),Z2219,(R u57 Z3118 57),Z3979⟩,⟨Z1030,Z2430,Z3388,Z4095⟩⟩,⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1678 1) 37),Z2753,Z3756⟩,⟨(R u26 Z452 26),(R u101 (R u71 Z1988 71) 101),Z2897,Z3921⟩,⟨(R u65 Z845 65),(R u124 Z2261 124),(R u94 Z3204 94),(R Z4000 u91 91)⟩,⟨(R u7 Z1146 7),Z2488,Z3469,Z4124⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z1754 100),Z2784,Z3789⟩,⟨Z499,(R u57 Z2067 57),(R u121 Z2935 121),(R Z3939 u76 76)⟩,⟨Z897,Z2342,(R (R Z3262 u95 95) u128 128),(R Z4039 u91 91)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z2562 u58 58),Z3545,Z4143⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1865 100),Z2808,Z3854⟩,⟨(R Z621 u5 5),(R Z2142 u58 58),(R u124 (R u121 Z3027 121) 124),(R Z3959 u76 76)⟩,⟨(R (R Z968 u84 84) u91 91),Z2372,Z3334,Z4058⟩,⟨Z1359,Z2619,Z3610,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1564,(R u124 Z2684 124),Z3710⟩,⟨(R (R Z386 u80 80) u88 88),Z1931,Z2865,Z3898⟩,⟨(R u71 Z749 71),Z2223,(R u121 Z3136 121),(R Z3985 u84 84)⟩,⟨Z1067,Z2454,Z3427,Z4101⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),Z2760,Z3762⟩,⟨(R u26 Z456 26),Z2011,(R (R Z2911 u88 88) u128 128),Z3925⟩,⟨Z865,Z2299,Z3227,Z4006⟩,⟨(R u71 Z1174 71),(R u57 Z2499 57),Z3501,Z4130⟩⟩,⟨⟨(R Z163 u36 36),(R Z1787 u36 36),Z2791,Z3820⟩,⟨Z519,(R u57 Z2080 57),(R u121 Z2940 121),(R Z3944 u76 76)⟩,⟨(R (R Z914 u84 84) u90 90),Z2348,Z3278,(R Z4043 u91 91)⟩,⟨(R u57 Z1251 57),(R Z2567 u58 58),Z3566,Z4148⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1869 100),Z2824,Z3873⟩,⟨Z665,(R Z2166 u122 122),(R u121 Z3039 121),Z3964⟩,⟨Z977,Z2385,Z3341,Z4063⟩,⟨(R Z1365 u28 28),Z2643,Z3632,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1569,Z2700,Z3716⟩,⟨(R u65 Z415 65),(R u101 Z1936 101),Z2878,Z3902⟩,⟨Z771,Z2236,(R u121 Z3143 121),(R Z3990 u84 84)⟩,⟨(R Z1102 u30 30),Z2460,Z3439,Z4116⟩⟩,⟨⟨(R u65 Z71 65),Z1731,Z2766,Z3776⟩,⟨(R u26 Z460 26),(R Z2034 u36 36),(R u57 Z2922 57),Z3929⟩,⟨(R u26 Z875 26),Z2330,Z3234,Z4010⟩,⟨Z1195,(R u121 Z2529 121),Z3514,Z4134⟩⟩,⟨⟨Z247,(R u100 Z1846 100),Z2796,Z3827⟩,⟨(R Z570 u28 28),(R u121 Z2106 121),Z2999,(R Z3950 u76 76)⟩,⟨Z921,Z2359,Z3319,(R Z4048 u91 91)⟩,⟨(R u121 Z1280 121),(R Z2593 u122 122),Z3572,Z4153⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1892 101),Z2833,Z3877⟩,⟨(R Z678 u30 30),Z2185,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z3970⟩,⟨(R Z992 u28 28),Z2394,Z3372,Z4087⟩,⟨(R Z1470 u30 30),Z2647,Z3651,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1577 u32 32),(R u101 Z2729 101),Z3722⟩,⟨(R u26 Z446 26),(R u37 (R u7 Z1962 7) 37),Z2883,Z3908⟩,⟨(R u1 Z814 1),(R u100 Z2254 100),(R (R Z3180 u30 30) u58 58),(R Z3994 u84 84)⟩,⟨(R u7 Z1137 7),(R Z2482 u128 128),Z3454,Z4120⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u100 Z1749 100),Z2770,Z3783⟩,⟨(R (R Z492 u76 76) u90 90),(R u100 Z2055 100),(R u57 Z2926 57),Z3935⟩,⟨(R u26 Z879 26),Z2336,(R Z3258 u128 128),Z4015⟩,⟨(R Z1206 u32 32),Z2547,Z3524,Z4139⟩⟩,⟨⟨Z267,(R u100 Z1853 100),Z2802,Z3833⟩,⟨Z605,Z2135,(R u57 Z3013 57),(R Z3954 u76 76)⟩,⟨Z935,Z2368,Z3327,Z4054⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z2613,Z3578,Z4158⟩⟩,⟨⟨(R u7 Z336 7),Z1905,Z2843,Z3881⟩,⟨(R u7 Z716 7),Z2195,(R u57 Z3111 57),Z3974⟩,⟨(R Z996 u28 28),Z2414,Z3382,Z4091⟩,⟨(R u96 (R u94 Z1529 94) 96),Z2660,Z3668,(R u96 (R u94 Z1529 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R u94 Z1541 94) 96),(R u124 Z2678 124),Z3696⟩,⟨(R u7 Z343 7),(R u37 Z1911 37),Z2858,(R Z3895 u76 76)⟩,⟨(R u7 Z725 7),Z2220,(R u57 Z3123 57),(R Z3980 u84 84)⟩,⟨Z1032,Z2435,Z3390,Z4096⟩⟩,⟨⟨Z61,(R u101 (R u65 Z1692 65) 101),Z2754,Z3758⟩,⟨Z453,(R u101 (R u71 Z1997 71) 101),(R Z2906 u128 128),Z3922⟩,⟨(R u65 Z849 65),(R u124 (R u100 Z2263 100) 124),(R (R Z3205 u122 122) u128 128),Z4001⟩,⟨(R u7 Z1148 7),(R u57 Z2490 57),Z3470,Z4125⟩⟩,⟨⟨Z141,Z1758,Z2786,Z3791⟩,⟨Z503,(R u57 Z2070 57),(R u121 Z2936 121),(R (R Z3940 u76 76) u84 84)⟩,⟨Z909,Z2343,Z3266,(R Z4040 u91 91)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2563 u58 58),Z3550,Z4145⟩⟩,⟨⟨(R u7 Z305 7),(R u100 Z1866 100),Z2811,Z3861⟩,⟨(R Z647 u69 69),(R Z2143 u58 58),(R u124 (R u121 Z3028 121) 124),(R Z3960 u84 84)⟩,⟨Z973,Z2374,Z3335,Z4059⟩,⟨(R Z1362 u28 28),Z2620,Z3612,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1565,(R u100 Z2685 100),Z3712⟩,⟨(R u1 Z389 1),(R u101 Z1932 101),Z2866,(R Z3899 u84 84)⟩,⟨Z759,Z2224,(R u121 Z3137 121),(R Z3986 u84 84)⟩,⟨Z1076,Z2456,Z3432,Z4102⟩⟩,⟨⟨(R u65 Z67 65),Z1712,Z2762,Z3763⟩,⟨(R u26 Z457 26),Z2025,(R u57 Z2919 57),Z3926⟩,⟨(R u26 Z866 26),(R u101 Z2304 101),Z3231,Z4007⟩,⟨Z1186,(R u57 Z2503 57),Z3508,Z4131⟩⟩,⟨⟨(R Z164 u36 36),(R Z1788 u36 36),Z2792,Z3823⟩,⟨(R (R Z540 u76 76) u91 91),(R u121 Z2093 121),(R u121 Z2942 121),(R Z3946 u76 76)⟩,⟨(R (R Z916 u84 84) u90 90),Z2349,(R (R Z3289 u32 32) u60 60),(R Z4044 u91 91)⟩,⟨(R u57 Z1253 57),(R Z2588 u122 122),Z3568,Z4149⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1870 100),Z2829,Z3874⟩,⟨Z667,(R Z2167 u122 122),(R u124 (R u92 Z3087 92) 124),Z3966⟩,⟨Z980,Z2388,Z3351,Z4064⟩,⟨(R Z1366 u28 28),Z2644,Z3635,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1571,(R u37 Z2703 37),Z3718⟩,⟨Z440,(R u101 Z1937 101),Z2880,(R Z3905 u91 91)⟩,⟨Z776,Z2250,(R u121 Z3144 121),(R Z3991 u84 84)⟩,⟨Z1121,Z2461,Z3443,Z4117⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1732,Z2767,Z3778⟩,⟨Z473,(R u100 Z2048 100),(R u57 Z2923 57),Z3930⟩,⟨Z876,Z2332,Z3235,Z4011⟩,⟨Z1198,(R u121 Z2532 121),Z3515,Z4135⟩⟩,⟨⟨Z261,(R u100 Z1847 100),Z2797,Z3828⟩,⟨(R Z571 u28 28),Z2117,(R u57 Z3010 57),(R Z3951 u76 76)⟩,⟨Z922,Z2361,Z3321,(R Z4049 u91 91)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2594,Z3574,Z4154⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1895 101),Z2834,Z3878⟩,⟨(R u7 Z710 7),Z2191,Z3105,Z3971⟩,⟨Z993,Z2401,Z3373,Z4088⟩,⟨(R Z1472 u30 30),Z2648,Z3661,(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101),Z3724⟩,⟨Z447,(R u37 (R u7 Z1971 7) 37),Z2884,Z3914⟩,⟨(R u1 Z827 1),(R u124 Z2255 124),(R (R Z3181 u30 30) u58 58),(R Z3995 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z2484 u80 80) u128 128),Z3456,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u100 Z1750 100),Z2771,Z3784⟩,⟨Z493,(R u100 Z2056 100),(R u57 Z2927 57),Z3936⟩,⟨Z880,Z2339,(R (R Z3259 u95 95) u128 128),Z4016⟩,⟨Z1235,Z2553,Z3530,Z4140⟩⟩,⟨⟨(R Z269 u5 5),(R u100 Z1855 100),Z2803,Z3835⟩,⟨Z609,(R Z2138 u58 58),(R u57 Z3014 57),(R Z3955 u76 76)⟩,⟨Z938,Z2369,Z3328,Z4055⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2615,Z3579,Z4160⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z1906 37),Z2847,Z3882⟩,⟨(R u7 Z719 7),Z2196,(R u57 Z3112 57),Z3975⟩,⟨Z1025,Z2418,Z3384,Z4092⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z2668 u36 36) u60 60),Z3670,(R u96 (R u94 Z1530 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 (R u94 Z1542 94) 96),(R u100 Z2679 100),Z3707⟩,⟨(R u7 Z344 7),(R u37 Z1912 37),Z2859,(R Z3896 u76 76)⟩,⟨Z728,Z2221,(R u57 Z3124 57),(R (R Z3982 u84 84) u91 91)⟩,⟨(R Z1046 u5 5),Z2439,Z3401,Z4099⟩⟩,⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1698 65) 101),Z2755,Z3759⟩,⟨(R u26 Z454 26),(R u101 (R u71 Z1999 71) 101),(R (R Z2907 u88 88) u128 128),Z3923⟩,⟨Z859,(R u124 (R u100 Z2266 100) 124),Z3211,Z4003⟩,⟨(R u7 Z1149 7),(R u57 Z2493 57),Z3477,Z4128⟩⟩,⟨⟨Z155,Z1763,Z2788,Z3792⟩,⟨Z505,(R u57 Z2074 57),(R u121 Z2937 121),(R Z3941 u76 76)⟩,⟨(R (R Z911 u84 84) u90 90),Z2345,Z3267,(R Z4041 u91 91)⟩,⟨(R u57 Z1248 57),(R Z2565 u58 58),Z3563,Z4146⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u100 Z1867 100),Z2813,Z3866⟩,⟨Z652,Z2148,(R u121 Z3036 121),Z3961⟩,⟨Z974,Z2382,Z3337,Z4060⟩,⟨(R Z1363 u28 28),Z2641,Z3613,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1566,(R u124 (R u100 Z2687 100) 124),Z3713⟩,⟨(R u1 Z398 1),(R u101 Z1933 101),Z2869,(R Z3900 u84 84)⟩,⟨Z765,Z2227,(R u121 Z3138 121),(R Z3988 u84 84)⟩,⟨Z1080,Z2457,Z3433,Z4114⟩⟩,⟨⟨(R u65 Z69 65),Z1729,Z2764,Z3764⟩,⟨Z458,Z2031,(R u57 Z2920 57),Z3927⟩,⟨Z868,(R u101 Z2317 101),Z3232,Z4008⟩,⟨Z1189,(R u121 Z2516 121),Z3509,Z4132⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1799 100),Z2793,Z3824⟩,⟨Z548,(R u121 Z2096 121),(R u121 Z2944 121),(R Z3947 u76 76)⟩,⟨Z917,Z2356,Z3317,(R Z4045 u91 91)⟩,⟨(R u57 Z1254 57),(R Z2589 u122 122),Z3569,Z4151⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R Z1888 u5 5) 37),Z2830,Z3875⟩,⟨(R Z675 u30 30),(R Z2169 u122 122),(R u124 (R u92 Z3088 92) 124),Z3967⟩,⟨Z982,Z2389,Z3352,Z4085⟩,⟨Z1447,Z2645,Z3644,Z1447⟩⟩⟩,⟨⟨⟨Z35,Z1572,(R u37 Z2710 37),Z3719⟩,⟨(R u26 Z443 26),(R u101 Z1939 101),Z2881,(R Z3906 u91 91)⟩,⟨(R Z782 u32 32),(R u100 Z2251 100),Z3158,(R Z3992 u84 84)⟩,⟨Z1129,Z2463,Z3445,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1734 u36 36),Z2768,Z3780⟩,⟨(R (R Z487 u76 76) u90 90),(R u100 Z2049 100),(R u57 Z2924 57),Z3931⟩,⟨Z877,Z2333,Z3236,Z4012⟩,⟨Z1201,Z2541,Z3519,Z4136⟩⟩,⟨⟨Z264,(R u100 Z1849 100),Z2798,Z3829⟩,⟨(R Z572 u28 28),Z2126,(R u57 Z3011 57),(R Z3952 u76 76)⟩,⟨Z926,Z2366,Z3322,Z4051⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2600,Z3575,Z4156⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z2837,Z3879⟩,⟨(R u7 Z713 7),Z2193,(R u57 Z3106 57),Z3972⟩,⟨(R Z994 u28 28),Z2406,Z3375,Z4089⟩,⟨(R Z1499 u95 95),Z2651,Z3663,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1672 1) 37),(R u101 Z2738 101),Z3733⟩,⟨(R u26 Z450 26),(R u37 (R u7 Z1973 7) 37),Z2885,Z3919⟩,⟨Z833,(R u124 (R u100 Z2257 100) 124),(R (R Z3183 u30 30) u58 58),(R Z3997 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z2486 u80 80) u128 128),Z3458,Z4122⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z1752 100),Z2772,Z3786⟩,⟨Z496,Z2061,(R u57 Z2928 57),Z3937⟩,⟨(R u26 Z882 26),Z2340,(R (R Z3260 u95 95) u128 128),(R Z4034 u91 91)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2557,Z3531,Z4141⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1856 100),Z2806,Z3837⟩,⟨Z612,(R Z2140 u58 58),(R u57 Z3015 57),(R Z3956 u76 76)⟩,⟨Z943,Z2370,Z3331,Z4056⟩,⟨Z1353,Z2616,Z3589,Z4161⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1908 37),Z2850,Z3883⟩,⟨(R u7 Z720 7),Z2217,(R u57 Z3116 57),Z3976⟩,⟨Z1027,Z2420,Z3385,Z4093⟩,⟨(R u94 Z1535 94),Z2674,Z3679,(R u94 Z1535 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401725 ok2401725)
