import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s505165 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 69826572574823) (lf 136355548954736) (lf 1161964988953313284)) (node (lf 2751766533) (lf 3211543) (lf 2751766533) (lf 2751766533)) (node (lf 106115691405471) (lf 3506553) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060287959238) (lf 131953878499386) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 9961593105864873607174) (lf 16712016057) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416622121) (lf 3424565) (lf 35737416622121) (lf 35737416622121)) (node (lf 1613893) (lf 835591) (lf 1613893) (lf 1613893)) (node (lf 136903761928345) (lf 835651) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 14429708439) (lf 17114833089) (lf 14429708439) (lf 14429708439)) (node (lf 2523172) (lf 3195211) (lf 2523172) (lf 2523172)) (node (lf 1695949) (lf 139648178307096) (lf 1695949) (lf 1695949)) (node (lf 139103053717661) (lf 835663) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (node (lf 172627486793754) (lf 3514795) (lf 172627486793754) (lf 172627486793754)) (node (lf 1958095) (lf 11275124776) (lf 1958095) (lf 1958095)) (node (lf 136905372803241) (lf 139652204838996) (lf 136905372803241) (lf 136905372803241)))) (node (node (node (lf 73735) (lf 1657386792662171696) (lf 139654620758136) (lf 73735)) (node (lf 1384489) (lf 3424537) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 3375485) (lf 12819325103) (lf 12819325103)) (node (lf 123709622509781) (lf 13893107776) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1812127763) (lf 208915598770268) (lf 1812127763) (lf 1812127763)) (node (lf 35737416572945) (lf 3359035) (lf 35737416572945) (lf 35737416572945)) (node (lf 14228750533) (lf 17046683655) (lf 14228750533) (lf 14228750533)) (node (lf 1810525) (lf 13893173320) (lf 1810525) (lf 1810525))) (node (node (lf 1261025489527685140) (lf 17114734817) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12752191638) (lf 3211601) (lf 12752191638) (lf 12752191638)) (node (lf 6241787981) (lf 138548935098396) (lf 6241787981) (lf 6241787981)) (node (lf 9371954918371161129118) (lf 16643981391) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 12617998490) (lf 3457381) (lf 12617998490) (lf 12617998490)) (node (lf 1744981) (lf 139649252048936) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 136353804124246) (lf 1941613) (lf 1941613)))) (node (node (node (lf 40133852274697) (lf 991335) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130966160048171) (lf 3195163) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 175926223028272) (lf 3473789) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622509721) (lf 12885737536) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 46731190542357) (lf 139104060407996) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 3408193) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1477224663142154308) (lf 13892780056) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 53332555767837) (lf 131954818023496) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7969822190145161576584) (lf 16980582625) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1556630) (lf 3490133) (lf 1556630) (lf 1556630)) (node (lf 15906611405) (lf 105564391079976) (lf 15906611405) (lf 15906611405)) (node (lf 1585320401323032608) (lf 17046683727) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 35736342732825) (lf 3547567) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 3408241) (lf 1564735) (lf 1564735)) (node (lf 120960776315076) (lf 139649520484396) (lf 120960776315076) (lf 120960776315076)) (node (lf 68727060930605) (lf 131956428636256) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 110512261243017) (lf 843863) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 3309873) (lf 3288719399) (lf 3288719399)) (node (lf 175926222913568) (lf 11274616839) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904298930389) (lf 139650862661696) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 10470228117) (lf 140203706269886) (lf 10470228117) (lf 10470228117)) (node (lf 97318390276241) (lf 3547567) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262138234951729288) (lf 10201382936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 121510733455517) (lf 14228774996) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 8117414157133615939724) (lf 16711950529) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416524441) (lf 3342687) (lf 12416524441) (lf 12416524441)) (node (lf 909391) (lf 13892911144) (lf 909391) (lf 909391)) (node (lf 23891312676) (lf 14227914836) (lf 23891312676) (lf 23891312676))) (node (node (lf 53330676293649) (lf 3244303) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956079) (lf 3252619) (lf 69823350956079) (lf 69823350956079)) (node (lf 120960574849172) (lf 116560715481146) (lf 120960574849172) (lf 120960574849172)) (node (lf 132507057627309) (lf 16107044966) (lf 132507057627309) (lf 132507057627309))))) (node (node (node (node (lf 2483101701) (lf 1974385) (lf 138554572243056) (lf 2483101701)) (node (lf 335909) (lf 3227927) (lf 335909) (lf 335909)) (node (lf 12953575599) (lf 3539321) (lf 12953575599) (lf 12953575599)) (node (lf 122060287959190) (lf 136351925076026) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 113261375897744) (lf 16711884985) (lf 113261375897744) (lf 113261375897744)) (node (lf 62126769446959) (lf 3473717) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704851525) (lf 16107044871) (lf 5704851525) (lf 5704851525)) (node (lf 9150593986187708924056) (lf 16107044931) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 117658348617879) (lf 17114800369) (lf 117658348617879) (lf 117658348617879)) (node (lf 2523156) (lf 3244363) (lf 2523156) (lf 2523156)) (node (lf 1794253) (lf 92369446043676) (lf 1794253) (lf 1794253)) (node (lf 1826911) (lf 1695846) (lf 1826911) (lf 1826911))) (node (node (lf 6375596055) (lf 3260675) (lf 6375596055) (lf 6375596055)) (node (lf 172627285327898) (lf 3539297) (lf 172627285327898) (lf 172627285327898)) (node (lf 62128917192777) (lf 131952670539816) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835670185) (lf 123159664394326) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 188423) (lf 1657386792527724592) (lf 139654889193596) (lf 188423)) (node (lf 1333088032240467976) (lf 3473689) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12819325087) (lf 3391869) (lf 12819325087) (lf 12819325087)) (node (lf 119311441764553) (lf 116561118134336) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1220629) (lf 25502392428) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 3277119) (lf 62126769446953) (lf 62126769446953)) (node (lf 13826064583) (lf 92369177608216) (lf 13826064583) (lf 13826064583)) (node (lf 53332555817045) (lf 116561655005256) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1261021641035644936) (lf 17114734785) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1556664) (lf 3391829) (lf 1556664) (lf 1556664)) (node (lf 7315628109) (lf 139648446742556) (lf 7315628109) (lf 7315628109)) (node (lf 1843297) (lf 16644694136) (lf 1843297) (lf 1843297))) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 103916399599773) (lf 3506533) (lf 103916399599773) (lf 103916399599773)) (node (lf 186923151433796) (lf 13892943916) (lf 186923151433796) (lf 186923151433796)) (node (lf 68727060930667) (lf 138552827412566) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 40134926082057) (lf 991319) (lf 40134926082057) (lf 40134926082057)) (node (lf 103365905588364) (lf 3457321) (lf 103365905588364) (lf 103365905588364)) (node (lf 175926223028256) (lf 3506557) (lf 175926223028256) (lf 175926223028256)) (node (lf 136903762043081) (lf 131954281152576) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1677893637) (lf 2089087) (lf 1677893637) (lf 1677893637)) (node (lf 97318524526761) (lf 3440961) (lf 97318524526761) (lf 97318524526761)) (node (lf 1477224663142154248) (lf 116558433779736) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 68725987057741) (lf 136352864600136) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 10404368998033204142098) (lf 16980582593) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 3539285) (lf 12953526441) (lf 12953526441)) (node (lf 1695823) (lf 11274838056) (lf 1695823) (lf 1695823)) (node (lf 15101321437) (lf 17047347326) (lf 15101321437) (lf 15101321437))) (node (node (lf 35736342700049) (lf 3178761) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356244527) (lf 3441009) (lf 35738356244527) (lf 35738356244527)) (node (lf 990910679573102740) (lf 105565599039546) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8389501005) (lf 136354475212896) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 95118293082253) (lf 2039929) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 3326257) (lf 4228259887) (lf 4228259887)) (node (lf 12953575585) (lf 1695751) (lf 12953575585) (lf 12953575585)) (node (lf 136903762026697) (lf 1695811) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1237015) (lf 17114833145) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 3408201) (lf 132503030833321) (lf 132503030833321)) (node (lf 8560262142083443769480) (lf 131951596797976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 123709890928797) (lf 14362001487) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 8117414157133615890572) (lf 1144052859925168320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16711622825) (lf 3408225) (lf 16711622825) (lf 16711622825)) (node (lf 1712335) (lf 116559507521576) (lf 1712335) (lf 1712335)) (node (lf 7449927751) (lf 131955623329876) (lf 7449927751) (lf 7449927751))) (node (node (lf 88521223381137) (lf 3260687) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823350956063) (lf 3408249) (lf 69823350956063) (lf 69823350956063)) (node (lf 1761367) (lf 117660227125306) (lf 1761367) (lf 1761367)) (node (lf 139104127393965) (lf 16643981414) (lf 139104127393965) (lf 139104127393965))))) (node (node (node (node (lf 4630585349) (lf 62129722499121) (lf 139654083887216) (lf 4630585349)) (node (lf 368677) (lf 3277079) (lf 368677) (lf 368677)) (node (lf 12953575583) (lf 3187075) (lf 12953575583) (lf 12953575583)) (node (lf 118761685827734) (lf 138550948364346) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 3288473609) (lf 136904768684216) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 3506485) (lf 35737416605737) (lf 35737416605737)) (node (lf 117111747322053) (lf 16643981319) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376104027) (lf 16643981379) (lf 6376104027) (lf 6376104027))) (node (node (lf 1253401) (lf 17114800353) (lf 1253401) (lf 1253401)) (node (lf 20669825044) (lf 3342667) (lf 20669825044) (lf 20669825044)) (node (lf 1794255) (lf 10469818396) (lf 1794255) (lf 1794255)) (node (lf 105785658223678075989245982) (lf 16107044943) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 6375858207) (lf 3293443) (lf 6375858207) (lf 6375858207)) (node (lf 12752224443) (lf 3391845) (lf 12752224443) (lf 12752224443)) (node (lf 62128917192721) (lf 136350717116456) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957033337000) (lf 14362132566) (lf 131957033337000) (lf 131957033337000)))) (node (node (node (lf 40133852209157) (lf 8892402629997261095088) (lf 40133852209157) (lf 40133852209157)) (node (lf 1333091880732491784) (lf 3490073) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 17114325179) (lf 3416479) (lf 17114325179) (lf 17114325179)) (node (lf 136903762043093) (lf 117660629778496) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1677893651) (lf 25502392412) (lf 1677893651) (lf 1677893651)) (node (lf 62126769446929) (lf 3326271) (lf 62126769446929) (lf 62126769446929)) (node (lf 14362984647) (lf 102264782405656) (lf 14362984647) (lf 14362984647)) (node (lf 68725987057755) (lf 117661166649416) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1261025489527685128) (lf 17114603713) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12752191638) (lf 3424597) (lf 12752191638) (lf 12752191638)) (node (lf 14027432133) (lf 94569274638376) (lf 14027432133) (lf 14027432133)) (node (lf 1585320401457348640) (lf 16912449615) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 3539301) (lf 106115557073053) (lf 106115557073053)) (node (lf 186923151433748) (lf 11543560236) (lf 186923151433748) (lf 186923151433748)) (node (lf 8389501035) (lf 139652339056726) (lf 8389501035) (lf 8389501035)))) (node (node (node (lf 79791760605864921497911300) (lf 1040487) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877965025420) (lf 3522857) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1441187619047604256) (lf 3539325) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136903762043033) (lf 136352327729216) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 5704458261) (lf 8523604031) (lf 5704458261) (lf 5704458261)) (node (lf 106114751783085) (lf 3473729) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595147913) (lf 117657945423896) (lf 128106595147913) (lf 128106595147913)) (node (lf 68725987057693) (lf 138551887888456) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 102815008792731) (lf 16712081633) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 3277151) (lf 12953526425) (lf 12953526425)) (node (lf 663631) (lf 109962437656616) (lf 663631) (lf 663631)) (node (lf 23891640388) (lf 117661971955796) (lf 23891640388) (lf 23891640388))) (node (node (lf 53328528744465) (lf 3162383) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356244511) (lf 3457393) (lf 35738356244511) (lf 35738356244511)) (node (lf 120960776315028) (lf 109963645616186) (lf 120960776315028) (lf 120960776315028)) (node (lf 8389500973) (lf 138553498501216) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 112711552966797) (lf 3080313) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 3375413) (lf 12819243183) (lf 12819243183)) (node (lf 12953526433) (lf 14227767303) (lf 12953526433) (lf 12953526433)) (node (lf 136903762026649) (lf 14227767363) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 10256777031044682629126) (lf 17114833137) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751766673) (lf 3457353) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443753096) (lf 136349643374616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139103053717709) (lf 14362992726) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 2214846491) (lf 3195139) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 3440993) (lf 16711622809) (lf 16711622809)) (node (lf 1695943) (lf 117659019165736) (lf 1695943) (lf 1695943)) (node (lf 6912794663) (lf 136353669906516) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020234789) (lf 3293455) (lf 3020234789) (lf 3020234789)) (node (lf 11732696719070832476190) (lf 3424633) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6376054855) (lf 123157785346106) (lf 6376054855) (lf 6376054855)) (node (lf 138554371571884) (lf 16912449638) (lf 138554371571884) (lf 138554371571884))))) (node (node (node (node (lf 4630814725) (lf 1657386792662171728) (lf 138555109113976) (lf 4630814725)) (node (lf 303109) (lf 3408153) (lf 303109) (lf 303109)) (node (lf 17114341567) (lf 3219847) (lf 17114341567) (lf 17114341567)) (node (lf 122060220711062) (lf 139650460008506) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 11879587985) (lf 2072701) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 3522869) (lf 62126769446957) (lf 62126769446957)) (node (lf 13691846853) (lf 16912449543) (lf 13691846853) (lf 13691846853)) (node (lf 14967087323) (lf 17046683715) (lf 14967087323) (lf 14967087323))) (node (node (lf 10330320810210796666888) (lf 17114800321) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 20669825044) (lf 3178833) (lf 20669825044) (lf 20669825044)) (node (lf 14631420108) (lf 136349911810076) (lf 14631420108) (lf 14631420108)) (node (lf 140202833862871) (lf 16107823216) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637210) (lf 3424613) (lf 104466222637210) (lf 104466222637210)) (node (lf 101553901283135817486237712) (lf 138549740404776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315742763) (lf 131955757547606) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 22541666230281) (lf 1040505) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698294953) (lf 3522841) (lf 127555698294953) (lf 127555698294953)) (node (lf 1581121) (lf 3441021) (lf 1581121) (lf 1581121)) (node (lf 136904298930391) (lf 123158187999296) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1946361877) (lf 208915598770268) (lf 1946361877) (lf 1946361877)) (node (lf 91882494582086001678942224) (lf 3350935) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1646665) (lf 109961363914776) (lf 1646665) (lf 1646665)) (node (lf 68725987057749) (lf 13422608456) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1261025489527668744) (lf 16980582641) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1507478) (lf 3473749) (lf 1507478) (lf 1507478)) (node (lf 15906480325) (lf 102265856147496) (lf 15906480325) (lf 15906480325)) (node (lf 1585320401457250336) (lf 16913129596) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905906333) (lf 3285391) (lf 139100905906333) (lf 139100905906333)) (node (lf 186922681532436) (lf 136350985551916) (lf 186922681532436) (lf 186922681532436)) (node (lf 8389533805) (lf 15033221216) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 110511187435657) (lf 1040471) (lf 110511187435657) (lf 110511187435657)) (node (lf 129754989961356) (lf 3326251) (lf 129754989961356) (lf 129754989961356)) (node (lf 1441187619047604256) (lf 3383707) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622493385) (lf 138551351017536) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 117108525703317) (lf 17114587327) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 3522881) (lf 132503030849709) (lf 132503030849709)) (node (lf 8560262142083443769540) (lf 123155503644696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139103053766869) (lf 14227767375) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 120409073885339) (lf 16712081601) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 3318163) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 11274936360) (lf 778319) (lf 778319)) (node (lf 23891640356) (lf 123159530176596) (lf 23891640356) (lf 23891640356))) (node (node (lf 53330676293657) (lf 3211535) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956091) (lf 3482023) (lf 69823350956091) (lf 69823350956091)) (node (lf 118761551593620) (lf 13893058618) (lf 118761551593620) (lf 118761551593620)) (node (lf 139104396091565) (lf 139653010145376) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 253969) (lf 16712016089) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 3391797) (lf 1450033) (lf 1450033)) (node (lf 565315) (lf 14362001415) (lf 565315) (lf 565315)) (node (lf 136904298930329) (lf 14362001475) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 14429659287) (lf 17114833121) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833297) (lf 3490121) (lf 132503030833297) (lf 132503030833297)) (node (lf 12175328519692063703106) (lf 138548666662936) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 121510330736797) (lf 15034081376) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 2214846487) (lf 3227907) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120665752) (lf 3490145) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1827023) (lf 123156577386536) (lf 1827023) (lf 1827023)) (node (lf 136905372803273) (lf 138552693194836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020234789) (lf 3326223) (lf 3020234789) (lf 3020234789)) (node (lf 106115691405487) (lf 3449251) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376054807) (lf 12483084346) (lf 6376054807) (lf 6376054807)) (node (lf 62129856929895) (lf 17046683750) (lf 62129856929895) (lf 62129856929895))))))
set_option maxRecDepth 65536 in
private def p505165 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde40b5c12302d5 0xc3414f440d86ea 0xbea208c2fb081f 0xa82209c30b061a) (w 0xbe4161441584d6 0x105e000813f04be 0xada165c30d0595 0xbdc17442b784e2)) (q (w 0x75c20dc2a30833 0x4130825e883b 0x974183827684bf 0xaca130c0010042) (w 0xc2a20fc2fd05fe 0x108e1588421861a 0xc3a137c26f05a1 0x1dc08942d1882a))) (q (q (w 0x109e04180c0884b 0x302214c0850181 0x99c13f442b80fa 0x15407342678042) (w 0x9d4182827284ff 0xa9200ac021002a 0xc34143427384de 0x9c4153442d853e)) (q (w 0x462217c0c3054f 0x804104407180e2 0x10ce17f82fc8863 0xbc221ac0f10195) (w 0xac408c44378842 0xc2c18682da8873 0x89221dc1cd0617 0xb8416f443d833a)))) (q (q (q (w 0x108e211811885bf 0x32c067806b0085 0x9dc18382c08087 0x10a035c021027e) (w 0x9141ee404382f6 0xb9a1ebc3d707c2 0x103c15842e785fe 0xa041838290887f)) (q (w 0x74413582dc8503 0x4e40a6812884d7 0x78c11241398276 0x53618682e48277) (w 0x9b4151429185e2 0x274033802285cb 0xba417b82ce80cf 0x406080802285e3))) (q (q (w 0xc36062841b03b1 0xc4220dc19b0449 0x107c08c444185ee 0xa7c1348438883f) (w 0xa7e06d822484d3 0x742221c21106c1 0x3c40644445835e 0x7040ba40c9822e)) (q (w 0x2ce0598022888f 0x3a207fc0ff0201 0x424072405780ae 0x3a607480550046) (w 0x39a080c2c1027d 0xb3202ac0550216 0xb0618780e785fe 0xc3a166c0350185))))) (q (q (q (q (w 0xb44115444985fe 0x2b40b2820a8897 0x104e209822a82cb 0x3f413d82ef0555) (w 0xd406342ab8042 0x113620880c0818f 0x108e03b84230455 0x33a208c4110185)) (q (w 0x58c09940cf807e 0xa36170828c8267 0xffa208c4110439 0xd40b7444f8422) (w 0x1136226821c88a3 0x332229c013009d 0x1dc0244455807e 0x116601f818488af))) (q (q (w 0x5ba161c2c3027d 0x7420b7c1d905e2 0x9441fb41d982c6 0x107e20f821c85e3) (w 0x25a136c26d0525 0x9dc010445b803a 0x9c6138828e84ef 0x8aa144c2ff0511)) (q (w 0x1104174428f83de 0x10dc10542298452 0x7bc20242e98456 0xb9414942ff83c2) (w 0xec0e181868527 0xb9609181d4830f 0x105a220c1af02d9 0x9ac17e41ff83fe)))) (q (q (q (w 0x342135c163043a 0xb0411642fd81e2 0x104c10e42c18882 0x65c0b9441383de) (w 0x10b406141978376 0x10b601a8417809e 0x8b209fc2c5027d 0x7040bc41b5836a)) (q (w 0x30c139816c858b 0x78c00c813c84e7 0x1ec02d413d8342 0x1124116405b8036) (w 0x32a03dc0c30542 0xc3c11642a1820e 0x41408180228893 0x416107844e8207))) (q (q (w 0x9fa13dc2ef04f5 0x2d4076802301fe 0x43407240b5817a 0x3ac00d8092817b) (w 0x3a607580e88037 0x104203dc03500f5 0x20c19540ed806a 0x9fe06a80cc81ff)) (q (w 0x2de05f80b70045 0x424085801b0045 0x9e01380668037 0x2033c3170551) (w 0x20412f40bf84ba 0x42613d80208103 0x8e2085c15f0391 0x2c01e41c9821a)))))) (q (q (q (q (q (w 0x7160ab81c4807b 0x520b3c15502cd 0x98c00040158012 0x613280008473) (w 0x8212ec2790041 0x9f4010426384ea 0x99617b82bc8043 0xafa13ac2f705e9)) (q (w 0xae414a427985c2 0x98e182826284f7 0x40205fc307017d 0xbe41414101860e) (w 0x8e6177823884fb 0x82000c2d70001 0xabc14b402185ae 0xa56157829a8507))) (q (q (w 0x4aa14bc2af0559 0x574096412b82ba 0xa6e0418342825b 0x5e2154c1ef06c5) (w 0x2ca0a8c151029e 0x99c16c40b38172 0xabe0f481d6855b 0x4ca03fc07f03ad)) (q (w 0x99414541338026 0x94c11d839884cb 0x3c03a804e8517 0xd0410a83388573) (w 0xc40d8816c857b 0x10408581808063 0x42e0a682ba8083 0x97607c80fb04b9)))) (q (q (q (w 0xe1c15dc21506fd 0x1060208184857f 0x75a16bc43f0225 0x3dc16b42d98106) (w 0x10fc06040f78186 0xb8620e80c485af 0x3da177c167039d 0x3cc08840f7806a)) (q (w 0x55c0e740f38142 0x10cc10e415582aa 0x2c004804c82af 0x2e01e804c8013) (w 0x7dc0fd83c7028d 0xbd6055811083ef 0x46217bc3cf028d 0x1aa039c0a900e6))) (q (q (w 0x2c217cc3230746 0x8aa010c0210532 0x1dc08c40b183da 0x17602e80e083db) (w 0x44a010c0990041 0x73202ec0f500ba 0x1c2070c05f00c6 0xd40b640718156)) (q (w 0x1fe0fa807e81eb 0x8b418780e702d5 0xb44060416b835e 0x7bc0b6c0830456) (w 0x8ac21b8206860b 0x1064188822a860f 0xc8e0f7822e862f 0x7bc041844b018d))))) (q (q (q (q (w 0xd0e12382be818f 0x5ba20ec12702e1 0x1142001c003000a 0x103c16580c5000e) (w 0xcc001804f050e 0x160c681808007 0x1e089843f0599 0x45410582750569)) (q (w 0x5be03b842c822b 0x462105c1690819 0x10fc06142b5856e 0x103611d82be8597) (w 0x45a216c1a902e1 0x46207cc0f90146 0xad41714433815a 0xb8e0b181ce856b))) (q (q (w 0x8241008245070d 0xb9c16c420185e6 0x80605582010413 0x892065c2370195) (w 0x8dc066443783be 0x80211bc03f0306 0x78c1bf834f03de 0xe1a100c40d070a)) (q (w 0x113e122843f842e 0x11661bd812b08b1 0xdea22ec12b0309 0x96a1bfc37f0432) (w 0xd0c2068203046e 0x117211bc0dd06fe 0xfc11b838103be 0x8de06e822506fe)))) (q (q (q (w 0x82a1bfc43f06f5 0xc8a105c1af01ce 0x90c1c0820b061e 0x6bc0ca81a106fe) (w 0xdf411b819d06f2 0x113c105c40d070a 0xe04112820108b2 0x96412a819f06e6)) (q (w 0xbaa0cfc0dd0416 0x58c172844505be 0x10b2105c1ef0403 0x10840ea822f0242) (w 0x70c17182db029a 0x7bc10583790302 0xe140f183750256 0x7bc16c420b881a))) (q (q (w 0x464158814d045f 0x1dc105834f0156 0xaec1c3824506fa 0xe140cf832d043e) (w 0x8241a7420b881a 0x89411580db061e 0xe140f7820b031e 0x2ac2114209881a)) (q (w 0x7bc11280db069e 0xde211bc40d070a 0x64c0c683750402 0x8241be8077046e) (w 0xe140cf832d03de 0xdca100c20b081a 0x8061bd82010686 0xba209dc1930275))))))) (q (q (q (q (q (q (w 0x90c15f420983de 0x10c100c2010702 0xc2c1164043833e 0xaee21d822c8417) (w 0xdcc1108223046d 0x67c196804301ae 0xe04121843e8087 0xb02021c2010086)) (q (w 0x78c20d419f835e 0xe1c10b82008447 0x10e021837d048a 0x9dc05f802d0185) (w 0xac0d48174817f 0x8de09580048403 0x8ac0a581ad0585 0x42c0984277845a))) (q (q (w 0x804116410b83aa 0x78c09541318186 0xafe0c681748403 0x52160c18d0449) (w 0x71c0c142c382c6 0xac090830c8307 0xba60ba82e582e2 0x36019800d009d)) (q (w 0x4da185c07708a5 0x5040ad815d0252 0x91c12b84048253 0xc360f781d6826f) (w 0x95e1fc82570721 0x4dc1cc82430725 0x7bc18b830c826f 0x100c11d8404861b)))) (q (q (q (w 0xc8e11481d4862f 0x5dc0ba81210352 0x1dc0b18114865b 0xd0e0588276822b) (w 0x1040a181a70839 0x50e0c6812b000a 0x102c03dc1af00f5 0x10d4003434f84a6)) (q (w 0x36c1a7839900ee 0xa4e14980c0800f 0x51a021c0430705 0xf1417c434f8796) (w 0x34e06982a085f3 0x106a150c1f905ed 0x103c060437383be 0x7cc0d6806a86eb))) (q (q (w 0xc8e091832286f3 0x3e03a800f0099 0x100202bc0eb00ad 0x1d620483f30492) (w 0xd0619b82450681 0xdee1cc8245071d 0x49609281bf02e1 0x3ac093814f08b5)) (q (w 0x53e0df8146824f 0x49e02b812702e2 0x15c0938125028d 0x7ee0fd814686fb) (w 0x15c07581c10462 0xe0610b839886ff 0x7602b801d028d 0xf9c1d681150719))))) (q (q (q (q (w 0x16208ac3e3066a 0x16602b80eb029e 0xf8a0a7c18d06f9 0xcfa1c1c3f7042e) (w 0x8ac1b383b50616 0xac415984210512 0x51a144c3830222 0xe04144802b02a2)) (q (w 0x3ac0f480bd022a 0x3c40a7837f00ae 0x8c05c80b5013e 0x16403480b7013a) (w 0x25c00d801d004e 0x3ac07280eb003a 0x6c0ce81268037 0x6c0cc81268037))) (q (q (w 0xda410a83608037 0x6c0cd837c8047 0xd9c18683628037 0x102410a83fa804f) (w 0x1a6086810500b3 0x27620081ef080d 0x1a205cc08306c5 0x2cc049401b8036)) (q (w 0x3ac00d80e480d3 0x7405a80928037 0x15403440b381d6 0x7404b40b586ce) (w 0x7ec150410d81d6 0x3740674097812e 0x39607880e4822b 0xff405e84310815)))) (q (q (q (w 0x20c0eb82e705e6 0x2d404f840301d6 0x7408681fb03d2 0x7404980eb00ae) (w 0x15c075809701d6 0x6a41144093803a 0x15e02b8146812f 0x9e113816d004d)) (q (w 0x442011c0830045 0x8541cc40b585ae 0x25404f80b50722 0x3ac011802703d2) (w 0x1a405e80930166 0x8e075801d00aa 0x9e05b81f90129 0xf6c19d807b07e1))) (q (q (w 0x9c072802280d3 0x3ac00e805700aa 0x8e10783fa803b 0x23a013c23b07a5) (w 0x8541e9405581b6 0xf1c1e1823d00af 0xf0a047c14103fa 0x78402a40938422)) (q (w 0x23c04983cb0176 0x5b202ac3c706b2 0xc8a047c2a103d2 0x7dc0474095835e) (w 0x23e02a83c7028a 0xb6417682a70855 0x1540f4808f06d6 0x23e04983ca80ab)))))) (q (q (q (q (q (w 0x602059c2170779 0x6541de40b58312 0x2de03d82170662 0x5ac1dc80050165) (w 0x9541df815d02be 0x23c1e3824307a6 0x4a405b83b88177 0x2ec1d481df0836)) (q (w 0x95412183bf07a6 0xf3a05bc08f078e 0x23c1e380b7049e 0x2dc06b808e816f) (w 0x2f61ba84388177 0x83404f80e58106 0x56c0b080b70442 0x9541df807700aa))) (q (q (w 0x2ec1c4808f078e 0x23c06d80b680ab 0x27c02a8358813f 0x15406e833080ab) (w 0x20202ac08f016e 0x722040c277005a 0x15a04fc15f02c2 0x15205bc3c30476)) (q (w 0x2de05b83cf060a 0x1dc05582b505c5 0x3c60f8822a8177 0x38a05bc0b7011d) (w 0x8541e140918122 0x27e04f83d3021b 0xee400282190779 0x57c09e83a9012a)))) (q (q (q (w 0x2dc1ac815d02b6 0xc3c17381d50242 0x2de02a81ef0456 0xcc40f680a3017d) (w 0xc6c0a98165016e 0xa9c18680870736 0xadc02e831104ea 0x8ac1848067062a)) (q (w 0x15404f837703de 0x27c12283be813f 0x8441e5405780ae 0xf4a02bc3c300ae) (w 0x7bc04a409f848e 0x1540c983a9012b 0x5740af80050772 0x2cc0ae815f0302))) (q (q (w 0x15c04f838880ab 0x15412c83be813f 0x23c02b8389013e 0x15e03c843280ab) (w 0x9e02a8027079d 0x9a02ac291040d 0x9e04983cb021a 0x23e1fd81e107f1)) (q (w 0xbda049c12308a1 0xf7c1a481bf0372 0x4c016800a813f 0x9f4163816708a6) (w 0x8d412e8263039e 0x240aa842501f6 0x105414682df0566 0x1dc10b80c1054a))))) (q (q (q (q (w 0x2ce05480ab0142 0x8d40e68149039d 0x105416f82b3084a 0x2de03b80c1054a) (w 0xf741a381c1080d 0x2ce05b80b281f7 0x2de1f282bf07b1 0x4360e68235022d)) (q (w 0x2ce03b80b30179 0x39c15b82dd0219 0x43603b80f505a6 0x8a059c0830165) (w 0xb2c0384023842a 0xa4c0464071805e 0xac01a80b68223 0x2cc12883ee816f))) (q (q (w 0x8541fe8023042a 0x45e18283f88047 0x2cc10a83ef04aa 0x6a422440238046) (w 0x8c1fd40b3882a 0xf2011c215041e 0xa601480530502 0x14e04181ef05c1)) (q (w 0x332093c25307f9 0xe42066c11d0236 0x46e0118215024e 0x75a08ec097057d) (w 0x14c0f780b7012e 0x46c10b82150106 0x63417282be812f 0x85404b8256816f)))) (q (q (q (w 0x83c10a83fb0046 0x1fc02f80208047 0x12c027808d0116 0xa3413684190572) (w 0x4c06282a50546 0x13403782608043 0x36c111400f801e 0x50a025c361075e)) (q (w 0x85c1f2804b025e 0x17e11982150046 0xff40f7844b0185 0xafc015805f04a2) (w 0x17e10a821707ca 0x140d381d30081 0x8cc025812f0256 0x85410b802307ca))) (q (q (w 0x23c14f404180be 0x8c10a820f06c2 0x2b416140418082 0xc02781d101c2) (w 0x1dc07c8457021a 0x9c415b80350046 0x3d407382dd05a6 0xe440f78126809f)) (q (w 0x9c420c845703aa 0x61416982cf0076 0xebc09581230126 0x36c10b83e50276) (w 0xf6401a802306c2 0x8e10a83ef0082 0xfe4127807b07f9 0x1041ec83ef0046)))))))) (q (q (q (q (q (q (q (w 0xb441664023842a 0xff402fc1ef0456 0x8c12a83f904a2 0x8e020821507b2) (w 0x29c020c2690599 0x6c400e834480df 0x1bc027804306da 0x93c03b83f901ee)) (q (w 0xf0410782530722 0x63c1f7818d07b2 0x854011821707ca 0xd40cf83fd004e) (w 0x6340c783d907de 0x8c10b821507ca 0x6dc0de834e8047 0xbc2238346809f))) (q (q (w 0xd422b406f8056 0x85401183fa80ff 0x2ac0724023841e 0x1014047c077011b) (w 0x8c128824f07ee 0x25e03884048127 0x8c1cc809306d1 0x8b4058837881c3)) (q (w 0x19c187805d0456 0x105415880a10152 0x3041ba80bd053a 0xf441d383290106) (w 0x72072c0770046 0x9c074401d804e 0x3a6013810281cf 0x10a00dc0270035)))) (q (q (q (w 0x86c1fb801d01ca 0x3961828404804f 0x2da013c023004d 0x101207bc1bb0106) (w 0xf84063c0c704aa 0xffc10c83ed01ee 0x9e0118399004e 0x95401180970731)) (q (w 0x105418781b507ee 0x9c1a5802f0186 0x8c1b480e10816 0x1012013c0db01ae) (w 0x94412a840b01e2 0xc3c05e807707ee 0x10ac1cc8415014a 0xdc41b480d700fa))) (q (q (w 0x9e06d8023004e 0x1f61f6821907fd 0x25e0d481c30575 0xbba070c08d0805) (w 0x40417c82c900ca 0x6b41e283a30162 0x8b405080ab0366 0xc3c03981190226)) (q (w 0xa9420a82df0566 0x8ec121807701c2 0x2c403540f1804e 0x6cc0d680610746) (w 0x55402680a10156 0x464089822d0012 0xacc187801300e6 0x1054078828d05be))))) (q (q (q (q (w 0x1dc0708427054a 0x1ce01382430476 0x1cc1fa830507e1 0x9c12282430476) (w 0x17400e804280e7 0xcc017829b017e 0xadc15380c30182 0xc2418a834d00ce)) (q (w 0x8ac05680a70146 0xd8c1b382a90846 0xd5c1a9831906be 0x90c11d821b00e6) (w 0xe5a00ec027048a 0x741a88137060a 0x9c123823b0046 0xf7c0558040803b))) (q (q (w 0x20406140278806 0x7ac158840f0842 0xe7421181ed017a 0x1ec05583b7063a) (w 0x11403b802700d2 0xd9c03d835a804f 0xe5c03d838a8083 0x102039c02306f6)) (q (w 0xc141af4027804e 0x9c1fa804187e2 0x7606d801c8103 0x3861f5821907f9) (w 0x3c61f1821907dd 0x3de1b0821906b9 0x3e61fc821907cd 0x40620784210261)))) (q (q (q (w 0xcb418a802b085d 0x43615481038456 0x2da08dc30501ed 0x3e4059c0c10166) (w 0x8641d640b98172 0x20c0594127875e 0x4a60d481728167 0x4c61c682190721)) (q (w 0x4f610181cb004d 0x464030809b0029 0x115c001811300ae 0xa3401a807702de) (w 0xb3420a82b3054a 0xf6410c83d48007 0xf8411d83de80af 0xd2c0e080b68233))) (q (q (w 0x20c10c807107da 0xda420583ff0516 0x27c05b41418046 0x1c410c808307d6) (w 0x91c1cb836707fa 0xdcc18b81410476 0xe2a038c0230232 0xf841238243004e)) (q (w 0x72c00e80230836 0x4741f6409f844e 0x14c10c822f0056 0xf8420283ff03de) (w 0x432029c02306d2 0x40415881ed0156 0x89c0e580270172 0x4dc1828350816f)))))) (q (q (q (q (q (w 0x14c12380b70173 0x1c404f821f03be 0xa2a038c01d0046 0x8c1b4840b0126) (w 0x91c09e83968127 0x24c11d8243062e 0x67c03881690046 0xfd2038c071006a)) (q (w 0x50404fc23b048a 0x3c205bc023062e 0x14c122835f0166 0x8c1eb8373016e) (w 0xbc420540538436 0x31c1fb409f813e 0xdea05bc09f06d2 0x91c12182450102))) (q (q (w 0x5a404f8227016e 0x74011807100a6 0x1c6160807c80a7 0x5f402682650265) (w 0x9a040c01302fe 0x70c04083eb046e 0xed418b80770176 0x91c121839706ce)) (q (w 0x27c0e580930476 0xfb2040c0530046 0x8c1ff80b30432 0x2de03d83e08127) (w 0x20401183690126 0xb0418280f88127 0x7411381cb004e 0x89c01382c101ee)))) (q (q (q (w 0x20404982430396 0x20401180b9003a 0xafa05dc093048e 0x4ac07c8005012e) (w 0x4c20b802b012f 0x9c03b808f0762 0xb8a047c2270396 0x140e1810105b6)) (q (w 0xd5409580f7018f 0x1dc013808f06c6 0x87c05c81cb044e 0x20402980230176) (w 0x9e04982470486 0xda41fb825501c9 0x14e01380810046 0x14c12182450081))) (q (q (w 0xfda013c081004e 0x1f2020c259048e 0x27c0e580538286 0x32c00240818446) (w 0xfac111812b000b 0x20411d83fd0432 0x206011801d004e 0x1e0118007013d)) (q (w 0x18c0e280a30559 0xacc03f82e303da 0x10540d5828d05be 0x30c1398011054a) (w 0x1dc01a802302de 0x8641f5813b076a 0xc9c1cb83cd07fa 0x90c11d8247062e))))) (q (q (q (q (w 0x464013801d000e 0x1e011809f0102 0x66411282ff0205 0x43c113820304b6) (w 0x8c013801d000e 0x10140f0807080c7 0x8c013801d00c6 0xc3c147840480c7)) (q (w 0xb341fb841504aa 0x8c03183e100f6 0x88c0294063800e 0xe6412c8041016e) (w 0x9c00e802300c6 0x19405f4041800e 0x340ea82e3023e 0xb9c16f81130012))) (q (q (w 0x56415b82a704e2 0x28c18a830f0626 0x8241158307015a 0xb04093816303de) (w 0x740138223000e 0x484094400d80ee 0x30c0ea81d10056 0xc4c15382e705be)) (q (w 0x7bc1158315061e 0x122025c04b02c6 0x14e01d82870056 0x6140f78101065a) (w 0xb8a031c12b024e 0xb7c08980bf00ca 0xc5418982b7054e 0x8ac04380ad0146)))) (q (q (q (w 0x1c60f7830d0412 0x1dc18f83bb073e 0x18c06381630432 0x4ac00380890096) (w 0x87c03b801d0446 0x40a006c027001a 0x34078818d03de 0x360208007048a)) (q (w 0x61404b810100a5 0xfc407c8077031a 0x90c111812b001a 0x1041228027003a) (w 0x58c038400d800e 0xc7402b813b0756 0x1dc03d83b7073a 0x1c122800d00d2))) (q (q (w 0x9c020801d0486 0x17c1eb404b808a 0x8c00680690096 0x90c02280070436) (w 0x4c2006c041048a 0x91c111812b000a 0x104123800d00e6 0x1c1138027003a)) (q (w 0x38408d80f8800b 0x360828408800f 0x2f200ec023000a 0xfea013c0770156) (w 0x14020c3e90432 0x84410983e48097 0x20c02782e880a7 0xd9202fc18b000a))))))) (q (q (q (q (q (q (w 0x8f420040638886 0xfcc041802700d3 0x1132013c005072a 0x7401380718106) (w 0x10a013c00500c6 0xd1c035805d0036 0x6d405881b3035a 0x19c187836f045a)) (q (w 0x105405480a50142 0x30405e82b1053a 0xe941e4808306ea 0x101c03b8005064a) (w 0x9c002839507e6 0x97c1a1401b80e2 0x1400d8062804f 0x3bc15782308037))) (q (q (w 0xdbc05280c880e7 0xec1a381a900e6 0xacc03f803101ea 0x1054146826f0832) (w 0x20c06282a50546 0x1dc01a807b080e 0xd941ca83f307ba 0x6c022800501be)) (q (w 0x1ce07683d88063 0x6e018801b0422 0xc600d823f0039 0x8641f481c70169) (w 0x2061ee83fb0256 0x72c011830500e9 0xc420383650036 0xd84038801b800a)))) (q (q (q (w 0x101a00dc01b0422 0x1002018c005060a 0xf7402f80310496 0x6c01180050812) (w 0x1412084088063 0x7741fd405f8046 0x9ec13c808b0266 0x2740eb82ed05d6)) (q (w 0xecc10180130106 0xfcc025803100be 0x342043c0050036 0x264007803b020e) (w 0xa8c146826d0116 0xf240608111054a 0x142048325074a 0x84019802d0046))) (q (q (w 0x17c20380870106 0x12c01883b30026 0xc941e4801b021e 0x101a007c00507e6) (w 0x9bc22080138482 0x6c04180c5054a 0xd401180050812 0x3e00283f3001e)) (q (w 0x90400d4021820a 0x84007821107fa 0x8bc12583f88063 0x6c10e82fb029a) (w 0xc4010800f0422 0x6c126801c801f 0x3e0028063001e 0x2f200dc18b0249))))) (q (q (q (q (w 0x42a010c085014e 0xb14118812103d2 0xbc1a380fb01de 0xecc20381690056) (w 0x13c2034031800a 0x8c40778038809f 0x5d409081d503d2 0xa8c20c804f02e2)) (q (w 0x1bc01080c306de 0x101c03b80450316 0xe6002821907d2 0xb7c024818705c5) (w 0x13e06182a5051a 0x8c40f4805503a9 0xdbc01880ef03b6 0x3ec16281210042))) (q (q (w 0x13c015802f068e 0xe41d9812b02c6 0x8641f483f300ee 0x140b4840707f6) (w 0xe5400e840700d2 0x2741154021800a 0x89c0618415061e 0x2741964031800a)) (q (w 0x1402582270316 0x15610581d88073 0x6b404e81ff060d 0xecc0b180550366) (w 0xac019802d0072 0xe941e484010062 0x841138077064a 0x141fd839507e6)))) (q (q (q (w 0x11c01480908063 0x2bc00f802501fa 0x4fc1418295052e 0x26c0a581f5035a) (w 0x8ac11681b50162 0xacc18781ed0226 0xa9420a8067051a 0x22401180c3053a)) (q (w 0x9a012c077001e 0x6e41a74027861e 0xd1c0c5801b02ea 0xf24012802b005e) (w 0x14025817b074a 0x79c071401b8406 0x6b4155806b0052 0x6d4030809b0296))) (q (q (w 0x7b4089822b045a 0xa34159830f0092 0xa9420a801100ce 0x8c0618417053a) (w 0x44005402980ee 0xa54005c0af003e 0x2c40fa827d027e 0x26c0a581ad0686)) (q (w 0x7b4089822b045a 0x105414682b3061e 0x1dc0078089054a 0x5ec1d98029005a) (w 0xe9419283f30096 0x2a008c0050792 0x9c40f681130136 0xa141a18315056e)))))) (q (q (q (q (q (w 0x411c825f0532 0xcc01680110852 0x80c00d83b30052 0x84025817b0062) (w 0xc941ca83f300ee 0x22400283c9074a 0x2e0298001801e 0x460e7820503a9)) (q (w 0x69402681d90029 0xb5414281c5007a 0x2b400880650212 0x2417d814d0426) (w 0xb7c0aa830304e2 0x26c03b821d0602 0xd12004c1210226 0x1044015802f088e))) (q (q (w 0x5e2008c2110316 0xc0c0d482b70012 0x107c0158033005a 0xebc027821d04d6) (w 0xfe403b80110256 0x8c00583fd07de 0x4108800f0112 0x2411e83fc8013)) (q (w 0xe440008211003a 0x9a004c0010422 0x94019802d02ae 0x8441e083a10642) (w 0x8441f784130426 0x8441c880090002 0x14c02040018002 0x74069800e8013)))) (q (q (q (w 0xc03440018002 0x101c1e48089025e 0xe002800f00f6 0xc09581a30309) (w 0x1fc01d8009008a 0x7416682a5051a 0x141f9800107ba 0x9cc0d780128007)) (q (w 0xf7401a8003072a 0x400e800507e6 0x84400080728007 0x8fc00640018006) (w 0xe00280010046 0xbc0908197068d 0xb9c06181d50056 0xa3c18a830f054e))) (q (q (w 0x101c0008401013a 0x5a40408249000a 0x140008023001a 0xa3c03a400b8006) (w 0xf741668415061e 0x401181cb0016 0xe0028003080e 0xbc09081970689)) (q (w 0xb9c06181d50056 0x7bc18a830f054e 0x8fc1fe83f9051e 0x60409580030422) (w 0x3400481c70312 0x9240008023000a 0x40118005001a 0x6001821100e6))))) (q (q (q (q (w 0xe00080dd0579 0x1f410a821707c9 0x2e02d80e6800b 0xd841c8808d07f1) (w 0xda40468404801b 0x1b400682150732 0x6140f2813500a2 0x140ca803f044a)) (q (w 0xc000824f057a 0x61421b812a801b 0xaf40028195007e 0x4001800d04b6) (w 0x3e00082bc8007 0x8541fe811706c1 0x36001800d04aa 0x341b480e5013d))) (q (q (w 0x16400182550396 0x614100829e8007 0x3c006c195007e 0xe0018059000a) (w 0x3e19a82190671 0x1a008c1af0891 0xcca003c23b0486 0x30405984150022)) (q (w 0xcac19b833f01fe 0x1c11d81150002 0x1e00182450006 0x25409380190271) (w 0x3c4096843d00ae 0xac061401181f2 0x484091805702ee 0x440f181d5024e)))) (q (q (q (w 0xc5418782a705ce 0x3c06d828f03de 0x38412180f90002 0x25402b40118476) (w 0x440d0819d024e 0x90c11d80f901c2 0x9140788001001e 0x25409d832e801f)) (q (w 0x406d82c10666 0x30c015832c8023 0x25418a8333054e 0x87c197828f03de) (w 0xd0419d801103c6 0x3c1198001067e 0x3c006823b0486 0x2a003c003000e))) (q (q (w 0x1e405e400b81d6 0x3cc02e82670152 0x4fc01b800b0086 0x6bc0d6836f07ba) (w 0xd1c0f981f50352 0x6d411580b1045a 0xcf419283a50792 0xacc14e80670002)) (q (w 0x2e0608415061e 0xbd2006c0070011 0x30420a82b305fa 0xd9411e84010106) (w 0x3e000833d007e 0x101c1b280830015 0x6440c1400b801e 0x3401f800b07e6))))))))) (q (q (w 0xe54000833d0006 0x33c0044003800e 0x1c19e800301b2 0x5c02840038002) (w 0x4ac13f80cd01d2 0x140ca803f030a 0x412380d7057a 0x35422a40058006)) (q (w 0xfec10a8409020e 0x1419e80030012 0x1c41b040038002 0x33a002c0030422) (w 0x419c800501b2 0xc108821b0012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok505165 : (runProg 5 (evenMask 217) (s505165,get4 s505165 0) p505165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h26 h28 h30 h44 h50 h52 h58 h59 h64 h81 h91 h105 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s505165 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z2811,Z4162,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u26 Z878 26),Z3424,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1582,Z3863,Z1582,Z1582⟩,⟨(R (R Z2217 u105 105) u123 123),Z4061,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u128 Z3096 128),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1187,Z3566,Z1187,Z1187⟩,⟨Z1712,(R Z3929 u115 115),Z1712,Z1712⟩,⟨Z2269,(R Z4093 u115 115),Z2269,Z2269⟩⟩,⟨⟨(R u91 Z538 91),(R u128 Z3294 128),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3663,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1889 101),Z3959,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2374,(R Z4122 u115 115),Z2374,Z2374⟩⟩,⟨⟨(R u7 Z722 7),Z3322,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3763,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z3994 u115 115),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2691,Z4139,Z2691,Z2691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2881 u52 52) u64 64),Z4166,(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z3434,Z970,Z970⟩,⟨(R u91 Z1590 91),Z3873,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2250,Z4069,Z2250,Z2250⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1199,Z3589,Z1199,Z1199⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3937,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2329,Z4104,Z2329,Z2329⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R u128 Z3298 128),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z3690,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨(R u37 Z1907 37),Z3978,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2432,Z4126,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z745 71),Z3331,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z3780,(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,⟨Z2117,Z3998,Z2117,Z2117⟩,⟨Z2753,Z4144,Z2753,Z2753⟩⟩⟩,⟨⟨⟨Z159,(R u59 (R u57 Z3001 57) 59),Z159,Z159⟩,⟨(R (R Z1046 u5 5) u17 17),Z3443,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3877,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2256,(R Z4074 u115 115),Z2256,Z2256⟩⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨Z1206,Z3615,Z1206,Z1206⟩,⟨(R (R Z1839 u44 44) u52 52),Z3950,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2342,Z4110,Z2342,Z2342⟩⟩,⟨⟨Z597,(R u128 Z3302 128),Z597,Z597⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z3713,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u101 Z1939 101),Z3984,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2461 u44 44) u64 64),Z4130,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z770,Z3339,Z770,Z770⟩,⟨Z1553,Z3827,Z1553,Z1553⟩,⟨(R (R Z2164 u105 105) u122 122),Z4016,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩,⟨Z2768,Z4149,Z2768,Z2768⟩⟩⟩,⟨⟨⟨Z187,(R u59 (R u57 Z3013 57) 59),Z187,Z187⟩,⟨(R u7 Z1135 7),Z3550,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3899,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2261,Z4078,Z2261,Z2261⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R (R Z3263 u123 123) u125 125),(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨Z1220,Z3620,Z1220,Z1220⟩,⟨Z1868,(R Z3955 u115 115),Z1868,Z1868⟩,⟨Z2362,Z4115,Z2362,Z2362⟩⟩,⟨⟨Z702,(R u128 Z3309 128),Z702,Z702⟩,⟨(R u91 Z1428 91),Z3757,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3989,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R Z4135 u115 115),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩⟩,⟨⟨Z778,Z3385,Z778,Z778⟩,⟨Z1562,Z3854,Z1562,Z1562⟩,⟨(R (R Z2168 u105 105) u122 122),Z4056,(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩,⟨Z2795,(R Z4158 u115 115),Z2795,Z2795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2859,Z4163,(R u1 Z38 1)⟩,⟨(R u50 (R u26 Z879 26) 50),Z3425,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨(R u91 Z1584 91),Z3864,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2219 u105 105) u123 123),Z4062,(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u128 Z3097 128),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1191,Z3568,Z1191,Z1191⟩,⟨(R u50 Z1726 50),Z3931,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2275,Z4095,Z2275,Z2275⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R u128 Z3295 128),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3665,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1891 101),Z3960,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2382,(R Z4123 u115 115),Z2382,Z2382⟩⟩,⟨⟨(R u7 Z723 7),Z3323,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z3764,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2028,Z3995,Z2028,Z2028⟩,⟨Z2693,Z4140,Z2693,Z2693⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2885 u52 52) u64 64),Z4167,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z3436,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u91 Z1591 91),Z3874,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2251,Z4070,Z2251,Z2251⟩⟩,⟨⟨Z440,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z440,Z440⟩,⟨Z1200,Z3610,Z1200,Z1200⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3940,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2330,Z4105,Z2330,Z2330⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R u128 Z3299 128),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z3708,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R u37 Z1913 37),Z3979,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2435,Z4127,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z748 71),Z3333,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1534,Z3782,Z1534,Z1534⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z4007,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨Z2755,Z4145,Z2755,Z2755⟩⟩⟩,⟨⟨⟨Z161,(R u59 (R u57 Z3002 57) 59),Z161,Z161⟩,⟨(R (R Z1123 u82 82) u85 85),Z3512,(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3878,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2257,Z4075,Z2257,Z2257⟩⟩,⟨⟨(R u26 Z454 26),Z3211,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1209,Z3616,Z1209,Z1209⟩,⟨(R (R Z1843 u44 44) u52 52),Z3951,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2343,Z4111,Z2343,Z2343⟩⟩,⟨⟨(R Z621 u5 5),(R u128 Z3303 128),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u91 Z1425 91),Z3715,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z1958,Z3985,Z1958,Z1958⟩,⟨(R u128 Z2464 128),Z4131,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z775,Z3351,Z775,Z775⟩,⟨Z1555,Z3828,Z1555,Z1555⟩,⟨(R Z2165 u105 105),Z4050,(R Z2165 u105 105),(R Z2165 u105 105)⟩,⟨(R u50 Z2770 50),Z4150,(R u50 Z2770 50),(R u50 Z2770 50)⟩⟩⟩,⟨⟨⟨Z287,Z3052,Z287,Z287⟩,⟨(R u7 Z1137 7),Z3551,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u128 Z1642 128),Z3918,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2263,Z4082,Z2263,Z2263⟩⟩,⟨⟨Z493,(R u128 Z3291 128),Z493,Z493⟩,⟨Z1221,Z3653,Z1221,Z1221⟩,⟨Z1869,Z3956,Z1869,Z1869⟩,⟨Z2368,Z4116,Z2368,Z2368⟩⟩,⟨⟨Z704,(R u128 Z3314 128),Z704,Z704⟩,⟨(R u91 Z1429 91),Z3759,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3990,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R u59 Z2611 59),Z4136,(R u59 Z2611 59),(R u59 Z2611 59)⟩⟩,⟨⟨Z795,Z3386,Z795,Z795⟩,⟨Z1563,Z3859,Z1563,Z1563⟩,⟨Z2170,Z4057,Z2170,Z2170⟩,⟨Z2799,(R Z4159 u115 115),Z2799,Z2799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2875,Z4164,(R u1 Z39 1)⟩,⟨(R u50 (R u26 Z882 26) 50),Z3427,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R u91 Z1585 91),Z3866,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2220 u105 105) u123 123),Z4063,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3102 u122 122) u123 123),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,Z3569,Z1193,Z1193⟩,⟨Z1749,Z3933,Z1749,Z1749⟩,⟨(R u37 Z2278 37),Z4097,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z546,(R u128 Z3296 128),Z546,Z546⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3670,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u101 Z1895 101),(R Z3975 u115 115),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2408,Z4124,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z725 7),Z3325,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z3776,(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩,⟨Z2031,Z3996,Z2031,Z2031⟩,⟨(R (R Z2696 u114 114) u115 115),(R Z4142 u115 115),(R (R Z2696 u114 114) u115 115),(R (R Z2696 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨Z156,Z2908,Z156,Z156⟩,⟨(R (R Z996 u28 28) u52 52),Z3437,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u91 Z1592 91),Z3875,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2252,Z4071,Z2252,Z2252⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1202,Z3612,Z1202,Z1202⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3944,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2332,Z4106,Z2332,Z2332⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u128 Z3300 128),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z3710,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u101 Z1932 101),Z3980,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2458 u44 44) u64 64),Z4128,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z758,Z3335,Z758,Z758⟩,⟨Z1540,Z3783,Z1540,Z1540⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4012 u115 115),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨(R u50 Z2758 50),Z4146,(R u50 Z2758 50),(R u50 Z2758 50)⟩⟩⟩,⟨⟨⟨Z164,(R u59 (R u57 Z3010 57) 59),Z164,Z164⟩,⟨(R Z1126 u85 85),Z3515,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3879,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2259,Z4076,Z2259,Z2259⟩⟩,⟨⟨(R u26 Z456 26),(R u59 Z3230 59),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1210,Z3617,Z1210,Z1210⟩,⟨Z1854,Z3952,Z1854,Z1854⟩,⟨Z2345,Z4112,Z2345,Z2345⟩⟩,⟨⟨Z628,(R u128 Z3307 128),Z628,Z628⟩,⟨(R u91 Z1426 91),Z3754,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3987,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4132,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩⟩,⟨⟨Z776,Z3382,Z776,Z776⟩,⟨Z1556,Z3829,Z1556,Z1556⟩,⟨(R (R Z2166 u105 105) u122 122),Z4053,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩,⟨(R u50 Z2771 50),Z4151,(R u50 Z2771 50),(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z293,Z293⟩,⟨(R u71 Z1163 71),Z3563,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u128 Z1651 128),Z3921,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2265,Z4085,Z2265,Z2265⟩⟩,⟨⟨(R Z519 u27 27),(R u128 Z3292 128),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1222,Z3656,Z1222,Z1222⟩,⟨Z1870,Z3957,Z1870,Z1870⟩,⟨Z2372,Z4117,Z2372,Z2372⟩⟩,⟨⟨(R u7 Z707 7),Z3319,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1430 91),Z3760,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3991,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u59 Z2614 59),Z4137,(R u59 Z2614 59),(R u59 Z2614 59)⟩⟩,⟨⟨(R u26 Z875 26),Z3388,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1579 u27 27),Z3860,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u59 Z2187 59),Z4058,(R u59 Z2187 59),(R u59 Z2187 59)⟩,⟨(R (R Z2804 u114 114) u117 117),(R Z4160 u115 115),(R (R Z2804 u114 114) u117 117),(R (R Z2804 u114 114) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z2880 u52 52) u64 64),Z4165,(R u1 Z45 1)⟩,⟨(R u50 (R u26 Z884 26) 50),Z3433,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R u91 Z1586 91),Z3868,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2222 u105 105) u123 123),Z4064,(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z3158,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z3570,Z1197,Z1197⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3935,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u101 Z2304 101),Z4101,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R Z567 u28 28),(R u128 Z3297 128),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3689,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3977,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2414,Z4125,Z2414,Z2414⟩⟩,⟨⟨(R u71 Z739 71),Z3328,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3778,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2034,Z3997,Z2034,Z2034⟩,⟨(R u37 Z2710 37),Z4143,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩⟩,⟨⟨⟨Z158,(R u59 (R u57 Z3000 57) 59),Z158,Z158⟩,⟨(R (R Z1018 u82 82) u83 83),Z3439,(R (R Z1018 u82 82) u83 83),(R (R Z1018 u82 82) u83 83)⟩,⟨Z1606,Z3876,Z1606,Z1606⟩,⟨Z2255,Z4072,Z2255,Z2255⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1205,Z3613,Z1205,Z1205⟩,⟨Z1818,Z3948,Z1818,Z1818⟩,⟨Z2341,(R Z4109 u115 115),Z2341,Z2341⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u128 Z3301 128),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z3712,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u101 Z1937 101),Z3983,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2460 u44 44) u64 64),Z4129,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z765,Z3337,Z765,Z765⟩,⟨Z1546,Z3823,Z1546,Z1546⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),Z4014,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨(R u50 Z2764 50),(R Z4148 u115 115),(R u50 Z2764 50),(R u50 Z2764 50)⟩⟩⟩,⟨⟨⟨Z185,(R u59 (R u57 Z3011 57) 59),Z185,Z185⟩,⟨(R (R Z1127 u82 82) u85 85),Z3525,(R (R Z1127 u82 82) u85 85),(R (R Z1127 u82 82) u85 85)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3881,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2260,Z4077,Z2260,Z2260⟩⟩,⟨⟨Z479,(R u128 Z3247 128),Z479,Z479⟩,⟨Z1212,Z3619,Z1212,Z1212⟩,⟨Z1865,Z3953,Z1865,Z1865⟩,⟨Z2361,Z4114,Z2361,Z2361⟩⟩,⟨⟨Z635,(R u128 Z3308 128),Z635,Z635⟩,⟨(R u91 Z1427 91),Z3756,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3988,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4133,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩⟩,⟨⟨Z777,Z3384,Z777,Z777⟩,⟨Z1557,Z3830,Z1557,Z1557⟩,⟨(R (R Z2167 u105 105) u122 122),Z4055,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩,⟨Z2794,Z4152,Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u128 Z3095 128),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z3564,Z1182,Z1182⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3923,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2268,Z4087,Z2268,Z2268⟩⟩,⟨⟨(R u91 Z529 91),(R u128 Z3293 128),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1224,Z3658,Z1224,Z1224⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3958,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2373,Z4119,Z2373,Z2373⟩⟩,⟨⟨(R u7 Z710 7),Z3321,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1446 u90 90),Z3762,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3992,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2690,Z4138,Z2690,Z2690⟩⟩,⟨⟨(R u50 Z877 50),Z3390,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1581,Z3861,Z1581,Z1581⟩,⟨(R u59 Z2189 59),(R Z4060 u115 115),(R u59 Z2189 59),(R u59 Z2189 59)⟩,⟨Z2807,(R Z4161 u115 115),Z2807,Z2807⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505165 ok505165)
