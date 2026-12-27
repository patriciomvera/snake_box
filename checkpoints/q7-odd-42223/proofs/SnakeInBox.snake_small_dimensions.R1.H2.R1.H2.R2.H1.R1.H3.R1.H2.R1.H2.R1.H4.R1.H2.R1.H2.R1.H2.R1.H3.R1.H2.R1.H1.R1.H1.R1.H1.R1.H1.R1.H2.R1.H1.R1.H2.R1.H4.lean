import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214730806) (lf 155653) (lf 155653)) (lf 26391030841380) (lf 62128917192777) (lf 140754468946140)) (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 3691421747) (lf 16846135515) (lf 3227943)) (node (lf 118209782145171) (lf 8389042205) (lf 53332690051153) (lf 3187075)) (node (lf 53330676293661) (lf 13758931077) (lf 17114718443) (lf 10469572636))) (node (node (node (lf 4630814725) (lf 589891) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 102157552558725185994768402) (lf 9445881518900173848766)) (node (lf 14027071633) (lf 3557179428) (lf 68725987057741) (lf 3350935)) (node (lf 1269787) (lf 69823216672815) (lf 9445746396616225063072) (lf 1597447)) (node (lf 123708011454621) (lf 876621) (lf 1007667) (lf 589864))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 121510599237829) (lf 3260675)) (node (lf 14295474323) (lf 9076626847213796245654) (lf 139103322218709) (lf 3342667)) (node (lf 990879889489084556) (lf 4362477601) (lf 7449960491) (lf 1106032)) (node (lf 11476983971) (lf 5436448837) (lf 8523800631) (lf 11543371820))) (node (node (node (lf 112711552868493) (lf 14362992726) (lf 112711552868493) (lf 112711552868493)) (lf 62125695672361) (lf 119311441764505) (lf 3326231)) (node (lf 1237015) (lf 532509) (lf 53332690001951) (lf 3342687)) (node (lf 14966579355) (lf 1153027619828400288) (lf 13429788191944845393964) (lf 10201194520)) (node (lf 12148056197) (lf 15906480269) (lf 1007723) (lf 116560312827956)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 26391030824968) (lf 101553310987325458780586000) (lf 69827243663423)) (node (node (lf 1695919) (lf 138552827412566) (lf 1695919) (lf 1695919)) (lf 450611) (lf 14698569883) (lf 3195179)) (node (lf 18143619768329) (lf 4362592311) (lf 53332622934096) (lf 10469212167)) (node (lf 53330676293649) (lf 12027628456416746422278) (lf 62129856946225) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 1597519) (lf 13221601413) (lf 13221601413)) (lf 130303739125901) (lf 14698602707) (lf 141304358772929)) (node (lf 1812127763) (lf 101167217918116) (lf 51132995575837) (lf 3293509)) (node (lf 6107127827) (lf 106115691372703) (lf 1941669) (lf 1105992)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 2056439) (lf 14362001448))) (node (node (node (lf 22541666230281) (lf 647240) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 1761367) (lf 3350935)) (node (lf 14295474329) (lf 101717107974297) (lf 139103322218653) (lf 3342673)) (node (lf 4228128799) (lf 141300197744825) (lf 16040943787) (lf 16912539772)) (node (lf 24741763391523) (lf 7315497029) (lf 17114783927) (lf 123156845821996))) (node (node (node (lf 139271) (lf 1695856) (lf 139271) (lf 139271)) (lf 35737416572945) (lf 119311374647448) (lf 3277083)) (node (lf 30238650343447) (lf 1024053) (lf 105784551419033653416149022) (lf 3309923)) (node (lf 8191210140627843104918) (lf 680003) (lf 16980484301) (lf 123155503644696)) (node (lf 30239321546787) (lf 778319) (lf 16980599003) (lf 12080578612)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 7181000739) (lf 114912791199888) (lf 572024230268092478)) (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 417811) (lf 53332555817045) (lf 3178801)) (node (lf 2147688456) (lf 35738356211759) (lf 141302345490649) (lf 11543085063)) (node (lf 106113677910173) (lf 40136939708425) (lf 62129789829168) (lf 138548935098396))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 1062946280693907596) (lf 1744981) (lf 141304291655872)) (node (lf 1466515) (lf 531458844581576742) (lf 105181121517887267174711324) (lf 3260743)) (node (lf 119857237680274) (lf 140200551833775) (lf 135255903748262) (lf 1695879)) (node (lf 2617548835) (lf 1925325) (lf 2056371) (lf 16912449576))) (node (node (node (lf 79791760605864921497911300) (lf 15033172040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 122610110881991) (lf 3211535)) (node (lf 12147990661) (lf 105565532897432) (lf 139103053652125) (lf 3195229)) (node (lf 4228112407) (lf 141300197695665) (lf 68727060930667) (lf 10200875032)) (node (lf 29139809902597) (lf 14027432133) (lf 2056315) (lf 139649520484396))) (node (node (node (lf 253959) (lf 16913129596) (lf 253959) (lf 253959)) (lf 91880723694654925561987088) (lf 6376104027) (lf 3244321)) (node (lf 47832447049751) (lf 4362510381) (lf 140202833862871) (lf 3309933)) (node (lf 35736342749209) (lf 1728707) (lf 1957999) (lf 139648178307096)) (node (lf 100617059360931) (lf 1827023) (lf 2072701) (lf 12214362166)))) (node (node (node (node (lf 873787397950718084) (lf 12885819456) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 5704933395) (lf 9445881521099734106334)) (node (node (lf 5436219409) (lf 17046683760) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 51133398294557) (lf 3309885)) (node (lf 119307817394327) (lf 4228309023) (lf 8302034753247350751392) (lf 12214255623)) (node (lf 123708011454623) (lf 43985364631560) (lf 1007735) (lf 12214255656))) (node (node (node (lf 1122439) (lf 917571) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 5704925252) (lf 3195139)) (node (lf 10537345171) (lf 105015642742935) (lf 139103053766869) (lf 3195211)) (node (lf 10805813403) (lf 1144019320927797406) (lf 8255283307) (lf 14362402902)) (node (lf 3615787041520735256611) (lf 1925315) (lf 8523817079) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 17046683720) (lf 24740957888517) (lf 24740957888517)) (lf 62125695688745) (lf 9076770979996205891734) (lf 3326223)) (node (lf 810733705035399300) (lf 1007679) (lf 1826911) (lf 3211615)) (node (lf 10805829783) (lf 1153027620231119024) (lf 68727060930605) (lf 105563317338136)) (node (lf 12148056227) (lf 14832738501) (lf 1024123) (lf 13087703092))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766673) (lf 6376087579) (lf 3309861)) (node (lf 100615985504407) (lf 8389140525) (lf 140202699579551) (lf 3285391)) (node (lf 35736342732825) (lf 46734412128261) (lf 69826438324271) (lf 100066027552796)) (node (lf 26940786663461) (lf 62127843418185) (lf 141304224768221) (lf 13893025846))))) (node (node (node (node (node (lf 286725) (lf 12214796342) (lf 286725) (lf 286725)) (lf 216195324652584968) (lf 53331750363153) (lf 139105000063196)) (node (node (lf 1433735) (lf 123159664394326) (lf 1433735) (lf 1433735)) (lf 434227) (lf 14967070931) (lf 3260711)) (node (lf 118209782210711) (lf 8388976669) (lf 53332690051105) (lf 3219847)) (node (lf 35736342700049) (lf 14295801989) (lf 17114718383) (lf 10469629980))) (node (node (node (lf 306264566675865605) (lf 1597512) (lf 306264566675865605) (lf 306264566675865605)) (lf 7315267629) (lf 14430150867) (lf 9408965512754617893054)) (node (lf 14027202705) (lf 12416622771) (lf 53332555702301) (lf 3178821)) (node (lf 1946378259) (lf 69823216672799) (lf 7181459491) (lf 1105987)) (node (lf 106113677861009) (lf 876623) (lf 811091) (lf 647208))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14564368581) (lf 3285391)) (node (lf 14295670931) (lf 9076653869361651826838) (lf 123709890928797) (lf 3178833)) (node (lf 1302559) (lf 35738289045536) (lf 7181459499) (lf 983047)) (node (lf 12013854883) (lf 6241787981) (lf 7986667575) (lf 13892943916))) (node (node (node (lf 95118293049477) (lf 15033172047) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 123709622509721) (lf 3162395)) (node (lf 17044108140563) (lf 1024065) (lf 69825498701855) (lf 3195235)) (node (lf 12819095703) (lf 1597507) (lf 16980484331) (lf 13892780056)) (node (lf 810742502000967812) (lf 1695823) (lf 1007707) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 101553901283135817486237712) (lf 572024230805094494)) (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 16846119067) (lf 3244331)) (node (lf 2147688470) (lf 4362592303) (lf 53332622934048) (lf 10470088732)) (node (lf 87045020344130017658339344) (lf 12027664488512300269574) (lf 62129856716849) (lf 123155772080156))) (node (node (node (lf 1351813) (lf 1695939) (lf 1351813) (lf 1351813)) (lf 130304007577741) (lf 14430134419) (lf 141304224555201)) (node (lf 369322658980085779) (lf 1499191) (lf 68725718556701) (lf 3342661)) (node (lf 10404368998033204142098) (lf 140200686117047) (lf 15839297700) (lf 647175)) (node (lf 8265006124671624773784) (lf 1695949) (lf 2023635) (lf 15033172008))) (node (node (node (lf 40133852274697) (lf 1695816) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 531476438915366982) (lf 3178761)) (node (lf 12147957893) (lf 106115288719513) (lf 139103053717709) (lf 3227987)) (node (lf 6375612447) (lf 141300197744817) (lf 16846250155) (lf 17046683655)) (node (lf 29139809902627) (lf 5167947789) (lf 2023639) (lf 11543642156))) (node (node (node (lf 253969) (lf 983119) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 123159866687640) (lf 3326235)) (node (lf 47830836387863) (lf 368669) (lf 105785658223678075989245982) (lf 3178861)) (node (lf 1318945) (lf 811075) (lf 16980484269) (lf 10201464856)) (node (lf 30239724216359) (lf 909391) (lf 17114816747) (lf 138550545711156)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 1728595) (lf 572022031244836926)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 12282405043) (lf 68725987057755) (lf 3309873)) (node (lf 10805780631) (lf 69823350956087) (lf 141302345490593) (lf 11543830572)) (node (lf 123705863954589) (lf 44535120437257) (lf 508967238280806448) (lf 139648446742556))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 1062944631225090188) (lf 51132995625029) (lf 141304157438144)) (node (lf 1728659) (lf 531458844581576726) (lf 123709890978005) (lf 3293511)) (node (lf 119857371898002) (lf 864796144030826654) (lf 1925227) (lf 14227767303)) (node (lf 3422855203) (lf 1794255) (lf 1728691) (lf 17046683688))) (node (node (node (lf 84122371432581) (lf 917576) (lf 84122371432581) (lf 84122371432581)) (lf 26941189365801) (lf 9076798002144061571270) (lf 3244303)) (node (lf 14295474309) (lf 105565532881048) (lf 9298167940976811344076) (lf 3277149)) (node (lf 6375596055) (lf 141300197695649) (lf 62129722712109) (lf 94568200896536)) (node (lf 10773132750418740527108) (lf 14832771277) (lf 8523849851) (lf 100067638165556))) (node (node (node (lf 385055) (lf 17046683727) (lf 385055) (lf 385055)) (lf 91882494582086001678942224) (lf 6241869907) (lf 3277089)) (node (lf 84023517438318590189256710) (lf 4362510365) (lf 140202833862815) (lf 3162479)) (node (lf 53328528793625) (lf 1613893) (lf 69826572574827) (lf 10469310492)) (node (lf 12282290339) (lf 1958095) (lf 8389501021) (lf 13087719478)))) (node (node (node (node (lf 1089541) (lf 12885884992) (lf 1089541) (lf 1089541)) (lf 128654538801323) (lf 6107619411) (lf 9445881521099734106302)) (node (node (lf 2951695242168969035784) (lf 16912449656) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12282388627) (lf 53332555767885) (lf 3326269)) (node (lf 12416458905) (lf 8523341879) (lf 9445746397716005191840) (lf 12214919222)) (node (lf 106113677893785) (lf 43985364615176) (lf 974931) (lf 12885426216))) (node (node (node (lf 1237127) (lf 1597552) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 6174711876) (lf 3219847)) (node (lf 12147957907) (lf 7010591510958326464662) (lf 121510733455517) (lf 3244363)) (node (lf 10805813389) (lf 1581121) (lf 7315742763) (lf 15033171975)) (node (lf 11208532131) (lf 1925339) (lf 8121147479) (lf 11543273516))) (node (node (node (lf 42334217674757) (lf 14227767375) (lf 42334217674757) (lf 42334217674757)) (lf 62126769446959) (lf 9076798002144061472918) (lf 3211543)) (node (lf 954848893111255172) (lf 549473242755448858) (lf 53332690034775) (lf 3244383)) (node (lf 12819112095) (lf 1153027620231119008) (lf 62129722466349) (lf 10201096216)) (node (lf 99517413499013) (lf 13758931085) (lf 8523833451) (lf 12080185396))) (node (node (node (lf 1187975) (lf 14227996756) (lf 1187975) (lf 1187975)) (lf 97318457409680) (lf 4501428942933745877018) (lf 3326245)) (node (lf 118208171548823) (lf 8389140509) (lf 8265145767599913156766) (lf 3309935)) (node (lf 53328528777241) (lf 11953832472922519257092) (lf 13503521126143666798638) (lf 105563585773596)) (node (lf 22542605918217) (lf 62128917192781) (lf 141304224653533) (lf 116560447045686))))) (node (node (node (node (node (lf 286739) (lf 138550679928886) (lf 286739) (lf 286739)) (lf 22542538801160) (lf 62127843385361) (lf 140754468831452)) (node (node (lf 1433759) (lf 14362214486) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 16846151899) (lf 3309863)) (node (lf 6715326495144419672198) (lf 11658900736126092673052) (lf 53332689952801) (lf 10200743943)) (node (lf 53328528744465) (lf 954875284410613892) (lf 1144045712696787118) (lf 13892812828))) (node (node (node (lf 1122437) (lf 647235) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 14698586323) (lf 141304359002337)) (node (lf 7674638256168252833928) (lf 12148170917) (lf 68725987057693) (lf 3195205)) (node (lf 6107144219) (lf 96114251527134608588390430) (lf 1594332548849745954) (lf 1597575)) (node (lf 123705863905425) (lf 876611) (lf 679987) (lf 1695784))) (node (node (node (lf 40133852209157) (lf 17046683715) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 14832804037) (lf 3293443)) (node (lf 10537345157) (lf 9076653868811560468630) (lf 139103322218701) (lf 3211601)) (node (lf 2214846491) (lf 106115691389105) (lf 4501501009324950700074) (lf 1106040)) (node (lf 801734203301724323) (lf 7315529805) (lf 2089207) (lf 116559775957036))) (node (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 123709622493337) (lf 3195163)) (node (lf 30238247673875) (lf 434221) (lf 69825364451415) (lf 3228003)) (node (lf 14966579351) (lf 565315) (lf 15906726061) (lf 116558433779736)) (node (lf 1368103) (lf 663631) (lf 17114833147) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 12885491776) (lf 1597573) (lf 1597573)) (lf 3020251171) (lf 123709085556881) (lf 572024230805094462)) (node (node (lf 1187857) (lf 15033303136) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 9224371956933029675162) (lf 3309867)) (node (lf 1677901832) (lf 4362592287) (lf 53332622835744) (lf 327687)) (node (lf 87046200935750735069642768) (lf 963883583311200390) (lf 62129722499121) (lf 10469900316))) (node (node (node (lf 1613957) (lf 14227767363) (lf 1613957) (lf 1613957)) (lf 792728653582860428) (lf 14698569875) (lf 141304291885280)) (node (lf 1237139) (lf 34638307581975) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 120407194837147) (lf 140200686117039) (lf 1958055) (lf 1695751)) (node (lf 8265006124671490523280) (lf 1679555) (lf 2023603) (lf 917544))) (node (node (node (lf 40134926016521) (lf 14227767368) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 531476438915366934) (lf 3211529)) (node (lf 14295441541) (lf 106115288703129) (lf 121510330736797) (lf 3342675)) (node (lf 2080595991) (lf 141300197744801) (lf 1126030764565946538) (lf 17046757502)) (node (lf 29140078370853) (lf 7315628109) (lf 2023607) (lf 11543707692))) (node (node (node (lf 385041) (lf 1695864) (lf 385041) (lf 385041)) (lf 62125695639569) (lf 123159866671256) (lf 3178785)) (node (lf 47832447000599) (lf 1024045) (lf 123710025195735) (lf 3195245)) (node (lf 18144022470681) (lf 1614019) (lf 15906480301) (lf 10201530392)) (node (lf 10846892702916925472774) (lf 1712335) (lf 17114816731) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 5839167571) (lf 4686022498755334094910)) (node (node (lf 3288604689) (lf 983152) (lf 3288604689) (lf 3288604689)) (lf 12148170915) (lf 53332555816989) (lf 3178813)) (node (lf 12416393367) (lf 69823350956079) (lf 141302345441441) (lf 12080021511)) (node (lf 106113677910169) (lf 43985364631620) (lf 62129789599792) (lf 11543085096))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 50583239802948) (lf 3162371)) (node (lf 10403111059) (lf 531454995955236886) (lf 139103322218715) (lf 3342663)) (node (lf 1286173) (lf 1144019871287656622) (lf 7449976939) (lf 14228185172)) (node (lf 6644080675) (lf 1925327) (lf 137455463973042) (lf 98967589650476))) (node (node (node (lf 79174032212100) (lf 983112) (lf 79174032212100) (lf 79174032212100)) (lf 62125695688749) (lf 8191327264458147414166) (lf 3260687)) (node (lf 14295670941) (lf 516147) (lf 8265136760400524181660) (lf 3342685)) (node (lf 6375858207) (lf 141300197630113) (lf 68726792478765) (lf 98966247473176)) (node (lf 99517413499043) (lf 15906513101) (lf 8389615723) (lf 105565196386356))) (node (node (node (lf 647199) (lf 17047347326) (lf 647199) (lf 647199)) (lf 91882494649641645491191824) (lf 6241869851) (lf 3326241)) (node (lf 84023517546408279781031942) (lf 8389140533) (lf 140202699612375) (lf 3211631)) (node (lf 53330676293663) (lf 46734412161093) (lf 62129856929839) (lf 94568469331996)) (node (lf 12282355879) (lf 1712209) (lf 68727664902236) (lf 12214403126)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 128654538793122) (lf 5839151123) (lf 9445881521099733975230)) (node (node (lf 14026940557) (lf 17046683768) (lf 14026940557) (lf 14026940557)) (lf 819754100241744018) (lf 68725987057749) (lf 3162431)) (node (lf 14564139161) (lf 8523341871) (lf 9445746397716005126304) (lf 12885426183)) (node (lf 106113677893777) (lf 647245) (lf 974899) (lf 548904))) (node (node (node (lf 1368199) (lf 983107) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 121510330785989) (lf 3227907)) (node (lf 14295441555) (lf 9076653869361651925158) (lf 139103053766813) (lf 3260747)) (node (lf 14832378013) (lf 4362592305) (lf 7449960547) (lf 15033491552)) (node (lf 11476967587) (lf 1053962173398220994) (lf 8121147447) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 14228774996) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 9076798001593970114710) (lf 3227927)) (node (lf 954862087250788484) (lf 532533) (lf 69825498701915) (lf 3277151)) (node (lf 14966595743) (lf 1153027620231053472) (lf 68726792233005) (lf 13087473688)) (node (lf 12148121765) (lf 15906611405) (lf 8523833435) (lf 12080242740))) (node (node (node (lf 1302673) (lf 14228062292) (lf 1302673) (lf 1302673)) (lf 105564995960976) (lf 14967087323) (lf 3162407)) (node (lf 118209782161559) (lf 3557138461) (lf 9371954918371161129118) (lf 3342703)) (node (lf 35736342732817) (lf 11953868503918561476612) (lf 13503584177088541343790) (lf 10469531676)) (node (lf 26940786663433) (lf 53331750395921) (lf 1153060609606910172) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650191573046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030841352) (lf 62128917192721) (lf 2089087)) (node (node (lf 1695903) (lf 14362280022) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 14967070875) (lf 3326247)) (node (lf 1253401) (lf 1564735) (lf 53332555735073) (lf 10201653272)) (node (lf 53330676293657) (lf 1630279) (lf 62129856946257) (lf 116558702215196))) (node (node (node (lf 1155205) (lf 1695811) (lf 1155205) (lf 1155205)) (lf 3984712917445207425036) (lf 14295916691) (lf 141304359002305)) (node (lf 1204243) (lf 12416622757) (lf 68725718556749) (lf 3227973)) (node (lf 2080595987) (lf 106115691372719) (lf 1941701) (lf 589831)) (node (lf 123708011454617) (lf 876635) (lf 549504032302579762) (lf 14227767336))) (node (node (node (lf 40134925950981) (lf 17047249022) (lf 40134925950981) (lf 40134925950981)) (lf 11879702699) (lf 990910679573217476) (lf 3326211)) (node (lf 12147990681) (lf 106115288719541) (lf 123709890863261) (lf 3244369)) (node (lf 2214846487) (lf 106115691389089) (lf 16040960235) (lf 16912449543)) (node (lf 1351717) (lf 6241755205) (lf 17114783959) (lf 117659287601196))) (node (node (node (lf 918820095555379332) (lf 917583) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672337) (lf 123159866687700) (lf 3244315)) (node (lf 47830433718291) (lf 434205) (lf 69825364418591) (lf 3260771)) (node (lf 14966841503) (lf 581699) (lf 139104127639725) (lf 117657945423896)) (node (lf 25841275035683) (lf 647239) (lf 16980599019) (lf 12080513076)))) (node (node (node (node (lf 1204359) (lf 12885549120) (lf 1204359) (lf 1204359)) (lf 7181017131) (lf 123159329751244) (lf 572024230804963390)) (node (node (lf 2214731785) (lf 15033368672) (lf 2214731785) (lf 2214731785)) (lf 417827) (lf 1810525) (lf 3326251)) (node (lf 17593863946248) (lf 8523358271) (lf 53332488618016) (lf 1105960)) (node (lf 87046201075363972919820304) (lf 44535120453701) (lf 62129789829200) (lf 10469965852))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 1062946280693907620) (lf 8043744303020015894674) (lf 141304291885248)) (node (lf 1269907) (lf 279253416822489110) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 86871888846994) (lf 140200686117023) (lf 1630375) (lf 1105999)) (node (lf 1335331) (lf 1794253) (lf 2056403) (lf 983080))) (node (node (node (lf 40134926082057) (lf 14362001480) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 531472590289027094) (lf 3162383)) (node (lf 14295670937) (lf 101717040857240) (lf 139103053717661) (lf 3178845)) (node (lf 6375596059) (lf 106115288670369) (lf 1941613) (lf 85772107743256)) (node (lf 24741763391493) (lf 3984911095072614285324) (lf 16577650871) (lf 138550008840236))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 62126769446929) (lf 1794139) (lf 3211553)) (node (lf 47832446984211) (lf 1024029) (lf 140202833862875) (lf 3260781)) (node (lf 53328528793629) (lf 1630403) (lf 139104127393965) (lf 138548666662936)) (node (lf 10846928735012479320070) (lf 1695943) (lf 1144052860663447770) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 6107603027) (lf 140204578693311)) (node (node (lf 5436088337) (lf 16912449648) (lf 5436088337) (lf 5436088337)) (lf 12148170899) (lf 68725718605909) (lf 3195197)) (node (lf 14563877015) (lf 4228309039) (lf 9445746397716005191888) (lf 12080701492)) (node (lf 123705863954585) (lf 40136872591368) (lf 62129655382064) (lf 12080021544))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 1433647) (lf 6174711890) (lf 3187075)) (node (lf 12013756563) (lf 531458844581478422) (lf 123709890977949) (lf 3162443)) (node (lf 6241394717) (lf 1144019871287656606) (lf 7315742819) (lf 14362001415)) (node (lf 2886000675) (lf 1794243) (lf 2023543) (lf 100067101294636))) (node (node (node (lf 42334217707533) (lf 16912449608) (lf 42334217707533) (lf 42334217707533)) (lf 35737416622121) (lf 9076798002144061571222) (lf 3293455)) (node (lf 14295670917) (lf 516123) (lf 9298154428528259072156) (lf 3162463)) (node (lf 3468267126628559306774) (lf 869299194036617376) (lf 68727060930637) (lf 100065759117336)) (node (lf 11611185315) (lf 14027432077) (lf 8389615707) (lf 12080144436))) (node (node (node (lf 647215) (lf 117661971955796) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 6376087635) (lf 3178789)) (node (lf 100615582834835) (lf 4362444829) (lf 140202699612319) (lf 3244399)) (node (lf 18143888220177) (lf 46734143692805) (lf 69826572574767) (lf 98966515908636)) (node (lf 819750800901554310) (lf 53331750395977) (lf 141304224768237) (lf 12214460470)))) (node (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 6107586579) (lf 9445881521099197104318)) (node (node (lf 11879587985) (lf 139654889193596) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 53332555767837) (lf 3309887)) (node (lf 7969822190145161576584) (lf 8523341855) (lf 9445746397715736690848) (lf 12886007872)) (node (lf 123705863938193) (lf 745549) (lf 1007699) (lf 1597480))) (node (node (node (lf 1630343) (lf 1597560) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 14295916741) (lf 3252619)) (node (lf 12147990675) (lf 9076653869361651925142) (lf 123709890928845) (lf 3293515)) (node (lf 14832345229) (lf 4362592289) (lf 8255299691) (lf 917511)) (node (lf 12013838499) (lf 1679437) (lf 8523800663) (lf 11543314476))) (node (node (node (lf 112710479126669) (lf 14362001487) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 123709622509781) (lf 3277079)) (node (lf 954862087519223940) (lf 532525) (lf 69825498701911) (lf 3318163)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 13429734148749316948012) (lf 10201137176)) (node (lf 11611185285) (lf 14832738445) (lf 1040507) (lf 13893009460))) (node (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 14832853203) (lf 3211559)) (node (lf 100615985488019) (lf 8389042221) (lf 1843297) (lf 3252619)) (node (lf 53328528777233) (lf 14295867589) (lf 13503584176538449985582) (lf 13087506460)) (node (lf 26940786647049) (lf 62127843418129) (lf 140754468946156) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143a450c2df0f99 0xaca451c3fb0946 0xef2452c44d0b4a 0x62453c4bd09a2) (w 0x6841ae43b98772 0x67c0c9808a9153 0x193c38086909157 0x18f437f86ba915b)) (q (w 0xcca457c0070752 0xef2458c07d00fe 0x1172459c4b90996 0x18fc31e48b58852) (w 0x194231fc0070c7b 0x1c03c86390e06 0x8c40de821c916f 0xdcc21c41bd846a))) (q (q (w 0x6640d4808a8463 0x1e432486589173 0x8d232cc6b50c93 0x1c0432548bb80ba) (w 0x192e03c80510c9e 0x180a45ec1a50115 0x78400c48bf899e 0x137c28548c183b2)) (q (w 0x57c05a81049187 0x231e2e585b4918b 0x232624f81810a15 0x13fc19d86070c61) (w 0x233621184589197 0x1802467c5e50bfd 0x1c0c35c48d1899e 0x234e03c83a90ca2)))) (q (q (q (w 0x1a0a46ac31b0c1d 0x189440b46838df2 0x1cd442e808a91af 0x20be417801891b3) (w 0x17fa344c7030d11 0x1c0c33248db8ad6 0x10ea46ec65b0ccb 0x171c22b48df893e)) (q (w 0xaa405d88c091c3 0x239620a843891c7 0x17fc30285e71165 0x239e14a82a89167) (w 0xb0a474c3270575 0x23a419382c38b5a 0xcac2e4861a91d3 0x23b614082a091d7))) (q (q (w 0x17f2358c6f90d61 0x123c2fe48ef8bca 0x75415448f18a9e 0x23d617a876e91e7) (w 0x22a47bc49d0a1d 0xef247cc32d065e 0x183a47dc5e70bd2 0x171c30e48fd89be)) (q (w 0x240631288ff89e2 0xafa2a1c54305b5 0x1ae41d449038b92 0x241e264874e920b) (w 0xafa467c627119d 0xc6c15949098b9e 0x1684307490b8b82 0x1664308490d8b3a))))) (q (q (q (q (w 0x169421c46118c26 0xe5c04983948c27 0x244620a844c921f 0x244e0b0848709f9) (w 0x2456048808f0685 0x6ae0d5807d0359 0x165a0d6c4870c45 0x24661378917880e)) (q (w 0xea248dc7030c71 0x1a8a31bc6370d6e 0x1ade1bd86b70e02 0x247604f824b0115) (w 0x22a48fc425088d 0x75c00c492181f2 0x10fc1c2492383be 0x249e07e82c0924b))) (q (q (w 0x22f2494c4010731 0xe1c29848bd832e 0xe54496c5711257 0x13c086492f8b2a) (w 0x24ce0af81329263 0x1ecc3b8893110b1 0x87249ac11501c2 0xac249bc24d0382)) (q (w 0x1e449cc1eb062e 0x1c31c863b0ca2 0xa2407280e90b7a 0x24ee03282348c77) (w 0xb7c10582330fa1 0x5042d2812105b6 0x24f61b983db0872 0x190e1d486430d79)))) (q (q (q (w 0x73c10446bd8da6 0x25061bf852a927f 0x9dc10e800b01ba 0x8cc0a08235015e) (w 0x41c17287d100ca 0x21d445387ed11f6 0x24ba4a1c8470bce 0xdcc21d88590a0e)) (q (w 0x8d40e082510a56 0x23ec2d480650466 0x181444c862b1126 0x211c2f38875114e) (w 0x251e17287d0928b 0x2e44408019128a 0x250c3b880c9018a 0x211c3f6816b0e9a))) (q (q (w 0x25162b786049287 0xb943c987d1114e 0x179c43a884705ce 0x1794423887511f6) (w 0x252e1ed852a9293 0x71c4a6c3730a55 0x254615088e5129f 0x25424a9c05f0281)) (q (w 0x25264a485f70506 0x1fb44a8c2e70f25 0x45c23649558bca 0x16a427e845308ba) (w 0x255e2f485e50b5e 0x114c22e80fb08d9 0xa824acc5af0b52 0x14344a1895b838e)))))) (q (q (q (q (q (w 0xa0c4ab895909b2 0x18ac44984010fda 0x179c45388990c0a 0x179442c884710ea) (w 0x255e4ad852a9287 0x250c1c3839506e6 0x181431588930802 0x207c44c82830862)) (q (w 0x21d42f388a705ba 0x25544a4888b108e 0x15a42f288590fda 0x1794423887511f6) (w 0x252602781109287 0x25224aac3730875 0x3f415f495982f6 0x2d605a893292bb))) (q (q (w 0x802499c1870215 0x140c085495f83ca 0x258e07e845892c3 0x201a4b2c6bb0751) (w 0x40416049678b7a 0x25ae200850e92d3 0x1f42471c5b111c5 0x1e4c29581dd05d6)) (q (w 0x179c30288a707b2 0x21d447d85691286 0x2522453c5e5108e 0x974104496d82f2) (w 0x7743b887d1009e 0x16c415488e3038e 0x1e4a4b7c74d108e 0x5ac0bc8307127a)))) (q (q (q (w 0x14ac49a8111058a 0x82410381c703ca 0x15a42e885b10b52 0x17e4423887511f6) (w 0x250c453896f05a2 0x17943b8804f0676 0x7744a58234926b 0x24f6128825d0fa2)) (q (w 0x24d417080c70f25 0x23ec2b48943127a 0x1ecc2f2884710ea 0x13c3b849358bca) (w 0xaa41b982cd0736 0x24f63d985b10a56 0x13c3b882cd11c5 0x7743e882610412))) (q (q (w 0x10043d9893d038e 0x207c31588991126 0x15a44a1874d126a 0x1794423887511f6) (w 0x2b416048a7914e 0x105421b48e3858e 0xf541e98604926b 0x250e024863a927b)) (q (w 0x21624b7c1110216 0x193a453c5e5114e 0x25c603c86c30e02 0x4ca4b9c0650465) (w 0x474223497582c2 0xdcc1cb49778b5e 0x23ec2b488b292f3 0x21d442388a71102))))) (q (q (q (q (w 0x194403c48b38bca 0x230606188c08ca3 0x251a4bdc0c112a1 0x23043f6897b1246) (w 0x23ec3a6837f0a56 0x21d442388a71102 0x230645985f70bca 0x1e247dc17b0a1d)) (q (w 0x9dc04548ad915a 0x170c159492384f2 0x169421b494781da 0x153c295497b8542) (w 0x10ec2fa837312fb 0x2606200839a92ff 0x39445b4983809e 0x167c21b498581d2))) (q (q (w 0x10da4c4c97f130f 0x100c1cc498b893a 0x263e25c848c931b 0xb124c8c54f0c05) (w 0x1b041d4499383ca 0x265617a881e8d83 0x13f21efc3df00cd 0x265e22c845b0852)) (q (w 0x4324ccc5c50b69 0x3b4086499b81ca 0x1a9e37f86a6933b 0x18d63808635000d) (w 0x115a4cfc5d30c1d 0x165a4d0c0e109b2 0x105422749a38802 0x269e2cd8436934b)))) (q (q (q (w 0x187e31085a90c3d 0x188619483270115 0x26a623f847d08a5 0xd724d5c4150869) (w 0x26b647c808b04ee 0x1ff24d7c30706b9 0x259a4d8c5bb0b7a 0x9b42ca49678b72)) (q (w 0x1be432a49b3880e 0x26d631b86a28cab 0x116a35bc6b70751 0x147a22ac4550b56) (w 0x165222dc3f107da 0x186a4dbc3f50ae2 0x1c0433649b98b02 0x1e40c589bb8c9e))) (q (q (w 0x26fe2b88530937b 0x11524e0c5cb0a61 0x112a4e1c73909b2 0x1e21c7c509071e) (w 0x16a429849bb9376 0x271e0f289c0938b 0x139627384e511a5 0x17d2273c5cb08ad)) (q (w 0x172416249c98ba6 0x272e01d803d0e9a 0x1206240847d0c39 0xafa4e6c5b10c39) (w 0x1f2a4e7c5cf0206 0x1c0c37a49d18aa2 0x1ae61d4857b0d72 0xcd619b80850669))))))) (q (q (q (q (q (q (w 0x4ac003863d0ccd 0x15b42b283bc866f 0x274e10c81c48c7b 0x18f6408880b0c79) (w 0xac24eac49d12f5 0x12742fa49d78502 0x276e26c862293b3 0x1b924eec219045d)) (q (w 0xea429286bb0dfe 0x15cc13688d28d77 0x169a4efc58f0b2e 0x17342da49e186d6) (w 0x18e631c800693c7 0x27624f2c5571391 0x10ec2cf837312fa 0x169a4bec49d1316))) (q (q (w 0x246c32d49e78832 0x27a6079891b800e 0x197c32ac65500f1 0x27b629a860a93d7) (w 0x27be20a80ed0899 0x26de30f89b70a39 0x27c647c862909e6 0x244a462c03b1189)) (q (w 0xdbc1c6491387e2 0x13ee1f884fa871b 0x10ba2c2c3f30b09 0xfc427e442f86e2) (w 0x7de01e81f689fb 0x103a082c03b0209 0xfb4208440f87da 0x15601c80548823)))) (q (q (q (w 0x23ca1c2c36d0709 0xfcc48e48f3852a 0x3ce01980f2923b 0x102207ac03301e9) (w 0xdc1c4440987ca 0xe2e01b838a8713 0xdf2028c03100a1 0xfa4274437d86ca)) (q (w 0x13ae1f484ea89d3 0x15ea2bfc3eb0afd 0xd941bd457b87d6 0x102e1f2840a86f7) (w 0x10821b5c36b0a49 0xd40f6442186d2 0x7be01a81ee83db 0x242a292c3eb0af9))) (q (q (w 0xdb4492457d8512 0x2496212898e9217 0x1ae2325c0310c95 0xcc4c246b987d6) (w 0x191e3238006930b 0x1a320c641000d 0x194c03c40078c8a 0x193e32780788c8b)) (q (w 0xea203cc65700f1 0x1b3421043a98d7e 0x108636584208ca7 0xdaa32bc6e306d5) (w 0x1b941b546bf8dce 0xdae374836a8d97 0x198a366c7010dad 0x1c0433e46638e02))))) (q (q (q (q (w 0x1a76380869c8cfb 0x193a36bc7010de5 0x1c0c34b464f8e02 0x1a9638186a48d2f) (w 0x1bb2368c7030da1 0x1c0c31c46e38e06 0x1b9638189048c73 0x1aba32bc7030cad)) (q (w 0x1bfc32e46af8dfe 0x1a0637f86808cbb 0x1b2a210c6ff0841 0x1be437746cb8dfe) (w 0x190637c86408dcf 0x1aca35fc6f90d7d 0x1b7c35446b38dbe 0x1e36f80068d53))) (q (q (w 0xea203cc6df00f1 0x1a8433043a98dbe 0x19ae350866a8cc3 0x19ea33ac6a10ce9) (w 0x1a84343467b8d42 0x1a3e350868e8d0f 0x191a34dc6a10d35 0xdb400c46478d42)) (q (w 0xeb61d6801886db 0x621b8c3710031 0xdbc00c436386c6 0xede1db801886df) (w 0x62350c7210031 0x20ac00c46df9052 0x1bb641180188dd3 0x62377c7bd0031)))) (q (q (q (w 0x211c00c46f38f3e 0x1bfe3bf80188df3 0x62380c8330031 0x202c00c47038fb2) (w 0x1dfe3f980188e43 0x623cfc83f0031 0x210c00c475d8eba 0x1f6641b80188f7b)) (q (w 0xef200cc83b0031 0x341de4015802a 0x5e00b83bc801b 0xe221dec7250779) (w 0xd9c1c5438986ce 0xe261f383888717 0x1ba21c5c3e70715 0xfbc1c646e98e62))) (q (q (w 0xd8e3918362871b 0x1a821b7c03f06dd 0x1cbc36f46a1805e 0xef639883bc8dbf) (w 0x2492392c02d1215 0x1ca437647318bd2 0x1bbe38986ee8ddb 0x1be2379c70f0de5)) (q (w 0x1c2c37f46f98e9a 0x1c0639c87008dff 0x1c0a385c735105d 0x1c7c39047038e2e) (w 0x1dfe38d877e8e43 0x1d723cfc7450f3d 0x1d243de475d8e0e 0x1f6639e87d88f7b)))))) (q (q (q (q (q (w 0x27ba00cc7410031 0xcc31d47f38b86 0x202e00a87208c77 0x1c2a033c02900cd) (w 0xa041594823802a 0x16e40f986f89053 0xd8c36f88b69057 0x1e8c3ce88b68dbf)) (q (w 0x20ce2e082b0905f 0x20de17082df0ee9 0xe2a41dc1af0c71 0x81232cc3e70cb2) (w 0x81a41fc1e90392 0x210e4c281eb04a6 0x10ea423c2610b2d 0x7a44c2490586ee))) (q (q (w 0x5c00a879e9217 0x263e36e84e8924b 0x8a485c1eb1215 0x1641bb8047039e) (w 0x16600b88228047 0x20ca411c04f1251 0x20d443188931216 0x242c4d382b093df)) (q (w 0x143c21d83e506ca 0x10c02489ef093e 0x1bfa4f7c1110216 0x1d724f9c017002a) (w 0x1e3a4fac017002a 0x242c15849f785c2 0x1704144857d13f3 0x15bc49249fb8636)))) (q (q (q (w 0x180430285e70bd2 0x27fe2a7859693fb 0x2a409588dd01e5 0x5400b86ee91bb) (w 0x50405f81329403 0x17a42b7800c9407 0x281630086050bce 0x281e003868d0425)) (q (w 0x10a4215801706e1 0x282622a8457007e 0xe6a505c3fb11a5 0xa543de4a0d86ee) (w 0x1e437d857a941f 0x183416d823f0a82 0x2fc3cf4a118bbe 0x28564798a1381a2))) (q (q (w 0xaac19d82d113ee 0x285e16e88a10fd2 0x170450cc1eb0561 0xc1434b86509437) (w 0x1a5e0bd8173030a 0x204450280171015 0x17a4302856f0ace 0x34390480b8c02)) (q (w 0x1c0a50ec017002a 0x287e00b8015001a 0x2802510c419086d 0x17a42b48a01801a) (w 0x1f0c30286010bce 0x5ec4f74a2385ca 0x39405549ef89fe 0x1244c24a258832))))) (q (q (q (q (w 0x1f32513c1110216 0x5c5094a298ad6 0xd44153886d1276 0x180c2f485e7142a) (w 0x28ae4ac8854942b 0x1f345148a150f1e 0x206c3f4862b111e 0x28a60278208942b)) (q (w 0x126c02d8379079d 0x27ec32486c107f6 0x44202dc57d01d2 0x28b602483cf830a) (w 0x101c04d405b80b6 0x13742b9805a8137 0x1d0c41e860f0c1a 0x177c50d85c110d6))) (q (q (w 0x138c469405b8512 0x11b422b4a2f89ba 0x183c44380e109b2 0x16bc2d489470afa) (w 0x285402d854f0c06 0x177c2e088950512 0x18ac4478627113a 0x16e43e876d1036)) (q (w 0x84c50ac12b05b5 0x195434686691463 0xa241738a3380f2 0x15f407480e50bbe) (w 0x13742e089d703d2 0x183c3068573145a 0x286c2e0886b0e86 0x16c17282890bbe)))) (q (q (q (w 0x18ac44e888f112a 0x16e3b6881b0c4e 0x1d0e4368a0513f9 0x24924fec56b0c09) (w 0x28162b48925801a 0x180430285e70bd2 0x16e02d8a3590da 0x229c51bc6270c01)) (q (w 0x16c18d889d1473 0x16e50b881b10fa 0xe2250bc3f50b2d 0x226a51dc6450d5e) (w 0x16fc47e405b80b6 0x28f62b986e491fb 0x164251fc3f50a39 0x126c3604a418ae2))) (q (q (w 0xaa2522c4911487 0x2c06d4a478526 0x177c47e4a498026 0x293624f84369497) (w 0x9ac527c1870685 0x3400a877e94a3 0x1e2a529c7f9002e 0x43252ac18702f2)) (q (w 0x7941608a5781c2 0x287a52cc293040e 0xc3c47e4a1f8fbe 0x158c50f4a5b8bbe) (w 0xe242254a5d8ad2 0x29860e68a2894bf 0x298e01980310219 0x28724f9c00d13e5)))))))) (q (q (q (q (q (q (q (w 0x3841624a1d9022 0xca44914a6583ca 0x162533c36106b6 0x50406d4059801a) (w 0x9f4009807d0266 0x8cc11a8247043a 0x14ac492802d07b6 0x15ac30185e70bd2)) (q (w 0x180a534c86d03ba 0x2282535c5e70ac6 0x9f2450c33b14d2 0x29b60428a6980fa) (w 0xaa2537c5bf110d 0x29ce1638a7183ba 0x7645094a758526 0x29e605985b494ef))) (q (q (w 0xac1498a7701b6 0x29de14982a90b9a 0xb0431080b512a5 0x21b450981bb057a) (w 0x254e16382930e8a 0x79442a804f0405 0x254c06d80ad0582 0x16a42f385e9124a)) (q (w 0x29d43e6826114ee 0xaa444a81c70056 0x1db4450881b058e 0x2286401829310da) (w 0x1f324a9c5690c09 0x1fa42b58a7785ca 0x29f618f860e94f7 0x184253dca7b0c05)))) (q (q (q (w 0xb1253fc5950a0a 0x10da540c2c10692 0x1842541c4170922 0x502542c50d0b16) (w 0x248c3c782bf02be 0x8d44ac834b06a2 0x14ac3e683db10aa 0x1d1443681c7039a)) (q (w 0x17a42fb89250542 0x29ec2d885a90bce 0x18ac447828310da 0x200c3f482dd1036) (w 0x16c4508a350eda 0x4b400680dc80b7 0x8ac4918141015e 0x8ae183860c82bf))) (q (q (w 0x1432450c25106c1 0x16c44d4a358816 0x5c00a86f280b7 0xc3c3074a7b801a) (w 0x2a260f289be950f 0x1eba53dc7a514f5 0x15dc45b405b80b6 0x14ac2b587cb0e22)) (q (w 0x10dc1b983650832 0x18341f485030876 0x126c1bd4a8b8c1e 0x106421b8439151b) (w 0x19443528639151f 0x2a4e27f846c9523 0x384160852f08b9 0x16a440684691262))))) (q (q (q (q (w 0x15ac30185b10b5e 0x18ac28882d30f72 0x1832288c2e508da 0x177c18e8a958aee) (w 0x16441fd8a3c952f 0x156c3724a3d8b2e 0x2a661308a3d0aa6 0x14443ea862b08d9)) (q (w 0x177c2718a7c8a23 0x197c54780f49537 0x10c32886550d4a 0x2a3e0858111145a) (w 0x26e024826d0135 0x140c37285730c15 0x18e420c84370936 0x1c9a54eca830ca2))) (q (q (w 0x278254fc0331262 0xfa430549e186d2 0x2a7c54e4aa187d6 0x7440e58aa1152e) (w 0x177c14189e10542 0x2a7e2dc8a2d1536 0x9d4551c1ef040d 0x2a443488685009e)) (q (w 0x2a964f0864f00f2 0x2a7c552831d1515 0xb9415585df1542 0xa840e881cb038e) (w 0x28b454d8a630506 0x2a419b4a8b8b72 0xc7454b8a11153f 0x2a2c4a4810b1522)))) (q (q (q (w 0x2a8454d8a83145a 0xa840e881cb05ce 0x298c2ef828313c2 0x26ec0c74a8b8b72) (w 0x5240a5860e9523 0x15e435f85a6954b 0xc7431f860d0832 0x63c54886710ce6)) (q (w 0x177c4f08aa1154a 0x10e41e3837a8ce3 0x18e420c86bf886e 0x2a9e32786510d46) (w 0x29f62ef815314f9 0x284454fc479153d 0x2a9c18e8a970c1e 0x19c44a4810b14fa))) (q (q (w 0x298c2ef89e11542 0x246e48d80f48ce3 0x12ba554c4150832 0x19fc3688657074e) (w 0x10e41e3820703de 0x25455485a7086e 0x1ac024810d0222 0x298c545867100da)) (q (w 0xb9c0e581d113c2 0x16e42ef82830542 0x137c3f14a8b8556 0x244c05a860b08ae) (w 0x19437281410ae6 0x16a42f48a1f077e 0x181c53586030b5e 0x15ac3f287d71542)))))) (q (q (q (q (q (w 0x127c49a8a8e816b 0x2d43bb895902f6 0x28b43288a990f6a 0x1c542ef8aa11506) (w 0x2a5c3f28a9b0fae 0x72418240b58b72 0x26e0c2809a9227 0x1f5431580b50fcd)) (q (w 0xaac02d85111516 0x144627f8630816b 0x11c421b4a8b8c0e 0xf1c4724aab882e) (w 0x1b9436e84e9126a 0x15cc3288655155b 0x2a8446587e7152e 0xb743eb87150c1a))) (q (q (w 0x177c187860f1556 0x54c0854aaf8b72 0x60c1a14ab182e2 0x2ac45574ab384d2) (w 0xc3c55985df0c1e 0x16c05a8aaf8b72 0x2a744a48aa6816b 0x27ec3388801152e)) (q (w 0x278417381cb03a2 0x177c55082830542 0x2a643284a9d94c6 0x15cc0f589ef1466) (w 0xc3f287e71556 0x183c30682b101ca 0xc6c2be89fb0c56 0x1f4c3eb87d50512)))) (q (q (q (w 0x177c5508607153a 0x42a4f7c5b914c6 0x28ce2ef8aa514fa 0x27ba54ec12b1421) (w 0x27be2dc8a33155e 0x2abe3f7862b0ffd 0x251c31c86d909d1 0xa844f081cb03a2)) (q (w 0x18ac3f24ab58506 0x183c5558ab50faa 0x60c557831b01ca 0x124516810d0222) (w 0x177c5318a3313de 0x2d602d80b50b72 0x10041cc80e70715 0x18e4357804f1262))) (q (q (w 0x298c3288645154e 0x15ac30149ef93c2 0x1ee255bc7d1156b 0x2adc3138ab9956a) (w 0x189c3ea4abb85ca 0x189c44c4abd8fda 0x2af2560c819157f 0x3d40864abb9576)) (q (w 0x197c1bd80010086 0x298c32786550d46 0x5042b881ac957b 0x15bc0318591143e) (w 0x180c381854f0ace 0x172415f829b0532 0xd0c18383090fa6 0xb7c17087b50eee))))) (q (q (q (q (w 0x61c135810b01c2 0x1fb431287e50fce 0x2aec19d82d305ba 0x1b9205ac0b5114e) (w 0x140c1b289df13da 0x10dc21c849b0a0e 0xc120d6ca831542 0x5ec0d683691532)) (q (w 0x19443278695053e 0x28cc2ef8aa1152e 0x27b62dc8a8314c6 0x2a3c49a8a8d11c9) (w 0x298c32786a313f6 0x2a3608880431292 0x2a3e1b483650871 0x2a8455dc9ed1519))) (q (q (w 0x2a5c5478a330bbe 0x7bc1024ac38b72 0x2aac2744ac58086 0xc6c4a3860f158f) (w 0x7743e44ac98bbe 0xb1c15482eb1597 0x18ac5648aaf0526 0x8241308aca959b)) (q (w 0x8416380430552 0xa4421c8aaf0c72 0x9fc2d28289051e 0x2b36547862b159a) (w 0x169c25485230dc9 0x2032254ca8f086e 0x105407a8acf9262 0x2b462dc8aa10952)))) (q (q (q (w 0x49424c8aab08f5 0x4dc21b4125882e 0x4dc49a447b8832 0x18e4021810d01ea) (w 0x28cc564847b15a2 0x177c5318a8f024a 0x84562447b8b72 0xa44562c4390c72)) (q (w 0x11ec2d28289051e 0x1944547818f159a 0x1e4342864f0cda 0x2a5c32a865f0dba) (w 0x28cc2ef8aa114c6 0x173c441447b8b72 0x6ec31c82c101ce 0x12a2566c0e1035e))) (q (q (w 0x18e43c58415024a 0x1f6405380bf01ea 0xb1c154802b159a 0x20341498a8f0c56) (w 0x2abc32a865f0ca2 0xa3c14886388953 0x44402189fb0952 0x2b0c23d810b1292)) (q (w 0x177c5508a970ca2 0x16e45478a3314c6 0x1b9429e860a88f7 0x10dc2d3849b0a06) (w 0x12a65418a8f1542 0xaa401580bf0031 0x20040d78293058e 0x2842557c9fb0c72))))))) (q (q (q (q (q (q (w 0x2b0e2ef8aa10636 0x10c4068aaf0f19 0x2b0c07a8931021a 0x12a420a84190256) (w 0x19940bd8a83151e 0x298c32a865f0ca2 0x16e451985df1542 0xddc52f8abc8953)) (q (w 0x10e431c849b0a06 0xa241478291086e 0x191435784a90b4a 0x298c2ef8aa10ca2) (w 0x12a62dc8a8f1466 0xc1431f81c9044d 0x1a541bc83cb0792 0x199c33486630c86))) (q (q (w 0x169420c8a110256 0x15e411e843b086e 0x183c3068503047e 0xa7c0bd84a9063a) (w 0x28cc53185df1542 0x89e2dc8a83151e 0xf2e5478005154d 0x3d420a84df14bd)) (q (w 0x1abc32a865f0796 0x12a62ef8aa10c8a 0x126c46f83c10a1d 0x196c33286e50256) (w 0x2a0c54780a901ea 0x10dc3238a428cc7 0xb6c2d2828f0522 0x292c11f85790cc6)))) (q (q (q (w 0x27ec254831d0c1a 0x252408581110086 0x177c5508a83044e 0x16e45478a3314c6) (w 0x12a6315888c844f 0x11ec11386639032 0x7bc32b867e844f 0x6c420c80e50b4e)) (q (w 0x1b6456481ee88f7 0xf342b046578cfe 0x18e401081cf0876 0x177c23d86570dc6) (w 0x19fa23dc1b1151e 0x7bc01086678c72 0x169414482910872 0x82429a81b108f6))) (q (q (w 0x298c2cb82070b2a 0x28b40368a8f1466 0x44404b8095021a 0x198c23dc5b90092) (w 0x2ab2113c227145a 0x18c4328865509fe 0x2a843038a970ae6 0x12ba331c5b90bbe)) (q (w 0x10544728437078e 0x195436786dd09d2 0x12ba367caab0c9e 0xf1c521c6430da6) (w 0x2a3c20a88e5086e 0x10dc1e3843894bf 0x169420c8a9c955b 0x1b6433286e5155a))))) (q (q (q (q (w 0x1b3c2bc8a5f09d2 0xb8455586631196 0xc3c307860d1566 0x28cc54782270676) (w 0x16e42ef8aa114c6 0x414889ee844f 0x9841824663800a 0x1b9429e85370b22)) (q (w 0x2a3c52685a7155a 0x126c28448cb9506 0x7a41924a9d87f6 0x4ac48982db0372) (w 0x25641bd88de955f 0x2a3c31c8211155e 0x2abe3328a631506 0xc141568261040d))) (q (q (w 0x83c1824acd85b6 0x3d40bd812b159a 0x2abc021810d0222 0x10542758a9d0dca) (w 0x199454188cb0b46 0xa3c56248cb951e 0x198c46585a50512 0x193c3518695151e)) (q (w 0x194403c869f0d0a 0x298c32a865f0dba 0x1a7e55686e48d2b 0x194434a859f0bc2) (w 0x1a565318a83151e 0x232e4398627101d 0x2abe2ca840106f5 0x1aec29e85370b21)))) (q (q (q (w 0x1414885a70d77 0x6d41004ac584b2 0x822568c1e7159b 0x1aea569c0430042) (w 0x2aba35dc25915a2 0x18d44b286a30aea 0x1aec2d3828f0c7e 0x10e45568ac515a6)) (q (w 0x9645318a83151e 0xdec46f89128d77 0x79c1038201009e 0x79e34d8a8f0c8e) (w 0x43410381eb01e9 0x18dc35181e69227 0x79e5418a8f0d82 0x15d4557c9910b21))) (q (q (w 0x2a7402181e6958b 0x105420c84eb1226 0x9645318a830d76 0x16520f3c6d90cb6) (w 0x1aee20082070486 0xdea489c259009e 0x2b4c35b4ad18d46 0x79c2cf8439155a)) (q (w 0x244c12c8a83151e 0x165c1e4843a83cf 0x1b9456ac3fb0936 0x1a5412c8ac503ce) (w 0x229c14f88cb1582 0x27e20f3ca83151e 0x105420c80f50612 0x197c35f89f98b4a)))))) (q (q (q (q (q (w 0x2a3c32786550d46 0xf941f4850c8d7f 0x24cc53186be95af 0x2b5c08880431292) (w 0xc2c1a146bf830e 0x1afc56dc25715b3 0x169a0f3c1e7030e 0x18d456845438a86)) (q (w 0x1adc2a1828f0d7f 0xc1256eca8f0872 0x83634d8647041a 0x84418280070d31) (w 0xb6c10686c1041e 0x1e5478add0b4a 0x167c2f086b70871 0xb6a003ca8f000e))) (q (q (w 0x83e14785e10422 0x1b1c362863f0dca 0x1c1a1826b0816 0x1434285849f0936) (w 0x54c071814d0086 0x2524085811102a2 0x298c0f3807502e6 0x1e5418a8f053e)) (q (w 0x1944351891306f5 0x2a0c54786e50c6e 0x208c1bd407594c6 0x298c32786590d46) (w 0x79c12c8ac483cf 0x2af203ac8a700ea 0x1d4569837704b2 0x10e42de85bb1582)))) (q (q (q (w 0x1d6003859b155a 0x2af20f3c3710b69 0x9ac1a189490616 0x1432182c5bd0b76) (w 0x1b74205869989d6 0x2b6c32786550d86 0xc1439f81871292 0x16ec5418075030e)) (q (w 0x1c2cd8aad0872 0xc160c38ad680eb 0x9ac1a1469b9196 0x2b6e353837a958b) (w 0x2ac4286840b0d8e 0xc3456281731292 0x15ac3e54add82e6 0x2b86021811095bf))) (q (q (w 0xdea56ec17315ba 0x10c1068ae38d56 0x53416d89490222 0x2b74085815101c6) (w 0x2ab403a807102e6 0x16642cd8439149a 0xa7c54780070b3a 0x10242cb40078d36)) (q (w 0x193c30186c30a9e 0x9ac4a48ac50616 0x15d4321407194c6 0x1d625786d30caa) (w 0x83603c86fb0afd 0xe9c23a82db047e 0x180c2a7859100ea 0x2ab40388179067e))))) (q (q (q (q (w 0x16742cc859b086e 0x298c1358a8f114e 0x9ac03a8aae895f 0x81c0d881ee8b33) (w 0x1a14568804f1452 0xc24185864f00f2 0x1afa34dc26b15a6 0x81c1478291009e)) (q (w 0x83411f824305b6 0x1a6c301854f0b22 0x16641d385e308ea 0x229c21b843915a6) (w 0x11d60bc826b151e 0x2b4432f89f91261 0x2b4c531864f0caa 0x19ac095469b84d6))) (q (q (w 0x15d411f86c105b6 0xc2c301854f0b22 0x10642cc843b0d36 0x11d42d2859f082e) (w 0x2a3c453807102f2 0x1c62578a6304d6 0x10c18589eb13f1 0x298c0858111158a)) (q (w 0xf0c1e0843a88eb 0x153c2ccc597095f 0x9ac45380710c06 0xc340b88ac480e3) (w 0xf941f585948d37 0x9ac34d807113d7 0x2264312888c80e3 0x235e46b881e93f3)))) (q (q (q (w 0x2abe313862b1125 0x27e4557807111ad 0x60c0884007800e 0x28b455788d700e3) (w 0x16c11380070092 0xc40874007816a 0xcec31840b58066 0x27e6248850a844f)) (q (w 0x27864f082890fe1 0xb6a568c04f0409 0xc341e54add8a82 0x10dc2838ac50616) (w 0x100448c80010832 0x2b121e5c26b0b2e 0xf2a572c30d02ea 0xf2e3b087051322))) (q (q (w 0x18fc328857512c9 0x3443ae4ae78c72 0x2bae0d78ae9817e 0x2bb6100801d040d) (w 0x7bc144830905b5 0x1a0409585e10a82 0x194432286650dca 0xfec5738aed0486)) (q (w 0x2bac48c85970b22 0x1d541e586030a9e 0x1c143ad82dd1506 0xb843a78ae50ec2) (w 0x1d521e5c75904d6 0xf2c3b54aef85ba 0x229c31386250ed2 0x2ab452143cb8ee2))))))))) (q (q (q (q (q (q (q (q (w 0x2bc655584371487 0x6c40f780f30af9 0x824103865d0d02 0x13a448a84190db6) (w 0x2aac52f86cf15e2 0x177c1a18aa50c1e 0x15cc18785b905c2 0x18c427f860d152e)) (q (w 0x1d84382875b04d6 0xcec2ef85b90c0e 0x5a52fc3cb061e 0x1daa579c1d51276) (w 0x7645744a5f94be 0x1d5c14982c70552 0x101c3284af58636 0x1d7a57bc597147a))) (q (q (w 0x7642958373121e 0x259451786af0716 0x1c143ad8017077e 0x18ac3b487630ec2) (w 0x153c30185e90bce 0x62c2874af995d2 0x193c517866d0936 0x2be457b826d0b16)) (q (w 0x183c3068a4b0ae6 0x1c143ad874f15ea 0x2a6c54b85df0ec2 0x18ac3b485b90ed6) (w 0x71c100466d8eb2 0xaf41548af983ca 0xc1c18d8757058e 0x2bf60bf850e95f7)))) (q (q (q (w 0x18342b98587145e 0x16c42d48afb0c1e 0x2bdc2a783c90c06 0x177c3b087050eb6) (w 0x14aa57dca9b152e 0x1d4c0ee8aff8ad6 0x127c1b98afb04c2 0x1dac541866d11be)) (q (w 0x1d6431587690b72 0x19442b989b28cdb 0x126c31c86470d82 0xdcc21c843b0832) (w 0x72c0e8856b0a56 0xb941508753038e 0x2a0c33687550506 0x2a5c3b087050eb6))) (q (q (w 0x1da42dc876b1536 0xf2e1e587590c56 0x1d8c2f385e913e9 0x1c52f83ca8cdb) (w 0x124038400780b6 0x27d60e38a288797 0x5cc52fc1510215 0xa4c16382a895f7)) (q (w 0xc8c19086509603 0x98413587b89607 0x2c1e2de87d2960b 0xd841ae832b059d) (w 0x2c2e45386009613 0x288e3ea856b1445 0x2a3c546818713d9 0x28cc2ef8aa108f6))))) (q (q (q (q (w 0x2a424f6c5b9152e 0x15cc4a486e5024a 0x165c2c884af0812 0x1b243288a8f0bbe) (w 0x2c12586ca630c92 0x105434f480b9016 0x183455584e90ae6 0x1a7e5478aa10c1e)) (q (w 0x2c34128835d1015 0xc1c18786050a9e 0x1b8432889ed0d3e 0x298c54b847b0c92) (w 0x16e42ef8aa11466 0x84c0e5897a9017 0xb6c28185730d2e 0x2a64344860f0c1a))) (q (q (w 0x1994331812b030e 0x6b42d28a8302f6 0x11ec3288a8f151a 0x177c5318a971542) (w 0x288a0d6c5b91466 0x153c51e825106ba 0x61c0d683070c0a 0x19445478a83151a)) (q (w 0x28cc2ef8aa108f6 0x6b62dc8a9714c6 0x2c34331c25106b9 0xc3c302854f1446) (w 0x202c0d6869f060e 0x28cc32886490dc2 0x2a8454b847b14c6 0x287a0d6c5b90bbe)))) (q (q (q (w 0x2c2a34bc5e70bd2 0x16ec48841ad835a 0x3400a80189017 0x15a4488c869002e) (w 0x288e2b7891093db 0x18042f385e913d9 0x5dc0884a3d8c0a 0x97c1044a8d8092)) (q (w 0x16c0d68a3c9533 0x3433641ad800e 0x19b62f485e70ec6 0x6b430286010ad2) (w 0x11bc02c4007800e 0x188c26c850b0962 0x19441fd85710da2 0x159c48c85970b22))) (q (q (w 0x180c2e4854f0ade 0xc1c184830b0ff6 0xb7c1708ac50f8a 0x21ec135818715ca) (w 0x189c312881310f2 0x216c42e87330bca 0x16642e8058835b 0x21e454b8a9b15ed)) (q (w 0x11bc16f88130c56 0x1f1443d805904c2 0x153c535856b0ad2 0x16e442d882d0e66) (w 0x2bca368c1ad1102 0x1c2c042807d04fa 0x50405f80d10266 0x21602c885d00ca)))))) (q (q (q (q (q (w 0x2143c381791589 0x8d2042c33b061e 0x14ac15483db06a2 0x16c4042881303ba) (w 0x180c2f385e900b2 0xdcc4c1884c810b 0x71c514884c947b 0x18ac43c8a3d0a56)) (q (w 0x1f1413082df1026 0x1b4443d8881010a 0x15ac3e24085835a 0x28f429541ad85ca) (w 0x18ac43c82a1038e 0xa0c0d682dd1026 0x216042887b0fc2 0x179c2f4856900b1))) (q (q (w 0x183a0d6c6050c02 0x2140d646d189b2 0x1e02d80070eca 0x5c00680150f79) (w 0x2884573408590e2 0x16442cb84af00ea 0x6b64b8840880eb 0x2aa106c2430419)) (q (w 0x29a409941298252 0x24ec4b98141048e 0x8fc16d497180ca 0x14ac2a78074847f) (w 0x104c21c837315a6 0x1d623785ed0b6a 0x8c24b8c56d12e1 0x15942da852b0826)))) (q (q (q (w 0x1d44b880850bd6 0xa5415482d10b92 0xf2c03ac7bd035e 0x1e440ee80d1017e) (w 0x18cc31784ff05c2 0x1d1c19d826b0d36 0x1dbc43f886f1082 0xcac15f4971800e)) (q (w 0x172451ec293058e 0xb1c19582bc94d3 0x38c0854ae58526 0x20142e38a3c95cf) (w 0x38407580e91112 0x2c3e18c82b2947b 0x2c460b98a3d0215 0xd5c589c2c71009))) (q (q (w 0x224258ac3070636 0x28ca588c6291622 0x2c4444f8b178b72 0x2c6632c88229623) (w 0x16f45568439157a 0x28b434a859b0b76 0x2c7648988569637 0x181c43787471636)) (q (w 0x207431488911637 0x20141a88a46963f 0x1b7434f831b162a 0x11ec27f86550ca2) (w 0x18b42dc85df152e 0x2c440ee8b1f113e 0x207414f886f0e8e 0x1c3b7887f12e2))))) (q (q (q (q (w 0x156c2cc497180b6 0x291e53282068b33 0xdea532c5750b21 0x10e45488ad31292) (w 0x154c3608417024a 0x193c3248b0d0d46 0x177c54b847b09fe 0x2c7c44f862d0b72)) (q (w 0x210443782610b32 0x7ac15a4b0d8e8e 0xa242de86450c76 0x2c4414f8b0c962b) (w 0x25c43e782df103a 0x16c003876f10fe 0x2c7458c8aa692e3 0x21bc42087470b76))) (q (q (w 0xa0c15081cb03a2 0x17843604b0d945a 0x2c4658e864913de 0x2a0c5168ad5161a) (w 0x74443788410e8e 0x2c6614182a10396 0x227c2dc847b0ce1 0x2c7640e88910c52)) (q (w 0x24a431f80e70cb1 0x7fc5538645021a 0x21043a38b1904b2 0x72c58e8a2d10de) (w 0xb7417382a103a2 0x14ec2c84b198506 0x25942f082db0a82 0x7fc31f814d15aa)))) (q (q (q (w 0x2bec0888ae70216 0x2c745418b1902e6 0xa8417381d10396 0x25c43f5828305ba) (w 0x21fc43788410e8e 0x14ee02d80070ede 0x183a4b8c18715b1 0x5c41a14ad98d9e)) (q (w 0x14ec44b4afb861a 0x6c4103453b800e 0x25c455e4b198412 0x9ac34d81871292) (w 0x10e455685bb0796 0x2af643785bd0b36 0x14d4027820d040d 0xfd42ca859710ae))) (q (q (w 0x2af444884f10a3a 0x21bc3a385bb1112 0x227c1e5826b0d36 0x1b0429189ee841b) (w 0x192416c80430b4e 0x2b14088847505aa 0x2b540c389711506 0x11d61e5826b0d36)) (q (w 0x17842f18aad0d81 0x2fc03a45e18b3e 0xb7c3e781dd01a2 0x1d1c44f820d08ea) (w 0x1fac19d886f1082 0xb843c8869b05ba 0x1dbc1e5889704d6 0xc3c23a8ad880eb))))))) (q (q (q (q (q (q (w 0x1d42dc85df152e 0x21bc42087470796 0x1dbc44b82e10d36 0x83616f87ce80eb) (w 0x13bc045805d1405 0x13c428e43cb89e6 0x1a6e523810e88eb 0x1c43f853b00e9)) (q (w 0xb1c1ad407580b6 0x201458687eb1407 0x13c44db4a478b7a 0x16ec4448a471122) (w 0x26de2de88050656 0xb1c523c2e50fd5 0x50c491835b0f9e 0xcac1ae8251136e))) (q (q (w 0x1d2443885bd100a 0x227c14f8b1a936f 0x7440e58b10957b 0x2af43f582830542) (w 0x1d1c56a8a83145a 0x26b255ec86f1082 0xe5c42b49ad93e2 0x242c32c804315a6)) (q (w 0x251c15982b103d6 0xc1c19588050512 0x26b4046827906ba 0x21c443788410e8e) (w 0x105c3724ad98e92 0x165c1bd85530872 0x252408884090086 0x13c42344b0d8b32)))) (q (q (q (w 0x165c1fa851d0a42 0x2a4409286e50aa6 0x1a9c36185e1161a 0x1914328864f0c92) (w 0x2c4c1ad45998b32 0x2c461838317161b 0x187a501c32b1405 0x3b4125888909e2)) (q (w 0x23e4086808b06ba 0x21c4046804913e2 0x2c4450c49f18e92 0x201414489f10b32) (w 0x21fc56c87cf1406 0x1dbc43788410e8e 0x166644b8891103a 0x1fac1728ad90f9d))) (q (q (w 0x26dc55e88910b32 0x1dbc40e8897113e 0xfd4506459990fe 0x242c278851d10ae) (w 0x251c15981fd1112 0x201418382890562 0x1a54163835d1122 0x21bc420829f1142)) (q (w 0x94440e889f136e 0x944584826d04b2 0x20743b7887f0b32 0xaca2ccc89f112e) (w 0x42c40281490512 0x2c2234aca3d1406 0x1fac17287cf1246 0x21c42cc81430d2a))))) (q (q (q (q (w 0x225c44f89b70e92 0x50e43f876f103a 0x21bc23d88411575 0x2c322ccc5b9152e) (w 0x166434f83070636 0x1b7432885df103a 0x16e454b847b0caa 0x74a2ccc86f0e8e)) (q (w 0x27bc33846958cee 0x11ec17381d10396 0x16643f582830542 0x16e454b85df10de) (w 0x1666027885688f7 0x11ec53e8aa5021e 0x225c0a185b90bbe 0xaca0a1c76f10fe))) (q (q (w 0x80223dc2b11216 0x24fa338c1c903d2 0x19c431f869f8086 0x4ac0bd8ac89143) (w 0x10c33286dd0222 0x2b0c4c286510caa 0x183c555857d01ca 0xac40f581e90bbe)) (q (w 0x50a49fc2890636 0x14ec02d800700ea 0x1d6075810a800f 0x1a620a1c25b12e1) (w 0x192c32a83930dba 0x20ec0f3453b803e 0x14405f80d10c9a 0x2ac4573850d0802)))) (q (q (q (w 0x180c2a789190a76 0x1e6400f87730526 0x16ec2de8439149a 0x1e8c38785b70b36) (w 0xb743cb879d0e1a 0x61c0888a83114e 0x239407a40518286 0x1974000801f0a77)) (q (w 0x2462326c6450c96 0x7b415846999322 0xc14483091077 0x1914340864b0c9a) (w 0xa3c29185a692e3 0x1b9420a80e7105e 0x25ac286849b09d6 0x17844b880450802))) (q (q (w 0x194432a86490dba 0x2a0c3ce870d0f46 0x50c0c381111266 0x178621485b48287) (w 0x180c2b7856714f6 0x1e643ca85c70526 0x1d407482650f52 0x14434c814315f6)) (q (w 0x18943d581871266 0xb743cb87b3114e 0x1b3c48a807080a3 0xb84318860f09fe) (w 0x177c54b830f162e 0x1e8c02886070b72 0xcec3d687b10e1a 0x1c616f879480a3)))))) (q (q (q (q (q (w 0x20ea028c0510ea1 0x193400182890636 0x1a04088810b0c96 0x1d62dc8a970c8a) (w 0x3440a1c1d90de5 0xb1c14982a9017e 0x183418d87988c9b 0x28bc3b985730c9a)) (q (w 0x25ac286849b093e 0x1e8c20085df0f3a 0x1a062dc8a970e1a 0x3b408486590731) (w 0x1dcc32687990afa 0x2a5c386868102f6 0x193620085b91536 0x19340c2804b0221))) (q (q (w 0x141403a464d8f42 0x15cc2ca860b0802 0x1a441388ad50dca 0x2a5c2ef86510c9e) (w 0x1d654185b91536 0x15cc1d486f10ac1 0x24424d8af70b2a 0x101c0c281110a1e)) (q (w 0x19343cb82e500ea 0x1e7438687a31506 0x16e454d8a970f36 0x18ac3d987ab00eb) (w 0x1eb4028879b0c4e 0x1463d387510f62 0x17a453d856f00e1 0x1c630286010bce)))) (q (q (q (w 0x1e62138cb0b0f4d 0xc1c18d835b058e 0x2a6c1338af68c9b 0x14743d584dd145e) (w 0x183c30684d90ae6 0x24f42b787950c9a 0x17a42a78a7b077e 0x1e8c30086050bce)) (q (w 0x2a5c2ef879d0e1a 0x188404686ce8c9b 0xd8418382cf0c1e 0x15bc2b3815f06ba) (w 0xb9c30287950ee6 0x1e5c58b807505ca 0x16e42ef8a970c9a 0x1c3c038879b04e2))) (q (q (w 0x1ec43d2870d0f46 0x1eb43d3875100a2 0x1c619588fe80a3 0x14602d800700a1) (w 0x16e5318a8f11a5 0x1b9407185750c9d 0x1b1c36286c30c7e 0x1d62cb85910812)) (q (w 0x2a4433785750dc9 0x106405540e3831e 0x57e363863f0522 0x14aa138c9491019) (w 0x153c2f9864d92aa 0x1024021815e8d03 0x51c0a28931021a 0x165c2c8809701c6))))) (q (q (q (q (w 0x2a440a38ace82bf 0x57c12c826d0d23 0x17d41388497094e 0x34439081af0d02) (w 0x1dec27f81dd017e 0x202438e87b90c66 0xbb42ec85f1101e 0xfac2c7427185de)) (q (w 0x1b0c204469987ca 0x1240d689de905f 0x2d44a48111162e 0xdea499c5b9152e) (w 0x2524088843b0086 0x25c6569837a927b 0x2b724dbc2891591 0x102421c858f0b4a))) (q (q (w 0x18d435186c306f6 0x2a9c5738151029a 0x252405a807504b2 0x44402480430216) (w 0x5440a682da80eb 0x7fc0fe81b893df 0x193c36184090b2e 0x8442a2857513de)) (q (w 0x2d403a828f0a46 0x444024810b1292 0x165c12c857e80eb 0x1bec36284090b1e) (w 0x24cc03a83a90dca 0x1d608880491292 0x1fd20dcc629100d 0x1a6403a46fb8b7a)))) (q (q (q (w 0x1d624b84a7151e 0x24ce2ec85f5093a 0x2a3c54189b51279 0xda41b28434936b) (w 0x155c56b89b493e3 0x21ca506c5f30aa2 0x28664318aa10c52 0x166c20b86a30c6e)) (q (w 0x28f64f88437127a 0x27ba55dc2970efd 0x96413686510426 0x1a2c33b81d31452) (w 0x1a2e31f86350c72 0x15442f98a0d1479 0x24ce2ec89330aae 0x96448986a312e1))) (q (q (w 0x1422506c8d30c6e 0x283255ec3e507d2 0x27c4531843b1506 0x155c2a88a0d957a) (w 0x12740b981850bea 0x2fc3ba4ac38bb2 0x7740ec8ad58dde 0xb1c14982a903c2)) (q (w 0xadc0dc87fe95b3 0x5240a3810d03fa 0x298c12c8a91162e 0x5240a282da8373) (w 0x38c2a0828f028b 0x1a64531859102be 0x259c31487fe81c7 0x6e4071428f8b7a)))))))) (q (q (q (q (q (q (q (w 0x165a56ec699051e 0x2c261368afb812e 0x1b14586c04f0811 0x165c0af86e51632) (w 0x125c58481b915ba 0xa3c2ec85f50d32 0x24c256eca8f14c6 0x6e40c78971028e)) (q (w 0x2b4c34541b9851e 0x9b40868b1912e2 0x1a8c0dc868b8092 0x298c36086370cea) (w 0x10dc2d284170832 0x2b742a885f30876 0xa3c50c82ef05da 0x17d20dcca8f0bb2))) (q (q (w 0x25c6253828f8aae 0x24cc5618ad90371 0x17644b8829f04e2 0x28320dcc2ef05da) (w 0x2af451689b502e6 0xc6431f8b1484e3 0x24ce2de828908f6 0x1d62ec80750be9)) (q (w 0x2b4c21c85a50cad 0x2c64104820703a6 0x1f624dac04904da 0x28363c580bf01a2) (w 0x11ec18c831711a5 0x240a50cc0490086 0x29a43fd49038656 0x1ccc085896f01c2)))) (q (q (q (w 0x444021885b105a 0x234c12c859694d3 0x2422561c1730a0e 0x39c16d8877060e) (w 0xa4c10982910152 0x1fec3448639058e 0x10c024896f0ca2 0x1ccc085811101c2)) (q (w 0x2a42344c85b105a 0x1ccc58b86891612 0x16e454b881310b6 0x1af635e84ac8d13) (w 0x169c18b86490ca5 0x3a4021852308f6 0x44453480e501da 0x216c41687330216))) (q (q (w 0x24261d382890b7a 0x25be08681fd0569 0x25bc07280ed0ca5 0x15d429e86490b4e) (w 0x5cc283858f0b2e 0x13fc516862d1212 0xa242de885b0e66 0x15cc3064653874e)) (q (w 0x18a4440831b15bb 0x194e2de865310f2 0x124c50c8ac30221 0x17d41448a2d0942) (w 0x1a22561c5bd0bb2 0x220418d82b103d2 0x194c56188790c52 0x1ccc2ec85f10bea))))) (q (q (q (q (w 0x16f4144885b105a 0xbb41778ad90ff6 0x6d42d346539026 0x28640f484770402) (w 0x143c0888a690b1a 0x216c41687330a16 0x81a344c2890b7a 0x234c534c25903d6)) (q (w 0x4a250cc2891432 0x10c0848933083e 0x24a442641298512 0x107e39981eb0cb2) (w 0x152c26c85490c45 0x24ec117850900b2 0xac4128858d060e 0x21dc2e3841f15da))) (q (q (w 0x4a408680ed0c76 0x16f442d882d0e66 0x5cc516854f0512 0x11dc2d3454b88de) (w 0x8142c681b50a12 0x7a415a81091632 0x1a240b98a190a96 0x1ccc27f8a2d0c5a)) (q (w 0x16f40ee885b105a 0x13c1cb44778512 0x14ac42683730a97 0x7944e083870c77) (w 0x183415888770ae2 0x22042be831b01da 0x17cc23b88790c52 0x194c2a785570aa2)))) (q (q (q (w 0x7743fd85bd0512 0x204c2ec85f115b2 0xbbc3c382ed0f8a 0x5cc074810e88ef) (w 0xb8c0dc84768ca7 0x1429d41b980a2 0x19740218aa706f6 0x252408581110d4a)) (q (w 0x11de54886510c8a 0xc7429dc5790c19 0x15e449f84768af3 0x2392352cb170b72) (w 0x183c02184e90d6e 0x63c18e89490222 0x19d458b85b900b6 0xc7637286d90d82))) (q (q (w 0x10d235bc1dd0d01 0xb8c40c493b882e 0x15043328a14927f 0x3943068657142b) (w 0x2b6440082890636 0x43404a8b19040e 0x1a942bc80490222 0x18a444c85b9162e)) (q (w 0xe8c19d8a63111a 0x26dc4004579874a 0x16e458b86d915b2 0x18a443388990dca) (w 0x129c2bc8a8f111a 0xbb4177849d092e 0x14aa2bcc5d90bea 0xdcc3e589b783ba)))))) (q (q (q (q (q (w 0x17cc176854f0876 0x1bc42af45798af2 0x1a4c13a455f8752 0xb6a588c0790de3) (w 0xc6c3064b138636 0x21ec2bc893e962b 0x1f520dcc0510372 0x11da2bcc2e305d2)) (q (w 0x183413681550636 0x2a5c2b985910c16 0x1f9431487ed0b72 0x25c42a885f5093a) (w 0xbbc2bc833b0bb2 0xba43ee87d70e2a 0xc74584807488ef 0x17d424b849d12e2))) (q (q (w 0x18a43f68b1b8bb2 0x17642fa849d0fca 0x1f743eb85790676 0x2c7623b82e905de) (w 0x1245698b190c8d 0x106402d80950d82 0x10ec58b8a3d082e 0x1fb42dc8a97086e)) (q (w 0x17cc13887e50c52 0x1f5c3ee8477163a 0x17644b882e90e2a 0x26d418e44778af2) (w 0x1b0433d86e5162e 0x2c6233dc5b9152e 0x1e431c869304ea 0xba43f342758ca2)))) (q (q (q (w 0xba43f0447788ee 0x1440dc8477136b 0x11de17187588373 0x16e42b98af50c19) (w 0x12743b486290ee2 0x1d3c2ec85510bea 0x49c16d4a3d85de 0xdea093c291063e)) (q (w 0x49c4ef8651080a 0x1420c82130872 0x1a8c360868f0dca 0x16e40008a970c6e) (w 0x17644b885f5092e 0x8400f8204800b 0x7bc16d85a50872 0x29f4307857d029e))) (q (q (w 0x1d7a093ca97063e 0x1d6c4ef8651080a 0x191c09387610e0a 0x1a1c3728705000a) (w 0x1a3c2dc8a970426 0x25c42fa84970d82 0x163b0875b0bb2 0x12093c2891625)) (q (w 0x1da4314877115d6 0xbb42ec85f5093a 0x1651e82ef0e9e 0x12326c1dd0c99) (w 0x1dac17687530d6e 0xba43aa400588ee 0x6e43b280050d0f 0x12744e4400580a2))))) (q (q (q (q (w 0x2c0c54a88d28373 0xab410349df8dca 0x57c12c8690947b 0x2fc0688721035e) (w 0x202440780751612 0x1274177877b0e3a 0xb8c2fa84a7092e 0x14417188190bb2)) (q (w 0x156435b87b882bf 0x219c02d469185c6 0x1c243be88d2952b 0x1e434281ee95eb) (w 0x1a4449f4b17806a 0x1fd20afc05102be 0x43437d81fd056e 0xc1c16381471262))) (q (q (w 0x9641ae83611522 0x1d458480e304a2 0x1274177833b14c6 0x17642fa84a7092e) (w 0x2992071c3a50d32 0xc6423d469184b2 0x1a5631a86948df7 0x9b458c8a658412)) (q (w 0x15fc2c74b1d8092 0x1cc0a389310812 0x19bc36286f5031e 0x1d458d86e51612) (w 0x125c24e82ef151e 0x1a642ec85f5094e 0x38e19d80e300eb 0x200437aca031131)))) (q (q (q (w 0x84429285449407 0x1bf40218aa70a46 0x2a4432481111292 0x298c1d283a30676) (w 0x14962de88008a47 0xe941d182890df5 0x24c40a389488df7 0xa240748b0e9637)) (q (w 0x11ea590ca03163f 0xe8c1448317862e 0xa2449c4b23874a 0x2c842918a03164b) (w 0xcec35286f50a4a 0xe8e53183a50746 0x148e2dc86f50a49 0x39405483250a85))) (q (q (w 0x1a7431a82910832 0xc961d281d30cee 0xc94569839b10a5 0x82458c833b053e) (w 0x1aa41bd43258a46 0x74c55486790872 0x197c34181ee8a4b 0x456988e501ea)) (q (w 0x7ba1d2c3a50a4a 0x2b4c0e986770cfa 0x82458c83a50736 0x285430643a5840e) (w 0x2b2415680e50db2 0x148c19283a50512 0x44404b8095040e 0x1b40358049021a))))))) (w 0xe8e14f8a630746 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,77681601432483448811888681),(3,8117522243524337041449),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,89070240825456),(17,3136275280045185146885),(40,990908476992716924),(42,9664798852),(44,1053962173800874068),(45,2150158272886700134573121592303632),(51,918842636349079693),(56,77380661420837475383255223),(58,2535600816102105243281421488168985),(60,14942214005766452543494),(66,1135035763589218428),(77,4169401032363879833612),(90,2147688455),(113,348481215023951614538849554767016760778777),(121,10256777031044749778962),(122,10256777044239291965458),(130,819742003801809042),(146,67076316897309),(147,572024226576678938),(148,1349318960253973655786179460482540123925323782),(161,815242252062326824),(162,549466645148737567),(175,36558070230344845541550875762976170009),(213,1008911880453062808),(214,1947311891813782304172406491709446),(220,572025879401341013),(222,8707917141872414662796),(243,75566940325728392431321220),(246,1324083581899038754),(247,1324087980348203042),(251,100067236438178),(262,138550008840257),(263,58828033122330),(275,141304291655745),(277,860257356004376686),(280,13221142610),(287,4501505487631985008666),(312,279806488991798458000047677465),(314,10231381280224242745922140287371230975885530152964),(327,563017031214661709),(353,7010591510958393573526),(386,53331616079897),(395,19607695129201303716200218557679796228),(398,778599037051933980059782843494523997718553551777210507280),(402,57901373376872439881671963378794951201751662919956711789510231141659992719366),(410,139650863194294),(411,1825580282690812405835944039596036),(433,89070240825411),(437,222108463161378),(438,887298196832829572),(439,109412279795844),(440,950348591616016516),(445,1459208065542299652),(446,1459212463857246212),(450,116561924366468),(452,21878079559),(453,21878194247),(454,14362927238),(455,292183169190877664491053064261),(465,105321984623283132679350403358135341456388562814229972259250077721),(468,14942340130748496445506),(470,923326993851793540),(475,986377388634980484),(476,1058434982672908420),(478,128657491853447),(485,347125403320260780989533806244705623842950),(487,53327991808008),(495,995381289220677764),(516,12396644407632368042000),(517,12396716465226405969936),(519,15034097868),(520,14027423888),(527,288578224462002961584087088331379859128328),(528,14647120165776485146642),(535,981902380739747986),(554,999917878962077846),(557,1153045214162182304),(570,77380661308244735920046240),(571,105563317837848),(573,19607695129203419520865495694713159684),(576,9445881518899032973502),(596,1157564205408059488),(599,5704917069),(626,21103644603738431038246131263311314950),(627,999917878962176150),(628,12913153249393756520478),(629,12913288357382577635358),(637,1008928926708973726),(638,1144037465621479582),(648,141304291393633),(657,77378373713788220673548400),(669,4686022498755132506159),(673,36876591411777829549260826),(677,328801260268757017),(687,277331515939624790701357154348),(700,12886376573),(701,1648379043718709294),(702,8523276310),(703,1648386740300103726),(706,139654017663150),(716,1134975278569955337),(752,1126035161471443122),(776,69826371108926),(777,5704810547),(783,1153061708313116862),(784,7600927858112060326022),(795,14352044320389790793794),(796,14499438098204019703812),(797,71334445515386897232633881),(798,1067472971340554304),(799,14647012050793696116740),(800,14794586003383372529668),(801,14794766178158820032578),(802,14610172612439680614406),(803,15089733908562725355524),(804,15089787958356128956422),(805,193140408490553001469529890820),(806,1062949029472338005),(807,14351918195407746891782),(808,14462598659850004201478),(809,436879402505281544),(810,14794640053176776130566),(811,533583855220026639660012183833917325033497),(812,3173159761542367019014),(814,3252503),(816,3350807),(817,1153027620230922289),(818,3219739),(819,10883876259756947587076),(821,3350811),(822,1139548708125474840),(824,247724370804678691),(826,3350817),(829,52250896888054437340184305043886506965458487400670622213050957849),(832,90168342978645),(835,98966248071192),(836,104911562676992109971455012533161115621268181885104021704810954777),(837,16270995640512541141221801573897509047472501497094297046097926),(839,3350827),(840,508966138701799465),(842,163423802844805316831514509316),(843,1139548708125704244),(844,7584186447),(845,4989943235028162873250335076589576),(847,216197523877076997),(848,89070240825351),(851,3252549),(855,3252551),(856,3285319),(857,3318087),(859,815246648699363413),(860,33854018603825024037568558),(861,34155733401252738070028296),(862,2150173130585465956269840052797468),(863,188188649182078803550041849860),(864,15053020595190753755202),(869,218260172464162),(870,3187039),(871,20604981281222446606158029047367598086),(872,1004372544080232510),(875,3187055),(879,26919828473276753842963664975991717892),(881,3219821),(882,14499618272979467206722),(883,3285357),(884,113810326306948),(886,89070240825416),(887,774708206148550700),(888,122105640140007374858846224),(889,89070240825384),(890,77378373722806967417684080),(892,1144003375592931454),(893,292186190066350948943497658372),(895,729668911339962396),(896,963859390498111574),(897,810737003167514676),(901,954852191243370580),(912,864780198695960640),(914,14161641669),(920,1139532766214004890),(929,1153060607593128056),(942,729666712316706840),(959,819744202422255670),(975,89070240825464),(990,1134996176338190460),(1004,1008895386771816544),(1017,423386199433338905),(1029,544987237797502998),(1041,4169401049959085973529),(1044,531458844581601302),(1045,76773541806041341268795511),(1047,14315105791298161410064),(1049,571991241227911206),(1051,11544002625),(1053,727944408699126223811706683426),(1055,247722721268752392),(1057,106179065725941981353646033718396168765444),(1059,508966136889843753),(1104,8052280037359399938320097612021766),(1105,508960089374457885),(1106,4353854987593344016406),(1107,139105066270805),(1108,9445746381771072995485),(1109,8301962670360853979270),(1110,11252865191024542220294),(1111,2150158270771006118228631549427716),(1112,105565935550609),(1113,140754468954238),(1114,9076798003793328914582),(1115,1582191371073917402547305542893572),(1116,8301962680807086891142),(1117,8707655931444088512657),(1118,8301962670360853946502),(1119,1139548160517644445),(1120,16980598910),(1121,572010485164728352),(1122,100065961246871),(1123,137453383598258),(1124,436900846606229533),(1125,1157564200911495232),(1126,9076770979996407218326),(1127,140204713017537),(1128,1153060609606721693),(1129,2150158270771006118235229424582662),(1130,572024230804963383),(1131,9482765970154007035968),(1132,954858789118541908),(1133,140754468946093),(1134,27204003916433218269806615),(1135,53332018757661),(1136,9408839395470833500310),(1137,74356059173770395689205907),(1138,5839167556),(1139,101167217803427),(1140,7121271975400382447766),(1141,9445881521099196866743),(1142,3691421732),(1143,1153061709319864540),(1144,1153060609605869661),(1145,101167217877155),(1146,1134990673343586328),(1147,563003285440167968),(1148,9408767325230800699526),(1149,436899746758762521),(1150,572024229395619902),(1151,9445881521098324631742),(1152,9408979025751650787518),(1153,9408708773487305965718),(1154,50583239729157),(1155,9335065932719427125272),(1156,23295046486680373026046942799778136088475475320848),(1157,1582191373794258791633498526580740),(1158,69825297104947),(1159,40136872591377),(1160,128657491853424),(1161,4169401049957542469657),(1162,35738288791561),(1163,508966138030718993),(1164,508966138030858257),(1165,1744450650320982405170890815881220),(1166,1076457628526428294),(1167,990912329042010308),(1168,62266432002194838129868934),(1169,7600927850414807957638),(1170,1053962173398220920),(1171,74356870835014338048475289),(1172,508960089106333704),(1173,135255903486023),(1174,135251071197255),(1175,74355062734282909073047600),(1176,40134926082070),(1177,164709626901468338884109904173419689197572),(1178,6174728277),(1179,15704875175),(1180,531454995955310633),(1181,50583642480708),(1182,97926385972542278228770841),(1183,12885926000),(1184,129756667945124),(1185,164709626901468338884109904176167998504964),(1186,1153060607593390253),(1187,391847256133091353),(1188,40134926139417),(1189,129756130738317),(1190,15839035461),(1191,15838257189),(1192,139648446742581),(1193,140754468700365),(1194,13221199957),(1195,129755525849138),(1196,436889298781052953),(1197,11073396786),(1198,74356870862036485904154777),(1199,91812442480676),(1200,436901396898586646),(1201,74356907868128918665355417),(1202,14610298737421724516418),(1203,139650191532151),(1204,74356870835014338048475283),(1205,508960090381426720),(1206,328798509677649945),(1207,35665341045686590859583510),(1208,563017031214604365),(1209,8707786535833684967581),(1210,122610177499282),(1211,9261256434031359631513),(1212,108306794856456),(1213,50583239565348),(1214,90168342880341),(1215,738659066553532501),(1216,508960089106317320),(1217,4169401049958951755801),(1218,1582191373794443236556237485244420),(1219,8255144021),(1220,90168342839381),(1221,68725986992210),(1222,436889300727111688),(1223,14757827656764711682078),(1224,139104999932013),(1225,9076653868811560337447),(1226,1144019866925113397),(1227,5152341173534668555024111376777366),(1228,140204511477938),(1229,30238247641096),(1230,47832447000584),(1231,572025880072405054),(1232,9076770979996205047831),(1233,508966138030923824),(1234,531472590490353686),(1235,7986708565),(1236,9076793500193768792262),(1237,50583374045252),(1238,2854842510815179141002500113578596375842398256),(1239,1153027619291398207),(1240,117659958976631),(1241,508967237542289425),(1242,116560313163860),(1243,129755526897837),(1244,9445881521099734081726),(1245,10662569380665836568582),(1246,1582186419313723367543556622385158),(1247,135253219131503),(1248,130856313733286),(1249,7969885235041178214486),(1250,138004682817702),(1251,130856313733159),(1252,69827377856604),(1253,855784546460819582),(1254,9445881518899099844787),(1255,7932955736791659724959),(1256,774687862700204076),(1257,8670771450496058425507),(1258,563003285439946788),(1259,531458844581601318),(1260,563017030879158357),(1261,9408965512754617630815),(1262,8707921645471974850723),(1263,11602029752403206963535069500923827241269111947270),(1264,100063746375747),(1265,137453047832754),(1266,572025879736844365),(1267,4501537032622934736915),(1268,1744450644276205706123557501714436),(1269,7583948848),(1270,1139541013557887088),(1271,549466645148721175),(1272,6174711875),(1273,8634058124478226071580),(1274,743134073912107033),(1275,10469965889),(1276,436900847009046560),(1277,314460346467187013344116736004),(1278,140754468700333),(1279,130299711848496),(1280,8634058124478226202668),(1281,77378373713788221009035318),(1282,9335119983066211795064),(1283,2150098839976533167854894152990724),(1284,4990052185540049432698621602742404),(1285,153825244086824920865670534109678828388358),(1286,1008905833205727260),(1287,9297974263098257735804),(1288,21103888034740915520487091319685120006),(1289,99516675235960),(1291,114906549289008),(1292,10779834711713804973606297141513014306124240912390),(1293,4685752248139048673321),(1294,1053962173263904832),(1295,1053962173263806516),(1296,6174711827),(1297,9335119983066211524720),(1298,3136194217999664881683),(1299,1582191373794443268086383283216388),(1300,328789163828871193),(1301,540485284350107673),(1302,53329065615377),(1303,21103644608692609047026881621257224198),(1304,27223612566436468823339090857851767654379073798162),(1305,69826907463705),(1306,831929559901816484800003047440),(1307,1148557009979408577),(1308,9408979009256828158037),(1309,23576710133412747406344198),(1310,2324537477657939599368),(1311,9445746397716004733009),(1312,131399223705648),(1313,20605184107796781495969785073182982172),(1314,123314344747336099095494722),(1315,138550545711149),(1316,116559172567192),(1317,69825498636350),(1318,53332018872349),(1319,436884902143983641),(1320,4169401045560502591513),(1321,1053962173263822902),(1322,1008892082800304153),(1323,10133643272),(1324,609122116668432877093686288392),(1325,69825498636353),(1326,1139541012483833908),(1327,34636764012569),(1328,2693463351933144473625),(1329,204807),(1330,10967185769380489306516867143272808452),(1331,633887566915096829551097151622),(1332,508936997617082376),(1333,16980467932),(1334,12886352031),(1335,117656267980919),(1336,101167217918125),(1337,869295345544609965),(1338,106115154485421),(1339,11543707701),(1340,137455463710867),(1341,128657491853352),(1342,69826907463703),(1343,38387564232374424141430817),(1344,77682560577619534917451926),(1345,6510305365),(1346,38387564173825979718180896),(1347,572024230804963393),(1348,135253218680871),(1349,141300130111585),(1350,22541934731281),(1351,696387),(1352,1947304459941199242945950717706246),(1353,119311239938145),(1354,2271892346101282818220920274100240),(1355,69826908135471),(1356,202684525636100104),(1357,69826908004383),(1358,508960090515742797),(1359,1926992330709070757955680631570436),(1360,69827176611919),(1361,88858040206233278605443080),(1362,572024230804463647),(1363,14124629661447130610268012530293063684),(1364,1724210334306181784301373176725508),(1365,6376087637),(1366,5704925261),(1367,1157564205408174176),(1368,52231164649497),(1369,292768063391211537),(1370,139104999932077),(1371,9372085537603895410732),(1372,9335178522163040223276),(1373,6715430092779994251318),(1374,6510313551),(1375,1157564205408174192),(1376,1157564200911765568),(1377,1393961290351289883734037408138196949055774726),(1378,508942496181854240),(1379,12913153249393488076830),(1381,1008905833407053868),(1382,445882754140520483),(1383,864726315578892310),(1384,328785315336847385),(1385,310774765319299077),(1386,6678496062888065990684),(1387,6510207008),(1388,869295345543512092),(1389,1787970838340345860),(1390,4686022498755535527998),(1391,139104126631980),(1392,22542136057861),(1393,1837510434241421316),(1394,9408947469215358951590),(1395,17594266624019),(1396,815240603533246488),(1397,815237854417674264),(1398,26391030841349),(1399,98966247579672),(1400,2515281263158860568163896319819804),(1401,4787228088294237820824163638861981),(1402,3164318368661698062457567396986896),(1403,172882219932017626141809767078320173989894),(1404,91820294275113),(1405,508966134742261777),(1406,436899746758762513),(1407,139101375668388),(1408,106115154485412),(1409,118479416146543790589607942),(1410,864785694038827049),(1411,819754096349077556),(1412,508966134272499729),(1413,1153060607592742997),(1414,831924723608161131886698168329),(1415,531454995955179542),(1416,2271823013599736708748040867020806),(1417,4686022464116690862106),(1418,572024230805094455),(1419,23576045938032255156076560),(1420,26391030816776),(1421,40134926131225),(1422,18776684208254841497455178687088476164),(1423,64874877280281),(1424,5192774758099788648500596354310169),(1425,292186190066377976038820020228),(1426,64874877411369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a1d2c251135d 0xc7203bc28900ee 0x24e454a43179542 0x148c5908a030512) (w 0x148c547833b062e 0x3d415682da862f 0x4ac21c88e50b4a 0x84c0e9800115a6)) (q (w 0x25458c8209040e 0x196c34686790cd2 0xea4321810d0222 0x1b403580490dca) (w 0xa7c547831700de 0x125c25380e30746 0x17d417682ef093a 0xa41c2406f8bb2))) (q (q (w 0xdec001821281c7 0x63c0398b1b028a 0x19bc34686a3127a 0x10ec37283a90c6e) (w 0x1ce4db87c08007 0x18dc00186a30d15 0x105c20c837300e6 0x10dc21d82ef0b4a)) (q (w 0x298c54785f304e2 0x153c19d829f0bb2 0xe2ab85590aa2 0x802034c0691639) (w 0x279a0a2c243047a 0x17cc03741d38522 0xc5e35b87b68523 0x9d4324804f15c5)))) (q (q (q (w 0xd6a13ac6fb1646 0xc7616386f50456 0x81407482391621 0x10c5698021021a) (w 0x183213aca6304ea 0x2541038325055a 0x1240868111012e 0xc5c13a806d00d6)) (q (w 0x1cc2af8535063a 0x105c20c83730792 0x10dc21d82ed0b36 0x17645318a8f0522) (w 0xc037854f0676 0x144002815f00de 0x1be05f870a8007 0xb8c409407381a2))) (q (q (w 0x9d6001805102bf 0x2a42148c2c714cd 0xc5e12c896f01d2 0x141c2b989091101) (w 0xc7651685970b22 0x1084334812b0a85 0x3b418386450caa 0x25bc1ae80e901ca)) (q (w 0x2b0c348831d04a2 0x20b43998493145a 0x16f417785f510b6 0x1f1414887fb0512) (w 0x217439a85d905da 0x3a4021810c863b 0x442192c6550df6 0x1b4a1d1c0491612))))) (q (q (q (q (w 0xe8434884ad064a 0x11ea192c3a3074e 0xd7408883070086 0xc5e19d8251062e) (w 0x394499890b1599 0x1086088810b0086 0x8dc54b83cb1101 0x11cc2d384211522)) (q (w 0xfd41e1851d0d7a 0xe8c19283170b2e 0x20b4399831d10f2 0x1e1c2fa833b10b6) (w 0x16f458f828905de 0xbb43e282910ff6 0xc7642e87350bb2 0x1a2428584dd1101))) (q (q (w 0x2c7c4168a2d1432 0xc96399885b0b7a 0x2c640f481090569 0x81c076841e8747) (w 0x1ccc1d18129021a 0x2c7c144885b105a 0xac2094ca2d0b7a 0x3b40848307083e)) (q (w 0x4a4128896f06ba 0x1ccc5168a19064a 0x2c7c144885b105a 0x13c42641298b7a) (w 0x7ac57643258222 0xc5c1928a9100ee 0xcec42d882d0e66 0x213203bcb1f0512)))) (q (q (q (w 0x21dc56985cb125e 0x3b404b81e500d2 0x434088820701ca 0x4a403b804904da) (w 0xa7c2ec85f305de 0x16f42ab8551105a 0x15643e282910ff6 0x21ec18e885d0e6a)) (q (w 0x14028800304ea 0x94413c89ac8007 0xc6c1ae877100d3 0x1de3b18707060e) (w 0xb6c094c0a90255 0x2ba414a81c50416 0x1c1432a866903ba 0x28fa13ac74f0ec2))) (q (q (w 0x1dc43b3858f09e2 0x27bc53e80f10a82 0x15cc3b843178512 0x2341368591135a) (w 0x1dc144831704ea 0x1d8c38382910eae 0xb6c4f7812884eb 0x1b04335868f0426)) (q (w 0xacc15881e504ea 0x276424b876900ee 0x1d843ad85f515d6 0x2c9414482ef0e9e) (w 0xa443ab85bd12e2 0x1d8c38382ed0ea6 0xbb43a986b70bb2 0x51c0a9850a80ef)))))) (q (q (q (q (q (w 0x1d9403b876a8253 0x144002800308ee 0x17d42a882708007 0x285a03bc971093a) (w 0x13c4454851d04a2 0x16ec3f687e30656 0x1a445442138b72 0xe9430640698656)) (q (w 0x15cc03a42718b22 0x1fb419d821304e2 0x176403b87e500d2 0x1c5c3ef82ef0eee) (w 0x1d617482ed0f6a 0x19ec109c417086d 0x1d42f985510676 0x1dc3f280690fda))) (q (q (w 0x1f743eb82ed0f6a 0xba43bb87df0e2e 0x1a62ec897105de 0x28643728a2d0cad) (w 0x183c30685731556 0xac447c81e90fda 0x2c9458f830704f2 0xd6c1b085bd0512)) (q (w 0x25c403482cf0fa6 0x1c5417687b50bb2 0x1f7c38b87dd0fae 0x15e417487e705d2) (w 0x26d402880050006 0xc343800300a2 0x9e445d400380a2 0x10b414b85b4800b)))) (q (q (q (w 0x1d618d8a4a80d3 0x11d203bc4151315 0x14f42d342718c52 0x101c0c288f684eb) (w 0xa5c14a879e8523 0x1de4068877e862f 0xc960f086ee863b 0x10ec541837511a5)) (q (w 0x16fc26f860a8747 0xf2e07682b6874b 0xa2e145828d0c71 0x39e07580e7116d) (w 0x107e14c829b06d9 0x108614982c90581 0xaf415f81f51241 0x1832216c2cb0c42))) (q (q (w 0x56408244738b42 0x42c4d0850a88eb 0x12b601580da88ef 0x384291c4d909cd) (w 0x75c0ef83b88a4b 0x157e1358a288a87 0x143a31ac17b0215 0x28a232bc4010302)) (q (w 0x12e4300466b84c2 0x10042ca46778bd2 0x19ee32386aa8cf3 0x19f62d2859b08f5) (w 0x182a341c4071415 0x177446946878bba 0x1a2e21184468d13 0xc5618a825b0685))))) (q (q (q (q (w 0x1a22347c4150895 0x59c4e746898bb6 0x115422c89970b66 0x1a0c1e6850882cf) (w 0x15cc2ee88d315ee 0x23f40ba81890aee 0x18321e6c3430c22 0x1a462c586830bb6)) (q (w 0x114c0b280ad0209 0x1004286469d88b2 0x1aa649183588d4b 0xa642e681f30589) (w 0x1ade4e682be8d57 0x234a369c1c70abd 0x1aa237ac5770ae6 0x1aa60ce81910c42))) (q (q (w 0x1ade0ac815d0d6d 0x138627084db11a5 0x43a37dc28b0569 0xa2c3284735947a) (w 0x5960b281049153 0x22da45dc1fb0219 0x251a45bc1eb03d2 0x4b424649098502)) (q (w 0x24c047850c825b 0x24ce00f837c9243 0xd6c1ac86b71239 0x165a35bc32b0b92) (w 0x22a048c0910126 0x10b248ec19d0322 0x136c1c7442d8b9a 0x125426e8508871f)))) (q (q (q (w 0x173c23088cc9273 0x1004284493d81fa 0x125426e850a92df 0x26b64c385f49343) (w 0x79a45dc8bb0569 0x5400683bd053a 0x26be0e68798853b 0x22d214ec0170539)) (q (w 0x1c041b7803b0b8e 0x76447348b5876e 0xf861f0894a91cf 0x17862f685c70bc1) (w 0xce24a5c56b119d 0x1e4a043c0870112 0x158c50249b585de 0xc4c30749cd90da))) (q (q (w 0xb0c15d49cf8b72 0xb0e3c289f28577 0xdba3c2c29b12d1 0x12ac49a49698532) (w 0x96012811e93cf 0xb0202ac055023d 0x18724f7c29903e6 0x25224f9c4ef0bda)) (q (w 0x162c2a24a03830e 0x3fc15f45458d06 0xfcc1f8861881ff 0x188407f808a940b) (w 0xbb43da40ff8536 0xb943e74a0b85d2 0x285e50587eb142b 0xb0250cc2ef0ef5))))))) (q (q (q (q (q (q (w 0x16d251ec03b007a 0xcb448e4a95885e 0xe12561c36106b2 0x58c15e4ac9805a) (w 0x100c1cd4acd8582 0x2bae201850c95c7 0x2bb620181890a1d 0x406215810108b9)) (q (w 0x1a92588c4d10c09 0xfc1c64b1d89be 0x2c862b185fe871b 0x2c8e06980c10e05) (w 0x165a593c4cb143d 0xa6c3cf4b2984a2 0x2cb62b386049657 0x1512597c3d10821))) (q (q (w 0x5437c45458b1a 0xe52598c875002e 0x3b431a4b338802 0x2cd62b385fe8c6b) (w 0x22a259bc3091051 0x227a454c0490086 0x2ce617a82f1156e 0x2cc643a800d1661)) (q (w 0x19a4eec1d713b9 0x21b4492406787b6 0x28063e18a00924b 0x27b246bcaaf11ad) (w 0x159c5114aaf8ac6 0x2ba60638ae89447 0x402039c0d500e5 0x173c3c241018b9e)))) (q (q (q (w 0x20ae41589668f0b 0x1962511ca230f95 0x173c4b14659806e 0x27762b289dc92c7) (w 0x2bd2512c28d1449 0xcc5544af58f06 0x3fe00780fe9553 0x1b7a517c3e9145d)) (q (w 0x178c09246a18d42 0x13961f484e4824b 0xf2a073c03301cd 0xda433e43cb8b86) (w 0x19f601a88b68bc7 0x138236fc5c31149 0xf9434144e187d2 0x1bd61f586f48d07))) (q (q (w 0xe3a452c0311151 0xfa4578438f8836 0x1b3e1f486ce9153 0x15121d1c9f10745) (w 0x2a844ef454587ca 0x277e5478aa6916f 0x2aa21e6c4df0799 0x12c4c64aa786d2)) (q (w 0x22a654788a89553 0x1a4245bc5c1116d 0x12e42fe469187ca 0x26ec0c64af19166) (w 0x13c4231851a831b 0x2cee16582be9377 0x2cf60e881cb0c7d 0x3d259fc04f021d))))) (q (q (q (q (w 0x43a5a0c6550cbe 0x2d160c28b438092 0x2d1e30782450c15 0x8b255dc2951575) (w 0x104c21b4b49842a 0x2c2e2648b0a9697 0x4d405f88e70639 0x18e433f81ee969b)) (q (w 0x2d461a98002969f 0x137430585870a11 0x17a430145878bba 0xc6c4194b538ad6) (w 0x2636026898c9067 0x2d562ff83dd0c01 0x103a5abc56d002d 0x159c00b440f87aa))) (q (q (w 0x3b459f4b598ade 0x2d5e2b28b56967f 0x2d6e3d5826b1119 0x25060eb856d1281) (w 0x2d763f3826b0f2d 0x20ba5afc38b1319 0x29fc1a1482f8c6e 0x92e125858494ff)) (q (w 0x9f25b0c14711a5 0x8b611681c50492 0xabe15b859d055d 0x163a15bc16b0685) (w 0x189c5024b638802 0x133c21b885c96cb 0x189c30f4b67891e 0x684264851c96d3)))) (q (q (q (w 0x12f400b4b6b8c56 0xa244194b6d89a2 0x28162e28a049067 0xa3614680e50569) (w 0x2dbe16181a10a39 0x116a5b8c02b0dd1 0x2dbc432445b834e 0xfc41d589d90956)) (q (w 0x123c1d983b507da 0x218459f876296df 0x147422f846502d6 0x13041f683f10a2e) (w 0x2dce070845c967f 0x1ba2256c4ad1601 0xac20edc1d503b6 0x2dd61f783f3138e))) (q (q (w 0x27161f783f31389 0xfcc5bbc1e50a61 0x11725bcc5a907de 0x6243244b7b81fa) (w 0x3844e382ae96fb 0xfc41f9846308aa 0x40443049c787de 0x21845b9857c96ff)) (q (w 0x16bc2d485d111fa 0x25725b9c3ef07e2 0x3dc160495d8b9e 0x2e0e0bd81109703) (w 0x2e165ba894710c1 0x7da5c3c16b00a1 0x7dc29841c18382 0x2241f98293052a)))))) (q (q (q (q (q (w 0x25925c4c5ad07de 0x17142984b8b967a 0xfbc1f982b103ca 0x2e3e2f28a04971b) (w 0x21b42de82891719 0x271c4304b8d8612 0xb0c0bc89350ec6 0xed41d5848f0992)) (q (w 0x1b4c1544b918766 0x1d8c168827f1096 0xcec43489c716ea 0x9fe43685bd0556) (w 0x1b4e0b5800310d9 0x8045bc85290c05 0x271e434826b038e 0x273c40585dd16c1))) (q (q (w 0xfe42bb857309ca 0xf8c2cb8591012e 0x21a413588270e5a 0x47415449cf90da) (w 0x273c2a786030b62 0x2184369884b138e 0x10c45c8851904fe 0xd0c0b583ed07e2)) (q (w 0x9fe189886904d6 0xb444e38b890551 0x2174260851908ca 0xfc41a1816b04fe) (w 0x21a4135833b07da 0xac213fc3130556 0x16f44688b790512 0x60456246d390da)))) (q (q (q (w 0xed41d586d30586 0x1b4e43288690766 0xa2c21a8379145d 0x2dd424785a5121a) (w 0x15cc43086010ca2 0x29fc1e68b730aee 0x2174562818902ea 0x209c39683e30da6)) (q (w 0x21b42de886904d6 0x9fc31888650626 0xb743ef8b8d10ea 0x21d213fc33b10e2) (w 0x1d8c5278379861e 0xf36434826b10ca 0x1b4e2f285c90c45 0x1d8c5278307079a))) (q (q (w 0x219413583f107e6 0xfcc36943cd90d2 0x153c2ff46d387e2 0xc1c3698378938f) (w 0x1b4e31888da86f3 0xb0c16e80c70fbd 0xf341bc83430302 0xecc1da83ab10ca)) (q (w 0x1a1e6c86904d6 0xb0c26480c701aa 0x5ac16e82e10fbe 0xecc1da83ab158a) (w 0x9fc3fc83cd10d2 0x173429843cd90e2 0x1fe41bc83cc939f 0x142a13fc87104fe))))) (q (q (q (q (w 0x66c1ab437982f6 0x28b432243cd8596 0x10644bd8a7f967a 0x123c2678b6710ba) (w 0x2dac4328a9b156a 0xb9c17282c30f86 0xed41f683f10756 0x209c39683e30766)) (q (w 0x2a5c13f881110e2 0x2d86434886d0b72 0x2fc5b3c1d90dd1 0x9fc4088b010056) (w 0x1bd411582be96e7 0x268408588a301c2 0x209c3968a9b02f6 0x2dfa115c5df10d2))) (q (q (w 0x130442e80db126a 0x21943158601091e 0x2dcc1618a8d0456 0xa4c1638b010056) (w 0xeac0838b610fbe 0xfbc1d983b507e2 0x20445b288750b72 0x8ae436887104fe)) (q (w 0x21844d0c48f1269 0x1194231851d10ba 0xfc4315845b034e 0x9fc408887107da) (w 0x2ec0158b6688b7 0x204417387df1602 0x2d86115876304fe 0x10dc430841316f5)))) (q (q (q (w 0x123c267885d126a 0xfc417287c3156a 0xb0c06387df07de 0xeac115876316c2) (w 0x173443883b3076a 0xac2b582328457 0x22410e86e900c6 0x2b415f4b61876a)) (q (w 0x4044308a4b060e 0x1f0c5b5886516c2 0xeac17382e50586 0xecc1da83ed07e2) (w 0x16c413f881107de 0x21c42f288750b52 0x2d9e11589c503e6 0x8041308a710f85))) (q (q (w 0x2d9c3ef8b01038e 0x9fc40889c503ca 0x2d9e434822b0b62 0x1cb41f18a7f0541) (w 0x21943b180a7104e 0xb9c5b082c287c7 0xeac1d983b50e5b 0x2712413c2e50f86)) (q (w 0x2a6c1f1882703e6 0xa0c1618b6b10ca 0x2d9c16387df05ce 0xfb41f883ab152e) (w 0x9fc40883b3076a 0x179443a85b910d2 0xf8e43688710456 0xfbe1f783f116f5)))))))) (q (q (q (q (q (q (q (w 0x2dc222dc45b07c5 0xb0a413cb010376 0x7cc39649c585ce 0x209c3ef82e50f86) (w 0xc1c15f82bd01ee 0x218422d88651496 0x21d41f182cb07de 0x16c42d785a90bca)) (q (w 0xecc1da83ab0456 0x8ae13f881110e2 0x2de443a85c516c9 0x21c43138b8e87c7) (w 0x27121f7c27f1022 0x218426f886516d6 0xc6c2ef8b750c1e 0xfc41d583ef10ea))) (q (q (w 0x21c41d983b507da 0x21b42de827f1022 0xfb611587f90502 0x212a1f7c48f1321) (w 0x18ac11587f9167e 0x116e438827f1022 0x1fe45bc8833114d 0x1d8a396c8710456)) (q (w 0x21c5c2835b059a 0x18ac2de82890636 0xfb43ef822b0ff2 0x21b4438827f1022) (w 0x2e143b140878c0e 0xa24043831b034e 0x21743968a0510ea 0x1fe42de862b08b6)))) (q (q (q (w 0x21c413f88110456 0x2da443a408790da 0xfc41f983070636 0x218452583e287db) (w 0xa241f682b116ea 0x1fe404388650b7a 0x21c413f88110456 0x12ac4d6408790da)) (q (w 0x1714311422b810e 0xf8e33e82b484ff 0xb0a1f6c2e9010d 0x30c05f885d0456) (w 0x8ae1d983b50756 0xfc63ef80870be6 0x153c2ac864d0f85 0xfc4061822b10ba))) (q (q (w 0xba404388690fbe 0xe14295422b810e 0x8ac0ed83ab07e3 0x8ca1f9c3ed0fbe) (w 0xfcc0058063043a 0xbbc161808901aa 0x76c1d583b3076a 0x1f7c04382ed0f86)) (q (w 0x2dba044c22b07da 0x354166885d16a2 0x123c06886e911ce 0x21b4044854f0bea) (w 0xed417782c30bb2 0x1f7c04383ab0766 0x21a044c22b07da 0x1e94044881105c6))))) (q (q (q (q (w 0x2262038afc810f 0x133c25c84cb0585 0x133425d808483b7 0x1912115c87f0f22) (w 0xf0c28643ab95b6 0x133c44d43b38a16 0x18121dac87d0f1e 0x2b7c44b43ed8c62)) (q (w 0x116e0bc811087e7 0x1f3425dc1cd0541 0x1441aa8742899b 0x1f3421b889b091e) (w 0x206c083859b05ca 0x16e443e82e905ba 0x24942f38b348c9b 0x1ba63a184c5096a))) (q (q (w 0xa82396c2611129 0xf841c247638b3a 0x14ac11a80298052 0x1d8c0e3856b0f4b) (w 0x19342dc82e91136 0x13362dc859d099a 0x822326c48f0c05 0xdfc4ab476384c2)) (q (w 0x2ad453585e9124a 0x1d8a3e1c59d0ad6 0x1f0c3e68763839a 0x16e42668855009e) (w 0x179c2f489248f87 0x16e43e188948fbf 0x1f0c17383b48f87 0x16e426684311136)))) (q (q (q (w 0xd4c1a682be876b 0x1f0e1b9839a899b 0x16d21dac2e90769 0xb42234485890a) (w 0x1ba637487cc8ff3 0xed62dc83b50f5d 0x22aa408c995113d 0x21c0454827810e)) (q (w 0x212e04388b88117 0x265a42ec0871179 0x21c47c4861810e 0x1886043862090cb) (w 0x282200bc087002d 0x21c4914869810e 0x56043801490db 0x299a006c0870019))) (q (q (w 0x21c5794871810e 0x10b6043842c90eb 0x59a455c0871239 0x21c3544167810e) (w 0x3fe04380fe8d53 0x2b0a14ec0870539 0x21c5ab48b9810e 0x23e60438b58917b)) (q (w 0x13aa043c08716d9 0x114a48ec50f08e2 0x10f4295416582ca 0x255e2658a1c9247) (w 0x21fc3e285e511b5 0x265e0a8810e932b 0x1e4a4e2c4bd00b1 0x1e1a502c8930992)))))) (q (q (q (q (q (w 0x2342504c8790992 0x269c4404a679166 0xf415d4a7f876a 0x1adc4754ac38076) (w 0xec01f84588d6f 0x224c501885895b7 0x2ce2579c3b5103e 0x229c57ec2f3140a)) (q (w 0x107c2da4b39876a 0x130434587f91182 0x108c4b3874d0b6e 0x22742dd888b08be) (w 0xed45798811076a 0x220459c88108ff3 0x1ecc57984ff0ff2 0x206a3fcc3b5103e))) (q (q (w 0x268c3df4af385ba 0x2ce63018ab50a9e 0x123c267896b0f01 0x9ac17982f11672) (w 0x280c4294b39830e 0x1dea501c5e51672 0xa6c39082e701a6 0x1fbc21185b50532)) (q (w 0x17942db8a03102a 0x280e57985bd0b76 0x1f6422d80d30f15 0x108c2da82990536) (w 0x21443ff8883009e 0x17942db8a03102e 0x1fe457985bd0b76 0x280e16e879a88b7)))) (q (q (q (w 0x71c295445b88b6 0x2cae14c8b2a9673 0x207259fc0170dd9 0x2d6616e8b578af2) (w 0x116e22d8b61853e 0x2ae25b2c0e1021d 0xa8421b81cd091e 0x16762f2859b0b3a)) (q (w 0x1e6c2ce898b1039 0x1fe42cd82dd1026 0xb7440b445b88b6 0x180222dc45b0b3b) (w 0x3845674ab98982 0x13c4211845f11c2 0x1dea567c5bb102a 0x2d9e31282e71616))) (q (q (w 0x2b3e5678813076a 0x2b3c5b4c2e91039 0x2bcc22d87f905ba 0xba444d445b9406) (w 0x23445c1878e8ff3 0xed444e86270bca 0x21f442a804f0ff2 0x1e3a567c88f08b6)) (q (w 0x27343e684bd05fa 0x189c30088cf11b6 0x2db62f287f896d7 0x2db45b5898b1135) (w 0x166c44e888f159e 0x227a567c45b076a 0x5cc32c4b6d85d2 0x244c4118a2d1292))))) (q (q (q (q (w 0x216444c85bb1227 0x2b3c1da8893076a 0x234631388d096df 0xa6c14c80d30f79) (w 0x201444484230b6a 0x16f42dd85b711a2 0x2dce2c088ea96e3 0x12e417382c30ef2)) (q (w 0x189c2de86010996 0x23be2b488ee96eb 0x2dd65678b7508b5 0x2dd45bcc2e70f21) (w 0x2dbc567845b16e2 0x5c1b64b7185d2 0xe0c1bf83bd002a 0x2dd6173878a86ff))) (q (q (w 0x21325bdc40b0a11 0x21e443d85bb1226 0x28525b8cacf16e2 0x34c06087bd1282) (w 0x17b42f282e9010a 0x2dfe5b78b710bd6 0x2e163c885991705 0x2dfc2f282e91122)) (q (w 0x21fa5bfcb6f16e2 0x17945bf8b8985d2 0x2b025b7cb6f16e2 0x123c53f4b719226) (w 0xcec42c8b710c02 0x2b3c21885bb08b6 0x2dbc1da88a71126 0x19aa53fc3b5113e)))) (q (q (q (w 0x27b43768b71839a 0x5400680171402 0x18045aa8563097a 0x27b631388db119e) (w 0x215c489c913112d 0x2b3c2dd845b13da 0x123c4d349ed94fe 0x22444d3c6270c02)) (q (w 0x29fc5b7845b13da 0x215c2dd891293db 0x2b3c4f685e51122 0x10da489c2e914fe) (w 0x269c5c249ed891e 0x269c2f28b78934f 0x29fc4898b6f08b6 0x3400b87d8934f))) (q (q (w 0x13d45aa8b7f802a 0x1794475861d0b02 0x1ffc448832b0c4e 0x116c2db89a71106) (w 0x29fc56785bd0b76 0x262c180878a934f 0x166c5b78913134e 0x226c2f28b6a9227)) (q (w 0x22624d3c3b5113a 0x1f440e6820904c2 0x230442c804f11b6 0x29fe1da889f0c56) (w 0x1c02567c4c90c01 0x2dbe0068015002e 0x1c640280711111 0x2dba477c4c511dd))))))) (q (q (q (q (q (q (w 0xcac47589f30b02 0x18a42dd85b71362 0x123405b812e970b 0x294c25a84290bc2) (w 0x1864195832f0b02 0x23bc5c284f111fe 0x18a42de85b7159e 0x18a42de85bb00e2)) (q (w 0x40c29682c480e3 0x2de205bc40d0116 0x212c05b8271098e 0xcac278861f0b06) (w 0x20144448749010a 0x16c42f285eb0bda 0x16f453f862900e2 0x116c2db89a70b76))) (q (q (w 0x2dca038c2e91226 0x2d5453d40b78bd6 0xcac2f2861d09ea 0x2dc2dd87a90b6e) (w 0x16f43cc87b10c4e 0x116c1da87b30f5e 0xe2c1ca407180e2 0x1c617480708207)) (q (w 0x25a21dac2e90f61 0x10ac2da445b8536 0x132c25c8b308bc3 0x10c40ed822a9097) (w 0x23fe2658b7e91df 0x2492489c5630a55 0x18124b4c4bd09a2 0xb9c3bd49a787b2)))) (q (q (q (w 0x12f42688a5294ff 0x2dce16e8812959f 0x2d625c2c2f510fd 0x22225acc29f0bca) (w 0x179435b4b8d85d2 0xb7453f4b8f8c4e 0x2e462c0853094ff 0x2e4e2f286250c31)) (q (w 0x207a5cac4f50c39 0x23d43ac4b9785ba 0x2e662f4837e91eb 0x2e6e3b885c10ead) (w 0x18ca5cec26b0cf1 0x15c45ce4b9f89fe 0x2e8e00a875c9743 0x2e962b685651249))) (q (q (w 0x15fa4b4c9690f1d 0x6540454ba78a6a 0x7d40128ba98346 0x1d1415f82bb1656) (w 0x121427e4bab8596 0x7cc3cf842b08ae 0xd340128b2b0582 0x221c07e8bab0652)) (q (w 0x170440182cb0b7e 0x2bcc038876d113a 0x3143c74bad8b6e 0x166c21c4baf893e) (w 0x1db45d785089763 0x14bc22e84d900e2 0xafc15d85b31656 0x3f457982cb0b6e))))) (q (q (q (q (w 0x170440185bf110e 0x223c038876d113a 0xb4015852a975f 0x10a42158371139a) (w 0x17a427e4bb38e8a 0x7cc5d985b508ba 0x2ece07e82c10a5e 0xac052840f0a55)) (q (w 0x2cac029802d004e 0x18841a6834b1766 0x22542008baf0652 0x2bcc16587450b6e) (w 0x21f444785c11006 0x221c5d6885508c2 0x1c43b6889d0b7e 0xbbc3c740278c5a))) (q (q (w 0xb040f9879f0172 0x18ac012889b1656 0x3f40138463034e 0x16fc40188870596) (w 0x2bcc2db889d0b82 0xdba013c0710eda 0x77c2954053817a 0x189c3fc40a58706)) (q (w 0xaea013caf3004e 0x65408c808b03ea 0x21c453b41198346 0x170440182cb0e8a) (w 0x1db444e8af3004e 0x4645d5402780e2 0xb2c3a281a30c42 0x200c44380fd004e)))) (q (q (q (w 0x16dc44e85c10b7e 0x9e038876d15e6 0x2bca08cc52d0575 0x1fe401385e516d6) (w 0x6562f589b8804f 0x2bf21a6c5ed1729 0x18c431784ff1182 0x103e01385b9103e)) (q (w 0x216420089c70b2d 0x9c13585b91166 0x271e32c83989373 0x16e440f89b91021) (w 0x2bf24dcc40f004e 0x204401385b91166 0x16e440f840f1372 0x9c2dc87b3004e))) (q (q (w 0x103e01385b91132 0xb0441580b912a1 0x16dc165816708b6 0x16ec445896701fa) (w 0x9c2dc80710ee2 0x2db431588709023 0x1043a687630fa2 0x16ec44580fd023e)) (q (w 0x1c43b889670596 0x204444c80270b72 0x103c07e82cb004a 0x1c43b885bb1116) (w 0x1ecc01389670b72 0x17823b1c0270b72 0x75c0ef86f90536 0x2db4453856b0a56)))))) (q (q (q (q (q (w 0x2ec417283730fa2 0x16ec44589670b6e 0x118444080270b72 0x1dc42dd888b0ec6) (w 0x1d8e01385b900e2 0xb2c5d481f511d1 0x3f43b1840f1023 0x1dc43a685bb1116)) (q (w 0x9c4b385b900e2 0x1d8e2b2852a881f 0x1c4415c2dd0eb1 0x185c355805291d3) (w 0x24f422b845b0b6a 0x14e21180cd01fa 0xb7440a87ef1026 0x9c2de85bb0b6e))) (q (q (w 0x205222dc8e9081e 0x185e01385bb05ba 0x153c2b58b050b2d 0x25444f6860292a3) (w 0x26e640c859b0802 0x103c4068b5916c2 0x116e22d82dd102e 0x26ec262800d10d1)) (q (w 0x1154214803f10ba 0x2176278862511c2 0x2172434cb6716c1 0x21762788b930b02) (w 0x238421188691025 0x20543f784f101fa 0x16e4474845b05ba 0x9c20785bd0b76)))) (q (q (q (w 0x21a632c839488b7 0x205c20785e51371 0x1d6440684611026 0xb7430b845b00e2) (w 0x20aa470c2dd16d2 0x116c30b88e108c6 0x2b0c35b445b80e2 0x26c43b3832b0596)) (q (w 0x179401385bb00e2 0x185e207845b0c4e 0x1ade00680171745 0xcac05b834d16aa) (w 0x16f403885b70eae 0x116c31385e5004e 0x2e3a05bc617081e 0xd3619582cb1586))) (q (q (w 0x1edc56782fd0ef1 0x236c2ff86010ac6 0x16f405b834d0c2f 0x116c31385e5004e) (w 0x3f408c40b7881e 0xd36174876e8233 0x14a470c0b700e2 0xe4c3df405388c2)) (q (w 0x13e443687cb0b2e 0x14ac2a7852d0c46 0x71c0e6843906e6 0x14c5c48201040e) (w 0x94415d81e50b36 0x16dc07e881106ae 0xcac1658ac3171a 0x9c47085bb016e))))) (q (q (q (q (w 0x2cec2d8845b081e 0x16ec2db8b8d01fa 0xcac47080b7004e 0x2012029c40f08b6) (w 0x16f4029845b85d2 0x1ada029c0b7004e 0x1c43a840b78996 0x14c501407180a6)) (q (w 0x24f4066836e8b37 0xb2c08c87a88b6f 0x166c313832b11d6 0x14c01385bb00e2) (w 0x16f43cc840f0bca 0xed2013c053004e 0x2272013c02700a6 0x1ae4305405394de))) (q (q (w 0x25ac44a4071968e 0x2ec065879e8233 0x166e16e8a5c881f 0x18c430085ff097a) (w 0x238616e87969023 0x1faa408c5b11021 0x142a474c2e316c2 0xddc21a48eb82ea)) (q (w 0x26c631885fe927b 0x26c24dcc2dd0e05 0x166e2da84290b36 0x26ee16e82df0f69) (w 0x27ba501c5df0c19 0x3144dc89ef8b9a 0x119c07e811d0172 0x13f422e4a6f8862)))) (q (q (q (w 0x29de5d0887a89fb 0x1184561ca5b0fc5 0x2b3e53782dd0fc2 0x2b3c440863114cd) (w 0x1802533c8e914de 0xb843bb4a6f8c62 0x299c57ec2dd159f 0xdc4d2873694cf)) (q (w 0xf9c51d47378066 0x28ee26f868e934b 0x142c1d984910dc9 0x2d6616e87e49677) (w 0x7bc1c586b30d09 0x1ace5338b5883df 0x1954533ca971031 0x203c54d818b0ce6))) (q (q (w 0x2d9e40b881f0e3a 0x263458c81ef040d 0x2d9c0368095009a 0xaac233880d0892) (w 0x7be0838431102e 0xa825b3c96b1031 0x10641184b698506 0x2da40e38b3d0a56)) (q (w 0x1ee42b58a670c8a 0x1c744078b6105ca 0x1e6c3ea881f1012 0x2a6c40f4a678d66) (w 0x29ba5b5c6b3102e 0x136440e845d0b5e 0x14341c3848f093a 0x299c201898d0a1e))))))))) (q (q (q (q (q (q (q (q (w 0x119c40680fd16d6 0x7bc21888170b9a 0x7be359879b026a 0x2540268b77040d) (w 0x299c54d89bc94cf 0x177c1d28b470ae2 0x1c7440785cd020e 0x207c40a84df026a)) (q (w 0xe9c2bd4a67902e 0x12c636a86fd0962 0x2d1c2588a9b0c91 0x100c2bc85df074a) (w 0x1a9428583b30a1a 0x205440684df14ce 0x7bc4098461071a 0x1e6c38e880f026a))) (q (q (w 0x29fc3598817103e 0x2baa0f7c6b30faa 0x31438143b382fe 0x12c624f89348807) (w 0x1bfa2bcc0c703dd 0x2ec06586b385c2 0x15e408b82c913de 0x137c405457983de)) (q (w 0x2ec06587208dab 0x299e16480fd13de 0x173415f83071495 0x45c525c2c90526) (w 0x207c0f78a67102a 0x20720f7c579102e 0xb743bb457985de 0x2bae2688b3094cf)))) (q (q (q (w 0x1f1a5b5c08f0319 0x137c22546d58daa 0x2db61b383691062 0x142455280971379) (w 0x1f1a5bbcb470a16 0x1e2438082f711e6 0x31c5268792971b 0x31405c87d8972b)) (q (w 0x27e626e89f89743 0x174422b84d9150d 0x7bc07e859b0b5e 0x23a457e88110b9e) (w 0x166c16e8ac28b37 0x59c4f7836e8b37 0x2e32408c5cd01fa 0x32c164881114b6))) (q (q (w 0x7bc2cd80bb018e 0x115c2d786d28b37 0x2e435587209023 0x13643078307018a) (w 0x17340f780fd1022 0x248410348118bbe 0x1c446981e504da 0x126c248853d0a62)) (q (w 0x2d1c2d383870ae2 0x105422583a516ee 0x4d4408881509be 0x1c74404880f020e) (w 0xa0c2ef8b610b9a 0x204c17287b91536 0x1f543cd8a7f0faa 0x32453f40718b36))))) (q (q (q (q (w 0x1c62cd87d500e2 0x27bc05d80cb06dd 0xb242e680fd02ce 0x11340708a4a82cf) (w 0x255a408c41509be 0x33c40949578972 0x1c40b388151022 0x1f92038c1ef0b36)) (q (w 0x1f222cdc0710b3a 0x32c3ec82df11e6 0x205c2cd82c90176 0x104c225407180e2) (w 0x20460388b968b37 0x59c44584151729 0x224c0f788110fda 0x105c275416780e2))) (q (q (w 0x1c40b3888083df 0x1c440887ec82cf 0x1dfa038c167019e 0x7840a1416783c2) (w 0x1936326850a8287 0x832408c1eb0d71 0x288431c420d85c6 0x11242334a4b93e2)) (q (w 0x2a1e171889094b7 0x3ca561c0970319 0x1914525865d0002 0x657681290ca2) (w 0x1a5a525c2dd0fa5 0x2544369860509a2 0x18c43f384011376 0xb743ed469785ba)))) (q (q (q (w 0x25c437a46978d2e 0x138c3f38b778ba6 0x267c3068aed09ba 0x1f6c3f585d3093a) (w 0x2e365b087150fae 0x179c50e84d107d9 0x1ee42b586d30bd2 0xb8c3d843ed85ca)) (q (w 0x59e0ec8166972b 0x2ec06588f30dfd 0xcc01a82ae9747 0x32c47980189757) (w 0x2ddc3c64bad8176 0x1374271878115da 0x174c24e899f0c1a 0x2df60ba8b7c96ef))) (q (q (w 0x204c406849f16cd 0xac41fb881096cf 0x14244b785db0bba 0xfde307890d0c22) (w 0x19e42cb855b0de9 0x1c7440487b9160a 0x32c1ec83849023 0x20440ee86050a56)) (q (w 0x1374318881912a2 0x1c43f7880d07ee 0x5bc1fb85051012 0x29fc3ea8b6702fe) (w 0x127c3f78809101a 0xfde03888130ef6 0x204621b84191679 0x5f41a1495192f6)))))) (q (q (q (q (q (w 0x159c4d8417d84d2 0x12e447f49b18bce 0x31c0388a4a91ff 0x2382525c0710ef2) (w 0xc4c5c646978d2e 0x2d9c5c287e096cf 0x24f234bc6971496 0x1944159828b0b4a)) (q (w 0x65d58aed0002 0xd0c13481fd138d 0x20fec5030a02 0x7ac0f481fd13e2) (w 0x61f484e31066 0x1a5a0fec2df0f89 0x7843cf4501818e 0xb8c44d469783b2))) (q (q (w 0xf045be86c0927b 0x123c284850b086a 0x17741588a6f0486 0x18442e8859f0bb6) (w 0x271e189860f121a 0x98e0c482630685 0x2eac30883eb138d 0x43be89c78626)) (q (w 0x1e1c22483130f02 0x14040838a4b0ee6 0x1e2426f89c68003 0x1e1c3be8a4b0002) (w 0x2ddc3c840018a02 0x1c243be87870002 0x652583130a02 0x2189c37315fd)))) (q (q (q (w 0xc4c21d400185c2 0x1a4434982728627 0xac2280c09900f2 0x31c3ea447388e6) (w 0x1a421f6c3ed0d23 0x43bd83ed16c2 0x1ee40ee897c87db 0x207418083030faa)) (q (w 0xc6c409813507ee 0x43f7879b07da 0x1064079400180e2 0x1a243064071882a) (w 0xe1c4c643ed8dea 0x32414f8afc87ef 0x149430746918002 0x32406787768a4b))) (q (q (w 0x1a46000869105c2 0x1922349c2e30f21 0x15ec35c86fd07fa 0x29ac50043fd8d06) (w 0x29fc06480008af7 0x1a0c06787d48d07 0x25ba000c0010d22 0xb7c40b468389be)) (q (w 0x1a4436987c88d23 0x1676000859c8d73 0x14ac5bf8631134d 0x2b2c2f485e70ad6) (w 0x1f9434886b90f92 0x205c54380010b3a 0xfa430840018002 0x264287459d87d6))))) (q (q (q (q (w 0x140204cc1890686 0x14061a1850f047a 0x1f62348c4e311d5 0x45cb46b98176) (w 0x23ae026867c8da7 0x2cc417b84bd0f25 0x2d542b585630fa2 0x18c44d3c6010bfe)) (q (w 0x2204000881f114e 0x1b4c3f680cf0002 0x32c37c46d38002 0xb8c44f49c791ce) (w 0x440f86d31497 0x177426e860e8003 0x11c6238860e8da7 0x277a543c5010c19))) (q (q (w 0x74024804f0396 0x2d9e2b7860295db 0x138c37a4b7789a2 0xfb42718a84970b) (w 0x143a18ac3150686 0x9ca542c49b07f6 0x10640954273915a 0x248408748ad882e)) (q (w 0x18345c2860e9243 0x2e362b48602970b 0x192451786c916f5 0x2a0c5108b8a8d93) (w 0x2e141ba875e96f7 0x2a0c21b843b0b3e 0x2e2e382875b0132 0x2e142b782630ea5)))) (q (q (q (w 0x180430285d10cda 0x2e2c247849b0922 0x1c143ad8631061e 0x43b580010ed2) (w 0x2e162fc800684c7 0xc561a1826f0629 0x284414480f50215 0x28bc29e81d30256)) (q (w 0x191432e84df13f2 0x2b5c27186550cd2 0x14ea0e9c60d030e 0x1b0c372864f0bb6) (w 0xff2508c40b0d8a 0x16744f88a110742 0x162c280823d1292 0xd0c2ce85df0c1a))) (q (q (w 0x1a444f8809913f2 0xb7c1d0c1870a1e 0x2b143ce83148a03 0x17a416f859d1446) (w 0x123c24d86010c0a 0x61c05a89f90a02 0x98e18782630c62 0x62280c2970ddd)) (q (w 0x2dfa4fcc0bf01a2 0x1c25e84d11362 0x17c45ad834302d6 0x1f243d5878b0002) (w 0x2832131c30f04c6 0x261a4d8c2d111e6 0x167c2ed85dd1486 0x98a508c60f0bbb))))))) (q (q (q (q (q (q (w 0x2e32131c2e105be 0x13c4284a2389a2 0x1a463488a869487 0xc52543c2e30edd) (w 0x2764307855709ba 0x1ec43ce87a30ba6 0xc560c380b514a2 0x21041d0849b03a5)) (q (w 0x61c05a85df0c1e 0x293c134825705c6 0x137434841d3862a 0x1e8c2e9849d0c1e) (w 0xe82134c7b10f3a 0x2d413481d3093e 0x97452741d3830e 0x2a1c0e982f90f62))) (q (q (w 0x74e187800104c6 0x74a134c0331681 0x74e303833b0862 0x8ca18aca130f1d) (w 0x12f404388f90432 0x98c4484087827e 0x181c0e9843105c6 0x78400c413f8676)) (q (w 0x2e4201426383b2 0x12402781ac8743 0x100e58c8aa2835b 0x1a462b384b50585) (w 0xb0a4a2c4c51289 0x17fa509c5e70bd2 0x251450986010d22 0x3459f4691906e)))) (q (q (q (w 0x15a45004a13802a 0x15b42b28a1e949f 0x249e2e789269547 0xa59fc03116d5) (w 0xf4c26b4b41891e 0x13a428d851f08de 0x192444486e108c6 0x4d409b817d126a)) (q (w 0x21bc3a384ff0862 0x215a0bec4d902d6 0x71c29583730736 0x2cfc2cb82090a9e) (w 0x2a942bb817d1586 0x4fc27f860d0c1e 0xd0c3b7886f0e8e 0x18bc18785df04d6))) (q (q (w 0x1ec444b86070676 0x166434d417d85c6 0x135e3678a1087a7 0x13fc2ef86cf0c1d) (w 0x60c0b88179027e 0x1d1c187826b0686 0x894104451f8f62 0x147c2bb8a028b33)) (q (w 0xb8c44b817d061e 0x183c2bb86ce82fb 0x9bc1a1451f8c1a 0x2aac02d426f8306) (w 0x2ac428f4a039562 0xf142044a118c1e 0x81a204c5910b2a 0xc401a870d04d6))))) (q (q (q (q (w 0x2dae2b486b68e1b 0x15ea5c5c4c91569 0x239c37f4b8d9446 0xb245cbc0bb0196) (w 0xb245d14baf818e 0xa4c55d4ba3818e 0x70612681c09577 0x652126c5c51721)) (q (w 0x130447f41958b8a 0x23a619d88e891ff 0x275a1d0c0c70741 0x9c41449d7804e) (w 0x2d4e25e8b529053 0x2cda4d2c0371349 0x16fc51d4b37804e 0x28ee1f28ac28b7f))) (q (q (w 0x217250dc3211435 0xc40d6485d88c6 0x2b0e56b8b3a835b 0x17721fec3eb07f9) (w 0x27c44a845dd8ba6 0x2bb60188aec92a3 0x1b221f6c59d07d9 0x16e428f46c9957a)) (q (w 0x23462f288d08a3f 0x217257fc1d715fd 0xf940d6485d8b96 0x14413582b6835b) (w 0x1d3c26485f10ea2 0xc3c0be843105c2 0x31c3b94b3b827e 0x20da5c8c26b16ba)))) (q (q (q (w 0x287a5d1c0c71746 0x15845358b53077e 0x165c201867f0dc6 0x2a942b98a3b167e) (w 0x16743868a970c1a 0xaac2f884ff061e 0x13242ef8b3b1722 0x5f409f82e10eee)) (q (w 0x2e8c47089bb05be 0x2cec1878b910686 0xaca371c2dd05c2 0x53e0a7814d121a) (w 0x11ce2bb81eb08e5 0x28ec59f85990b2d 0x2a942d082b28b33 0x31c3e9490d828e))) (q (q (w 0x1b8c3bc875705ba 0x31c3f44b9185c2 0xb843b6878f05ba 0x241e48380029747) (w 0x7140b482150115 0x17a437f81310022 0x180c05d80cb0b62 0xcdc00d83de8263)) (q (w 0x9f423c80a9046a 0x1534105821705b6 0x13142fc84b50586 0x183c07084d90262) (w 0x1a4414485df0afa 0x2eac19d877d0eea 0x29fc3bb4131818e 0x14ac3e187da842f)))))) (q (q (q (q (q (w 0x4c416e81c70a9e 0x153c0e381e5120e 0x82458c82070ae2 0x16642ca8597011a) (w 0x243451d818d167e 0x2eac2ce834302d6 0xcd45c88ba308e6 0x181c218833b04d6)) (q (w 0x4fc27f830f02fa 0x2382098c2e10dc6 0x4c43b98b3b018e 0x27bc207413185c2) (w 0x1db2029c05301fa 0x14a0c6c1310b72 0x181c3f488030592 0x4c42dc85c1004e))) (q (q (w 0x16e449e4053831a 0x5c0f3413182fa 0xe34298418d801a 0x132415b8006866b) (w 0x10c4170878f056f 0x9ac09885f1020e 0xf7e187813f00a6 0x60c38685df0a3d)) (q (w 0xf7c562817902e2 0x17c409f84ff061e 0x27da0c1c0530262 0x10c415b81830b72) (w 0x9ac09885f1020e 0x223a15bc30f00a6 0x16e418782b714a2 0x15f20c1c0530306)))) (q (q (q (w 0x60c3d742b781da 0x17c42ee8a108307 0x167409f84ff0262 0x2a3c02985b904de) (w 0x60c187805314c6 0x177c4f0418385c2 0x534054826887bf 0x147e0c18894829b)) (q (w 0x166606b80c30eb9 0x111a2cec04711d5 0x147c43e45f986fe 0x1b8e16e87e88a3f) (w 0x1c3606b80c30031 0x15f2475c0d70dfd 0xe62292c5df0a4a 0x1f6201bc0370062))) (q (q (w 0x1e7a483c0d70186 0x251a4fbc0d70186 0x17a42fc4a118512 0x214a2fcc5af0bce) (w 0x1e3a59dc84d0306 0x23142734b9181aa 0x147c1708b90918b 0x243ae451f8dc6)) (q (w 0x125c49d46e3801e 0x2e460c1876a9277 0x2522071c3db01c5 0x41c00383db82d6) (w 0x10c459d85f10862 0x147c2dc813f0992 0x1eb417081830f1a 0xddc1cb413f8306))))) (q (q (q (q (w 0x16e409f817c9677 0xb743f3413f8a3e 0x135e2dc84d682fb 0x2e8e55085d310dd) (w 0x1e025d8c0d103cd 0x18725d9c69b009e 0x25ac42c4bb58c66 0xc161828862976f)) (q (w 0x1a3e1f3868f10bd 0x20025d2cba50f99 0x5544054bb98612 0x52452f480b82a2) (w 0x1a3e1f4868e94bf 0x10e42cf85a30a89 0x1434352864b003e 0x2a0c0888a8f09d6))) (q (q (w 0x22422a2c6550dba 0x6322d1c791098e 0x120426a418d802a 0x120648085c716aa) (w 0x77405f80871761 0x13aa5d8c7c90c97 0x2c2a5ddc50b1506 0xc244024bbd8c4a)) (q (w 0x2a525e0c2e3177f 0xef40c64a958026 0x2f0e2478006831b 0x136427d850b02ba) (w 0x2f1e55785fe978b 0x2b0a2a3c5470319 0x151c2ff4bc989c2 0x29343c6454796aa)))) (q (q (q (w 0x2ddc5a98a1e9797 0xf4c3d84bcd8a66 0xb8c1838bc10526 0x1fac2e3833f067a) (w 0x15fa1e9c2e31112 0x1bf42048bcf8a7a 0x12432786490d86 0x1ec4204c69b009e)) (q (w 0xb6416a830b0b4e 0x2f042e48293112e 0xcfc19e8307027e 0x202c20a886f0e8e) (w 0x13fc171889b0b76 0x2f162418bc497a3 0xa4c3d885b5176a 0xcec0838bc10b92))) (q (q (w 0x112419f83070862 0x1fac1718bd11122 0x2f3a5dac3d305c6 0x6b432485950dfa) (w 0x13fc44b869b0092 0x21bc3a38307027e 0xc3418585a90b62 0x2141848805077e)) (q (w 0x2f0617185ed0bd6 0x5840ae848f0281 0x58626c84fb0a16 0x164432885371791) (w 0x187c34d85710092 0x22440b088970c66 0x16ec3d885a71782 0x1e44402889b00ca)))))))) (q (q (q (q (q (q (q (w 0xc2c1868309077e 0x83404282d505c2 0x16a42e885ed0bd6 0x112420a8bb50b62) (w 0x1d1c437884107a6 0xcf417183070676 0xb843c44065867e 0x229c31289011616)) (q (w 0x24641f7850e82c3 0xb44479420d880e 0x4d408380bf063a 0x28d21e9c33b0f6e) (w 0x1aaa1f7c4eb155a 0x42c0f3863381c2 0x272c06885c9017e 0x4fc453830707a6))) (q (q (w 0xa5c149831c87a7 0xb7c18483d3052a 0xc76032833f026a 0xf4e17083090ef1) (w 0x104c526469b863a 0x1eac4a488508d57 0x4fc1838161067e 0x1dcc2e48bb282c3)) (q (w 0x246619f833d060e 0x58448c86ab0b69 0x194453831d0b92 0xf4a0b0c69b027e) (w 0x58618e81610526 0x165c18ec4010fb5 0x14cc5228bba87a7 0x1b845bb87d7143e)))) (q (q (q (w 0x24043f2820d0c92 0x1c5409f88a70fc6 0x26ec3f38b530fba 0x272e2b889da9233) (w 0xcfc185830d1231 0x2bf40b0830700ca 0x1204300416182c2 0x143e203850e8903)) (q (w 0x1d142b3864b0c05 0x24665a9818c8c97 0x200c5bb85c90c96 0x229c16f83090f9a) (w 0x1eaa325c13f00ca 0x169c3ff85c90812 0xb6416a830b0612 0xcf41838863111a))) (q (q (w 0x4fc5de8415067e 0x11242dd87371016 0x2d4c2c0818c85ab 0x2ddc3d68bc50c46) (w 0x10c408385b50f96 0x112445382e3060e 0x2ee216cc13f177a 0xcfc16f82d90b92)) (q (w 0x2fc21742d585aa 0x290216cc4490862 0x120c30186230a9e 0xcf42da82d9097a) (w 0xc1c453864b05aa 0x17140328161027e 0xbdc31286e885ab 0x1a4216cc78f111e))))) (q (q (q (q (w 0xcf6170878b0c4a 0x13fc0d589a100a1 0xcec08382d5067a 0x1940b082e30862) (w 0xb54149869a85ab 0x19445e68bc885ab 0x1f743f38a85041a 0x26ec18587d70e2a)) (q (w 0x2ef43f287e91016 0x4fc03288a7067e 0xb5457e82d502c2 0x229c4d3406585ba) (w 0x4fc03282e3113e 0xb84502860282c3 0x42c5168268841b 0x13fc113816084d3))) (q (q (w 0xb8c44f88a7041a 0x1232106c13f00ca 0x144c59884290272 0x1f4453785670ade) (w 0xcec083805105be 0x17ec44588a70862 0x19444f8161041a 0x2ada113c13f05c6)) (q (w 0x229c113879305ee 0x227c0b0820d0bf6 0x58609f82e300ca 0x180a106c2dd0fd9) (w 0x15ac45382279342 0xb8c44f82df0fa2 0x196032813f02c2 0x10420b0c4f70c39)))) (q (q (q (w 0x28fc2c942d587aa 0x2e4c1988571104e 0x172426484ef13e6 0x22c416a851c8663) (w 0xcca16ac90109e2 0xb540ad8b93049e 0x56e2e3890109e2 0x115a16ac48f1359)) (q (w 0x2252199c42909ea 0x2ef4447833d94a2 0x1ebc09f893d00ca 0xcfc19e82d8867f) (w 0xb6649e80650f5e 0x11ea19ec45d0e71 0x215a19fc0651566 0x10be07084099262))) (q (q (w 0x20ea2b7c8bd0a55 0x2b4c21d45938b7a 0x5ac1a08007091e 0x41c19f80430222) (w 0x16f4420886f0862 0x1ec4402828905b2 0x2454088433f85c6 0x164a2ddc18700ca)) (q (w 0x2a0c2a288d30422 0x2c7c03c8685128e 0x16f414482b10472 0x2c645534211950a) (w 0x10ec56984090212 0x2b140b8826b086e 0x5ac003848f00ca 0x41c3d88897158a)))))) (q (q (q (q (q (w 0xcfc15580650862 0x1b0c1f7410985c6 0x195432784190dba 0x5c6541894904d2) (w 0x1b1431f820f1585 0x126c286840b0d8e 0x5c457381291562 0x2acc562813f029a)) (q (w 0x1941a1825715c2 0x5360c3810b1292 0x23940758aad0755 0x2524085814d082a) (w 0xd0c12b8ae11566 0xd0a075c18700ca 0x2b143d5414d84ca 0xb7c3e5417180ca))) (q (q (w 0x9cc570890a841f 0xacc15882390b76 0x20e416f8289163e 0x16f405a83050686) (w 0xb640328801111a 0x95e09f8109177a 0x1940a68ac50f29 0x2ef40b8825684d3)) (q (w 0x19320b8c13f0212 0x229c29985671406 0x294a139cad7027e 0x2a3c139821116a6) (w 0x4fc4538b77158a 0xd0c12d80b504de 0x9a456b8a8500ca 0xb6412b810902e2)))) (q (q (q (w 0xb7c4d887c8816b 0x41c5de80b5030e 0x4d409f81090676 0x1f4c50887e282e3) (w 0x1812108c06505ba 0x56e31284c902b6 0x2d6212bcac511c1 0x2d40c3821102b6)) (q (w 0x424453833b02e2 0x3ac3d640b5827e 0x223441c88670e7e 0x4245de80b50556) (w 0x34456a40eb827e 0x2ddc139891882b7 0x96c542813f114e 0x1eac3ca834304de))) (q (q (w 0x1940758ac5029a 0x2ef405a82930b92 0x2ec20a6c13f0212 0x1eac39e800705be) (w 0x2ef40a6816b030e 0x17c421881070526 0x172409f8109114e 0x13dc096414d816a)) (q (w 0x19412b80ea825b 0xcc450f40eb829a 0x18142a782dd0e2e 0x13244a2817d165a) (w 0x2d641a089bb0c4a 0x2d40a680eb030e 0xb8434840b58212 0x2b143b940eb8c4a))))) (q (q (q (q (w 0x295403282e10f1a 0x19605a810901d6 0x2d606880bf0df1 0x1f441708b8b0f25) (w 0xb8c44f88a705be 0xcec318813f00ca 0xb8c44f88a7134e 0x14aa032c13f00ca)) (q (w 0xc244a340eb86fe 0xda422741098512 0x10141f6413f86ce 0x5244cb414d87f2) (w 0xa4c16382bc82e3 0xc640a988288423 0x6ec0df82bc84af 0x7840ec837084d3))) (q (q (w 0x9ce2f4813284df 0x1a2209fc0ed027d 0xaf630586110476 0x1c8216cc45f0d15) (w 0xc1601580c303b2 0x1f54198c1c716d1 0x23e2182c305067f 0xd0630286010bd2)) (q (w 0xeae3dc8b0514c1 0x2da1f7c2e91429 0x2e443b240b78972 0x102e47385988813) (w 0x13de136825911a5 0x151605f88e70e41 0x159e1448b1f07c5 0x5544d280490219)))) (q (q (q (w 0x1fcc15a894703d6 0x5560768415089e 0x1512228c4510719 0x177c58a454581a2) (w 0x16ee18d85248b27 0x111a2fdc26d040d 0x3400a836d06e2 0x2cda318c3bd002e)) (q (w 0x9942cb464b81da 0x1fac177877684cb 0x19341748b788c9b 0x1c5c17a87488c9b) (w 0x2b423a46898e3e 0x54407941138226 0x1520a8c2b50562 0x7842954055804a))) (q (q (w 0x9b432a44758706 0x121c4ba469184b2 0x7240e788ae890f 0x47408a8458839f) (w 0x2d8406a87d4822b 0x4a40d78aa68d37 0xaac086898b0e42 0xb44027890501a2)) (q (w 0x2fc063849d0eb2 0x1a6c409881d0a8a 0x15164068b610faa 0x1a6e11182251451) (w 0x1b16213856f06e1 0x2a42363c83f1085 0x15dc1fc86f5024a 0x16442cb8097028e))))))) (q (q (q (q (w 0x4960328111021a 0x1b16212843f0d89 0x2e12374c62b1571 0x127c47d473d8be2) (w 0x13ac190853a9017 0x1a8c366864f0c6e 0x3a400f83c106f6 0x142c40583930126)) (q (w 0x42c46f8a83130e 0x24e24f85bd0222 0x5b6074816d0215 0x269435681eb0df5) (w 0x10741f1437b8712 0x10c1bd844f0b4a 0x2a340b68931021a 0x2d0a1bdc0ed0b7a))) (q (q (w 0x52c36f439382ee 0xf06074810b14be 0x18fc091c1231449 0x1bd21f1cb250c8a) (w 0x267c30684dd145a 0x14ee2e98b1f0636 0x16f429d84a113c9 0x1b362ef88d48a77)) (q (w 0x1a7a239c32108e5 0x156442346fb84c2 0x175c24985f4904f 0x20ee1b989128baf) (w 0x165241fc2590cf1 0xecc0b786f5057a 0x1a0c26f84a30a1a 0x208a1d9c4011272)))) (q (q (q (w 0x28b459284a38cb2 0x9b42cb4843963e 0x23c1cc4407880e 0x222e0578486908f) (w 0x273a45ec0170439 0xfc01e860b0ae2 0x1c2c0c1874091ab 0x23860088009001e)) (q (w 0x1bfa47cc9bf0c19 0x19446c80d505f6 0x28f437182c70e42 0xec0078abb0842) (w 0x1ec01e80110012 0x23ee38d80830102 0x1c5a48ac6a50e81 0x1d2447d891985d2))) (q (q (w 0x2aec1638a3c91f7 0x1aca49ec71b0012 0x3c39082d301aa 0x1c5a169c0110012) (w 0x194383842105ba 0x251638d803d0076 0xec16984211371 0x251446c871b007a)) (q (w 0x4400780090e42 0xb4e03d80830102 0xb4c16082931371 0x1c8438d803d0076) (w 0xb4e008800f0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,8117522243524337016873),(2,8707732492637753811089),(3,8117522243524337041449),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,89070240825456),(17,3136275280045185146885),(18,7969822190145161576581),(19,974901),(20,116561454334093),(27,5369307143),(40,990908476992716924),(41,572019280787808280),(42,7969822190145161576592),(44,1053962173800874068),(45,2150158272886700134573121592303632),(50,5704785945),(51,108312365498509),(52,1126035161471164563),(55,7822234727856382967892),(56,10256772556582583205911),(57,99516675235924),(58,69825498636343),(59,68725987008597),(60,14942214005766452543494),(66,1135035763589218428),(67,9335047891933444989085),(68,508960090381066257),(69,95668115996806),(72,62129654865929),(73,164712784223680807718443140182350380605446),(76,436899745752399889),(77,4169401032363879833612),(82,129756667682949),(90,1144013822027341950),(91,9335106465120168116248),(113,14228693133),(115,1764762774112797123438590556241924),(117,1062978169551364260),(121,10256777031044749778962),(122,10256777044239291965458),(127,74356059178275094559613072),(128,999917328065290387),(129,1468220762892083268),(130,819742003801809042),(132,47833118335001),(137,12215132311),(138,9076766473646994038937),(140,540485287773020192),(145,382836206842617875),(146,1416251145683068098564701825716855093485174790),(147,572024226576678938),(148,53332488216599),(150,77078245363381793302241437),(152,138546988621889),(159,531472589282271257),(161,99516876472360),(162,61026049794084),(166,172883050800909705851671127187664360685574),(167,4686004453566807531547),(168,688330328327437770552456183826),(170,292180146544197145004463169561),(173,6678496062889743712284),(175,116561118470228),(176,77380661420849020523757727),(178,4990007617582793537179848369430674),(179,819754649057902646),(182,30238650376217),(184,34636696854536),(190,12080513089),(193,69826572361793),(198,9224480051020600803506),(202,140754603040958),(213,1008911880453062808),(214,237708971094752496350132379657),(220,572025879401341013),(222,8707917141872414662796),(224,12215214247),(231,17614096554156082120578501895277133830),(233,8264713367052251471937),(237,1139539363417989148),(243,75566940325728392431321220),(246,1324083581899038754),(247,105785658223675876898922526),(251,100067236438178),(254,116559775957057),(262,139650057355329),(263,11543642177),(264,9076667383459068944550),(265,6174761045),(267,105565197139996),(275,1139548160516612181),(277,9298212976966775767068),(278,475422778667898028170589372556),(280,13221142610),(287,4501505487631985008666),(293,139654017663153),(294,140203504746662),(299,52230493741087),(305,99516876472432),(306,508966136890007597),(308,9076653869361651818659),(311,950359038251647110),(312,77077323026175908667465888),(313,1139548705038491794),(314,4501537039771236974642),(319,1148555359906676926),(325,14499438109751106387972),(326,531454995149824019),(327,563017031214661709),(328,4612194978517299175441),(334,75566940577960761782354100),(343,34088551759894),(347,69824827285529),(349,855785096552431766),(350,172883050740072379654446714704344276664326),(353,1053962173263609884),(361,135252816224310),(362,121504424362069),(364,1013430876867567812),(386,117110874611776),(393,1139505824487145557),(394,99516674932764),(395,99517815881848),(398,810710061843882036),(402,6678496064539347533868),(408,1351733),(409,9408947483511224983702),(410,135255903879334),(411,1825580282690812405835944039596036),(414,74357129206533204751736918),(415,105565197213760),(416,1153060607593128099),(422,138548666081304),(433,89070240825411),(437,222108463161378),(438,887298196832829572),(439,109412279795844),(440,950348591616016516),(444,436900847075696665),(445,2454386987185176477888969860915206),(446,1459212463857246212),(447,128657491927237),(450,116561924366468),(452,21878079559),(453,21878194247),(454,1753287),(455,35666890761363059643064389),(457,184663529318694929),(464,89070979194932),(465,17614238565688349308204211445759606790),(466,572024230268117079),(468,14942340130748496445506),(469,475420963065122413234861973529),(470,923326993851793540),(473,21103888037222538919164349475291635718),(474,16911867944),(475,986377388634980484),(476,1058434982672908420),(478,128657491853447),(480,47832447049753),(485,391847256132993049),(486,7121298996998213705881),(487,53327991808008),(489,6641336832673469333552),(493,88515585318937),(495,100064081920067),(496,13758660749),(497,10779522463165412299167766626873185238830771388420),(502,172883050800909704340255580229150282219526),(503,16912842805),(504,1062966073983533188),(505,130300450308140),(507,896269657059958801),(510,2251609938613435822092305500979206),(513,10846928736112460767240),(515,508966138030661649),(516,954846692409614360),(517,959367887847620632),(519,99516675203192),(520,14027423888),(527,887309743919513732),(528,9076622342513851834518),(534,7121267469050499432582),(535,1134990127547097113),(552,14967054535),(554,999917878962077846),(557,138550679355445),(568,4686022498754193219646),(569,4686004481604354170921),(570,129756667748485),(571,609131789255712046175146475545),(573,19607695129203419520865495694713159684),(576,633902378470293652773843484828),(578,1108008118578200754),(579,14966546578),(593,2292152471574858675216783537020944),(596,1157564205408059488),(598,64080189707046046227693714),(599,5704917069),(600,53332153114653),(605,29140413947945),(614,77682560577619534917410966),(619,11602052057228968861758113787050688795630916206598),(624,2150175607069896720337866078683142),(626,2576128491667288936085706539925510),(627,999917878962176150),(628,12913153249393756520478),(629,12913288357382577635358),(635,18777495598732707710884511605890203654),(637,1008928926708973726),(638,5152341173534742342002605238239382),(640,6678527593585029709868),(647,508960090381090833),(648,141304291393633),(655,8523808833),(657,972895731106103391),(658,65289927304967419196850231),(669,21104030033901641181582688402515632134),(673,1058441031262027910),(674,9298023790596242014249),(675,77380587633872727027957938),(677,328801260268757017),(687,4169292959168036372505),(691,19607695129201303384059735593275490308),(695,981892482517467299),(700,138551350525981),(701,9335043413075513671724),(702,8523276310),(703,1648386740300103726),(706,139654017663150),(707,38387748713332559537995867),(713,69826908110903),(716,959366237305110552),(717,950324398870159430),(718,1582208708279871308746537518120969),(721,9298154421375527026716),(731,7933059319031923941522),(733,7969961829219655663671),(735,572010484829167686),(747,68726725288027),(750,38387933104198907553398812),(752,1126035161202704531),(753,205521622862499596563317391364),(764,1139548709199741141),(765,508929300431511560),(776,69826371108926),(777,5704810547),(779,9445872513896182890549),(783,1153061708313116862),(784,869299743725060230),(792,8634067138275356352716),(793,104465886896151),(794,436896996301971481),(795,14352044320389790793794),(796,14499438098204019703812),(797,71334445515386897232633881),(798,1067472971340554304),(799,14647012050793696116740),(800,14794586003383372529668),(801,14794766178158820032578),(802,14610172612439680614406),(803,15089733908562725355524),(804,15089787958356128956422),(805,391848905400557593),(806,16912908444),(807,14351918195407746891782),(808,14462598659850004201478),(809,436879402505281544),(810,14794640053176776130566),(811,4169401060404647960605),(812,387348603703902224),(814,3252503),(816,3350807),(817,1153027620230922289),(818,3219739),(819,10883876259756947587076),(821,4169292948172920094745),(822,1139548708125474840),(824,247724370804678691),(826,3350817),(827,140754468692181),(828,508967237542551600),(829,11990680904179520684036),(830,1582191373794258791636246970105860),(832,90168342978645),(833,4685981954812607651913),(835,572022031244836955),(836,138551351476359),(837,990910679707459780),(839,117655663714383),(840,121198982731834944844447750),(841,138548934615068),(842,163423802844805316831514509316),(843,99516876472440),(844,7584186447),(845,490932494578032665),(846,74356907868128918665347224),(847,216197523877076997),(848,3286111874179291240596150509764612),(850,508960090515644448),(851,3252549),(852,633883637574137179581516587142),(853,116004986986525),(855,3252551),(856,3285319),(857,729668911339962433),(859,1053962173263577112),(860,8264956585625143771232),(861,34155733401252738070028296),(862,2150173130585465956269840052797468),(863,188188649182078803550041849860),(864,15053020595190753755202),(866,7859263330040406917252),(867,12961311734123777020668210853762367492),(868,1416249784221313715604778705854924835998793734),(869,218260172464162),(870,69826907979831),(871,2515256504055474295104290727002118),(872,1004372544080232510),(873,572022030372397118),(874,529890325310404170320494034966),(875,3187055),(879,423386197889835030),(881,89070643503128),(882,14499618272979467206722),(883,3285357),(884,1139548159779446977),(886,89070240825416),(887,774708206148550700),(888,122105640140007374858846224),(889,89070240825384),(890,2576145827663652890332513010057222),(892,1144003375592931454),(893,508931499656159237),(895,729668911339962396),(896,963859390498111574),(897,810737003167514676),(901,954852191243370580),(902,117110136389744),(912,864780198695960640),(914,14161641669),(918,65973986369577),(920,1139532766214004890),(922,19042611016973841802141704),(923,117655663714311),(926,77682819093261286949191721),(929,1153060607593128056),(942,729666712316706840),(945,129205771018404),(959,819744202422255670),(962,968375087236694163),(975,89070240825464),(978,1062966072104558756),(990,1134996176338190460),(993,108307264643080),(1004,1008895386771816544),(1007,139105066909816),(1017,423386199433338905),(1020,16912416821),(1029,436895898468065305),(1032,982952199622686833986763005958),(1041,4169401049959085973529),(1043,563012081197359145),(1044,34088551882774),(1045,105563317248024),(1047,2150173129678439523142843855552528),(1049,8523276326),(1051,11544002625),(1053,139103992840261),(1055,4169459609948582699049),(1057,292188005004809558153851379737),(1059,360328107061944337),(1061,9372085528807870210174),(1070,77078356066362032257179798),(1072,628947897159993720095179522198),(1074,1148524020670529670),(1076,25994856929566480065085456),(1078,869292046472691846),(1080,77378373727311667429376134),(1082,584378428746742609997659922589),(1093,1826971),(1104,8052280037359399938320097612021766),(1105,508960089374457885),(1106,1582191373794627758048966672064521),(1107,139105066270805),(1108,37480611550194927575646236),(1109,869290396399935622),(1110,10404346509172259651611),(1111,2150158270771006118228631549427716),(1112,105565935550609),(1113,140754468954238),(1114,77077212341178725563400278),(1115,172883715414947215111058485853499808677894),(1116,77380661164109754017226886),(1117,35665341045682192544636950),(1118,1053962173263757483),(1119,1139548160517644445),(1120,16980598910),(1121,572010485164728352),(1122,67103352950441142543147160),(1123,137453383598258),(1124,436900846606229533),(1125,1157564200911495232),(1126,9076770979996407218326),(1127,140204713017537),(1128,1148557007496159389),(1129,2150158270771006118235229424582662),(1130,6752116386754567520350),(1131,1157564200911634496),(1132,954858789118541908),(1133,140754468946093),(1134,27204003916433218269806615),(1135,53332018757661),(1136,116557293281345),(1137,74356059173770395689205907),(1138,5839167556),(1139,12349513891),(1140,16912908353),(1141,7859128216003735076892),(1142,3691421732),(1143,1053963823134769180),(1144,1153060609605869661),(1145,101167217877155),(1146,1135012669414613016),(1147,563003285440167968),(1148,74356243564620248546983998),(1149,138554974986294),(1150,572024229395619902),(1151,1139539363417989216),(1152,9408979025751650787518),(1153,9408708773487305965718),(1154,50583239729157),(1155,1008923426667380832),(1156,391847256133115929),(1157,1582191373794258791633498526580740),(1158,4686004453566807547935),(1159,40136872591377),(1160,128657491853424),(1161,139103993102500),(1162,608039282317795360),(1163,508966138030718993),(1164,12080701565),(1165,1744450650320982405170890815881220),(1166,866596112242180292797012377630),(1167,990912329042010308),(1168,3579091706258489786385),(1169,1062971022390223012),(1170,128657491853432),(1171,7932928714643804045465),(1172,508960089106333704),(1173,135255903486023),(1174,135251071197255),(1175,74355062734282909073047600),(1176,40134926082070),(1177,1459212463857246217),(1178,6174728277),(1179,15704875175),(1180,572010485097562141),(1181,68725584339012),(1182,1107991623353032758),(1183,12885926000),(1184,117111747092643),(1185,164709626901468338884109904176167998504964),(1187,391847256133091353),(1188,40134926139417),(1189,140204712665261),(1190,15839035461),(1191,15838257189),(1192,14647129172423903354886),(1193,140754468700365),(1194,13221199957),(1195,9335106465120168443968),(1196,436889298781052953),(1197,11073396786),(1198,7932955736791659724953),(1199,91812442480676),(1200,436901396898586646),(1201,7969961829224420925593),(1202,14610298737421724516418),(1203,139650191532151),(1204,1139539363417227292),(1205,508960090381426720),(1206,328798509677649945),(1207,508960090515800137),(1208,563017031214604365),(1209,8707786535833684967581),(1211,9261256434031359631513),(1212,108306794856456),(1213,50583239565348),(1214,90168342880341),(1215,738659066553532501),(1216,508960089106317320),(1217,4169401049958951755801),(1218,1582191373794443236556237485244420),(1219,8255144021),(1220,90168342839381),(1221,68725986992210),(1222,436889300727308305),(1223,14757827656764711682078),(1224,139104999932013),(1225,9076653868811560337447),(1226,9445881500200824635436),(1228,140204511477938),(1229,30238247641096),(1230,47832447000584),(1231,572025880072405054),(1233,508966138030923824),(1234,324298208920715280),(1236,9076793500193768792262),(1237,50583374045252),(1238,68726725247061),(1239,819684822552518693),(1241,508967237542289425),(1242,139648446742653),(1243,129755526897837),(1244,810737003167514689),(1245,12081004609),(1246,1582186419313723367543556622385158),(1248,130856313733286),(1249,7969885235041178214486),(1250,76473192162263870943240276),(1251,9371774751291959558270),(1252,69827377856604),(1253,9408965512751395758175),(1254,139104127500408),(1256,774687862700204076),(1257,8670771450496058425507),(1258,563003285439946788),(1259,34088551882790),(1260,563017030879158357),(1262,129204428841123),(1263,1724197956718882512015388124954628),(1264,100063746375747),(1265,137453047832754),(1267,68725315903517),(1268,1744450644276205706123557501714436),(1269,7583948848),(1270,14831755346),(1271,101167352012950),(1272,6174711875),(1274,743134073912107033),(1275,117110136389752),(1276,99516675235952),(1277,314460346467187013344116736004),(1278,140754468700333),(1279,130299711848496),(1280,1053962173263740972),(1283,2150098839976533167854894152990724),(1284,9335047913369357680668),(1285,12081004669),(1286,1008905833205727260),(1287,9297974263098257735804),(1288,47832917008409),(1289,128657491853384),(1291,16912908460),(1292,105563586273344),(1293,571987392601645097),(1294,1053962173263904832),(1295,1053962173263806516),(1296,6174711827),(1297,139104999809181),(1299,1582191373794443268086383283216388),(1300,328789163828871193),(1301,540485284350107673),(1302,53329065615377),(1303,2576128492272046993798200480104454),(1304,27223612566436468823339090857851767654379073798162),(1305,69826907463705),(1307,1148557009979408577),(1308,9408979009256828158037),(1309,237708969987889299084955287558),(1313,1008859095840792585),(1314,123314344747336099095494722),(1315,138550545711149),(1316,116559172567192),(1317,139654889193537),(1319,9335119983066211516460),(1321,1053962173263822902),(1322,1008892082800304153),(1323,10133643272),(1324,609122116668432877093686288392),(1325,123159866671191),(1326,1139541012483833908),(1329,204807),(1330,10967185769380489306516867143272808452),(1331,98966516015132),(1332,508936997617082376),(1333,16980467932),(1334,12886352031),(1336,101167217918125),(1337,869295345544609965),(1338,106115154485421),(1339,72241139578356694281363497),(1340,137455463710867),(1341,128657491853352),(1342,69826907463703),(1343,12886179893),(1344,77682560577619534917451926),(1345,6510305365),(1347,138548666179608),(1348,135253218680871),(1349,141300130111585),(1350,22541934731281),(1351,696387),(1352,1947304459941199242945950717706246),(1353,119311239938145),(1354,75566940505900969258008739),(1355,69826908135471),(1356,202684525636100104),(1357,69826908004383),(1358,508960090515742797),(1359,1926992330709070757955680631570436),(1360,69827176611919),(1361,1067472970535247924),(1362,572024230804463647),(1363,25692736069540179337207812),(1364,436889300727177233),(1365,6376087637),(1366,5704925261),(1367,139104127500400),(1370,139104999932077),(1374,6510313551),(1375,1157564205408174192),(1376,1157564200911765568),(1378,508942496181854240),(1379,12913153249393488076830),(1380,14228750533),(1381,1008905833407053868),(1382,9076626847213796245663),(1383,98966516015156),(1384,328785315336847385),(1385,310774765319299077),(1387,6510207008),(1388,869295345543512092),(1389,1108004270019068039),(1390,4686022498755535527998),(1391,139104126631980),(1392,22542136057861),(1393,436889300592893960),(1394,9408947469215358951590),(1396,99516675235864),(1397,76776124651994073097543806),(1398,1724197950976484900374946167070729),(1399,98966247579672),(1400,9445872506202085826686),(1401,12885884981),(1402,386269332112014665571836854288),(1403,172882219932017626141809767078320173989894),(1404,91820294275113),(1405,508966134742261777),(1407,139101375668387),(1408,106115154485412),(1409,118479416146543790589607942),(1410,864785694038827049),(1411,819754096349077556),(1412,508966134272499729),(1414,831924723608161131886698168329),(1415,531454995955179542),(1416,1153060608667132061),(1417,4686022464116690862106),(1419,23576045938032255156076560),(1420,26391030816776),(1421,40134926131225),(1422,4685981954812271992864),(1423,64874877280281),(1424,140754468946155),(1425,959365687549337652),(1426,64874877411369),(1427,76473192162267170082291764),(1428,97314363244624),(1429,100617327509624),(1431,14027366544),(1432,1144042962843959422),(1433,508960089106333764),(1434,1153060609606901933),(1436,15839297573),(1437,382846105198592005),(1438,119988322805682997972582406),(1439,237708063293524588113074257929),(1440,7822140146764233809961),(1442,436871705521209361),(1443,572024230804963375),(1444,6494042138999314997388),(1445,14160724053),(1446,828762399142289462),(1447,163424407381511107640194809860),(1448,636367678935053049598718189609),(1449,139102919172253),(1450,140754468946125),(1451,138551351476288),(1453,123151745294385),(1454,98960409002033),(1455,12027714032506381869073),(1456,16913006645),(1457,508967238280945737),(1458,83015275585544),(1459,1139548159443837101),(1460,434212),(1461,9335119983066211352600),(1462,963840147165290563),(1463,1053962173935091798),(1464,4169292952571235082265),(1465,116561118134325),(1466,123155772080181),(1467,1139548158436941981),(1469,144295842330118957532919670712743565238278),(1470,123616244075262640916799494),(1471,1053965472738410592),(1472,74355727132375418844422291),(1473,53328260309000),(1475,990908476455616545),(1476,138552692867125),(1478,76473782453573926408921132),(1479,9408978994412817670278),(1481,9408979023553500029150),(1482,16911966248),(1483,828761847708721180),(1484,1139548710139240645),(1485,1144014371111755800),(1486,4169459609948582846505),(1487,141304157175905),(1488,1008895387510186080),(1489,138546988892239),(1490,130306758606892),(1491,1648386740300128302),(1492,869290396399902854),(1493,4161200135),(1494,828761848849571952),(1495,100617461899292),(1499,9371513505126418186272),(1503,1135007169977524287),(1505,7822140146764435136553),(1507,1153060609606762608),(1509,702623121031209042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1426f85b30679 0x3c31583490fb2 0xf400880090076 0xef219ec4d9007e) (w 0xcf42ff8b110bce 0x9c2b58b5311aa 0x2cd425e83bc867b 0x23e21a4cb770c02)) (q (w 0x1bfc19e82bb060e 0x177c17282e70dde 0x44004803b001e 0x23ec38d803f007a) (w 0xb4c49e8717004e 0xd241728712867b 0x189c2f2893d0e2e 0x2400786f911f6))) (q (q (w 0xcf619e82d30022 0xcf41a4c2e70dfd 0x3c169893d0e2e 0x1c6c2e680110012) (w 0xec2e588cc85a7 0x3241a4433d807e 0x1c5c0088009001e 0xb4c2de86cc8e37)) (q (w 0x1c6e067871a91ab 0x136449a84550e71 0xe8437f88c9093e 0x1f6401f803b0e42) (w 0x3c004871b0e16 0x142a47dc29f0022 0xfc01d89351386 0x66c37f849f127b)))) (q (q (q (w 0x23ec166811f02d6 0x1c2c3ec80390076 0x4400780090e36 0x25164dc872091f7) (w 0x1c6c47d80df0336 0x25d6008800f0012 0x74c5528b471379 0x171c284874d012e)) (q (w 0x104c22a811509b2 0x24d421b89870e72 0xfc397802f127a 0x1c2c08387d90b7a) (w 0x4d408f82d30022 0xe401d897501be 0x2438d88fb001e 0x8744b983bc822b))) (q (q (w 0x1bbc5358b530ad6 0x24007870f039a 0x74e0e380830022 0x454247849d0e92) (w 0x23ec38b80df11da 0x1f64169871b0e16 0x37e0088009001e 0x4563f980ed12c1)) (q (w 0x16ac2d78a3710c1 0x1c6e040803f0076 0x23b400e81b10d41 0xad412080730e2e) (w 0x113436f85a5083a 0x42c37f808f0a06 0x18d41e08115021a 0x44004800f01da))))) (q (q (q (q (w 0x2b6a281c2d30b7a 0x1c7c3a4871b0b96 0xcf43858065093a 0x44004800f0fb2) (w 0x140c39c471b891e 0x2400787d90e36 0x140e00880df0dc6 0x1d021dec5630779)) (q (w 0x106c1d283fd0ae6 0xc8c284844d0b3e 0x904391802f09be 0x24240768281056a) (w 0x1c2a1fec2d30b7a 0x233422c841b9696 0x44004803b001e 0xcf439c471b807e))) (q (q (w 0x3c3ec874d07fa 0x4406f86e30012 0x171c38d433d8a06 0xb5c20e80aa87fb) (w 0x6c4047801d0d42 0xad4086810b0482 0x1ce407683c11212 0xa04476833d07fa)) (q (w 0x24007871701ba 0x16f400880df0dc6 0x1bfa00ec50305a6 0x3c31a893500e6) (w 0x2ae16980110012 0x3c466841b0d39 0xfc00880090076 0x1d3206ec2d30556)))) (q (q (q (w 0x136406e85c711aa 0x74055873908aa 0x3c3ec803f0076 0x4406f86e30012) (w 0x614490401d8a06 0x74224846a8157 0x1964411874081bb 0x1f640b981850e1e)) (q (w 0x1ca4004800f0022 0x2344174874881bf 0x90406f41b18e3e 0xb4c2de82b3056a) (w 0x37e00886e301ba 0xb4c0d8831b0e99 0x1cbc0e8890a8363 0x275c38782d30e46))) (q (q (w 0x1bfc0c381850362 0x2400787d902f6 0x4437180df11da 0x37e00e846d05a6) (w 0x11b20c3c1dd0ec5 0x1bfc06f871701aa 0x2400787d902f6 0x37e00886e3003a)) (q (w 0x172c22e84d91229 0x3c3ec803f0076 0x37c21180110012 0x37606e87390e52) (w 0x1be206fc5c708b9 0x44004800f1472 0x18642d985468363 0x171c31388b508ba)))))) (q (q (q (q (q (w 0xec00786f9114e 0x1ce401f80110012 0x7406e846c8483 0x1b3206ec2d30512) (w 0x33c06e42d789be 0x23bc2f28ab4867b 0x934179868905ea 0xfc01e82f10dde)) (q (w 0x24390833d0e2e 0x16f40008011001e 0x2462126c0dd05a6 0xb5c3a643c1867a) (w 0x1f641a482d311a2 0x1ce40088009001e 0x1c5c00e80dd08c2 0x93416985bd067a))) (q (q (w 0x72126c3c10e92 0xe8200ec24d14b6 0x15ac1f842d78022 0x74c0e684d10dde) (w 0x3c004824d0e1e 0xb5c47681c70022 0x4437f82d301ba 0x27620e9c009001e)) (q (w 0xba416b433d8b42 0x37437f81d30e92 0x74e008800f0012 0x93438587d911be) (w 0xe86008800f0012 0x104c20a80df0e71 0x10dc06fc03f0076 0x1c8400088c909b2)))) (q (q (q (w 0x127c06e82d30b7a 0x93438587d903a6 0xf06008800f0012 0x22bc32f81e902a1) (w 0x1c8c397802f0c86 0xbac389415185a6 0xb340e982a903ba 0x13521fec3c101ba)) (q (w 0x6c446784f507ba 0x117426c86cd0df2 0x1c2c169803f0076 0xf76008800f0012) (w 0x1d241ee801d0e71 0xff42d685b305de 0xf0412681d3026a 0x270200ec2d30b7a))) (q (q (w 0x544299894b0b0a 0x1bbc394870f06ea 0x1ce417e87490042 0x28841808a8311da) (w 0x7438b82810962 0x16f4041803f007a 0x127c06e810705a6 0x93438587d903a6)) (q (w 0xe84008800f0012 0x15f40d8401d8782 0x279c21b8749091e 0x8620a82d301da) (w 0x18ac303833906b5 0x279c24787490362 0xaac0418081086e 0x69c166841505a6))))) (q (q (q (q (w 0x860108707003a 0x3b439489310e1d 0xb4c14f82d70dc6 0x3c00880210dfe) (w 0xf5c20840218012 0x241718720807b 0x3760108011001e 0x18045aa84b50779)) (q (w 0x1be445386250bfe 0x440078009003a 0x1d0206ec0dd0e92 0x1c8403280dd00a6) (w 0x44004800f0042 0x1be427882408043 0x1ce40088009001e 0x1954546870e81bb))) (q (q (w 0x20cc1218ac70dba 0xbc00886e3163e 0x1b342c984ff0e5e 0x84177874901ba) (w 0x54616985bd003a 0x13640a8846308a9 0xbbc3a480dd0d9a 0xb4c2de803f0076)) (q (w 0x3760108739003a 0x118c0d382cd023d 0xe6a01cc0390076 0x444372809706ea) (w 0x1ca416d804b0a82 0x1b7433286550256 0x39455582430db2 0x1b3418d8593158e)))) (q (q (q (w 0xa2458f857d1066 0x177416985bd005e 0x7427f872f0e46 0x8439c80390dc6) (w 0x1c7c00880dd003a 0x50401e8270805f 0x22d421b8133091e 0xbc37c84f101be)) (q (w 0x8439c808100f6 0x37437f801d0342 0x1c7c004800f0022 0x13c4470874c805f) (w 0x194383846308aa 0x10c40108739005e 0x8600e803f0076 0x171c26c86cd0e99))) (q (q (w 0x108c22f8adb08aa 0xb4c2de803f0076 0x20401088d9003a 0x1bfa017c07b0106) (w 0x44004800f05de 0xe6008802100e6 0x18ac374857d1165 0x1b8c07680390e92)) (q (w 0xb4c008871f019e 0x20401088d9003a 0xbc39c807b0106 0xbc08487388073) (w 0x1c1a017c03905a6 0x8446c802f019e 0x86041808100f6 0x1bbc31584c913f9))))))) (q (q (q (q (q (q (w 0xba438f82e50e92 0x8438b801d05ba 0xd240088009001e 0x1c5c0088009001e) (w 0x125c10940098042 0x462c28530801f 0x1d1200ec5b90a3d 0x136430a40098012)) (q (w 0x14c4380845d0ae2 0x15f44a381e501c2 0xa241b8836f1066 0x8600485df0636) (w 0x13f2017c16508b1 0x173c4b180fd08c6 0xee03986b28073 0x13fc23288ff0c61))) (q (q (w 0x2514032803a807f 0x60c00c403b8676 0x74000803f0e16 0xeb41db83b90c0e) (w 0x2401d875d0676 0xb34010875c803b 0x16e458082a90efe 0x16a42d8801d0e42)) (q (w 0x138c552850a807f 0xce019891a80f7 0x2a3402786c70219 0x20e26082d88103) (w 0x2192045c0090115 0x2431040dd8012 0x42600483ac81bf 0xee20a8c00906e1)))) (q (q (q (w 0x241db41658012 0x74e004836c8363 0x21c2109c00910d9 0x240f342418012) (w 0x936004842c83cf 0x107a138c0090a85 0x2445542d38012 0xb6600486a885af)) (q (w 0x2ea219cc0091171 0x245c743498012 0x9be004826e86db 0x2442004c0090d89) (w 0x231a1b8c4cb0972 0x88410343a18846 0x2ec00c4221840a 0x27c04543ad8196))) (q (q (w 0xede1ad824902b2 0x2c445a985e716fd 0x1f243c5856b11b6 0xaea1dcc2e505ce) (w 0x24c442843bd81f2 0xe6c20284d68783 0x15ac295837310a2 0x23b40e381fb05ce)) (q (w 0x20cc18d86cd04ae 0x224439d883510c6 0xb943e48027152e 0xe1c4bc43d7911e) (w 0x15c4298852b10a2 0xff630683dd8b9a 0xf3415d80f90425 0x25c367441b8596))))) (q (q (q (q (w 0x165420d87690222 0xff418f83dd0c16 0x1cec0f281f903f6 0x37c0138a970bbe) (w 0x71c173878b000a 0xb943e488910ad6 0x1b3a0fcc3d70ffe 0x183418f8aed0bf6)) (q (w 0x177c39d88630c16 0x1da41738027152e 0xff452183dc87fb 0x1406f841b0ed2) (w 0x15ac0e382e70f16 0x1ffc17287c91122 0x8c2002c1f907ae 0xf042958a7d154e))) (q (q (w 0x72c0e383d7004e 0xb943e4856b03a2 0x7cc5d041f99122 0x1e2c00281f90ed2) (w 0xf5c3ff881705ce 0x12a43d582830542 0x224416e881711ae 0xb64120400590f2)) (q (w 0x141dc889083f3 0x58c0ac835c800b 0x71c0754159820a 0xa8447f86030bd2) (w 0x22fc5ba41638506 0x58e2b581630bce 0x1734118c2990b69 0x7b4072866685b3)))) (q (q (q (w 0x26120f6c8330afa 0x5de088810d02ee 0x15ac2958b991569 0x22440b180048773) (w 0x1417287c8800b 0x1da45148850800b 0x3740b0808a82c7 0x1f9406586b882c3)) (q (w 0xc441a143c1800a 0x23cc1e0425b84b6 0xc4600287e50592 0x28ec2ca892d0731) (w 0x7942e28147167e 0xd0c59282b10566 0x218c144830905c2 0x41c3d588510e76))) (q (q (w 0x16f40008b5b111a 0x1f2419d83110ffe 0x2954088400185be 0x194027887901aa) (w 0x1f9442880010ed2 0x220a000c7ab000a 0x20d443183a106f6 0xb1c47343118e76)) (q (w 0x205c00287e5120e 0xc443c5437b8002 0x1da4483829501aa 0x1eac00287e5019e) (w 0x23fa188c37b0ffe 0xdee30085ff0ac6 0x1f9448382a711cd 0x23fc4a943d7800a)))))) (q (q (q (q (q (w 0x22442f385e916fe 0x17dc07543dd8622 0x17a42f383d707ba 0x2d42075c8910622) (w 0x9840b14311859a 0x71c4738acb0782 0x3ac30283110552 0x205c30185b10f56)) (q (w 0x224400287e50002 0x224451c889282c7 0x3ac43c8001102e 0x22442b4816287af) (w 0x17a4188860082c7 0xb3447383c087bb 0x4921e0c0050fca 0x1cec41a8863009e))) (q (q (w 0x494257882e824b 0x165c41a8863151a 0x2832092c5910ae6 0x4941ee83fd91ce) (w 0x1f2413083c10ed2 0x17a43018ab50a9e 0x1eac5358b7f08de 0x143f28001102e)) (q (w 0xf5c07588791122 0xf0440b412582c6 0x235c24041638002 0x22440008893114e) (w 0x1f921e0c0eb10f2 0x1f2418980051596 0x21e4092848f1122 0x1a7c1f1431381d6)))) (q (q (q (w 0x16f4546816d0ce2 0xf5e39d883510c6 0xb1c5808af90f09 0x24d444183d70ffe) (w 0x123c00088170f16 0x1da40758879024a 0x1eac189826102c6 0x1f9405f80050fca)) (q (w 0x242c2b343d7800a 0x16f410082090092 0xffc4fd43dd8d3e 0x105c457855b0b2e) (w 0xdcc46784351126 0xf740e389130ac6 0x218c338869f1442 0x440b873b106a))) (q (q (w 0x1da40758879091e 0x1eac189826102c6 0x134425e8b7f0a66 0xff21eec1251122) (w 0x4d41ee87ff058e 0x143f28001102e 0xc1c58183c087bb 0x288421b85e30c72)) (q (w 0x220c54686710d3e 0x1e2c25687ff126a 0xc4c13083d707ba 0x49424781630ed2) (w 0x1f9439d883510c6 0x440b87ab000a 0x223c44680eb10f2 0x1607c80548003))))) (q (q (q (q (w 0x3ae3e482ed0001 0x3e62e281f315c9 0x2d22092c29b1701 0x5820b1c2d70276) (w 0xb8c00041618bda 0xf06177878a8627 0x25fa1a7c34f02c5 0x28341a78003091e)) (q (w 0xff43c585d90f56 0x4447887905de 0x205c10f8acb01d6 0x1e2c06380eb0626) (w 0x2075c00105de 0x3ac3f2831385d2 0x3ac06a83c081d7 0x600083130fca))) (q (q (w 0x9cc045809f0281 0x9ce33d837c81d7 0xd72189c04f0731 0x9ac40781a70c52) (w 0xc1c43389eb04a2 0x38407e87f71052 0x217c21184f109ce 0x217c2cd8446869f)) (q (w 0xf9c23280830982 0x3243c1408387d2 0x4de2848ad7026e 0x9c5d180830002) (w 0x4da041c3e907ca 0x9ca09bc3e907ca 0x169420e82a10396 0x4232834f0896)))) (q (q (q (w 0x10c40418873026e 0xe7439583e907ce 0x20e0138373104a 0x1fda09bc2e910dd) (w 0x217407080fd1052 0x24045c98307049e 0x172c43988a709e2 0x93c2ef8aa0849f)) (q (w 0xa8209bc027026e 0x219c2d0867903fe 0x4dc00083eb1542 0x11c041885b0d1e) (w 0xc4c3b08399072a 0x7fe01383e507ce 0x163c28488cb11e1 0xf944538867173a))) (q (q (w 0x2af2127c3e907d6 0x7fc127886f093a 0x216c34781370002 0xe641ca80470106) (w 0xf9401383130ec2 0x2041c7a307ce 0x68400041378c56 0x7fe31480008343)) (q (w 0x2127c6250001 0x119400042738982 0xe762648000869f 0x20cfc19f0001) (w 0x131400043c18986 0xf76263800087af 0x21f1c4bf0001 0x13bc00043e989e2)))))))) (q (q (q (q (q (q (q (w 0xff6279800087d7 0x21ffc5130001 0x118c000440d881a 0x107e28a80008837) (w 0x2216c45f0001 0x12cc00041a7834e 0x118e25a800088bf 0x2232c4b70001)) (q (w 0x664000446d89da 0x65e0cb80008333 0x20c9c1930001 0x69400041a98352) (w 0x12062908000834b 0x2254c5170001 0x147400044ad8a36 0x628c8000895f))) (q (q (w 0x6aa259c4ff09f5 0x13fc23541ab89fe 0x12d627f84d288d7 0x119a25bc4ff09a9) (w 0x13fc316446789fe 0x13061398a08897f 0x164a261c5c10d99 0x17040a744c58b82)) (q (w 0x11ce2e08472829f 0x1492263c1491219 0x170401044c98b82 0x24e0bd80928043) (w 0x219c4f5826b0f45 0x2a842dc886a89a7 0x1a6443344d58bbe 0x21cc2f285ff0a9e)))) (q (q (q (w 0x134c46544d789aa 0x1812269c4d509ae 0x28425444d587ae 0x69c08f40a1895a) (w 0x1f042a789b6823f 0xe54413869906e6 0x134c43783e707ca 0x1e8c43380830fba)) (q (w 0x1943dc40839092 0x85404543e58ea6 0x17940438ab487cf 0x1dc40ea82e30ede) (w 0x10c403284090eba 0x31c1f280bf01a2 0x29b404f83e689a7 0xf9e2458132813f))) (q (q (w 0x924119805d04f9 0x50210cc9d30432 0x5c1f08973013e 0x29b41f3821904fb) (w 0x135e4ee887487cf 0x29b410c813304f9 0x9f614a81d509ae 0x9f410c83d9002d)) (q (w 0xa540ea852b09ae 0x153c05f80d10e42 0xebc21883f08433 0x1c840ea854f0432) (w 0x8ca10cc0bf01a2 0x27e09d8235013e 0x9f6244848b0b69 0x8b21f8c4830909))))) (q (q (q (q (w 0x64c0cf808b042a 0xc40d413b8276 0x262c232813b033f 0x10c420a8b53103a) (w 0x1c8414a81d5018e 0x8b63cd80bf01a2 0x67e23280c7033d 0x1e6a241c5f100a1)) (q (w 0x21c241419f833e 0x10c40cf8545010f 0x34439081d5018e 0x1e6a0cfc79b017e) (w 0x13d428844838a8a 0x120c1a085e9091a 0x4ec09c813d0852 0x7541168815033e))) (q (q (w 0x2fc0688721052a 0x75431e809e8273 0x4e405f80d10e42 0x10c416a8002813f) (w 0x21c40e881b0273 0x31c2188219013e 0x2fc068872103aa 0x31c1f284d30f36)) (q (w 0x196459d87be810f 0x9dc0b1409f83d6 0xb943df413b85ae 0x1e0406086ed15fe) (w 0x17a41bf852b0056 0xb942bd413d8bce 0x76c09e85690ad6 0x284a09ec5e70bd2)))) (q (q (q (w 0x58e2f385e90ad2 0x280209ec2e70279 0x14ac1dc856905ca 0x17a41bf81db0662) (w 0x720cfc2e70bce 0x287400a8017001a 0x1f6a10cc56903ab 0x14ac0ec813d827a)) (q (w 0x58c2f385e906fe 0x1bb4061813c845b 0x58c295802b045a 0x4f62f385e906fe) (w 0x17a42f3866b1221 0x7740678a010cda 0x4f453d819f143e 0x58e2f385e9038e))) (q (q (w 0x1ed457f8b23159d 0x179c2f4837f05be 0x422116c30505ba 0x184216ac1d90186) (w 0x137c3e985710636 0xe343f189ef0a62 0x1d544bb8461022e 0x6ec3da82611452)) (q (w 0x4f446085a915fe 0x1f9c09b85f9038e 0x8b40cf85290c0a 0xac0b184cb05aa) (w 0x45e2f385e906fe 0x2f43bb89590ea9 0x4dc08b81091646 0xb5409e822d033e)))))) (q (q (q (q (q (w 0x58c26586050056 0x67c3cb41178a52 0xac0b182d5022e 0x2c04010877e822f) (w 0x67c52e80cf0b32 0x5c006801d143a 0x45c2958569002a 0x17a42f385a906fe)) (q (w 0x3401f401d9182 0x17a42f38015002e 0x16c415440219182 0xf9c1708786807f) (w 0x204c16f87c5046a 0xc441f085e90b62 0xb40e9803f0c0a 0x15a429583d9003a))) (q (q (w 0x144400041178042 0x46c187860f09b2 0x16e40328409023a 0x4742dd87ee8003) (w 0xf6c39e411b8592 0x203440a811b0eb2 0xc4408b88e50002 0x17442d7803f0c0a)) (q (w 0xf641b985b90bca 0x842b4852b07a2 0x205208bc8c1003a 0x1d9208dc00111ca) (w 0x139c08d884d1292 0x5ac0d583ff083e 0x16bc30283110e7a 0x2b415485e50ba2)))) (q (q (q (w 0x16c408b80bf0176 0xf441b988c1003a 0x842b4852b07b2 0x45c00e87a6822f) (w 0x1744000879a8237 0x45c1e8801d0bca 0x14ac1ec86050236 0x230401f80210ad2)) (q (w 0xb341a980508003 0x17c401f86050002 0x15a429583d9003a 0x60c0be40018042) (w 0xfe16e87e08043 0x446080218042 0x4c0754117803a 0x8cc5368247043a))) (q (q (w 0x1ee42f38a7f046a 0xf8429583d905ca 0x45c50e87d50ad2 0x3ae00085e90bce) (w 0xe6493852f0071 0x79429885710989 0x14ac2b58a00822f 0x5c00681d305ca)) (q (w 0x46e2f485e7002a 0x1fd44008401125d 0x5a40908b130b52 0xe3407d805508a2) (w 0x14456685310506 0xd2c125820b126e 0x84c13c835506a2 0x16c411a823304a2))))) (q (q (q (q (w 0x2c7202ac5d10b52 0x13c0268659137a 0xe6c04187110f2a 0x100454d8a97072a) (w 0xb9c17287cb0f7e 0xf64302813700aa 0x15a41f0852b06e6 0x17942f385f10236)) (q (w 0xcec00e88c10b72 0x24c43aa405581d6 0x239207dc0e101fa 0x196208dc7e106e6) (w 0x10041ca839b009a 0x4f654b8a9b0243 0x11640b1c41b0ea9 0xe541cd8387009e))) (q (q (w 0x1b420b4c5a90b5e 0xe1c32c845d063e 0xb2c20d811e833f 0xe5c020804f0eaa) (w 0x3ec0b48405033e 0x16bc08d87e3027a 0x1e5c1b985d10b52 0x1062dc87db152e)) (q (w 0x16ec200804f02c5 0xe1c1c68395072e 0x13140f285710a62 0x1e5c02087d31066) (w 0x16e42d485af0fce 0x1f6c1b980eb1182 0x1542f48a5d0a56 0x206a000c01d0002)))) (q (q (q (w 0x446080418a3e 0x18141a9873c80ab 0x1f7c3d7852b07b2 0x15415482cd139a) (w 0x400e85e90b62 0x4f202ac0010fd2 0x4dc21c8415004e 0x206c43e8605112a)) (q (w 0x743d788c10a3e 0x21541ec837300aa 0x1f7c2f489cd0a56 0x15629480018002) (w 0x1f140e3866b10f5 0x1c2c05d876503ba 0x743d381e103b2 0x3ae00e884d0002))) (q (q (w 0x2b4130895f0581 0x16c416386ed0f7e 0x250c10440fb8b52 0xc6c159883303d2) (w 0x1fd4130869f0512 0x20c2dc87270f7e 0x1d7c2dc80fb07be 0x7640f081c710a6)) (q (w 0x2ec37640fb83ba 0x23040ec81e101f6 0x3ee42a87a10002 0x1db4027872d0411) (w 0x1a5c3d787cd0176 0x3ec00081dd038e 0x242c32c8b3a8237 0xacc3b580ed01d2))))))) (q (q (q (q (q (q (w 0x81413188390176 0x16e40e382890636 0x16c4471411f8106 0x98c40081638b52) (w 0x40e3820503ca 0x98400088c1023e 0x1daa08fc25f04a6 0x7640278169875a)) (q (w 0x47e130811f0002 0x8441b783270021 0x80c0f2801182c6 0x71c2f285e70b52) (w 0x67e00081d903c2 0x1392008c5a90021 0x6ae5478415155a 0x6ac38080bb0ecd))) (q (q (w 0x183c2b984d908ba 0x6ae18382b90c1a 0xd6c38083b3026d 0x1d7437f834912ba) (w 0x14bc0d582bf015a 0x2a5c547801103ea 0x13c0268ae902d2 0x16c4163819f0062)) (q (w 0x179c2e885a90b5e 0x40ec81e10bca 0x3ec08d88c10b72 0x802008c08301d6) (w 0x71c1b78167022e 0x1672018c1d903c2 0x183c159820902a6 0x1d6c144831b0402)))) (q (q (q (w 0x20c2dc866b0eae 0x45c514876a822f 0x4401880a70176 0x71c2e885a9023e) (w 0x3ec08d88c10002 0x27c33e401181d6 0x2c7c4a387cb04da 0x58c3db82890636)) (q (w 0x13c514820503ca 0x1bbc05380bb0ea6 0x7840e380110f76 0x16e400081dd03b2) (w 0x3ac07d811b1182 0x4dc26a40118106 0x202c05f87728063 0x1d443d680310802))) (q (q (w 0x4453d81430176 0x17a42f380eb01f6 0x2008c0550002 0x443cb809f8662) (w 0x1d40f489e881d7 0xfb207dc8330afa 0x13743f3845d07ee 0x130c07087e309b2)) (q (w 0x2c942be8a9b00ea 0x1f4c3ed85b90636 0x27c3f487d70e2a 0x16a42d783bf0062) (w 0x3ac00880551182 0x287c4768a52822f 0x71c2f485e7022e 0x287a08bc0110002))))) (q (q (q (q (w 0x71c2f485e716d2 0x4ca08dc0110002 0x67402881410172 0xe43f1411f80fa) (w 0x93403e849f126a 0x16c44ac87550596 0x1f842f285e90b5e 0x17c08f4039803a)) (q (w 0x2d94266405f849a 0x1d5439e804f02d6 0x1ddc2688b1100be 0xc404f87db0072) (w 0x16c42f881170236 0x4402a85e90b52 0x2612008c0eb003a 0x20c4fd40318106))) (q (q (w 0x1560418a268073 0x259202fc0830c89 0x20c327409f8106 0x1e6041807881d7) (w 0x195208bc0830ca1 0x20c324411b8106 0x4ce04186c0823f 0x190a0b1c0830dc9)) (q (w 0x20c31b41698106 0x6ae04183a8833f 0x1af202dc08300b5 0x20c46942038106) (w 0x8b604189de840b 0x2a42123c08308f5 0x20c57b424b8106 0x39e04180e685ab)))) (q (q (q (w 0x19f2182c0830745 0x20c522430f8106 0xcc604188a48623 0x2df21a0c0831379) (w 0x20c57643498106 0xd560418b7a8697 0x22ba1d1c0830b39 0x20c0e743a98106)) (q (w 0xaf604182bc839f 0x13da1d9c0830acd 0x20c34843b98106 0xf860418b1687b7) (w 0x202049c0830125 0x20c0bb40818106 0x230400e80208107 0x5de0c1820e8043))) (q (q (w 0x77400e88c103fa 0x206200ec0210002 0x203400081c70cd6 0x15f453e83a28043) (w 0x1fbc07b842083fb 0x80410481e503fa 0x843ac8819160a 0x16a419f81dd0f72)) (q (w 0x20240538001038e 0x206c084879b0b72 0x17a446081d5101a 0x7600e80110bce) (w 0x1ee4010c2e50fa9 0x7840eac9bb01ef 0x7f6008800103be 0x740ec81d703a9)))))) (q (q (q (q (q (w 0x6000801103fa 0x21fa008c08f0495 0x15644e4401d85c6 0x158c28885fe83ab) (w 0x8262f28a3683fb 0x1b72107c6a7013d 0xa4c4f1433f8d62 0x7d60fa82108747)) (q (w 0x1802002c07d0009 0x6841ae43e78982 0xfde45988da87db 0xffe0cc81a90115) (w 0x7e220fc6590c75 0x4ec03941f9858e 0x17d4063848f0006 0xb8c17788130f0e))) (q (q (w 0x21f40ee85d90f4e 0x1cc2b5887e80e7 0x4ee00085fe80e7 0x31c001442180e6) (w 0xa228c27705ae 0x1ba23dc361059a 0x18c0ee822f042a 0xa9c11a40638f0e)) (q (w 0x18e3c382d700c6 0x18c19c853b1101 0x11ec0d0819b0eca 0x1cc399882d08a2) (w 0x7e43fd85f5091e 0x21fc2ec82ef0f0e 0x57c43d87a70842 0xd62031c42110fe)))) (q (q (q (w 0x6640d4821301ba 0x18e031887c80df 0x13c1cd8405083d 0x2c941b98947163e) (w 0x1e9c295884d0eca 0x1e1c43d81dd018e 0x16f4144854f05de 0x14aa039c06310fa)) (q (w 0x153c3d240298052 0xb3406d419980c6 0x874228801311e6 0x14ac119838107b2) (w 0x9e40b080590052 0x18c2a7819904ee 0x6542e287a710fa 0xc1c18d888103ba))) (q (q (w 0x1fec171881300e6 0xa4c539815e8027 0x4ec43f40138026 0x4e031854f0026) (w 0x17f2031c1e51255 0x32c385407387ae 0x21320afc8e70176 0x42ff854f1346)) (q (w 0x1e9c00987c504c2 0x9844d1416190f6 0x21340ccc559032b 0x1f143d3816110fe) (w 0x18020b0c87b0026 0x4ec2b1805908c6 0x430041a98002 0x7e41eb81a883f3))))) (q (q (q (q (w 0xc0c43f41a982c2 0x1e1c00987c50352 0x1ce2b480728353 0x8be09a800107cd) (w 0x21fc00982ed0f89 0x4e0b081a9045e 0x16420afc2cd02bd 0x4c01f41618ab2)) (q (w 0x6a613985fc807f 0x8be06280b90df1 0x17ea19cc4bd15d5 0x11140c343e78092) (w 0x42b586031096 0x107e47380b4830f 0x1782210c1d111d9 0x2d343bc4451852e))) (q (q (w 0x30c475447b8fa6 0x12160b486dc8907 0x15cc0a98169131d 0x174c4cf860d0566) (w 0x42c008810c82a7 0x12260c1878c8023 0x1422245c8f30905 0x2692260c50b012e)) (q (w 0x137c22584c112de 0x1356357809e899b 0x135e2d3853d0712 0x1d72276c5450ef5) (w 0x135a277c0d103b2 0x176c0b144d78c12 0x135c1c483a50d5a 0x1074077844c89af)))) (q (q (q (w 0x13c61748790889b 0x1dd4279c1cd11d9 0x413986030ad6 0x1dd227bc07509e2) (w 0x13ee0008ab505ca 0xf5c2318b210585 0x14c3bd813709f6 0x13c43c680010f0e)) (q (w 0x1dcc27b8075020e 0x13dc5cb877689ef 0x13ee27b8777059a 0x1e3227ec2cd172d) (w 0x41c067878700a6 0x13ec3bd84f70eee 0x118c2b182c280a7 0x13de5aa85ff0c02))) (q (q (w 0x14e02982b70e9d 0x94c12f824b021d 0xaba087ca29009e 0x22ec19881fb0642) (w 0x2442087c10f021a 0x542190c3d708c6 0x65c0454151884e 0xca41de4197834a)) (q (w 0x7740ec86ee834b 0x93c30043298196 0x13ee13e848c877b 0x247a27fc1770f89) (w 0x272c28445038972 0x1dd2289c4010cf2 0x293a0adc7b502b6 0x180425e85158ac6))))))))) (q (q (q (q (q (q (q (q (w 0x37a28bc0010bfe 0x71c41d4519811a 0x28044bd851b8876 0x1dd425e84d10a3b) (w 0x1ed424782e90f9e 0x147e3da87c505ce 0xa4c15480bb0651 0x1ed41f283298592)) (q (w 0x1f3c17187b88a43 0xc960ec83248a4b 0x17343da82930b69 0x145449186028a53) (w 0x1094213826f0a77 0x1ed429087c50a52 0x1a2a290c5250002 0xa7c4dd4525885a))) (q (q (w 0x14863dc85210a53 0x1dd229ec00107dd 0x4dc1bd454385ce 0x151e14d85b48a8b) (w 0x1bbc17380d30ee9 0x14f42e682310a8e 0x8c4212853a8463 0x1f1429e8b69038e)) (q (w 0x14ee17487ce8463 0xf141cd42318462 0x30c19243c58792 0x1ed429087c51602) (w 0x2c0429042318462 0x38407e86d48a7b 0xb522b3c2310f9a 0x2e3423786030a9e)))) (q (q (q (w 0x4dc3e58a9b152e 0xf340cd825106b6 0x1f4401387bb0e22 0x4421e6c52106da) (w 0x10c4001834b02d6 0x1f2c54d8a970f2a 0xa841b687d1026e 0xa0c29080270ea6)) (q (w 0xb5a2bdc7cd0462 0x15ec1ac835b0492 0x2e1c08542498a42 0x1d4c12482bb01c2) (w 0x8c4218851f079a 0x150c50587cf0f6a 0xedc1ac42498f6a 0x1ed4000853a8577))) (q (q (w 0xede29e82498492 0xf361f78b010f69 0x13642578b010a3d 0x10c41b080a30c1e) (w 0x16e406f83070462 0xcac3e885df0f9a 0xf3229ec521076e 0xf36290853d026e)) (q (w 0x28841508b3d0f29 0x137437a805f0936 0x183c3068a971536 0x1f2c58087b50506) (w 0x8c429087bb0e22 0x1f442ef87cd0b72 0xcac06f808d060e 0xf361e68521076e))))) (q (q (q (q (w 0x148458082e70f69 0x148406f819d0eea 0x16d21dbc3b7079a 0x2b437743cd8002) (w 0xac0f1453d8056 0x56c4ac87528af7 0x1e542bd829f0652 0x6ec0adc7bf076e)) (q (w 0x6ee2e683b70582 0x56e0dd829902b5 0x1e542b389310ea5 0x56e0ad80e10f7e) (w 0x8c44ea836d0f9d 0x56c3e883b7038e 0x14f448141bb8a42 0x9a40dd87b50526))) (q (q (w 0x56c3e8832b0b92 0x8420adc3b70a42 0x56c0ff85c90576 0x148419582931206) (w 0x68418087748377 0x1ed41b6835b0f9e 0x148419581ff0376 0x28a43ca41bb82b6)) (q (w 0x25243ca426984a2 0xd5a160c7bf02d6 0x71c29082c104d2 0xc92134c7bf076e) (w 0x924160c3b70176 0x2722124c2690ea6 0x4dc3e787cb0b12 0x28a4247825106c2)))) (q (q (q (w 0xedc0e384310006 0x1d4c0ad832707fe 0x177c11887bf0c1a 0x16e412483070a42) (w 0x1e543e681bb0fa2 0x4dc0fc41bb8582 0x1ed428f83ef0493 0x56c11884310376)) (q (w 0x7e429d415b8a42 0xb1c3da84310a3e 0x2d44118815b0a42 0x147c3ca87cd0596) (w 0x56c16382310862 0x155c3e5415b8a42 0x3941568a308377 0x1241f380111632))) (q (q (w 0x2c941dc82050522 0xa242ec8b1f05de 0x6ac34680650e22 0x16f43dd81690cd2) (w 0x6ec3e6815b0f6e 0x274400787cb0f2a 0x5a617787748023 0x17cc40841bb818e)) (q (w 0x6ec3da423191da 0x1e54007809f0462 0x1d4c3e585510aae 0x1edc3dd87110022) (w 0xba43da401182b6 0x25457d41bb8376 0x72c45d80550062 0x16f414084210542)))))) (q (q (q (q (q (w 0xf940d0813880ab 0x127425587750376 0x1f343ca8011135a 0x25612882068023) (w 0x33c06485430f69 0x1ee44688a168273 0x41419987c70c96 0xa543da80d9025a)) (q (w 0x17142da80b10dde 0x4e43a985ed0886 0x10941c1815b0f6e 0x56c4a387b681b3) (w 0x6ee14a8500825b 0xe5402784010f59 0x11742168387072e 0x38426c87c708ae))) (q (q (w 0xc6c2be84c3025a 0x1edc09c87530512 0x109406c87d102b6 0xadc3db423186e6) (w 0x8c42e587c702b6 0x1d4c1bf80d90fa2 0x5a43e740d98272 0x3543ba416981aa)) (q (w 0x5a410487b905c2 0x234416e87b882d3 0x1ed450b82e70eea 0x210c3ca416982d2) (w 0x1f1c29287cb0463 0x5a43e8831b025a 0x1d4c2de80d90512 0x56c3db87cd0272)))) (q (q (q (w 0x114025803081b3 0x4b64ff852a8097 0x152429841698802 0x29f41ba88b684d3) (w 0x15cc2be813d0bbe 0x153c2cb858f04da 0x45c6860308de 0x1f2c3e8840100ea)) (q (w 0x443e781370c4e 0x1eec38881390f8a 0x1f340ad87b70b7a 0x180c2a780548523) (w 0x56c3db87bb0002 0x1f2c3e884730f9a 0x1edc14887530c4e 0xe741de405582b6))) (q (q (w 0x1c428384368523 0x165c5d385948583 0x1bf432e82c10f96 0x2c94159834900be) (w 0x1f4414881750312 0x194000879509fe 0x1f342de87110f8a 0x56c3db83090512)) (q (w 0x36653580d88523 0x20dc14884cf0f7e 0xb8c3e783090686 0x1e52148c15b0f6e) (w 0xa4614887cb04d6 0x17c32e8071086d 0x26603280990252 0x55a160c39d0c01))))) (q (q (q (q (w 0xc9e074814f09c6 0x7e20c4c1890a1d 0x9d2194c51508c6 0x5ec4b542758a7e) (w 0xaa406581ba8667 0xc9414887b9059a 0xca409d41bb8176 0xc9614887b9026e)) (q (w 0xc9a194c6350125 0xad2193c1730646 0x18d43ba436d861e 0x1d43e886270a2e) (w 0x1ee40ad87b7064a 0x123c06c43b78522 0x1efc19287cb0666 0x4e43a982ef0f9e))) (q (q (w 0x24c19240d98eea 0x1ed40dd8753076e 0x1f1400887cf0a86 0x1f343dd871101b2) (w 0x3663ba815b0f6e 0x443e280d50f69 0x463e783ef01b2 0x1f443e580750461)) (q (w 0x1edc2de85170c4e 0x36414887b902b6 0x362118c7cd0022 0x14721dbc0110a2e) (w 0x288c301848f097a 0x1ed42cb854f0002 0x1f143e584010376 0x4dc3df80d90272)))) (q (q (q (w 0xa443dc8753076e 0x131c1a041398022 0x154136848f12d6 0x1ed409c879508e6) (w 0x4dc0dd87d10f96 0x1c443a983b70c4e 0x1f340ad87b70b7a 0x4d43df82910f72)) (q (w 0x1efc118801101b2 0x922008c011064a 0x10142cb4055899e 0x4e6172801081b3) (w 0x15602a80d501ed 0x1e5a07bc1c70cd5 0x1f9c200859704c2 0x445f854f01aa))) (q (q (w 0x15609c80550022 0x56e3e980750fc5 0x27140ddc5e71641 0x8c600081f91446) (w 0x27c51786af16bd 0x123c2c3868312de 0x15dc2a7855b0c06 0x98433c85970ae6)) (q (w 0x220443d84010b72 0x41188627026e 0x20b439987a710fa 0x15600880551026) (w 0x8c643b80750ff5 0x1d9a124c0551099 0xc963b8829180ea 0x1f6a1dbc267122d))))))) (q (q (q (q (q (q (w 0x15400880d505ca 0x5342cb40558492 0x7cc13481c4829b 0xdfc1c18165071a) (w 0x109c212826f0a56 0x92614985ab0846 0x9a6000839d1569 0xea21dec42d0b75)) (q (w 0xf9621a8419082e 0x17a1f7c4dd0d0d 0xdf2078c63f01e2 0xef2107c365041e) (w 0x25ac427437d8846 0x2d1c36443bd910a 0x2c8c3bb44c18982 0x1406032875489ff))) (q (q (w 0x42287c3f5095d 0x121456342418482 0x23dc1074485801e 0x243c1cc801f011e) (w 0x58c10286ad0716 0x1284147401f8802 0x124c2c385d6811f 0x167c26b844a851f)) (q (w 0xe941f786110b42 0x25c42343a589be 0x2141ce82c2812f 0x112c1eb85a28897) (w 0x4240d884b48897 0x12d600088da8943 0x135e3b3806510ed 0xb3428ac8e7081d)))) (q (q (q (w 0x3400a836e8a2f 0x75c008436f802e 0x1476232844a83af 0x147e55f8075026d) (w 0xeb616688e70759 0x1486271898d023d 0x4a40a784c702ad 0xe520a7c4e30646)) (q (w 0x163a0abc3991266 0x180a11ec597047a 0x7f405b44e384e6 0x43b884090676) (w 0x7f628881f8816f 0x181c543833b016e 0x14ee55a8010816f 0x86229ec8f30021))) (q (q (w 0x138c20442198ac6 0x35417b874e8a7f 0x102429f856b0022 0x1d542b585288a7f) (w 0x420484e30a7e 0x2de05b8409950e 0xaca294c0d50e9d 0xb7c269453f8132)) (q (w 0x1d3c19d85290eca 0x77400844d385c2 0x15642a1c52b0a53 0xf5c35b45498a9e) (w 0x7e60fc81bb08c6 0x10422b3c56b0021 0x1d62254c4a90142 0x93c09b87710812))))) (q (q (q (q (w 0x15ee14485a68813 0x7e22c2c0df06b1 0x134c57741f98812 0x1a9449c818a8813) (w 0x46c51782050ce6 0x123c29d44d38802 0x22fc173874e8b0f 0x1d5417280110ad6)) (q (w 0x166e00082c70b27 0x42cd840b0b25 0x151a205c4090eb2 0x25ec3aa454782a2) (w 0x1d6455a848f14ea 0x102c3b281390002 0x29e43ae41398812 0x2c0416388e703c2))) (q (q (w 0x409c87550526 0x40a09cc4090eb2 0x1d7c1b986830802 0x288431c86ad0a56) (w 0x252c55a8771091e 0x7340e580110ad6 0x2c04000875503a2 0x1d6c3a88139038e)) (q (w 0x1d9420487590e0a 0x40e0fc876b0816 0x1d7a09cc0b70eb1 0x153c30c857116c6) (w 0x11f40fc85ff0ed6 0x18045aa81bb0d6e 0x2ca40ac44098002 0x1d7c549840108ae)))) (q (q (q (w 0x17fc3b5854f00d2 0x6ec35b847f08fa 0xc94000860116aa 0x7e408187570812) (w 0x2a4c2dd41598972 0x189c3b88b9b064a 0x7e425c847f02b2 0x134a0acc1030eae)) (q (w 0xe642b983750122 0x131454b8a9b072a 0x1d94549802f070e 0x1a414a875d01ae) (w 0x1d6c3af84010b6a 0x180c2a781f90e0a 0x1dc408187570852 0x1d5c192876b1736))) (q (q (w 0x56410481f90206 0x2daa017c0010676 0xbc00086030ac6 0x13bc39289128123) (w 0x419284510b6a 0x40c3ab81f9096e 0x24435b8563119e 0x2a4c2644159805e)) (q (w 0x7e419281590b66 0x158c46787710636 0x40c3ab802f0d6e 0xa5423a875c82b3) (w 0x11440ac84230b6a 0x1adc2b188cf064a 0x40c3ab800103f2 0x7843ae402f805e)))))) (q (q (q (q (q (w 0xc94295845103b2 0xbc2b483d9119e 0x7e408187570122 0x984008402f8002) (w 0x1e603c86f08123 0x153c2b580910b21 0x5660e9852a8123 0xb3405d80cb11e6)) (q (w 0xc9648e850c8413 0x1f821ccc56f0021 0x6ec19044098026 0x15942b689108643) (w 0x1c433081328817 0x3b43c44071882e 0x84c1f684578e9e 0x7fc30f83e907fa))) (q (q (w 0x11d605d87bc87db 0x1582269c5db15b9 0x14360cf84ef8dd6 0x206225ac4b50021) (w 0x12b22b7c7e705ba 0xdcc2a145938836 0x26b421d83030a9e 0x262a2a1c87b0956)) (q (w 0x2ac1d9459b8826 0x114c22c84d901c2 0x2ae3d688390b36 0x8ec01881c900f1) (w 0x153c19e8247056a 0x2b4410381c70a56 0xe5c5548373061e 0x288448280ab070e)))) (q (q (q (w 0x1cfc24e8a930ca6 0x1942de81071072 0x21ec429804f0b8a 0xc3c04a40798f5a) (w 0x91c183817106ba 0x2c6410f8694812b 0x160c128827b1452 0x23406e861f06ba)) (q (w 0x16f441c873f012a 0xfa414487ad009e 0x256032881903fe 0x24141cd848f0a1d) (w 0x7fc1f4809506ee 0x206414f80790342 0x214c027899b00ca 0x21ec3d685430f1a))) (q (q (w 0x1e44ce888480f3 0x1e63d68853009e 0x1a6c00881dd1311 0x1eb443d849d012b) (w 0x174c43d89d910a6 0x2722055c0791132 0x1e444c887b012a 0x43a03cc8530f5a)) (q (w 0x2562de8323055a 0x1e206ec04f0441 0x1e3405581a11682 0x20643d681070a86) (w 0x1e3203cc87b00ca 0xb1c47389f90606 0x42055c0651032 0xa4c055810f94e2))))) (q (q (q (q (w 0x206403c8801058e 0xf3203cc87b00ca 0xac00c80ab8166 0x2c042e681d902e3) (w 0x72603288190526 0x18020eec0491531 0x1d428f82218642 0x17142e58899110a)) (q (w 0xa5c0b8423b8002 0x2b7a0b8c8e704c6 0xb429588530102 0x1e3406d802d8036) (w 0x5c415489f9052e 0x41c41c88e70476 0x200403288190f5a 0x21ec03c88970392))) (q (q (w 0x2cc016801881b7 0xa8c4fc85b50f1a 0xb600087ad1072 0x25240b8c38b012d) (w 0xb02156c04f133a 0x2b041fb42c1826e 0x10a444243218022 0x14ac21b8aaf022a)) (q (w 0xb04209843906e6 0xa8c01685b51492 0x8ec00080db020e 0x1e444b81c91002) (w 0xb643d80651032 0x2214557851f0bfd 0xb4131845100d2 0x19440c80010476)))) (q (q (q (w 0x1e444b81c91002 0x4110402d90f6 0xb843c64079849e 0x36e0008603073a) (w 0x226406d856b02ed 0x21ec1d6881900f2 0x4203cc02d0ed6 0xeb440c40db85be)) (q (w 0xb43b580db022b 0x7261668bac82ef 0x266406384131795 0x5da00cc019052a) (w 0x2ec00c41778ad6 0x42ff85110196 0x5dc08a80db0392 0x21ec03c802d0ed6))) (q (q (w 0x24fc1d6876a8033 0x660168019112e 0x9e4008402d912a 0x4560ef801081b7) (w 0x420bbc2350021 0x18400841c98ada 0x77e119801080c3 0x86a0dec1bd0021)) (q (w 0x87c13d421b843e 0x78e10f81e28443 0x42119c5650021 0x854008423584ee) (w 0x8a61148010842b 0x20da02ec05d0021 0x1d0c008423b843e 0x84e109801084c7)))))))) (q (q (q (q (q (q (w 0x4213bc21f1609 0x252c008427184e2 0x9ee4a0801084f3 0x42160c9dd0021) (w 0x87c4dd433d95fe 0x114e4e98010875b 0x421d5c21f0755 0x61c00840098012)) (q (w 0x2960528010830f 0x42245c48b0021 0x2d9c00843f787ee 0x147e10f8a168a1f) (w 0x42037c06f0021 0x87c02a426984d2 0x87e551801080ab 0x42104c2090021))) (q (q (w 0xfb4008440b8816 0xfb6218802c8023 0x1dea2a1c2e31431 0x1d72043c2ef010e) (w 0x5400685658076 0x15ae2b3852a802b 0x4a4587456d8a52 0x5c00a459b8512)) (q (w 0x1d7c032884c802b 0x1dbc032887e8b3b 0x88e11185d68b43 0x112a1ccc1d70731) (w 0x1bfa225c4630376 0xb2406580bb0a7a 0x85e3bd823b042e 0x26412784890f25)))) (q (q (q (w 0x159c2ff8603091e 0xa241598773164a 0x85c3bc85bd0612 0xcec3c787090476) (w 0x85e032874f0002 0x18642b880910ee5 0x171421884b708fa 0x17c422586270bca)) (q (w 0x18045aa878d0c4e 0x112e2f28627119e 0x148409e83750265 0x1c244e08781070e) (w 0x1e243c985b90efa 0x134c0f285710f1e 0xac426186d3098a 0xa2402987731436))) (q (q (w 0x1e3c3c985b90636 0xe8c059826e8913 0x1bfa059c0011602 0x10ac1cc852b022a) (w 0x133421a878906e6 0x1e3c2dc841308fe 0x26ac09e44cd891e 0x45429583730f02)) (q (w 0xb642da829b0dfe 0x14ec2b3848f099a 0x4059877705ca 0x1e4c2dc8a971536) (w 0x12243bc85cd0f1e 0x13da225c7730896 0x1dec22581370002 0xd0210bc78d042e))))) (q (q (q (q (w 0x1e22225c6591046 0x17142e5879300a6 0x17542a889d88913 0x13c610b84f0899b) (w 0x13de10b82ed0f21 0x13c49d8ae315e9 0x1d3c2de8b1f164a 0x1de43b9878106e6)) (q (w 0x2b64294852b0412 0x1ddc4ec854f0aa2 0x17644b884f709e2 0x85c3c8878f0f1a) (w 0x814202839a8b47 0x2c7c592804f1276 0x1e041b9874f0b7a 0x14ac10487790ee6))) (q (q (w 0x153c2a88ad90a52 0x13c43bb877d0e12 0x1e342ec897109ee 0x82610b87910f1e) (w 0xd1c2c180110215 0x7fc0b583ff00de 0xc3b94011820e 0x1e3c21881070022)) (q (w 0x13dc56c87790b46 0x1d3a008c4f10eee 0x13c43bb801109fa 0x176410485f5091e) (w 0x1a4a008c2170f22 0x1e4c008877b042e 0x125c10489c88023 0x14c144831b02a6)))) (q (q (q (w 0x1ddc3be8ad90ef2 0x25c42dc84f709e2 0x168c3c8878f0ba6 0x1e3400881310ef6) (w 0xec2cc4011842e 0xee06780c301ae 0x14ea037c5b9152d 0x54e000856d088a)) (q (w 0x150c3c880110f0e 0x85e24487788413 0x299c3bd82df0411 0x173410b42098ef6) (w 0x1e442e88544842f 0x443c3899f0c1e 0xd1e3c785b90412 0xffe00884830f0d))) (q (q (w 0x1e02241c2950b69 0x1564244c2611346 0x1dda278c7730f1a 0x13c429484f785d2) (w 0xdcc4c0878c89fb 0xb343a7852b009e 0x1dcc17487770916 0x13c400887870412)) (q (w 0x111a27ec4fd0f02 0x19641b9844908d6 0x2c7c411826d1302 0xb343a78773009e) (w 0x2b64245823d0ef2 0x193420089a3084a 0x17d43c682c3091e 0x13f42a781c90466)))))) (q (q (q (q (w 0x443c382090bb2 0x13c63c084f10be2 0x1e4c3bc80f907fd 0x9c2dc85bd0eee) (w 0x120a07cc78f0412 0x29429586ff087e 0x1e1c0618529042e 0x120c1ff443f8022)) (q (w 0x72411982c3084a 0x443c382ed087e 0xb0e10b82e90eee 0x17ac1bf839907fd) (w 0x1ddc17682c30bda 0xb0e008878705d2 0x92c4668387012d 0x1e2426380e1085a))) (q (q (w 0x14c23981111262 0x1c2456c878d0ef2 0xb0c3c982170676 0x824067874f009e) (w 0x13c400887870f02 0x10b4291409781f2 0x1de404a8457068e 0x24c40ec80e11602)) (q (w 0xcec3be870907fe 0x33c3a787730b5e 0x1e3c10480110f0e 0x1d3c04b80dd0f02) (w 0x1e1c06787810ee6 0x1e4c07c84f10022 0xffa04ac4f70586 0x2c043bc4097852a)))) (q (q (w 0x1e24213826f00a6 0x13dc04b83a10b6a 0x443c38209012a 0x14e1618793042e) (w 0x234341844b12d5 0x19c3c08a9b152e 0xcec384891302ee 0x12d43c6848f026e)) (q (w 0x1dcc13c87930b72 0x159c000853b11de 0x14c3c880110f0e 0x1dda033c78f0412) (w 0xb0437f80c316d2 0x429d88ef014a 0x1e4400887870ace 0x19e03381c700a6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072827),(1,8117522243524337016873),(2,7969822202790015131801),(3,8117522243524337041449),(4,959382730113581100),(6,128657491853445),(7,8389353557),(8,10469679132),(9,140751716917332),(10,1053962173263577153),(11,128657491853475),(12,116560380239984),(14,138552692867137),(15,1393950400152250771268359146093710458164068358),(16,105565196386349),(17,3136275280045185146885),(18,7969822190145161576581),(19,974901),(20,129756600500365),(22,14228562032),(23,9335160492920386289688),(24,163424709612943488351884935172),(25,212945636025510547506212257796),(27,5369307143),(28,38385829990702727129333764),(29,117110136389697),(30,14026932365),(31,140751716122689),(32,12885942392),(37,180759195041038193900940091401),(40,990908476992716924),(41,10470006812),(42,1139497023025184813),(44,1053962173800874068),(45,262470492295730738828130066448),(46,86321394720812),(47,1783450743219552262),(48,112709673787436),(49,135255902707751),(50,5704785945),(51,96767492587548),(52,1126035161471164563),(55,69827109462063),(56,262468981064669255241939746839),(57,1153060609606656096),(58,69825498636343),(59,68725987008597),(60,9335007363931959066720),(61,4686022498754461663263),(64,180759195041033694149871869956),(65,163424709612943490551042342916),(66,1135035763589218428),(67,7084364944562203394092),(68,508960090381066257),(69,11678236816),(71,563017031214702669),(72,1139541005436829737),(73,2454411748404514850545819638243334),(76,240188176051454170395798855686),(77,4169401032363879833612),(79,1783483732595408962),(80,9445732885817342435424),(82,129756667355180),(85,139104731152531),(89,139101174423733),(90,1144013822027341950),(91,83571407069208),(108,508966136420106257),(109,106114751537196),(111,106115691372688),(113,14228693133),(115,215421515808933400127878594564),(117,1751925545827958790),(120,14456693229382109350876470473903882244),(121,10256777031044749778962),(122,10256777044239291965458),(123,6087934491217239547929),(125,21103461990241803122837092631513710596),(127,74356059178275094559613072),(128,999917328065290387),(129,1139545957937119256),(130,819742003801809042),(132,112710814679172),(135,101167217917996),(137,12215132311),(138,11074052140),(139,1765436344710070278),(140,540485287773020192),(141,1805968741356404742),(143,1841997538375368710),(144,279803768502790377722012311582),(145,382836206842617875),(146,9076626847212990832787),(147,572024226576678938),(148,53332488216599),(150,882795694502051888),(152,138546988621889),(153,1837526928123854914),(155,141304224292960),(156,105563317854232),(157,17181941996),(158,314472437459566278491144486953),(159,531472589282271257),(161,99516876472360),(162,61026049794084),(166,1416257952161417415992676311125823542029172742),(167,4686004472810744242207),(168,117112149655684),(169,139102516584492),(170,292180146544197145004463169561),(171,11953868506118054551622),(172,1062939682885746820),(173,7896026217644439642164),(175,954869236022583380),(176,563012083210649645),(177,1769972933713297474),(178,129203489095812),(179,819754649057902646),(180,7231862329361950122032),(182,30238650376217),(184,1468220762421993489),(187,1062946280089681964),(190,12080513089),(193,69826572361793),(195,9372085517260313051180),(196,508960090381361169),(198,9224480051020600803506),(201,88521357631584),(202,4169450602749327941673),(203,95668317397088),(204,4612194978516494032937),(207,1751958535203815490),(208,106113677893728),(210,7121271975399778410649),(211,106113677860960),(212,9445872513899808071776),(213,1824016129241743426),(214,237708971094752496350132379657),(216,120407396073604),(220,572025879401341013),(221,17181941995),(222,8707917141872414392364),(224,12215214247),(228,15906480172),(231,2150158270166174178968100162125830),(233,108312768168068),(234,572025879736844333),(235,11074297900),(237,1139539363417989148),(238,202684525636165649),(239,1062942981554798636),(241,810738653508698157),(243,9224480020230516654212),(246,2576029444373375114356198498942980),(247,105785658223675876898922526),(250,9076667383459068944559),(251,100067236438178),(252,139098422247448),(254,1144053408338542689),(255,141304358510688),(257,262472305979671137239836409884),(258,262470491963644309505084358662),(260,12886179868),(262,139650057355329),(263,3911115113777477492740),(264,9076667383459068944550),(265,106114751643692),(266,96218744381484),(268,1139541012483932287),(269,128654538793005),(271,1067472970534256684),(272,97318457180205),(273,563003285842567213),(275,1139548160516612181),(276,130303604662316),(277,9298212976966775767068),(278,210471569040521303720353382404),(279,1144003376331300990),(280,7896161326732772384852),(281,15906725932),(282,106114751782956),(285,10469515309),(286,62129655382063),(287,4501505487631985008666),(288,9445602261634724921388),(291,2393487760056462351299445629517828),(292,1062966624209264821),(293,237703832053155936910962720774),(294,869295345343078544),(295,141304359002208),(299,52230493741087),(301,508942495712141344),(305,1153060607592693804),(306,508966136890007597),(308,139098757791788),(311,116010624786578),(312,129203690422316),(313,139103053717600),(314,531485786106380338),(315,864753254150807593),(316,140204712665132),(317,117111747010604),(318,135254628515995),(319,1148555359906676926),(325,14499438109751106387972),(326,531454995149824019),(327,4686036009554417557595),(328,7895891080516546781208),(334,75566940577960761782354100),(342,12027605929070747131921),(343,34088551759894),(347,69824827285529),(349,9445602264933326971031),(350,21103888029793991583204930840321720326),(361,108314177724548),(362,21103786612795120378584834491535310854),(363,106114550341789),(364,137453047832739),(386,2150175606163128555128804287315974),(391,163424709428498568361369796612),(392,15053020599040051159106),(393,360328107062009881),(394,99516674932764),(395,99517815881848),(398,810710061843882036),(400,1139479982474002476),(402,105785658232683075817701406),(403,572010482681241625),(404,299610809094431441627621040134),(408,163424709797464981081071755273),(409,4169401060404647665689),(410,135255903879334),(411,1825580282690812405835944039596036),(412,9372085528807869751422),(414,139101375586348),(415,2875719),(416,158470228893074475671022075910),(420,15089873537195483340806),(421,210465826642909663278395498505),(422,138548666081304),(423,119311307055200),(426,17614238565688349234385713802558873606),(433,89070240825411),(437,222108463161378),(438,19607451713049867542484281890147794948),(439,128657491853511),(440,1139539363417989232),(444,436900847075696665),(445,1153060609606721632),(446,7933059288242645106743),(447,128657491927237),(450,116561924366468),(452,21878079559),(453,21878194247),(454,1753287),(455,35666890761363059643064389),(457,184663529318694929),(460,119859922100268),(462,139103053258848),(464,137453383622834),(465,137453047832757),(466,314472437348885814598844350530),(468,262470491963644302907209203716),(469,475403129933503033113273770009),(470,12080128045),(473,2393487757940325545539344191848452),(474,16911867944),(475,508966138030694417),(476,2292174755704602402217194485432326),(478,963823652745953312),(480,121510330343520),(482,59928551694344),(485,391847256132993049),(486,139104731414706),(487,53327991808008),(489,6641336832673469333552),(491,139103053652064),(493,14794797680813739851782),(494,121509793472608),(495,100064081920067),(496,1992455546986249306128),(497,121510330736736),(498,2150163224646783453100124716187652),(499,508929300431577105),(500,140202699579488),(501,140202699612256),(502,12147621973),(503,572022031244861531),(504,135254897287346),(505,130300450308140),(507,140754467930156),(510,140202699120736),(511,99516675227676),(513,10846928736112460767240),(515,508966138030661649),(516,140751716122676),(517,130306758541356),(518,114912723607648),(519,99516675203192),(520,14027423888),(525,119311441272928),(527,1144015472569852030),(528,30240126869509),(534,119311441764448),(535,1134990127547097113),(549,1260124147566027260679733265645082747548598278),(550,531476438915145747),(552,1126035161202729107),(553,8670771446647633502252),(554,999917878962077846),(557,138550679355445),(559,121510733455456),(561,139103053766752),(562,121510732996704),(563,119311374647393),(565,119311374155873),(566,122610245099616),(568,4686022498754193219646),(569,572019278774394921),(570,9297974253752878661756),(571,609131789255712046175146475545),(573,828762390618603548),(576,9445723876418527690848),(577,1126035160867184803),(578,2535563672762512243093092331700254),(579,14966546578),(580,47152276415573285262401564),(581,7859141737247976816668),(592,76170481051454408871673953),(593,2292152471574858675216783537020944),(596,9445732885817342918752),(598,9445732885817342558304),(599,9445732885816805687392),(600,53332153114653),(601,1004422578033639521),(602,17181941804),(603,8154442781860312612961),(605,29140413947945),(607,141304291885153),(608,11602029752403040810052932383283328903455107694598),(609,8523595831),(610,8523726903),(611,572022027553349663),(612,7969961829219655204919),(614,563012083009724501),(617,572022031446270014),(618,1472735358306844738),(619,963886878691082305),(624,2150175607069896720337866078683142),(625,1139548160517644384),(626,2576128491667288936085706539925510),(627,999917878962176150),(628,12913153249393756520478),(629,12913288357382577635358),(630,9298023757608678400028),(631,14315231907482903871532),(633,30240126902313),(637,75566940523918666772398258),(639,959365687548477468),(640,810731501515186228),(641,1139531116745236676),(646,37480722275692616723480620),(647,1139548159443836972),(648,141304291393633),(649,5172633493306766826251792895516720),(650,101167217713272),(651,106115020038264),(652,106115691372561),(653,1139539904515711013),(654,8634071608333704101916),(655,16912908333),(656,8295819993983468025814271247327238),(658,990910129817288800),(660,12148056108),(669,139104999931948),(670,101167217795116),(671,19608080559365722637895041472975454214),(674,1139548158973976672),(675,75566940483365925335228548),(676,882805041156464749),(677,328801260268757017),(687,4169292959168036372505),(690,729666712316706881),(691,16980484140),(693,139101375594540),(694,139101375733804),(695,12886376560),(700,138551350525981),(701,549504032302579767),(702,8523276310),(703,1648386740300103726),(706,9445602261634725052560),(707,139104998891564),(713,77379443800615120482279520),(717,531478088518131743),(718,116558433681473),(720,1135023664531472449),(731,7933059319031923941522),(735,572010484829167686),(776,69826371108926),(777,5704810547),(779,9445872513896182890549),(783,1153061708313116862),(792,8634067138275356352716),(793,104465886896151),(796,14499438098204019703812),(799,14647012050793696116740),(800,14794586003383372529668),(803,15089733908562725355524),(809,436879402505281544),(811,4169401060404647960605),(812,387348603703902224),(817,1153027620230922289),(818,3219739),(821,4169292948172920094745),(824,247724370804678691),(826,3350817),(827,140754468692181),(828,508967237542551600),(832,90168342978645),(833,4685981954812607651913),(842,163423802844805316831514509316),(843,99516876472440),(845,490932494578032665),(847,216197523877076997),(850,508960090515644448),(853,116004986986525),(855,3252551),(861,34155733401252738070028296),(863,188188649182078803550041849860),(869,218260172464162),(873,572022030372397118),(875,3187055),(879,423386197889835030),(883,3285357),(886,89070240825416),(889,89070240825384),(890,2576145827663652890332513010057222),(893,508931499656159237),(896,963859390498111574),(897,810737003167514676),(901,954852191243370580),(902,117110136389744),(912,864780198695960640),(920,1139532766214004890),(922,19042611016973841802141704),(923,117655663714311),(959,819744202422255670),(975,89070240825464),(990,1134996176338190460),(993,108307264643080),(1020,16912416821),(1041,4169401049959085973529),(1043,563012081197359145),(1044,34088551882774),(1045,105563317248024),(1049,8523276326),(1053,139103992840261),(1055,4169459609948582699049),(1076,25994856929566480065085456),(1093,1826971),(1104,8052280037359399938320097612021766),(1105,508960089374457885),(1107,139105066270805),(1108,37480611550194927575646236),(1110,10404346509172259651611),(1112,105565935550609),(1118,1053962173263757483),(1120,16980598910),(1121,572010485164728352),(1122,67103352950441142543147160),(1127,140204713017537),(1134,27204003916433218269806615),(1135,53332018757661),(1139,12349513891),(1140,16912908353),(1142,3691421732),(1143,1053963823134769180),(1146,1135012669414613016),(1148,74356243564620248546983998),(1150,572024229395619902),(1154,50583239729157),(1161,139103993102500),(1170,128657491853432),(1172,508960089106333704),(1176,40134926082070),(1178,6174728277),(1181,68725584339012),(1188,40134926139417),(1190,15839035461),(1191,15838257189),(1192,14647129172423903354886),(1194,13221199957),(1195,9335106465120168443968),(1196,436889298781052953),(1197,11073396786),(1203,139650191532151),(1204,1139539363417227292),(1205,508960090381426720),(1206,328798509677649945),(1208,563017031214604365),(1213,50583239565348),(1214,90168342880341),(1216,508960089106317320),(1217,4169401049958951755801),(1222,436889300727308305),(1224,139104999932013),(1225,9076653868811560337447),(1226,9445881500200824635436),(1229,30238247641096),(1230,47832447000584),(1231,572025880072405054),(1233,508966138030923824),(1236,9076793500193768792262),(1237,50583374045252),(1239,819684822552518693),(1241,508967237542289425),(1242,139648446742653),(1248,130856313733286),(1251,9371774751291959558270),(1252,69827377856604),(1254,139104127500408),(1260,563017030879158357),(1264,100063746375747),(1267,68725315903517),(1270,14831755346),(1271,101167352012950),(1272,6174711875),(1274,743134073912107033),(1275,117110136389752),(1279,130299711848496),(1283,2150098839976533167854894152990724),(1287,9297974263098257735804),(1288,47832917008409),(1289,128657491853384),(1294,1053962173263904832),(1295,1053962173263806516),(1296,6174711827),(1300,328789163828871193),(1301,540485284350107673),(1302,53329065615377),(1303,2576128492272046993798200480104454),(1305,69826907463705),(1315,138550545711149),(1317,139654889193537),(1323,10133643272),(1324,609122116668432877093686288392),(1326,1139541012483833908),(1329,204807),(1330,10967185769380489306516867143272808452),(1332,508936997617082376),(1333,16980467932),(1339,72241139578356694281363497),(1341,128657491853352),(1342,69826907463703),(1344,77682560577619534917451926),(1345,6510305365),(1347,138548666179608),(1348,135253218680871),(1349,141300130111585),(1350,22541934731281),(1351,696387),(1353,119311239938145),(1354,75566940505900969258008739),(1355,69826908135471),(1357,69826908004383),(1358,508960090515742797),(1359,1926992330709070757955680631570436),(1363,25692736069540179337207812),(1366,5704925261),(1378,508942496181854240),(1379,12913153249393488076830),(1380,14228750533),(1384,328785315336847385),(1385,310774765319299077),(1392,22542136057861),(1400,9445872506202085826686),(1401,12885884981),(1402,386269332112014665571836854288),(1408,106115154485412),(1411,819754096349077556),(1412,508966134272499729),(1414,831924723608161131886698168329),(1417,4686022464116690862106),(1420,26391030816776),(1421,40134926131225),(1423,64874877280281),(1426,64874877411369),(1427,76473192162267170082291764),(1429,100617327509624),(1431,14027366544),(1432,1144042962843959422),(1433,508960089106333764),(1436,15839297573),(1440,7822140146764233809961),(1442,436871705521209361),(1447,163424407381511107640194809860),(1450,140754468946125),(1451,138551351476288),(1454,98960409002033),(1456,16913006645),(1462,963840147165290563),(1463,1053962173935091798),(1464,4169292952571235082265),(1465,116561118134325),(1473,53328260309000),(1476,138552692867125),(1482,16911966248),(1486,4169459609948582846505),(1487,141304157175905),(1490,130306758606892),(1493,4161200135),(1495,100617461899292),(1499,9371513505126418186272),(1503,1135007169977524287),(1505,7822140146764435136553),(1507,1153060609606762608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc3c086830279 0x16e424781371226 0x1e343b982790f26 0x14ec47784b50f1e) (w 0x410480110f0e 0xa0c4ad80530f22 0x19c1a8848b0eee 0x8240088787096a)) (q (w 0xffa033c0530f22 0x25610482c711ce 0x184204bc1370351 0x28bc57a86a50292) (w 0x189c3c985b907de 0x156c13382550bfe 0x1c24200858f0b2a 0x82404b878f0efa))) (q (q (w 0x1e043c680110f0e 0x14cc033854d0ae2 0x14c3c880010ac6 0x3e6172806681bb) (w 0x2a419b8ad311b9 0x7a4130813d09ba 0xa242be88331626 0x2a6c2ef87730986)) (q (w 0x1de44b3848f0d06 0x233c04a8a6b0f26 0x1df438480f90eee 0x158c04b80670f1e) (w 0x82402987910002 0x37410580110f0e 0x151204ac7810f1a 0x1e342a780670912)))) (q (q (q (w 0x40ed82090c06 0x1e1c04a80530f22 0xb52008c7730022 0x2844444405384c2) (w 0x45aa40678ede 0x107c18183fe812b 0xb1c149810f11ce 0xf5c28740a9913e)) (q (w 0xce428881ba81bb 0x68400840f9873a 0x1ecc00182ef027b 0x5ec5db4149913a) (w 0xce4598801108c6 0x180404a81bb091e 0x8ea04ac8990002 0x2543b841db81aa))) (q (q (w 0x22040ed8186812b 0x8263b8881f00ca 0x12542cb8535041d 0x25ac20086791302) (w 0x5ec4518859009e 0x35413080110d3e 0x82409b8881030e 0x2543d987711132)) (q (w 0x244c19c8006830f 0xdcc20f8353054e 0x13c4ac89810022 0x226410481370be2) (w 0x10c404a87b30ee2 0x271a04ac859030e 0x2540c3c2cd0176 0x8261348010812b))))) (q (q (q (q (w 0x25440f82df05c2 0x3e604a80f8842f 0x4417b851107ed 0x25440f81fd01f2) (w 0x25f44404095842e 0x7f604a8a4a81f3 0x61e0fe8187103d 0x227c20f82ef0021)) (q (w 0x256442c4217812a 0x61e0c387710f66 0x61c00880d501f1 0x25444f8217054e) (w 0x19cc156818e81f3 0x61e32386410d6a 0x61c482848f0291 0x24c44a4899b01d2))) (q (q (w 0x22040d78859009e 0x21143a580d5016a 0x25444f801101f2 0xcec40387b30ee2) (w 0x227c171881e816b 0x2a205ac0b5012a 0x35444040a9812a 0x2d4054881f00ca)) (q (w 0x107a054c0110ee2 0x2a40fe881f059a 0x4d44da40a98022 0x25604a889f0152) (w 0x2a604a82e70fd9 0x2d604a82e90fd9 0x133c02a88c10a75 0x161c09440e98862)))) (q (q (q (w 0x229c14182a10696 0x5ac08581110342 0xb5c11b80950fda 0x1fb4074888105ca) (w 0x2d444f8011012a 0xa8207cc0a9103e 0xa0c24783390a36 0x22043b880f90006)) (q (w 0x227c04a87ed01d2 0x2a4008889d016a 0x4a64aa891281f3 0xce409481d7045d) (w 0x2204453853b091e 0x227c07c82e501d2 0x4404a87ed016a 0x25410640a98152))) (q (q (w 0x8540e240958152 0x144413440a983e2 0x4267853a816b 0x3e61e0801081d3) (w 0x4204ac0950f65 0x17a02ac2fd00aa 0xbc402a4149964a 0x3a4173801080ab)) (q (w 0x17c2bf89b281d3 0x72c47641878dee 0x686000853a831f 0x420a3c1471051) (w 0x131c35240c98192 0x1ea20f8c02704ae 0x171404a41fd80ea 0x35606a8010841b)))))) (q (q (q (q (q (w 0x14a44be421585de 0x4ac2a08b12842f 0x13a436c866502c6 0x60c400412b8512) (w 0x1e6a117c7ef0ff6 0x9c583423789da 0x97413b88188477 0x976200885684ab)) (q (w 0x972133c1350a39 0x15aa12ec59502c2 0x2052134c1d3038e 0xfc409427789ae) (w 0xab62ce880c84f3 0xb0623183d71439 0xb0e3cd80650f4d 0xb5e139834f0c61))) (q (q (w 0x2072178c46d0b25 0xc6c26443378b42 0xb4e16985b48673 0xd1e23688c50919) (w 0x6a42b4856305ad 0x99e13380108353 0xe8a16bc0190add 0x421a9c4250bd2)) (q (w 0x1d440243c1897a 0x7042a643ef9112 0xffe595824c8383 0xc5c34b81c50f3d) (w 0x267c26984e4862f 0x14f4207441f811a 0x31e0638010881f 0xb3440d842785c2)))) (q (q (q (w 0xb8c40d440f881e 0x115e2b98160887f 0x1226253855d0be9 0x21ea1f4c3e90129) (w 0x2d4008448b84d6 0xcec13c82e105be 0xfa05ac87f0c0e 0x17c4303833b0c5e)) (q (w 0x18bc2044279816a 0x2d42f886070676 0x76000801c816b 0x15a429583d90c05) (w 0xcec10081c7173e 0x1b5c2bf401d803a 0x55c12185350d46 0xe1c2008b9d1346))) (q (q (w 0xcec0f2853105ae 0x21f413c80950b8a 0x73417a899482af 0x55c00e82010812) (w 0xefc13c80950916 0xbd619d8b72803b 0xbd43f08ac90ad9 0x29dc01f8b9f003a)) (q (w 0x80200ec33b109a 0x742ad8157044a 0xcec16b826b1346 0x1e9c4268a7710fa) (w 0x21fc127803e803b 0x9e404a801d05c6 0xfe18087e0803b 0x26aa0abc6570fb5))))) (q (q (q (q (w 0xfec27585970792 0x126c1cf826b153a 0x165429a85968403 0x1f6a112c5070622) (w 0x14fa13cc5c90a26 0x8ec3e982890612 0x1fac000871504f2 0x9fa13cc183012a)) (q (w 0x2b1428285950ae2 0xd0a13fc4d90616 0x9e20bac175061a 0x2543f5800104fe) (w 0x22b411f42798306 0x199408d85a50b3e 0xf2436c86dd086a 0x46e0c481830402))) (q (q (w 0x10d2100c6e70ac1 0x1b744a689ab03de 0x153c0a281c70402 0x3ac27741458a6a) (w 0x165c29a811b028a 0xc1c56285050b2a 0x1c540c1818904f2 0xb8c19d82d702ea)) (q (w 0xb843cb83ad003a 0xeb4000858716ba 0x161a075c2e30fd6 0xc74284411b8002) (w 0x3ac16b87eb0236 0x3ae1d682e30676 0x2661a482250131 0x812075c2dd01d5)))) (q (q (q (w 0x17a4300411b84ea 0xaec15f4145826e 0x5d616382930422 0x1db20c4c24f0129) (w 0x7403281f901d6 0x724119801483df 0x8461f580948403 0xe32112ca2910a9)) (q (w 0x1e43f3423f8892 0x17f41eb829c849f 0x9e600e881284eb 0x69201ec09d0079) (w 0x118c0a241a58596 0x57e0af8278828b 0x2a213fc5c30899 0x430b40a983ae))) (q (q (w 0x1c61b480708577 0x131a0d4c0010351 0x70c54a42f58b82 0xc2616e83aa8387) (w 0x552185c5c106f9 0x27c41f241558b86 0x53e2e0814e861b 0x92a18eca8f0909)) (q (w 0x172404a43438896 0xda62e380948693 0x2521bec5eb0129 0x189c04a439f8bda) (w 0xcae19580948757 0x2521dfc5830129 0x13d404a43c989f2 0xcb6196809487af))))))) (q (q (q (q (q (q (w 0x252197c32f0129 0x7fc04a43e58b02 0xfae1fe809483ff 0x2521fdc61f0129) (w 0x187404a43fd8c36 0x112e30c8094886b 0x17ba04ac6230129 0x181c25f444d8c0e)) (q (w 0x122e2688010890b 0x4205fc0bf0021 0x2e400840c18182 0x123626780108173) (w 0x420cdc19b0021 0x344008419d833a 0x34e069801081a3 0x42062c0c50021))) (q (q (w 0x644008405d80ba 0x119623280108323 0x421eec3dd0021 0x64c008439d873a) (w 0x460a080108327 0x12da097c135025d 0x64c0454135826a 0x2872050c4ad0142)) (q (w 0x2fc39041418782 0xfa41c6419381a2 0x12561f2844b0a62 0x25ea1fdc57107f5) (w 0x122c0a0435586aa 0x15c426c844a8283 0x123c199848c894f 0x81402283ce896f)))) (q (q (q (w 0x29ac1bf4045841e 0x207418084ec841f 0x12340008602879f 0x12fe54182d4897b) (w 0x42263c6130541 0xfa4273405d80ba 0x183a264c423085a 0xb6e2ef82db153e)) (q (w 0x226a0a6c9910299 0xcac21a44cf85da 0x5450e44d18692 0xe3423f84e6802b) (w 0xcb404544d786de 0x4f41b044e9865e 0x1944e4881c89db 0xdbc29844ef8272))) (q (q (w 0xfa41b4844a86df 0x76032801c89e3 0x111456444f5816e 0x42c0d7804a888b) (w 0x352025c03b0222 0x2de06780b712da 0x18020d7c00109c5 0x15d441f44f7891a)) (q (w 0x13f617387ea89f3 0x32c282c8e708e9 0x1ef2283ca470596 0x27bc05c850f818a) (w 0xefc11045118596 0x143a1afc3fd06be 0x143e12682990536 0x143c126829309f9))))) (q (q (q (q (w 0x68c06d83568a1f 0x68e19582cb0a1e 0xf941be81c10a61 0xb743f14513841a) (w 0x12340d0451b902a 0x23a403282790a3b 0x148e170833b075a 0xcec032803b04f1)) (q (w 0x283a01dc523052a 0x151c1384523852e 0xb4a29dc1d7014a 0xff2169c43d0706) (w 0x13521c1c32b0692 0xc4c284838b09ba 0x130603d84c08a7f 0x422a0c425143d))) (q (q (w 0x4f405f84af090e 0x6741098584890f 0x5d2120c2410322 0xc720bac32b0692) (w 0xc6c58f84c309a6 0x16f42e98971056e 0x9b40f48a64863b 0xcc41b6454387ce)) (q (w 0x88c10243318092 0x3945a2422384be 0x130212fc2050752 0xdb62e9849309ba) (w 0x88c34f867104bd 0x7ac14688a08447 0x16f404f822304a6 0x61427083428447)))) (q (q (q (w 0x10044b583750a12 0xc4498428d9306 0x844268422d845a 0x1306027899c8927) (w 0xbc20aac28102aa 0x2882178c463034e 0x44431f816b1786 0x7440e5834b00be)) (q (w 0x4462188107145a 0x24c44a480e70685 0x126c35f40e7945a 0x25ec2638285050e) (w 0x118419c434b8542 0x151e33b8bc689c3 0x142436d816f09d5 0x8341be84948a9b))) (q (q (w 0x15760688564892b 0x18022b0c1f90edd 0x103c3b64565873a 0x90616582408ad7) (w 0x12b22bac37d1249 0x44e1f484c90226 0x13a41af457f885a 0xfac1fd435f841a)) (q (w 0x94612882130b22 0xfee1cf837d0109 0x8341be83e507f9 0x160609e835c87fb) (w 0xeca128c1ff04a1 0xd741c9816b15c2 0x1b7c13f83070b02 0xfa4109888901da)))))) (q (q (q (q (q (w 0x21040ff84d907d6 0x9fe40285bd0f62 0x44e21683e30225 0xa7202ec88b00b9) (w 0xf3c3cd439396aa 0x2c9404c82b28767 0x1d1c1358ac50512 0x2efc13c85bd1082)) (q (w 0x2fc2ae4099900a 0xd261a4810284d7 0x100435284a70b1d 0xf8e1d5835a879f) (w 0x157605f80d102c9 0xd641b0819d09d1 0x13a40c8835a86b3 0x160e37d824686c3))) (q (q (w 0x13da1f1c32b07c5 0x8943b644f79182 0x16161e08058844b 0x32c166853d08e9) (w 0x36c1b0821288eb 0xf5c21a435986b2 0x15d21b0c369073e 0x177c2bd4369873e)) (q (w 0xadc18588148aeb 0xc6c18580668af7 0x1616245858480cf 0x20122bdc57b0fdd) (w 0x34c3de406780ce 0x9cc13140c18182 0x13c239808281a7 0x20e4208857100a)))) (q (q (q (w 0x362077c0ef01e1 0x4dc06940d984da 0x39409540d39136 0x2c7c2be84c3098a) (w 0x49a078c5b9056e 0x49e26180f108f2 0x20cc5d581ed036e 0x29f416d412b8bbe)) (q (w 0x1f9a0dbc57d0636 0xf041c941ed8032 0xa1c15042638c02 0x1f4c166847a850f) (w 0xe4e3f7875705b7 0x45c024826d0805 0x7d404540498cfe 0x17340c8819d01be))) (q (q (w 0x64602383968117 0x81412f81e907cd 0x2f44f785b6833b 0xd8a0fac2cb01fa) (w 0xb1c06180d70a7a 0xbbc06a879684bf 0x19642a880d886c7 0x23c3ed8823003e)) (q (w 0xa3c2398075064e 0xc921f3c7150ba6 0x196435781850db6 0x29a44ce83258716) (w 0x208c20084798ca6 0xf9c3ed8587809e 0x1f8a1f3c23b0fa6 0x16463e9830b056e))))) (q (q (q (q (w 0x16440ff82ed06b1 0x41c16787e707ce 0x129419987da87cf 0x267418587e2894b) (w 0x1322185c7db009e 0x13043f1804f14ae 0x1f9c252830b0fb6 0x92a185c7d307ce)) (q (w 0x81c39a80351612 0xe6201ac323035a 0x107422741ad888a 0x4341c480430662) (w 0xc2a021c0ed1262 0x2152185c363042a 0x22542ac82611346 0x46608c88548647))) (q (q (w 0xcd40e283bf0435 0xc2c10a87e88437 0xcc617187d48617 0x1faa185c30b042a) (w 0x2564033433581aa 0xcd642b8107066a 0x148c2da827b07f5 0x83406b80090f7a)) (q (w 0x14a406187b1066a 0x18c10340098fd6 0x97402788230ae2 0x225c031c26110ae) (w 0x201403a88890b96 0x41c03343358f62 0x8340314335866a 0x117c21284fa86c7)))) (q (q (q (w 0x22221f3c39f0422 0xe840f283070796 0xf2e1be849507fa 0x3b415a81e50435) (w 0xf2c04281131112 0xf9c06b80c30f7a 0x83414481ff0b7a 0x35c29140ed900a)) (q (w 0x30c3de40ed81da 0xd8c07681e103b2 0x243d88335112e 0x96c02540098fd6) (w 0x35444b817910ae 0x226c004881d100a 0x1382004c30b0fd6 0x12e03a87e30846))) (q (q (w 0x287a076c2ef0191 0x1252089c39f06fa 0x3b43aa41798a5e 0x1e6a10dc2150012) (w 0x33c3b7425b972a 0x2410d87eb056b 0x15cc2a8858e8013 0x100454d8a97008a)) (q (w 0xa3c04787db1306 0x1f9c3cb87150862 0x1fa42dc85d30eaa 0x38428c82c4808b) (w 0x28cc14c81f30496 0xbbc27f89491262 0x173402287db152e 0x1f9c3cb833b0e2a)))))))) (q (q (q (q (q (q (q (w 0x1163f485b90eaa 0x1f6c27f86331261 0x124a10dc75505de 0x1e5a147c1ff073e) (w 0x116022832b0436 0xf4a076c0ed0fd5 0x11210dc79704c2 0x1163f5800901da)) (q (w 0x114076c8e90fa9 0x30e0618142808b 0xc0c06a42c59602 0x11414982c7021e) (w 0xc0c087430b8012 0xd8e14982c7066b 0x215c15a804f14b1 0x43c2e6889704c2))) (q (q (w 0xc2c1628293058e 0x14aa15ac009008a 0xb161bf80150392 0xb141be82490b69) (w 0x10941d142018402 0x2dc40e42c5873e 0x80205bc7b110ae 0x76c06785290526)) (q (w 0x173440e80b7058a 0x2402282b5042a 0x39a022c2e90013 0x63c2108067064e) (w 0x201419d87b108e6 0x1dbc42b80090e8e 0x63c210808280cf 0x1dbc44b80670f62)))) (q (q (q (w 0x19e02288050012 0x22242e580630f61 0x2dc43d8408380ea 0x39e17380c8816f) (w 0xeca033c0670012 0x15ea100c00905ba 0x19c100813905ba 0x19c5b042018012)) (q (w 0x1f0c29540678012 0x7fc1678358842b 0xb162f88044856b 0x20841cb804f0f39) (w 0xc2e3ad836506ce 0x260c3f342c5858a 0xe5e3cb87550fb6 0x5ec1de85cb08ed))) (q (q (w 0x123c220843d091a 0x11cc04488688767 0x1d443af876b0802 0x123c24683b3029e) (w 0xece1b980750342 0x1e643fa89831001 0x14ac1b983b30eae 0x159c00084e30ace)) (q (w 0x13c5c1848c8767 0x9b425143cb8342 0x2b4451487e70472 0x1e5c3ed8075064e) (w 0xf2c3fa42398fa6 0x8e611c88ed0f32 0x8e43ab88ed0ea9 0x138c1d98529038e))))) (q (q (q (q (w 0x1d5a11cc5670002 0x9840b442918522 0x1f6c3f3879706e6 0x19ac3fa4169872e) (w 0xece40089af0f32 0x10c41e5c05502d1 0x1c321e9c2010472 0x22142e584230906)) (q (w 0x15c0e743e78002 0x134c07281dd0136 0xc6c2be80390da6 0x15e39387a10df6) (w 0x260c13083730259 0x35c379409b8802 0x172c21184510906 0xf9c02b809b0f52))) (q (q (w 0x15e2dc800100ea 0x1e643fa809b1001 0x80411c83d300ae 0x172c01783ca80af) (w 0x1d5c09c80750ece 0x80411c843100ae 0x6fc01581e280af 0xe8402a87e28057)) (q (w 0x1d400084310056 0x1fd433588008057 0xac3ab80d78f32 0x80402b81c70472) (w 0x213c14b83a08057 0xa941d040e58dda 0x19ac442412d8002 0x1d4072812d0f52)))) (q (q (q (w 0x7840ec81c70002 0x35e0e3823901ae 0x4e414885cb005d 0x80402b802b01ae) (w 0x109421683468057 0x42a2851a80af 0x149402b820e81af 0x1f9a02bc2730002)) (q (w 0xadc06b40e580aa 0x35c1d987d281af 0x15e11c81f900ae 0x15ea06bc0010a89) (w 0x35c11c81f903b6 0xae100802b00ae 0x1ebc0e682610449 0x80411c87e9112a))) (q (q (w 0x120c4fb412d8056 0x4e600085cb0846 0x4b409c8075110d 0x151401582011006) (w 0x804000802b0082 0x208c02784788057 0x201444b84010f62 0xb143b7802b10ae)) (q (w 0xa7c17382b4825b 0x4e616282dd103a 0x215c09c80b7112d 0xb143b78009025a) (w 0x5f419040b78056 0x1f6c2c38796825b 0x4e60a9812d0fa6 0x6820bec3ab0969)))))) (q (q (q (q (q (w 0xb740be880d096e 0x4b60a9812d0272 0x4e600083ab0a8d 0x4e43f381db1031) (w 0xa7c07241bf825a 0x3960968431037e 0x1f6c3cb80f702d1 0x5a6072812d01ef)) (q (w 0x153c0bd83cf1425 0x13dc0dd8b550cee 0x6fe00083ab0bfe 0x6fc3cd809b1019) (w 0xec40641cf83b6 0x54413083cd1452 0x71c0ec81e10186 0x8340b481bf039e))) (q (q (w 0x4b402a80e5025a 0x12344c840c38862 0x1dac20082f704ca 0xbc0a9875f0eb2) (w 0x30c000820d0eaa 0x1540be882a81cb 0x30e21880c301ca 0x4072c18906f5)) (q (w 0x406180e4825b 0x20e2015c02b016e 0xd941b388211666 0x76c40440b78056) (w 0x8e405b805701ae 0x15e01582c51082 0x6242bf813f1061 0x16f402b80c304e6)))) (q (q (q (w 0x20f4420875b0fe2 0x14fa015c2c50056 0x10044e485570aa2 0x2de0eb80c080af) (w 0x225c4c183730a56 0x2702061c8570f62 0x15c4060846b03e6 0xdcc2c78387088e)) (q (w 0x260c2008823084a 0x8cc1f9822b010a 0x2564061854f0392 0x10c402287b110ae) (w 0x2dc444b40c38056 0x39617f87b110ae 0x241a680090186 0x110c1f880a08187))) (q (q (w 0x38429588bd1502 0x75c0e280a908a6 0x24c413d829903e6 0x1ec42e680f90182) (w 0xb7440e82e710ae 0x2524519824a8143 0x215c06c82e7152e 0x1ec444b80a10a9e)) (q (w 0x9c01580450e8e 0x39400482dd0186 0x9e004834d0012 0x544381829b0799) (w 0x159c05281530b9a 0x114c2a082d88143 0x9ec14c81f303ae 0x2860a980010142))))) (q (q (q (q (w 0x1e840d084b70f59 0x14ac29d8a128153 0x132c24682d312b2 0x6842b380010972) (w 0x159c27185cd0152 0x2ce433540a98002 0x1f6c1cb87e706e6 0x173408180b30f2e)) (q (w 0x412483a28187 0x3e61d687d481b3 0x40c05480c301b2 0x29ea09fc02b0b9a) (w 0x158c2b4879706a6 0x2a5c54d82d482a3 0x1f9c52e826108de 0x5a62a785b90e2a))) (q (q (w 0x5a414983530319 0x4fc2b4856302a2 0x173408180a90002 0x1f5209fc02b004e) (w 0x10941a983cd0076 0x158c06b8015802a 0x40c09f81af0ad2 0xb9401580270b9a)) (q (w 0x9c2e681030152 0x123c199403b8056 0x159c0d080d3097a 0x1fa444a80550be2) (w 0xec02080b310aa 0x173421880270206 0x152c41040278056 0x9a01dc36506ce)))) (q (q (q (w 0x114c00b40278616 0x2da00bc1f303ae 0x260c1b9852b12b2 0xed4174889710ae) (w 0xe7c16c80c08153 0x215c0428959084a 0x2a40e4823305d2 0x2a60158027076a)) (q (w 0x2b4414d80ad1325 0xba43d888570f7a 0x1734052852b038e 0x2961bf83990012) (w 0x21418082510b01 0x2942a781c90816 0x2a414781ff07fa 0x24013802b0656))) (q (q (w 0x22042c00916c2 0x1dba042c08501ca 0x1161858085008a 0x9842b886790fb5) (w 0xeac09c87970706 0x21605080010166 0x1f9c1b98b390abd 0x1f6c1cb87970faa)) (q (w 0x1141a4808501b2 0x52052c02b004e 0x21405285690ac6 0x9c02283490b9a) (w 0x158c0c640158056 0x5409640858ad2 0x5f200ac027008a 0x9c022801505ca))))))) (q (q (q (q (q (q (w 0xb4c29d8912804f 0x1540d0856712ae 0x29600085cd0862 0x11400a82dd004e) (w 0x16e41ef40158056 0x97a013c067107a 0x1f5c42080d50606 0x39c00a402b8012)) (q (w 0x9e013802b008b 0x2d82015c7d70011 0x54067802b004e 0x54067802a804f) (w 0x16f42ec89e080cf 0x2441e87f11082 0x84422f84ac8013 0x2602280088153))) (q (q (w 0x540d182e900cd 0x19c1728009004e 0x54067802b16c2 0x5402587d28013) (w 0x5f42b38001012e 0x9e00480e902a6 0xb9c3ea82e10a39 0x2401381530a3a)) (q (w 0x2dbc3418a12804f 0xb4c295853b06e2 0x25c24784b90996 0x540be81f50342) (w 0x159c01385cd0002 0xb74052402b8012 0x2401380a10056 0xae0fe8798804f)))) (q (q (q (w 0x33c02a83390fa5 0x5421884610846 0x56a022c009004e 0x10c402280cf00aa) (w 0x1160048027002a 0x25c0d485270a05 0x54022834f026e 0x22022c0090002)) (q (w 0xcbc097404b8276 0xd8405e80c90e62 0x15a42b1829d07ae 0x400a80cf0096) (w 0x2402283ab041a 0x2bc42898b268097 0x9842cb854f0bfa 0x1f6c3cb838d0802))) (q (q (w 0xeac01380010272 0x154022804b0012 0x33c00480270862 0x2a40d4404b802a) (w 0xeac025834f034e 0x1160048015008a 0x12e218805501f1 0x1160228009004e)) (q (w 0x112033c21909c5 0x632022c015019e 0x43018a6b0ad2 0x2862b18512812f) (w 0xf3414d80cd0361 0x400a842505b2 0x404240a98b9a 0x2b617287e6810b))))) (q (q (q (q (w 0x1142e680a9012d 0x15438140b78012 0x2dc14c829b019a 0x11401380150862) (w 0x1a0c3ed40b78012 0x7d405680550fc6 0x123c01380150862 0x2b60228009016e)) (q (w 0x2b424682f30149 0x2960048045016e 0x15bc05281570fa9 0x2dc247848d015a) (w 0x1f41af40a58012 0xeac26884b302ba 0x400a82cb03ea 0x1f600480a9004e))) (q (q (w 0x29403e804b0011 0x362013c045004e 0x2a42e68293010a 0x19c0c4404b8012) (w 0x12c01381a9026e 0x400a80450152 0xba444b40098012 0x1f6c4ac8796802b)) (q (w 0x8d410e40278eaa 0xe140bb81df0016 0x14ac1dd83af01c6 0x208c3f3400b8012) (w 0x1163aa87db0f2e 0x12e3f081b90fd5 0x14d43f3808f003d 0x166c26287db0486)))) (q (q (q (w 0x11242dc88330096 0x127438a87d70fa6 0x1fac2e980090fc2 0xe1c0fd8928803f) (w 0x38426c845d0542 0x215c419857d0986 0x5417488050f62 0x12e2e5801f0506)) (q (w 0x19e0ad82e907dd 0x1f4c00f84dd0985 0x15d4365809e803f 0x134c0f48413155a) (w 0x2a0c18d88330096 0xba443f88050f62 0x2400f83df002a 0x102200ac0670b72))) (q (q (w 0x5414f801f890a 0x1564016404b8012 0x2402589d9042e 0x562025c5d3002a) (w 0x260a033c5290196 0xfb429587b106e6 0x2443f852910ae 0x1f404183ec80fb)) (q (w 0x1f6004887f100a 0x148408b82f50d49 0x58c357838b131a 0x15cc2ad809f0266) (w 0x2a0c041c5950b2e 0xfb4200826108e6 0x1dbc23a88570f62 0x1d1c420880500fa)))))) (q (q (q (q (q (w 0x54004804b10fe 0x276400f404b8892 0x5414f80090ba6 0xa3200fc04b0a9e) (w 0x1ec44c183b9078e 0x8f42c785970ae6 0xfb454188570802 0x112419d8093064e)) (q (w 0x21fc42087470a9e 0x9843d8407d8012 0xfb442b84010b2e 0x201403e876f08ea) (w 0x12c2a7801f10fe 0x88a00fc0150012 0x156434d87fd06da 0x85c03b84890aaa))) (q (q (w 0x1ec39b8b6d0522 0x272401585b90ba6 0x2411883ef093a 0x239c17680668097) (w 0x153c02582cd0176 0x8c41f7849d1392 0x5600a8009003e 0x239c05d80cb0de5)) (q (w 0x240758b56803f 0x2410b82788097 0xbe411b40678096 0x2072033c0670606) (w 0x9e4033807b8262 0xd0a00ac009002a 0xf142864067830a 0xd0c299804d080e)))) (q (q (q (w 0x1ccc41685f10b0a 0x2ce4476404d8012 0x19641ca807d86e6 0x132044c4010112) (w 0x142426e808900aa 0x11cc301848f12d6 0x213420081f10f4e 0x1d443d833b0002)) (q (w 0x159a026c0090ff6 0x243f0804d00aa 0x122c2998a1e809b 0xdd430189a9033a) (w 0xc9c1c3847306ee 0x1143cb83971506 0x1f9c3aa87db004e 0x22600087d70e2a))) (q (q (w 0x23b2047c48f0875 0x1f404740a5838e 0x172c54980890c06 0x54004804d0002) (w 0xc9c516822c80fb 0x22142108473031e 0xac148873716da 0x13403a807d02b6)) (q (w 0x143203ec0150b72 0x19641ba823d09f2 0x2dc441189831636 0x1fc422487f50802) (w 0x1ff2044c799145a 0x20045418089044e 0x17c403e87570fa6 0x1f600a804d0002))))) (q (q (q (q (w 0x45438180a701f5 0xdcc1bb852b067a 0x684247814f0242 0x11cc38a87d700ea) (w 0x98404140898fce 0x2a0c20084730112 0x1c543f387db0f2e 0x1112041c0750fae)) (q (w 0x180c295808987b2 0x20c052808f8002 0x25ea041c107009a 0x23c0e38603091e) (w 0x1f404187d30002 0x1d52026c015009a 0x1f62b387e701ee 0x159c2a7821b0fcd))) (q (q (w 0x20c17285668107 0xe242b984d48107 0x20c02640a5874a 0xccc033404d802a) (w 0x180c247884d12d6 0x243d387330002 0x98423782d480cf 0x15a42b1856700b2)) (q (w 0x11cc19380670a9e 0x20b439987650f4e 0x15b2033c0750012 0x20e00086030112) (w 0x19c41d4855b05a9 0x98437d8a830a66 0x1e843938a1308e6 0x19ac0a14089864e)))) (q (q (q (w 0x10ec1b9852b038e 0x29e0008603091e 0xca41e0848b0111 0x288404180a70e4e) (w 0x64301848f13e2 0x42e584510012 0x11cc13084be8113 0x29e3d087271042)) (q (w 0x47c3ce83110609 0x163c11e82610ae6 0x29c20080370b2e 0x2242a78567076e) (w 0x19c2e5802f064e 0xde19d80090032 0x2dbc299828d109d 0x24c24783c10916))) (q (q (w 0x264402940898e6e 0x11cc54180890342 0x1cdc5b6802b064e 0x1d403380370522) (w 0x6419d80010b72 0x159c041402b8012 0x59c04d87f4806f 0x643cc85cb08a2)) (q (w 0xa9c04d40538012 0x16fc23d8a9d014a 0x14c3fe84b109be 0x1fec3f887571506) (w 0x42dc802b0f32 0xdc0048019053e 0xdba015c015009a 0x19e4419857103ca))))))))) (q (q (q (q (q (q (q (q (w 0x4240d885cb0dda 0x1d438088e702ca 0x984065877f11ce 0xb3405d88e7003e) (w 0x13400c80370056 0xb5200fc0150012 0x954239846f029e 0x1e6c2a78219091e)) (q (w 0x17fc30088090e3a 0xb5c5458183096a 0x7c00a82790002 0x2400f822f0012) (w 0xe44534828c802b 0xe5c01380450eaa 0x1c543eb80090fc2 0x7e3ed87e70f2e))) (q (q (w 0x19e414582450561 0x62c0f582590cde 0x24a44c680470686 0x61c036818a8057) (w 0xe2c35a86af0cea 0x41c17780458056 0x1334284814b003e 0x11243ed896b0802)) (q (w 0x1c543eb823b0676 0x243f08797093a 0x24d43f1401f8fce 0x243f0849d003e) (w 0x29a4192401f8fd6 0x100402788230ca6 0x1360048b88808f 0x14e00a82e9003d)))) (q (q (q (w 0x95c18c81470d49 0x101c08d858e80cf 0x14dc29c85a680db 0x10cc041c06d0a1a) (w 0xa0459280670242 0x225c20088410e8e 0x2443f849b0922 0x2c9403380828113)) (q (w 0x124424d8089082a 0x21fc42087470502 0x19e44b84010012 0xe9c1c5833f09d5) (w 0xae02380450056 0x9b428685350cf1 0xdd4592834100da 0x10540aa89ab09b6))) (q (q (w 0x25ac28482570056 0x1d1c140833b00ce 0x1004004887f1082 0x15344b54045912e) (w 0x12c424f89511506 0x1d1c44b8401008a 0x215c279800910fe 0x5400f80530f62)) (q (w 0xba43e9401f8476 0x287a00fc01f100a 0x40dd86010782 0x1422022c00116aa) (w 0x1f6c2008679094e 0x4106879704c2 0x11424f87e702fa 0x7c00487e10756))))) (q (q (q (q (w 0x6ec1314045802a 0xbf4023c3ab0002 0x7c0be820d008a 0xaec3e9401f802a) (w 0x1d942c38018808b 0x243d3884d02be 0xe041fe800c80a7 0x2c0e98351068a)) (q (w 0x153c2a4802902ee 0x1dba033c5290012 0x11d43d888570b0e 0x14c0048019042e) (w 0x20e004802c80db 0x1ec403180c70edd 0x834036808305da 0x1fd40cc821680c7))) (q (q (w 0x1fec40287991002 0x7c00a800900c6 0x11d4194876e80c7 0x127c4f882ef0e8e) (w 0xe3c07982ae80db 0x196c099830d048a 0xc3c2ad855300be 0x165c31f86390c8e)) (q (w 0x8c3388a2104ba 0x10044b5816f02fe 0x215c44b895904c2 0xc0c3a388410f62) (w 0x16f4029849f00da 0x14c177880480a7 0x14e00f801500c6 0xf0453d81951425)))) (q (q (q (w 0x5ec25883bc80bf 0xbc54984d708b2 0x6c419780cb020a 0x11fc23e8483086a) (w 0x123c02f813500d2 0x18040dd8b550a9e 0xeac00c80130bfe 0x7c029800102fa)) (q (w 0x4e00a820d0012 0x8fc015401f8096 0x142428982570057 0x684247814112d6) (w 0x1c7440487ef0ace 0xb5c40684010f36 0x8ec3cd84f30012 0x2407587d50fde))) (q (q (w 0x23b44a788de805f 0x7c01782fd0ace 0x5407587d50fde 0x7e004801304f2) (w 0xb8c017c09905ad 0x4c11b800904b6 0xbec01787b08097 0x24009804b0af2)) (q (w 0x144c0a5802a805f 0x123c0a0896b0a12 0x10042cb854f1322 0x1e6c01b8255101a) (w 0x4404871d1032 0x54009801f005e 0x7c01b82df0b7a 0xb7c3f74015805e)))))) (q (q (q (q (q (w 0x7c0098037002a 0x18fc0a44015805e 0x5fc01186711442 0xb5c12a896b02de) (w 0x202438e879b101a 0xdc0048279093e 0xae01b82f70b7a 0xdc01582f70fdd)) (q (w 0xbc00f8013002a 0x4c3f487f90027 0x7e3fc87e8802b 0x13c4ec87c30a91) (w 0x225442a85d90802 0x1ebc004887d0ad6 0x1ebc00a83230026 0xf3200ac0131136))) (q (q (w 0x1e7c2e5842b0162 0x221c04781d7022a 0x159c18d85df11fa 0xae00980151006) (w 0xbe2e584290799 0x4c3f482e50055 0x1a5c4ff82148057 0x1d444385cb08a2)) (q (w 0x98442a8401009e 0x145c01b876d0f5e 0x200c02088950056 0xae00a80010026) (w 0xac106804715e5 0x11e00987e9002a 0xbcc40d84bb02f9 0x1fa414087af008e)))) (q (q (q (w 0xac00a80131006 0x18040dd8968808f 0xda025c0010756 0x4c025881b05be) (w 0x12e023802b002a 0x1e7c00d808110a9 0x273423f80690906 0x145c2ff86010eda)) (q (w 0x441e817d0756 0x11fc09a401b841a 0x206c0c0811880a7 0x12c24f87af0036) (w 0x200c00a802b008e 0x4e004801310fa 0x1f9a00ac5010fa9 0x1d5400487e1063a))) (q (q (w 0x6e3f580130fa6 0x6aa015c3770321 0x7a42ba836b001e 0x20cc2698a7d00e2) (w 0x1f9c4b8831b0afa 0x243f085d30fae 0x1fac3cb801b020e 0x134007c23b0fa6)) (q (w 0x106450381b68037 0x7a447688a903a2 0xc6c41984c309a6 0x1d1c140889708e6) (w 0x6c17487b11082 0x116c009823b001e 0x13cc3d8401b801e 0x3c00d82ff100a))))) (q (q (q (q (w 0x6e0e08494801f 0x87c0898a1f07ca 0x1602023c46507ba 0xfac02e821309d2) (w 0x12b2025c13d03fe 0x11c026c04b023a 0x4f40ff8359059e 0x1c0a023c2ed0026)) (q (w 0x11c198405d8172 0x12b2023c00f0fd6 0x17e09e81ff0096 0xf941be82330035) (w 0x13417482668037 0x7fc1ac82cf0036 0x3c28f8013027a 0x3e0238b61008e))) (q (q (w 0x3c023c2ef0fd5 0x2722007c00f05ce 0x57c09e85491682 0x13600482790032) (w 0x77c1fc820b024d 0xdcc29380e30736 0x20b42e98529009a 0x1d94426804f0032)) (q (w 0x11c2026c00902be 0x115c1e18203006a 0x9842ac81d5104e 0x643b28473009a) (w 0x20b405a87a702be 0x174c2dc829f0012 0x24ec1bb812a806b 0x1d4418d80f100de)))) (q (q (q (w 0x1e843ce85d3018e 0x1522026c5d312e2 0x123c1ee89c9088a 0x4f400480c70006) (w 0xd40048019009a 0xb444738192809b 0xd409880c700c7 0xd60078013009a)) (q (w 0xc24786811391 0x243fd87990a52 0x100c0358b0c809b 0x58c36186850092) (w 0x125c2bb819f0356 0x754413845702c2 0x20044b8804d04c2 0xcec09e82db0726))) (q (q (w 0x243fd85d3053e 0x8bc3cc87f10e32 0x3c0098009006a 0x150c01c403585de) (w 0x266c003848f120a 0xa7c00c8857009e 0x21fc2b088410e8e 0x8b201cc13d0012)) (q (w 0x252458d899d02e2 0x13c4cd86470d6a 0x11cc420874710ae 0x98443f86710df6) (w 0x1ec401c80090032 0xaf201cc561100a 0xc41fc8b190b16 0x13c49883130056))))))) (q (q (q (q (q (q (w 0x10c1c58ac710ae 0x5b408f86b50dc2 0xe400c8473151a 0x21043a385b90ac2) (w 0x20143d8800910fe 0x11d417580c68063 0x21fc03d80310073 0x3c0098009006a)) (q (w 0x2fc06886f28063 0x123c2ec85f4806b 0x6403380350006 0x7fc1ac813d0012) (w 0xf4453d4035817e 0xf4008827d0732 0x4f40ff804b095e 0x11941ee81ac8087))) (q (q (w 0x12400180428093 0x83400d8035052a 0xbb400481ff027a 0x9ac031403585de) (w 0xd417682d10a7a 0xbbc009800f0062 0xd6177800f018e 0xe6c32c83770a85)) (q (w 0x13c18984491336 0x17c42b83f508d2 0xa7c09e8267095e 0x7fc00d88410e8e) (w 0x15845928b1f04fe 0x2443f801908ea 0x3c01887b10b7a 0x10e01a88050026)))) (q (q (q (w 0xc3c1838663040d 0x5ac32c802b048e 0x215c4a4804f0982 0x2c940218123151a) (w 0x11d42b08289163e 0x24420887f03fe 0x3c01887b10b7a 0xae01a88050026)) (q (w 0xac40e8427066d 0xae0048035001e 0xe1c11083bf0a61 0x1014274831306ba) (w 0x79458f830f011a 0x215c027899b040e 0x984420820d027a 0x20142de86fb03fe))) (q (q (w 0x10e00480190f62 0x1bec021808110ad 0x1ec400480191082 0xe43b74043900a) (w 0xb7c40e40398086 0xc401a802b0072 0x12d2007c013001e 0xb9c3ea402b826e)) (q (w 0xac13c82d70306 0x1592018c0090412 0xe609b80358002 0xe2021c0550fc1) (w 0x3c018804985d6 0x60c010404b8026 0xc4025827905ae 0x860048013001e))))) (q (q (q (q (w 0x10d41fe82110539 0xc60c4820d0002 0x1f8c24a82f10539 0xac404680ef03ca) (w 0xc418384e90566 0x1f5c0c4820d0002 0x1e5c59282890e2a 0x13600080728097)) (q (w 0x8c2b086710095 0x1f6c13082890b06 0x1f8412787d70f2e 0x5f411d85f10012) (w 0x13a404683070072 0x8e0c4804d0062 0x8c0be82fd0071 0x3c0108189008a))) (q (q (w 0x118c13a40238026 0x42b3801b0bfa 0xd200dc189041a 0x3e417e80130312) (w 0x3c01080230036 0x12401b401b8026 0x37422281a08043 0x532011c0010ada)) (q (w 0xc6c000846f08c6 0xe74301403184c2 0x8c018821905d6 0x11cc406857d14fa) (w 0x8bc404871d0f36 0x1e400085b90306 0x6c010800904f2 0x242011c013001e)))) (q (q (q (w 0x8442fe844b0ae2 0x28740c4800108c6 0xc60c4804d0f36 0xd60c481790141) (w 0xfdc01a82df0061 0x84011820d0312 0x24007801b00f2 0x6e00f800f8026)) (q (w 0x2a010c4ab1391 0x8a418b400b8a52 0x9f422e80110a5e 0x2fc2e5846d0852) (w 0x119418a829501a2 0x221a011c00f0026 0x4340708023133a 0x104009813d0016))) (q (q (w 0x2154267804f0036 0x3c40187af0eda 0x2c2a780208047 0x226c02084cf0046) (w 0x3c00d800910fa 0x121c1a8853c8017 0xf742224021862a 0x5dc06d8b2f0042)) (q (w 0x14a45d280290a56 0x104009800b0012 0x2552010c01b001e 0x2e94010852b0956) (w 0x226c00584cf0a52 0x3c00d800910fa 0x2c176840e8017 0x2e007889b0036)))))) (q (q (q (q (q (w 0x40a289cd0bfd 0x1040058021826e 0x2492005c00f0026 0x12bc1f284e9081a) (w 0x834007844b086a 0x8e005801303fe 0x13c419681c303ed 0x24941f2849507fa)) (q (w 0x9f2014c3dd06d2 0x28c00884ed0546 0x10d425784e9013a 0x7fc1cf821108ca) (w 0x1a5c2954031827a 0x441ea83d1015e 0x12bc011803d06d2 0xc409e81ff001e))) (q (q (w 0x8e009800b041a 0x120401e888b0021 0x2401183e908d2 0x4c005813d03fe) (w 0x83400480310052 0x4c005801b03fe 0x3c44d82ef001e 0x44267840e8023)) (q (w 0x226a008c00f0036 0x460078011087e 0x249200dc2e50fd1 0x65c2574023806a) (w 0x112c45883bf0822 0x8342318211086a 0x8c0c4804d0002 0x8440d80650eda)))) (q (q (q (w 0x2c0088189009a 0x24009800f10fa 0x3e5c487e08017 0x1f6c03b805703d9) (w 0x12744f887550f2e 0x1ec2008c2e90012 0xa8444b806f0222 0x1fac3b782831536)) (q (w 0x4600887471082 0x16e40088009001d 0x105c58d805a801f 0x6d458c85a704da) (w 0x4602786950366 0x1834272831f0cb1 0x162413683130c16 0x1bc0088a290b1a))) (q (q (w 0x287c1e285330fce 0x27241768a21120a 0xc247846507ba 0x1f6c2e98797009e) (w 0x1f5c38a87eb0eaa 0x4f42dc80090fc2 0x10dc24780508023 0x72c58d810d154e)) (q (w 0x1ec402782a103a2 0x21fc2b088570506 0xaac09e801105d2 0x2d5c00780090016) (w 0xfa007c00909ea 0xf6c3f340118012 0xcc07a8b190cbe 0x24c458d89e71442))))) (q (q (q (q (w 0x1f6c3cb8905009e 0xc043eb87150eaa 0x13f415580110956 0xa007c00f0016) (w 0x243cb8a1f07ba 0x96435d4011827a 0x17644ec8551051a 0xcec3f3896b02e6)) (q (w 0x127402787150fae 0x42009c0090fc2 0x4c14781ff07fa 0xcac3aa87db0f2e) (w 0xbbc005800f05d2 0x1c55389ec801f 0xa0c15081d10396 0x43458d887f0556))) (q (q (w 0x215c4a4816b009e 0x1dbc3f587b10012 0x1d42003c00f0016 0x745ab400f8586) (w 0x1c13c801511ea 0x66412040078012 0x2c3cb87e7090a 0x463ed87eb000e)) (q (w 0x106c4f7802500b9 0x314381401381fa 0x36c12680ff0532 0x5616585cd046a) (w 0xd5c183841f01bd 0x1c543eb806f002a 0x243f085b912e2 0x66c00987e30ba6)))) (q (q (q (w 0x443f382ed0596 0x46003800b0fd6 0xe3418382b911f1 0x36c07e83570bbe) (w 0xba428785070a22 0xb2c2e685b90022 0x46003819b0016 0x119c1e4852d0129)) (q (w 0x9340d280050b62 0x241ab80db0426 0xcac0cd82cb0b9a 0x1fac17680058016) (w 0x141a009c0070022 0x44009800505fe 0xd6a002c0070016 0x44195800503fe))) (q (q (w 0x2c00382cb0336 0x141738046800b 0x145b080ec800b 0x6c422681e6800b) (w 0x239c05f80d10aba 0x1e14985cd058e 0xbb4004808704f1 0x13d400383370023)) (q (w 0x2ebc002800b0012 0xa003c00b000a 0x2fc0ff81430942 0x2c040ba88e703c2) (w 0xe00482c70116 0xcdc0088065150d 0x2c004800304f2 0x145d78007000a)))))))) (q (q (q (q (q (q (w 0x98401640038016 0x1ec442b804f14b2 0xb1c08783630ede 0x1e14985cd0012) (w 0x13bc18185290d01 0x1c13c83370956 0xbbc00140078012 0xcac21782be8023)) (q (w 0xcdc3b787b1058e 0x173400480070022 0xc00580050526 0x32c1648504800f) (w 0x14001800705de 0x45441d40038016 0x21ec38580591306 0x25ea002c84d0f4e))) (q (q (w 0x32003c70304d2 0x1400381150252 0x173414d80aa800b 0x1414c8016800f) (w 0x123c1e0848b000e 0x173408180090342 0x2dc443d40058072 0x363f0884d0f4e)) (q (w 0x2d3a008c2e50f2d 0x28a4568828504a6 0x298c143834b0542 0x1f40614013839a) (w 0x1bec1bb8852802b 0x540e68013098e 0xaac00680110076 0x2401c85cd0206)))) (q (q (q (w 0x16001800b000a 0x11542d9852f1501 0x230c26c83bd09ce 0x123c08580e10a16) (w 0x12d40d0817b1526 0x1734081817d0056 0x4e001800b0012 0xf8200ac2fd004d)) (q (w 0x2c6c03782071632 0x93c3ed8261009e 0x5400882fd151a 0x127c00640118012) (w 0xb9c50f400d86f2 0x1364006828f009a 0xcac1d583fd09a2 0xaac00280130022))) (q (q (w 0xc08180090002 0xd52002c00b0b9a 0x123c0a083750a66 0x824301800f1306) (w 0x1c7440480010ace 0x1e6a006c00904f2 0xab416b800d0612 0x173400181030012)) (q (w 0x143ea82e70016 0x16004800303de 0x287c006c271011d 0x342c240118ace) (w 0x360d085670012 0x159c0048ac90a55 0x4c0e3897a8027 0xf042458011001a))))) (q (q (q (q (w 0xc0d08007091e 0x1a0c1c5400d8016 0x27c247898d0d5e 0x15cc2ad8991040a) (w 0x2a5c54d85950b2e 0x1f6c1308a830802 0x1f5c38a87970fce 0x10c17285b90002)) (q (w 0xe40cd83e3001a 0x2c00282cb0012 0x14bc09240118006 0x45426c87030202) (w 0x3f4047850913de 0x1f6c20086830fc6 0xac16585cd0fce 0x684247817d0ace))) (q (q (w 0xc00882eb05ce 0x1f52002c00b000a 0x1400682e705c2 0x1417280f8801b) (w 0x27d404d4005801a 0x2400c803704aa 0x81c1c68a88801b 0x180c12a802f0122)) (q (w 0x341ce8209012e 0x3c156804f0032 0xa4c2e68baf0206 0x3600480b30002) (w 0x4615480bb04dd 0x9e400086ab0745 0x1400680090166 0x14aa009c00b0006)))) (q (q (q (w 0x12640e386f50122 0x2c6c54684370cd6 0x10e41b983750ada 0xfc423484a8802b) (w 0xa4c2fe8085005e 0x1c7400a8189009a 0x3c156801d1012 0xa7c12785cd0206)) (q (w 0x41d18413001a 0x2400580b304f2 0x5e0098003000a 0x24d41f284f104ed) (w 0x62400b848f0582 0x74404871d002a 0x1734081800f055a 0xe8c20980b304f2))) (q (q (w 0x24127800d0002 0x140018013053e 0xb24008400d8016 0x1414983a3001a) (w 0x600580030002 0x9c40944003803e 0x21f4247800b000e 0x40d089690012)) (q (w 0x1db45158003000b 0x23a003c0010f5e 0x6f2006c567022a 0x36c02983b100c2) (w 0x2cac1ff83cd00fe 0x6840038005001a 0x400585cd0012 0x1fa457980030ace)))))) (q (q (w 0xac57940058002 0xc00087e9000a 0xc000801a8007 0x2c0405f86968007) (w 0xc14982c7066a 0x16000889b0016 0x1943b682c90a29 0x21f400280079036)) (q (w 0x2c00180090002 0x140598006800b 0x2c000887d0006 0x12) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h30 h44 h58 h64 h74 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2028,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z327 71),Z4139,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3501⟩,⟨Z535,(R u30 Z1519 30),Z2437,Z3866⟩,⟨Z774,(R u114 Z1757 114),(R u115 Z2843 115),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4079 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1087 30),Z2086,Z3262⟩,⟨(R u71 Z369 71),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2343,Z3613⟩,⟨Z599,Z1571,Z2487,Z3912⟩,⟨Z800,(R u37 Z1876 37),(R u57 Z2925 57),(R (R Z3987 u84 84) u100 100)⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u7 Z1146 7),Z2154,Z3323⟩,⟨(R u74 Z473 74),Z1391,Z2367,Z3670⟩,⟨(R Z702 u94 94),(R u30 Z1620 30),(R u37 Z2716 37),(R Z3932 u120 120)⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),(R u57 Z3012 57),Z4006⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1195,Z2253,Z3430⟩,⟨Z493,(R u30 (R u29 Z1503 29) 30),Z2389,Z3757⟩,⟨(R u71 Z746 71),(R Z1658 u94 94),(R Z2778 u50 50),Z3949⟩,⟨(R u114 Z910 114),(R u101 Z1941 101),(R u57 (R u29 Z3123 29) 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2033,Z3226⟩,⟨⟨(R u71 Z332 71),Z4145,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 (R u29 Z1248 29) 57),(R u101 Z2320 101),Z3519⟩,⟨Z551,(R u29 Z1554 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3897⟩,⟨Z778,(R Z1788 u51 51),Z2863,Z3972⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1112,(R u121 Z2102 121),Z3300⟩,⟨(R u1 Z398 1),(R (R Z1336 u94 94) u122 122),Z2347,Z3639⟩,⟨(R u29 Z618 29),Z1585,(R u116 (R u114 Z2580 114) 116),(R Z3916 u100 100)⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),(R Z3991 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4103 u100 100),Z158,Z158⟩,(R u71 Z1161 71),Z2170,Z3328⟩,⟨(R u74 Z479 74),Z1423,Z2371,Z3696⟩,⟨(R u7 Z713 7),Z1639,(R u101 Z2742 101),Z3936⟩,⟨Z865,(R u37 Z1911 37),(R u121 Z3038 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4125 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1199,(R (R Z2273 u100 100) u124 124),Z3446⟩,⟨Z499,(R u30 (R u29 Z1507 29) 30),Z2404,Z3773⟩,⟨Z754,(R u37 (R u1 Z1677 1) 37),(R u114 Z2796 114),Z3953⟩,⟨Z919,(R u37 (R u7 Z1973 7) 37),(R u121 Z3137 121),(R Z4031 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1041 29),(R (R Z2060 u100 100) u120 120),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 (R u29 Z1254 29) 57),Z2330,Z3545⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1558,Z2467,Z3901⟩,⟨Z787,Z1822,(R (R (R Z2881 u52 52) u64 64) u184 184),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1126 u94 94),Z2117,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u74 (R u65 Z421 65) 74),(R (R Z1363 u28 28) u155 155),Z2354,Z3647⟩,⟨(R (R Z650 u69 69) u93 93),Z1597,(R u115 (R Z2646 u113 113) 115),Z3920⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R u121 Z2941 121),(R Z3997 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4107 u100 100),Z164,Z164⟩,Z1182,Z2201,Z3384⟩,⟨(R u74 Z483 74),(R (R Z1445 u84 84) u124 124),Z2375,Z3743⟩,⟨(R u7 Z722 7),Z1650,Z2755,(R Z3940 u84 84)⟩,⟨Z878,(R u101 Z1932 101),Z3105,Z4016⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4129,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1203,(R u37 Z2278 37),Z3471⟩,⟨Z512,(R u30 Z1511 30),Z2414,Z3816⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2806,Z3959⟩,⟨Z954,(R u101 (R u71 Z1999 71) 101),Z3158,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4075 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1056,(R u57 Z2074 57),Z3258⟩,⟨⟨(R u7 Z344 7),(R Z4164 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),Z2336,Z3603⟩,⟨Z579,(R u29 Z1565 29),Z2483,Z3905⟩,⟨Z794,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2919 57),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4095 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u74 Z467 74),Z1384,Z2361,Z3663⟩,⟨(R u74 Z679 74),(R Z1605 u93 93),(R u37 Z2708 37),Z3924⟩,⟨(R Z833 u145 145),(R u101 Z1899 101),(R u57 Z3000 57),Z4002⟩⟩,⟨⟨⟨Z264,(R Z4113 u100 100),Z264,Z264⟩,Z1189,Z2220,Z3390⟩,⟨(R u74 Z487 74),(R u30 (R u29 Z1451 29) 30),Z2382,Z3752⟩,⟨(R u71 Z736 71),(R Z1654 u94 94),Z2768,Z3945⟩,⟨(R u114 Z899 114),(R u101 Z1936 101),(R u57 (R u29 Z3112 29) 57),Z4021⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1222,(R u37 Z2291 37),Z3495⟩,⟨Z525,(R u30 Z1515 30),Z2427,Z3823⟩,⟨Z770,Z1730,Z2821,Z3963⟩,⟨Z971,Z2023,Z3187,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4047 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z993 u52 52) u148 148),Z2029,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z328 71),Z4140,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 (R u29 Z1242 29) 57),(R u101 Z2313 101),Z3503⟩,⟨Z538,(R u30 Z1520 30),Z2439,Z3868⟩,⟨Z775,(R u114 Z1758 114),(R u115 Z2850 115),Z3969⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z4080 u100 100),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u30 Z1091 30),(R u121 Z2093 121),Z3263⟩,⟨(R u71 Z370 71),(R u74 Z1317 74),Z2344,Z3632⟩,⟨(R u29 Z605 29),Z1572,(R u57 Z2506 57),Z3913⟩,⟨Z801,(R u37 Z1880 37),(R u57 Z2926 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,(R u7 Z1148 7),(R u74 Z2158 74),Z3324⟩,⟨(R u74 Z476 74),Z1392,Z2368,Z3689⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2719 37),(R Z3933 u124 124)⟩,⟨(R u65 Z851 65),(R u37 Z1907 37),(R u57 Z3015 57),Z4007⟩⟩,⟨⟨⟨Z290,Z4118,Z290,Z290⟩,Z1196,Z2256,Z3441⟩,⟨Z494,(R u30 (R u29 Z1504 29) 30),Z2392,Z3767⟩,⟨(R u71 Z748 71),Z1659,(R u114 Z2784 114),Z3950⟩,⟨(R Z911 u84 84),Z1958,(R u57 (R u29 Z3124 29) 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2034,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),(R u101 Z2322 101),Z3521⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u29 Z1555 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3898⟩,⟨Z779,(R Z1791 u51 51),Z2869,Z3973⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4084,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1118,(R u121 Z2106 121),Z3306⟩,⟨(R (R Z410 u10 10) u137 137),Z1341,Z2348,Z3641⟩,⟨(R Z621 u5 5),Z1586,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3917⟩,⟨Z807,(R u101 Z1889 101),(R u121 Z2937 121),(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4104 u100 100),Z159,Z159⟩,(R u71 Z1165 71),(R (R Z2191 u44 44) u171 171),Z3351⟩,⟨(R u74 Z480 74),Z1426,Z2372,Z3701⟩,⟨(R u7 Z714 7),Z1641,(R u101 Z2746 101),Z3937⟩,⟨Z866,(R u37 Z1912 37),(R u121 (R u115 Z3039 115) 121),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4126 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1200,(R (R Z2274 u100 100) u124 124),Z3449⟩,⟨Z500,(R u30 (R u29 Z1508 29) 30),Z2408,Z3810⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u114 Z2797 114),(R Z3956 u120 120)⟩,⟨Z922,(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),Z2064,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1265 121),Z2332,Z3550⟩,⟨(R u74 Z573 74),Z1560,Z2471,Z3902⟩,⟨Z788,Z1831,(R (R Z2882 u52 52) u184 184),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u94 94),Z2122,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R Z1364 u28 28) u155 155),Z2356,Z3649⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1600 u93 93),Z2700,Z3921⟩,⟨(R u1 Z819 1),(R u101 Z1895 101),(R u121 Z2944 121),(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z178,(R (R Z4110 u100 100) u120 120),Z178,Z178⟩,Z1183,Z2217,Z3385⟩,⟨(R u74 Z484 74),(R (R Z1446 u84 84) u124 124),Z2376,Z3746⟩,⟨(R u7 Z723 7),Z1651,Z2757,Z3941⟩,⟨(R Z889 u50 50),(R u101 Z1933 101),(R u57 Z3106 57),Z4017⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4130,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1205,(R u37 Z2281 37),Z3472⟩,⟨Z515,(R u30 Z1512 30),Z2418,Z3818⟩,⟨Z765,Z1712,Z2808,(R Z3960 u84 84)⟩,⟨(R u115 Z958 115),(R u101 (R u71 Z2000 71) 101),(R u30 Z3178 30),Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4076 u124 124),Z35,Z35⟩,(R (R Z1073 u69 69) u93 93),(R u57 Z2076 57),Z3259⟩,⟨⟨(R Z360 u136 136),(R Z4165 u124 124),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u121 Z1277 121),Z2340,Z3604⟩,⟨(R u74 Z584 74),(R u29 Z1566 29),Z2484,Z3906⟩,⟨Z796,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2921 57),(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4096 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3320⟩,⟨(R u74 Z469 74),Z1388,Z2362,Z3665⟩,⟨(R u74 Z689 74),Z1606,(R u37 Z2710 37),Z3925⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u57 Z3002 57),Z4003⟩⟩,⟨⟨⟨Z266,Z4114,Z266,Z266⟩,Z1191,Z2221,Z3424⟩,⟨(R u74 Z488 74),(R (R u29 Z1473 29) u157 157),Z2383,Z3753⟩,⟨(R u71 Z739 71),(R Z1655 u94 94),Z2769,Z3946⟩,⟨Z907,(R u101 Z1938 101),(R u57 Z3116 57),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4136 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1231 u84 84) u120 120),(R Z2299 u173 173),Z3496⟩,⟨Z526,(R u30 Z1516 30),Z2430,Z3824⟩,⟨Z771,(R Z1735 u50 50),(R Z2829 u51 51),Z3965⟩,⟨Z973,Z2025,Z3198,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2030,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z4143 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1244 57),(R u101 Z2316 101),Z3505⟩,⟨Z540,(R u30 Z1526 30),Z2444,Z3895⟩,⟨Z776,(R Z1760 u100 100),(R Z2856 u120 120),Z3970⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4081,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u30 Z1094 30),(R u121 Z2096 121),Z3293⟩,⟨Z386,(R u74 Z1322 74),Z2345,Z3633⟩,⟨(R u29 Z609 29),Z1578,(R (R Z2511 u50 50) u51 51),Z3914⟩,⟨Z802,(R u37 Z1883 37),(R u57 Z2928 57),(R Z3989 u84 84)⟩⟩,⟨⟨⟨Z156,Z4101,Z156,Z156⟩,(R u7 Z1149 7),(R u74 Z2161 74),Z3325⟩,⟨(R u74 Z477 74),Z1393,Z2369,Z3690⟩,⟨(R u7 Z707 7),Z1637,(R Z2722 u181 181),(R Z3934 u124 124)⟩,⟨(R Z859 u113 113),(R u37 Z1908 37),(R u121 (R u115 Z3036 115) 121),Z4008⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,Z1197,Z2262,Z3443⟩,⟨Z496,(R u30 (R u29 Z1505 29) 30),Z2394,Z3769⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u114 Z2786 114),Z3951⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R u121 Z3132 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4067 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1028 29),Z2052,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z334,(R Z4149 u120 120),Z334,Z334⟩,(R u57 Z1251 57),Z2325,Z3524⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u29 Z1556 29),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3899 u84 84)⟩,⟨Z780,(R Z1813 u100 100),Z2875,(R Z3976 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4085,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1123 u94 94),(R u121 Z2109 121),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1358,Z2351,Z3644⟩,⟨Z629,Z1588,(R u116 (R u115 Z2627 115) 116),Z3918⟩,⟨Z810,(R u101 Z1890 101),(R u121 Z2938 121),(R (R Z3995 u84 84) u120 120)⟩⟩,⟨⟨⟨Z160,(R Z4105 u100 100),Z160,Z160⟩,(R u71 Z1167 71),(R (R Z2193 u44 44) u171 171),Z3352⟩,⟨(R u74 Z481 74),Z1432,Z2373,Z3706⟩,⟨(R u7 Z716 7),Z1642,(R Z2748 u113 113),Z3938⟩,⟨Z875,(R u37 Z1913 37),(R u121 (R u115 Z3040 115) 121),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4127 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1201,(R (R Z2275 u100 100) u124 124),Z3469⟩,⟨Z503,(R u30 (R u29 Z1509 29) 30),Z2409,Z3811⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),(R u114 Z2798 114),(R Z3957 u124 124)⟩,⟨(R Z940 u51 51),(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,(R u57 Z2067 57),(R Z3237 u191 191)⟩,⟨⟨(R u7 Z342 7),(R (R Z4162 u120 120) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1270 121),Z2333,Z3598⟩,⟨(R u74 Z575 74),Z1562,Z2480,Z3903⟩,⟨Z790,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u65 Z424 65),(R (R Z1365 u28 28) u155 155),Z2358,Z3651⟩,⟨Z652,(R Z1601 u93 93),(R u37 Z2703 37),Z3922⟩,⟨(R u1 Z821 1),(R u101 Z1896 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3999⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4111 u100 100) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1186,Z2218,Z3386⟩,⟨(R u74 Z485 74),(R u30 (R u29 Z1448 29) 30),Z2377,Z3749⟩,⟨(R u7 Z725 7),Z1652,Z2762,Z3942⟩,⟨Z895,(R u101 Z1934 101),(R u57 Z3110 57),Z4019⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4131,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1206,(R u37 Z2285 37),Z3475⟩,⟨Z519,(R u30 Z1513 30),Z2420,Z3820⟩,⟨Z768,Z1723,Z2810,Z3961⟩,⟨(R u115 Z961 115),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2080 57),Z3260⟩,⟨⟨(R u71 Z364 71),(R Z4166 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1282 u93 93),Z2341,Z3606⟩,⟨(R u74 Z588 74),(R u29 Z1568 29),Z2485,Z3909⟩,⟨Z798,(R u37 Z1873 37),(R u57 Z2922 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4097 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),Z2148,Z3321⟩,⟨(R u74 Z470 74),Z1389,Z2365,Z3666⟩,⟨(R u74 Z691 74),(R u30 Z1608 30),(R u37 Z2712 37),Z3926⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z3003 57),Z4004⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1193,Z2222,Z3425⟩,⟨(R u74 Z490 74),(R u30 (R u29 Z1501 29) 30),Z2385,Z3754⟩,⟨(R u71 Z740 71),(R Z1656 u94 94),Z2773,Z3947⟩,⟨(R u114 Z908 114),(R u101 Z1939 101),(R u57 Z3117 57),Z4023⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4137 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1233 u84 84) u120 120),(R u101 Z2304 101),Z3498⟩,⟨Z529,(R u30 Z1517 30),Z2432,Z3825⟩,⟨Z772,(R Z1737 u50 50),(R Z2831 u51 51),Z3966⟩,⟨Z976,Z2026,(R Z3205 u122 122),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2031,Z3211⟩,⟨⟨(R u71 Z331 71),(R Z4144 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3506⟩,⟨Z546,Z1553,Z2450,Z3896⟩,⟨Z777,Z1765,Z2862,Z3971⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4082,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1099 u150 150),(R u121 Z2100 121),Z3294⟩,⟨Z387,(R u74 Z1328 74),Z2346,Z3635⟩,⟨(R u29 Z611 29),Z1584,(R u116 (R u114 Z2579 114) 116),(R Z3915 u100 100)⟩,⟨Z803,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z3990 u84 84)⟩⟩,⟨⟨⟨Z157,Z4102,Z157,Z157⟩,(R u71 Z1158 71),(R Z2164 u122 122),Z3327⟩,⟨(R u74 Z478 74),Z1421,Z2370,Z3691⟩,⟨(R u7 Z710 7),Z1638,(R u101 Z2729 101),Z3935⟩,⟨Z864,(R u37 Z1910 37),(R u121 Z3037 121),Z4009⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4124 u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1198,(R (R Z2270 u100 100) u124 124),Z3445⟩,⟨Z497,(R u30 (R u29 Z1506 29) 30),Z2401,Z3771⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),Z2788,Z3952⟩,⟨Z918,(R u37 (R u7 Z1971 7) 37),(R u121 Z3136 121),(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1032 29),(R (R Z2058 u100 100) u120 120),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u7 Z339 7),(R Z4150 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u29 Z1253 29) 57),Z2329,Z3525⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u29 Z1557 29),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3900 u84 84)⟩,⟨Z782,Z1819,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R Z1124 u94 94),Z2112,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1362 u28 28) u155 155),Z2353,Z3645⟩,⟨(R (R Z646 u69 69) u93 93),Z1589,(R u116 (R u115 Z2630 115) 116),Z3919⟩,⟨Z811,(R u101 Z1891 101),(R u121 Z2940 121),(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4106 u100 100),Z161,Z161⟩,(R u71 Z1175 71),(R (R Z2194 u44 44) u171 171),Z3382⟩,⟨(R u74 Z482 74),(R (R Z1444 u84 84) u124 124),Z2374,Z3742⟩,⟨(R u7 Z720 7),Z1649,Z2753,Z3939⟩,⟨Z876,(R Z1931 u166 166),(R u121 Z3041 121),Z4015⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1202,Z2276,Z3470⟩,⟨Z509,(R u30 (R u29 Z1510 29) 30),Z2411,Z3814⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),Z2799,Z3958⟩,⟨(R Z943 u51 51),(R u101 (R u71 Z1997 71) 101),(R Z3155 u93 93),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1053,(R u57 Z2070 57),Z3253⟩,⟨⟨(R u7 Z343 7),(R Z4163 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1271 121),Z2335,Z3599⟩,⟨(R u74 Z576 74),(R u29 Z1564 29),Z2482,Z3904⟩,⟨Z791,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u65 Z430 65),(R (R Z1366 u28 28) u155 155),Z2359,Z3661⟩,⟨(R u30 Z668 30),(R Z1602 u93 93),(R u37 Z2706 37),Z3923⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2999,Z4000⟩⟩,⟨⟨⟨Z263,(R Z4112 u100 100),Z263,Z263⟩,Z1187,Z2219,Z3388⟩,⟨(R u74 Z486 74),(R u30 (R u29 Z1450 29) 30),Z2380,Z3750⟩,⟨(R Z728 u143 143),(R Z1653 u94 94),Z2767,Z3943⟩,⟨(R u114 Z897 114),(R u101 Z1935 101),(R u57 Z3111 57),Z4020⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4132,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,(R u37 Z2287 37),Z3488⟩,⟨Z522,(R u30 Z1514 30),Z2424,Z3821⟩,⟨Z769,Z1727,Z2815,Z3962⟩,⟨(R Z964 u84 84),Z2022,Z3186,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u57 Z2083 57),Z3261⟩,⟨⟨(R u71 Z368 71),Z4167,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,Z2342,Z3611⟩,⟨Z597,(R u29 Z1569 29),Z2486,Z3910⟩,⟨Z799,(R u37 Z1875 37),(R u57 Z2924 57),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4098 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),(R u74 Z2152 74),Z3322⟩,⟨(R u74 Z472 74),Z1390,Z2366,Z3668⟩,⟨(R u74 Z696 74),(R u30 Z1609 30),(R u37 Z2714 37),(R Z3931 u120 120)⟩,⟨(R u65 Z845 65),Z1905,(R u57 Z3011 57),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,Z1194,Z2250,Z3427⟩,⟨(R u74 Z491 74),(R u30 (R u29 Z1502 29) 30),Z2388,Z3756⟩,⟨(R u71 Z742 71),Z1657,(R Z2776 u50 50),(R Z3948 u100 100)⟩,⟨(R u114 Z909 114),(R u101 Z1940 101),(R u57 (R u29 Z3118 29) 57),Z4024⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R u101 Z2307 101),Z3500⟩,⟨Z531,(R u30 Z1518 30),Z2435,Z3854⟩,⟨Z773,(R u114 Z1755 114),(R Z2832 u51 51),Z3967⟩,⟨Z982,Z2027,(R (R Z3206 u94 94) u122 122),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
