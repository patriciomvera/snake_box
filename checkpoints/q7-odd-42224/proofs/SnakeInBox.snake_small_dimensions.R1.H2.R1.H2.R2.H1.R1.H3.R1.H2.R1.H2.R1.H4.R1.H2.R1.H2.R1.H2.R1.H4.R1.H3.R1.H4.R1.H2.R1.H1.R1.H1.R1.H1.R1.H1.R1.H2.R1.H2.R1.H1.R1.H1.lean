import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (lf 11208532131) (lf 119310502125705) (lf 13503584176538449985582)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1745107) (lf 16846250171)) (node (node (lf 117108525670547) (lf 15302393920) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 68725718556701) (lf 3195157)) (node (lf 88521223348365) (lf 69823216705567) (lf 1892455) (lf 3342663))) (node (node (node (lf 1409359877) (lf 12885426183) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 1925315) (lf 130857723298000)) (node (node (lf 1187857) (lf 16912449576) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 14564352199) (lf 70927023726655)) (node (node (lf 2080579607) (lf 17046683715) (lf 2080579607) (lf 2080579607)) (lf 101716973625493) (lf 9298167940976408625308) (lf 3440927)) (node (lf 6375858207) (lf 1441187619047604256) (lf 15638257893) (lf 3391829))) (node (node (node (lf 13221666949) (lf 16912449543) (lf 13221666949) (lf 13221666949)) (lf 6912532515) (lf 14832738501) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 102266661453876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 1777865) (lf 70927023841377)) (node (node (lf 101715631349911) (lf 15435874383) (lf 101715631349911) (lf 101715631349911)) (lf 105565532881048) (lf 53332690051153) (lf 3260715)) (node (lf 53328528793625) (lf 811075) (lf 16040960235) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 53331750395921) (lf 2056315)) (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 11879702701) (lf 14832853203) (lf 3482023)) (node (node (lf 120407194837147) (lf 16913301628) (lf 120407194837147) (lf 120407194837147)) (lf 1126004372998013082) (lf 6913024035) (lf 3506487)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 16980484325) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 10200743943) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 8560262142083443753096) (lf 16040911023)) (node (node (lf 139271) (lf 12080021544) (lf 139271) (lf 139271)) (lf 11068262641749675245580) (lf 51132995624981) (lf 70926889607261)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (lf 12550824099) (lf 139103053766813) (lf 3408153)) (node (lf 990879889489084556) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3457353))) (node (node (node (lf 4630618117) (lf 1597575) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 5436448837) (lf 129757943038128)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (lf 1433647) (lf 122060287918230) (lf 115457138711704186634616894)) (node (node (lf 711652314142883974) (lf 116561655005256) (lf 711652314142883974) (lf 711652314142883974)) (lf 101167217803412) (lf 12913153249393756454942) (lf 3391779)) (node (lf 12819112095) (lf 1441222253865205792) (lf 15638257865) (lf 3539285))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 126455515504774) (lf 15906480269) (lf 1859763)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 119311307448473) (lf 3162371)) (node (node (lf 101715631349897) (lf 17046683727) (lf 101715631349897) (lf 101715631349897)) (lf 11585104751532957909018) (lf 53332555735073) (lf 3457325)) (node (lf 53328528777241) (lf 1859779) (lf 16846282987) (lf 3457383))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 58826892337187) (lf 12396644407632502292496) (lf 8389615675)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244527) (lf 15772459235) (lf 3440955)) (node (lf 123705863905425) (lf 12027736546106338197510) (lf 16980484269) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 327687) (lf 1204359) (lf 1204359)) (lf 29139809902627) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 1302673) (lf 1597480) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 12544200349672429731860) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 123709890863261) (lf 3522841)) (node (lf 2214846487) (lf 140200551866543) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 78582687194285503361908741) (lf 14227767303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284114751620) (lf 6241755205) (lf 974899)) (node (node (lf 82209907429036952849055752) (lf 11543371820) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 1777753) (lf 140204578824415)) (node (node (lf 48930482233367) (lf 138551887888456) (lf 48930482233367) (lf 48930482233367)) (lf 1396149972701069334) (lf 140202833862875) (lf 3178789)) (node (lf 14966579355) (lf 106115624272032) (lf 1908937) (lf 3277151))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 778319) (lf 1040503)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 26941189365801) (lf 14564270233) (lf 3252619)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 106390194929469984315408416) (lf 3424565)) (node (lf 53328528744465) (lf 46734412128261) (lf 68726792478765) (lf 3309933))) (node (node (node (lf 900803497552822404) (lf 102265050841116) (lf 900803497552822404) (lf 900803497552822404)) (lf 10994736881380318601250) (lf 15101206729) (lf 8255135803)) (node (node (lf 29139004465157) (lf 139650460008506) (lf 29139004465157) (lf 29139004465157)) (lf 434227) (lf 68725718605909) (lf 3244303)) (node (lf 18143888236565) (lf 4362592287) (lf 15772442787) (lf 3408193)) (node (lf 8265006124671490523280) (lf 57729259986953) (lf 130307497500845) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 1925325) (lf 16040927409)) (node (node (lf 1433735) (lf 14227767336) (lf 1433735) (lf 1433735)) (lf 130304007577741) (lf 990910679573217476) (lf 16980590812)) (node (node (lf 7822230218758660702340) (lf 15435874371) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387137825643986964) (lf 139103053652125) (lf 3326235)) (node (lf 4228112411) (lf 1581121) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 10000375941) (lf 1867783) (lf 10000375941) (lf 10000375941)) (lf 2751782947) (lf 7315496973) (lf 811091)) (node (node (lf 11879456905) (lf 15302230060) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 53332287234073) (lf 140204511707326)) (node (node (lf 10330573011789929414664) (lf 15033172047) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1396180759831953430) (lf 140202699612319) (lf 3457321)) (node (lf 1318945) (lf 1597507) (lf 7315742763) (lf 3408225))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 1827023) (lf 1900728)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 6107586587) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 138001260044443) (lf 1013431976446263456) (lf 3359031)) (node (lf 87046201075363972919820304) (lf 125907571875973) (lf 16980484331) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 10469629980) (lf 24740957888517) (lf 24740957888517)) (lf 129204227498147) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 12885549120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 483379) (lf 68725987057741) (lf 3457297)) (node (lf 88521223397517) (lf 4228341807) (lf 1062977070778040484) (lf 3522881)) (node (lf 6644080675) (lf 99135754527523827993837576) (lf 61030076833839) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (lf 11476967587) (lf 119311039013061) (lf 16040943847)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 26941055131685) (lf 1794259) (lf 16846119099)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 139103322218715) (lf 3211543)) (node (lf 121506572181645) (lf 8523341871) (lf 57731273252903) (lf 3375433))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 1925339) (lf 130857723297968)) (node (node (lf 1140957193) (lf 17046683688) (lf 1140957193) (lf 1140957193)) (lf 1062946280693907596) (lf 14967054535) (lf 69826438225983)) (node (node (lf 10256524826167014998022) (lf 17047249022) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101167217918116) (lf 1826911) (lf 3522847)) (node (lf 86441664369572614550798358) (lf 1441222253865320496) (lf 15638257893) (lf 3424597))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 6912598055) (lf 15906480325) (lf 2056403)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 1777817) (lf 70927023841345)) (node (node (lf 101715631349909) (lf 15436734566) (lf 101715631349909) (lf 101715631349909)) (lf 1531963) (lf 53332690051105) (lf 3309867)) (node (lf 53330676293663) (lf 1614019) (lf 15906726115) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 15302066200) (lf 40133852274697) (lf 40133852274697)) (lf 25841543503907) (lf 53331750363153) (lf 8523849851)) (node (node (lf 46732801122323) (lf 12482895930) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 16846135515) (lf 3514795)) (node (node (lf 102814874558611) (lf 17047519358) (lf 102814874558611) (lf 102814874558611)) (lf 1126002723126591642) (lf 7181459491) (lf 3522871)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 15906676941) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 630851) (lf 17114718383)) (node (node (lf 253969) (lf 12482723880) (lf 253969) (lf 253969)) (lf 11068532859376786292772) (lf 51133264076821) (lf 14020102025499227553884)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 123709890928845) (lf 3424537)) (node (lf 990878240020267148) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3490121))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 6241787981) (lf 1007735)) (node (node (lf 5435957257) (lf 11543273516) (lf 5435957257) (lf 5435957257)) (lf 3288719403) (lf 118761350283414) (lf 115457138711704186097745982)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 4228276247) (lf 12913288357932668928030) (lf 3424547)) (node (lf 14966595743) (lf 106115691389105) (lf 1908965) (lf 3490139))) (node (node (node (lf 188423) (lf 10200875032) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 82814444134824463330082835) (lf 12080242740) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 14564368537) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 17047347326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11585104749883086422042) (lf 106390194929471084095537184) (lf 3522861)) (node (lf 35736342732817) (lf 1613893) (lf 16040943787) (lf 3539303))) (node (node (node (lf 110511187370117) (lf 10469310492) (lf 110511187370117) (lf 110511187370117)) (lf 58827831877675) (lf 14027432137) (lf 8523833451)) (node (node (lf 29138736029701) (lf 15302344762) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 1810525) (lf 3195149)) (node (lf 981871590655615122) (lf 35738356244511) (lf 15369789603) (lf 3522875)) (node (lf 123708011454609) (lf 15503794375) (lf 15906480301) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1105960) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 1695949) (lf 16040960233)) (node (node (lf 1433745) (lf 13422362664) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 12544182333624451366932) (lf 1711438235534458972)) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (lf 169328347856932) (lf 139103322218653) (lf 3195163)) (node (lf 4228128799) (lf 140200551866527) (lf 1071984270166999238) (lf 3244363))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 1026919682161262724) (lf 7315497029) (lf 1007715)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 7449468971) (lf 53332287332425) (lf 140204578693311)) (node (node (lf 10330320810210796666888) (lf 139651399532616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396180759832051750) (lf 17114603743) (lf 3375401)) (node (lf 12819095703) (lf 106115624206496) (lf 1925227) (lf 3318163))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 57727112224777) (lf 909391) (lf 974951)) (node (node (lf 10403111059) (lf 15302295604) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 1794139) (lf 3260675)) (node (node (lf 32437673631771) (lf 138552693194836) (lf 32437673631771) (lf 32437673631771)) (lf 138001528610987) (lf 123710025113761) (lf 3473717)) (node (lf 53330676293657) (lf 11953832472922519257092) (lf 68726792233005) (lf 3211631))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 96218878664867) (lf 123709085524113) (lf 17114833147)) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 53332555767885) (lf 3260687)) (node (lf 10478164982626875818004) (lf 8523358271) (lf 8634112179769926238370) (lf 3440961)) (node (lf 1335331) (lf 57729796874309) (lf 139104127393965) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338053) (lf 1794255) (lf 16040730801)) (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 990910679573217428) (lf 139105000063196)) (node (node (lf 7822230220957885309060) (lf 15436636262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 169328347742228) (lf 9298167940976811344076) (lf 3391773)) (node (lf 6375596059) (lf 35738356162593) (lf 1908841) (lf 3178833))) (node (node (node (lf 11074117765) (lf 1867911) (lf 11074117765) (lf 11074117765)) (lf 3154452519) (lf 14027432133) (lf 811059)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 15101272277) (lf 140204511576254)) (node (node (lf 10330573015638421454856) (lf 15034081376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953526453) (lf 17114587295) (lf 3506473)) (node (lf 18144022470681) (lf 565315) (lf 7449960547) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 10201194520) (lf 22541666164741) (lf 22541666164741)) (lf 10920940888539839889416) (lf 1958095) (lf 1769656)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 8255135771) (lf 3350935)) (node (node (lf 10404369013426366930962) (lf 138553498501216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 855786745484361882) (lf 1013430876934635680) (lf 3408183)) (node (lf 88521357631641) (lf 125908377247941) (lf 15906726061) (lf 3309935))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 1728595) (lf 17114816747)) (node (node (lf 86321931657363) (lf 13893107776) (lf 86321931657363) (lf 86321931657363)) (lf 417827) (lf 68725987057693) (lf 3490065)) (node (lf 121506840682651) (lf 4228341791) (lf 1044961022799544484) (lf 3547567)) (node (lf 2886000675) (lf 99135754527527676485877768) (lf 69826438324271) (lf 3539325))))) (node (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (lf 15235063971) (lf 8560262142083443769540) (lf 17114718443)) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 1728659) (lf 9372081034554964132026)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 123709890977949) (lf 3277079)) (node (lf 720662262378037388) (lf 8523341855) (lf 61029808365607) (lf 3408201))) (node (node (node (lf 4630585349) (lf 1597447) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 2214731789) (lf 98967589650476) (lf 2214731789) (lf 2214731789)) (lf 1062944631225090188) (lf 14564253847) (lf 115457138711704186634747998)) (node (node (lf 10268893331) (lf 13422420040) (lf 10268893331) (lf 10268893331)) (lf 101167217918100) (lf 69825498701915) (lf 3178785)) (node (lf 10805829787) (lf 1441222253865320480) (lf 1908967) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 17046683655) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427555) (lf 15906611405) (lf 2056371)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 15101272277) (lf 70927023611969)) (node (node (lf 119307817394325) (lf 16912449615) (lf 119307817394325) (lf 119307817394325)) (lf 11584834533905444192282) (lf 53332690018337) (lf 3375405)) (node (lf 18143888220177) (lf 1630403) (lf 16846266603) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 32438747504683) (lf 12396644407632502292552) (lf 8389615723)) (node (node (lf 15944596496389) (lf 13893058618) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 14832853147) (lf 3522821)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 13060772241828601151522) (lf 3359035)) (node (lf 106113677893777) (lf 1630279) (lf 15906676909) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10469212167) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 745549) (lf 140203773485231)) (node (node (lf 9961593105864873607174) (lf 12885426216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786292748) (lf 51132995510293) (lf 1711438235534573676)) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (lf 837768498751226002) (lf 139103322218709) (lf 3473689)) (node (lf 990879889489035404) (lf 140200686117039) (lf 108203214782563297027211302) (lf 3539273))) (node (node (node (lf 4630683653) (lf 1105999) (lf 4630683653) (lf 4630683653)) (lf 810742502000967812) (lf 7315529805) (lf 974947)) (node (node (lf 3288604689) (lf 13087637548) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 122060287819926) (lf 115457138711701987074490430)) (node (node (lf 18143619768341) (lf 15302459464) (lf 18143619768341) (lf 18143619768341)) (lf 4228177943) (lf 12913288357382577569822) (lf 3506467)) (node (lf 10671579287) (lf 106115288670369) (lf 15638241481) (lf 3211615))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 663631) (lf 137454121795762)) (node (node (lf 10134659219) (lf 13893009460) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 15101272265) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 123159530176596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124557991190806554) (lf 106390194929471084095471648) (lf 3375413)) (node (lf 53330676293661) (lf 46734412161093) (lf 9224444023324234498218) (lf 3211625))) (node (node (node (lf 684626317392527492) (lf 94568469331996) (lf 684626317392527492) (lf 684626317392527492)) (lf 10994736874783114616866) (lf 15101206733) (lf 8523833403)) (node (node (lf 46730922074117) (lf 126456320278586) (lf 46730922074117) (lf 46730922074117)) (lf 864788446912544912) (lf 53332555817045) (lf 3162383)) (node (lf 981886983952621714) (lf 69823350956091) (lf 15772475619) (lf 3350935)) (node (lf 8265006124671624773784) (lf 8486430125394151096454) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 1679555) (lf 16040960177)) (node (node (lf 1695889) (lf 647208) (lf 1695889) (lf 1695889)) (lf 95119232770189) (lf 12544200348022960848916) (lf 139105000063196)) (node (node (lf 7822122132367603810436) (lf 1867843) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328347856916) (lf 121510330736797) (lf 3244315)) (node (lf 6375612447) (lf 864796144299262110) (lf 1071984270166999206) (lf 3260747))) (node (node (node (lf 11074084997) (lf 15033171975) (lf 11074084997) (lf 11074084997)) (lf 1026919682631049348) (lf 5167947789) (lf 1007699)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (lf 4228243495) (lf 53332287332377) (lf 140203773386943)) (node (node (lf 84628054144109948558278664) (lf 14227767375) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396180759832051734) (lf 140202833862815) (lf 3408169)) (node (lf 14966579351) (lf 869299194036617376) (lf 7449976939) (lf 3342687))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 57727649128457) (lf 1712335) (lf 15638143161)) (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 6376104027) (lf 3285391)) (node (node (lf 32437539397651) (lf 139652204838996) (lf 32437539397651) (lf 32437539397651)) (lf 138001528610971) (lf 1013431976714764448) (lf 3506485)) (node (lf 53330676293649) (lf 125907840344261) (lf 1639370194860736556) (lf 3244399))) (node (node (node (lf 24740152582149) (lf 10469531676) (lf 24740152582149) (lf 24740152582149)) (lf 102816082665643) (lf 14027399313) (lf 16980599019)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 68725987057749) (lf 3293455)) (node (lf 10478164982626875768844) (lf 69823350956079) (lf 130307497681093) (lf 3473729)) (node (lf 2617548835) (lf 44535120437257) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 10773096719422698307588) (lf 1925327) (lf 15906709713)) (node (node (lf 1695919) (lf 1867816) (lf 1695919) (lf 1695919)) (lf 792728653582860428) (lf 972894631594852500) (lf 16980476124)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 8265136760400524181660) (lf 3490077)) (node (lf 4228112407) (lf 70922862583841) (lf 57731273269289) (lf 3211601))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 14832771277) (lf 679987)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 1777877) (lf 140203706269886)) (node (node (lf 10330573015638421438472) (lf 1867855) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416622745) (lf 9371954918371161129118) (lf 3522857)) (node (lf 35736342749213) (lf 581699) (lf 7449960491) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 13892780056) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929608) (lf 1712209) (lf 15571026104)) (node (node (lf 29138736029715) (lf 12482797626) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1126004372998078634) (lf 1859683) (lf 3424567)) (node (lf 106113677910173) (lf 125908377182341) (lf 130307900350637) (lf 3342703))) (node (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 6107603027) (lf 17114816731)) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (lf 417811) (lf 68725718556749) (lf 3358995)) (node (lf 86322065875085) (lf 8523341883) (lf 1062975421309026468) (lf 3178821)) (node (lf 6644129827) (lf 99135754527527676485861384) (lf 69826438291503) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 918828891648401540) (lf 11543085096) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926403964965) (lf 1744981) (lf 2072701)) (node (node (lf 117108525703317) (lf 139650862661696) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 121510733455517) (lf 3375385)) (node (lf 990879889489084564) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3424585))) (node (node (node (lf 2483134469) (lf 1105987) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 1679437) (lf 130857454665904)) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (lf 1062946280693858444) (lf 122060287918278) (lf 115457138711704186634747966)) (node (node (lf 10671562903) (lf 13893173320) (lf 10671562903) (lf 10671562903)) (lf 99517749035156) (lf 69825498701855) (lf 3359011)) (node (lf 10805829783) (lf 11806492703664705503264) (lf 15638257865) (lf 3490133))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 95668720124038) (lf 14832738445) (lf 1859795)) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 14564368585) (lf 70926889394241)) (node (node (lf 119309428007061) (lf 16913129596) (lf 119309428007061) (lf 119309428007061)) (lf 11585104751532957909034) (lf 53332689952801) (lf 3391789)) (node (lf 35736342732825) (lf 1728707) (lf 15906726059) (lf 3408231))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 12396576851988690042896) (lf 8389615707)) (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 14967070875) (lf 3547567)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 4362592315) (lf 15504023779) (lf 3391803)) (node (lf 123708011454621) (lf 12027628456416746422278) (lf 16980484301) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 876611) (lf 140203773452463)) (node (node (lf 1187975) (lf 548904) (lf 1187975) (lf 1187975)) (lf 11068532859376786243596) (lf 12544200349672429731908) (lf 1711438235534573660)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 139103322218701) (lf 3490073)) (node (lf 2214846491) (lf 140200686117023) (lf 128108608643271) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 1026919682631049378) (lf 5436448781) (lf 974931)) (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 122059885166742) (lf 115457101795695841518534718)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 7986470935) (lf 15101321435) (lf 3522851)) (node (lf 12819095707) (lf 106115624272048) (lf 15638241481) (lf 3244383))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 57727649128487) (lf 647239) (lf 8523800679)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 15101272217) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 15302557780) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276715) (lf 106390194929471083827036192) (lf 3391797)) (node (lf 35736342700049) (lf 46734143692805) (lf 1941613) (lf 3359083))) (node (node (node (lf 900799099506311300) (lf 98966515908636) (lf 900799099506311300) (lf 900799099506311300)) (lf 10994736881380318609451) (lf 14027432081) (lf 8255266875)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 68725987057755) (lf 3211535)) (node (lf 1286173) (lf 4362592303) (lf 15504007331) (lf 3375425)) (node (lf 8265006124671624741008) (lf 1646665) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 1794253) (lf 16040927441)) (node (node (lf 1302663) (lf 1695784) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 12544200349672429617172) (lf 16980590828)) (node (node (lf 7822230220957885309074) (lf 1867971) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 139103053717661) (lf 3277083)) (node (lf 2080595991) (lf 1144019871287591070) (lf 1044962122311188646) (lf 3293515))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 7315628109) (lf 1007667)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 48933972287513) (lf 140204511707358)) (node (node (lf 10330573015638421454868) (lf 14228774996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1396180759026647062) (lf 17114587355) (lf 3424553)) (node (lf 14966841503) (lf 106115221553312) (lf 7315742819) (lf 3375457))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (lf 10920688686960707141640) (lf 1695943) (lf 1900760)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 6376087579) (lf 3293443)) (node (node (lf 50031738724379) (lf 15302656096) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 1013431976714698912) (lf 3522869)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 15906726117) (lf 3260783))) (node (node (node (lf 24740957921293) (lf 109961632350236) (lf 24740957921293) (lf 24740957921293)) (lf 102815948431523) (lf 15101206673) (lf 16980599003)) (node (node (lf 83417800140907063963435012) (lf 109964048269376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 53332555767837) (lf 3326223)) (node (lf 88521223397525) (lf 69823350956063) (lf 1062977070778040516) (lf 3506497)) (node (lf 2885984291) (lf 99135164195684672269221896) (lf 69826438324327) (lf 3473789)))) (node (node (node (node (lf 872488965) (lf 12483354682) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 1794243) (lf 15906709681)) (node (node (lf 927837191354318982) (lf 15435874344) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693907620) (lf 14967054547) (lf 2089087)) (node (node (lf 1677910035) (lf 16913031292) (lf 1677910035) (lf 1677910035)) (lf 101716973740181) (lf 9298167940976811344028) (lf 3522845)) (node (lf 6375596055) (lf 70922862469153) (lf 197919140266056) (lf 3375445))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (lf 6912548903) (lf 15906513101) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 1843417) (lf 1148555359906676926)) (node (node (lf 101715094462613) (lf 1867983) (lf 101715094462613) (lf 101715094462613)) (lf 12953526425) (lf 1843297) (lf 3195179)) (node (lf 35736342749209) (lf 680003) (lf 109412288176133265261609002) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 116558433779736) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331913224) (lf 53331750395977) (lf 15571026104)) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 14967087323) (lf 3457285)) (node (node (lf 102815008792731) (lf 15436906598) (lf 102815008792731) (lf 102815008792731)) (lf 1126004372998078618) (lf 7181492323) (lf 3473719)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 15302098972) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 5704933395) (lf 17114816699)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 51132995575837) (lf 3178773)) (node (lf 121506572230805) (lf 69823216705583) (lf 1062977070777794724) (lf 3211591)) (node (lf 87650737709102135901454371) (lf 110514274869385) (lf 13503516619794991923246) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc0d64b0d8c0a176c3124b0b823a0cda584c3170e731ce412c4b078e720c5a582c12509511d4633187508b83189c31484450b821092270c4e109be129a581c441087a1012580c21511392bfe17889b295fb0f0c1e2840495f7116c22a862695f31a3c57bc635091d2bd6317849095e7108c28d45218ace164a28fc521082e147a578c6310c5e2b52577c75106292bb608e84a895d7181c35b4a338ace2b723a8c75114661a3a574c11d0a4612a2573c5670ad21842572c5cb04f92b8e179831895c3198c36086a895bf02040f1818c8d931fac364800695bb181c2c94adb8b4a197256cc65312cd2b5e25f84a895ab0c54569c9c309212b463348acf89f61a3a3ccc7990821262e4c583a4959b12d40778ac495970c0c193474f896a03bc27a874e938b17942bf474f827a27143a74ac9827629bc1d44ac789d61a62562c13d138e0c52561c2f1066d2b0623183fa880312a420084ae957f1eec2a8455f8abe15844bb4abd89ea124232fc5b1099a197a55dc63509212ae61788312956f048408f89808f430bc418b474f8e9e1e8455ac317142318f4248473994221ce2559c6911497292c2484a7d897e196a50ac2e505be027a388c4b914f91c3e50a870e8e171fa438546e78dce1c42377c6ef01192ac64e3813c955f12f432b4aad867e264a555c5a90cad2aa604282a48dc31b8439c4aa7867a196a552c33b06452a8e19d8aa18b6219621eac3d50b5e15da39bc7e90e6d2a7e1138326953b16842bc4a3581d229f22f6c67312c6248c4a58a350b5617b24fbc2f906ce08fc53589f504b917b62f6864113ee15da4c2c9850e6d1e4e3c984109537071c1d24a99938a1e8254bc4b503a604da54ac4c30cad2a4e4998a918b622a3e2608656951b11b42ad4a8b867e130c32d4a7d839229f2544c3cb092d2a1e2d58a85897e195a541c4cd150316bc32b4a7f896e29f6033813c94f7133c32d4a7981de124a53bc5f30d391e5610b825e8dab104436a879494eb02141534a7384760de419942c38586081c13f4a718f7e1c3a537c9850e1529b617989b2937f077c4df41f18b5207c2535c653047e0cca534c04b009a0cda533c6330d19299611f825894c708fc2ce825a943b287434b8441146908d6077831a845f08bc006823494c3033c272816a94bf0c0c19146ff8176027a07cc00701f21b243f586fe8a5f14bc24184a694bb0dcc1d14a5b93121fba52cc5d70ad215da52bc6410d71287e3398a1e8f1f0bac171809e8d971b2c3c7841094ab0bcc1894a538fda1b32528c6630d1928ce3f487f4943b1a7434c85d90bce28ca0f8c3eb143a191c2cb41ed83da02440f846ad8152029c1d346ab8d5a18ac3554a4f8cda0d1a526c6310c6e1aa2525c7f50f471fa43d14a498ca20df419a4a478c6e1a3a522c3d70aed290e2b585788e3b1e4420846e38dc61c72520c3910726027a51fc5e1120128f629986ba947709dc1b14517820e145c240849a945319e433f8968942f0e1c50b428986be0d8c0d48a2884e30a2414785b904e128e62d88656946f19cc34c4a358cea28ce33b842494631f143f74a2f871a0e3c04f4a2d9386124a515c277053d28a6162809e944f159c2bb4a25843e0c9a38dc7f30e35288e1d48a05063528863398694943f181c35c4a1d87d612aa50dc6690d1d286631a868e942f0e2404f4a158f7e1fe2509c2bf0352027a508c6e10ea5283e268865e941b1ea40ba871f8dce1c7a3a4c7df0e91282e1c586ba941317a434b4a078e061c4e3f687128e8f1fcc3a340fd860e03f419245ef8bde1a5a502c96f0ee11cfe3f6873e921f243c00d4a03906624dc04f48df91be207c00d47418e2e1f643a04a018b56197a4ffc5a30cad27f61b3898e93f7178434b49f98f8a1eda4fbc4410d3927d64c4873293e706c40b547598eb21ffc38349f1811a104437789ef8fda1e424f6c92f13d7169432b49e9898a279e2d5865693cb110c34e49e38cf2145c34c49e18ce61a5a4efc92d13bb16ac32c49db93320ea24ecc7770f7b1efc3de49d7899619723f8c54b0fe21fcc3dc47fd890212aa3b1c6e70ec51f163ff87fc835b1f142c340d3835a034c09449d58ace16524e9c8030ebb1fa43ae49d1847e161a4e7c5e505d20a9c05a8628939b0cec32c49cb890212f425347578dce1d5a4e4c481094d271e3a789c58fe61c223f0c63f0d1e1f843ff87ee93871e9c3aa49c18a021a3a4dfc1e9013d26f619f865893771f8431f49b982260c9a31dc6530b0e18ec19b49b781020a9a37bc7810db7023436d86f6936b13ec2a549b3842a0c4a4d8c5cf0d2126ae2d589aa935f17941138578935b1b1c4d349ab8bca15e24d4c0db0649269e0e983a4934b0bcc348831513471b743fa47a78dc61e9a4d0c2f30629267e15382a3040609fa4cec9990749266e0e983a50d1e26663b889978fe61fc24cac4bd0cb5264e265865a93231ffc3e2498f8ca60b5c11f83a1131b0ccc4c5c76f13131ffc3ac49878c320302102c2050ae526163f48772930705d40b9807902aa054c4c0c007011a1b343f686ee8da3001c367c6d10d9d25fe24184ae92fb0bc418a47798dce1de24bdc7f30f4125e60488093072925de00384110d9e1f9c3c949758a1a1a5236ec6dd0ea125ce334868c92e31d6419a496f8fe61d3a4b6c35105451086210801a92d708fc2c3863b0665) (ReplayFast.packedGroup 6 0x257a26dc4db0d9221b4438886b05ae0be41b383a30df31dbc4c48a6b15562202364c6c915022272364c91709fe229c17c836715361dbc4c48a6b13d622ea27fc0e9038e0b5c1d487730e1604dc09e806100b61cdc27f836706de0cb446e88e3156e083c32b859b04b113fe07481c705ae0ea43b9870b026e04f402d80490ee225ec31684ff05f61be227fc8dd023e03a41f786c90efa1be431e8491092613fc1e946f9838e263c55588ec8c5b071c07482d707521dcc385813d00c2016c09b876f0eca262417c87c9105e2c7411c820f04ce0ccc31686f8963b195c2d4894112322ada57dc0e909ee154424b844d07762ada26dc4db10da21c443582d705f20d9c1d1876f131229ac573c9eb110127f62d18567124715ec2bc858f88860f7a26dc923110e222444588951022223c449884b11420be41b38a9b01d2071c3b787710ee61d944bd870b026e04f408e805d00c60d140f982670ef6293c18384850bda12ac32683ed0b1e195a1a2c11f01d20be436c8ab704ca0d141a384db0c6a19bc24884ff0f31248e48b891f81d2071c48dc91b06ce229c47082d700ce0ea4537813c92370e943b787710ee626243b2870b026e04f402d806700c2242449288af11c220bc17c8ab70472083c13383330c5a1bd248bc84d10a20b5c489c2f906ce0e8c3b7898914d627ac432490b91ce233c42f889912a621ec45a890b01ca23f4487c33b0ddb1a7432c861f076d03962588935121a0d9c54d81c705ae1dbc3b9877713121d943858737105e130425f8929129a019c388813b01ca1bb442b8ab68ddb01dc23186ec921722d443d889910be231c47e88f58676196a463c2f906ce071c4c7889191222542456c11d046e07c2448c9ff129d215e11c820f04ad20ce3288332905f0be411d8265066618ac1a3482981020a72413c643093520964888939106a26023ffc277165600623f9c2f10fb20c543f6c96f0eb51fae34184e88fd315a432647e786160c2420f47e585ea0bdc36847cf8d061f3c1af47e38cfe0d7216fc2df05ca285c04f815f06b51f7e18483628fb30bc419a47d785e20cca3e7c169083d1cc600b8796843b1b24398821c84670a8c14e85db0bca006400782328f930be44fe401b906e006a3e1c8430f851efe40587be8f67208c3d947ab90361eaa3cbc833121d1e2e41f87968f1320ec3c54787908e1e223bdc8130f0d1db640b877a8ecf20ac3b64425905e1092023c0470ecd0f1602b83c48773209c1dc43ed88ae0fb2027c44f009d0f9e22783e6809f0ef402743e7877a0f9a212c8290849006600c8424801f003c2124017802e109200dc91300351f0e48f801a8f7f215c00d47b391ea006a3d5c8c700351e5e48d801a8f17245c00d47899246006a3c3c89100351dee456801a8edb242c00d4767904a006a20fc41f00350f161e2801a87730ee400d43c7878e006a20ac41500350f0e1e1801a87930f2400d46d98eda1b6238cc76d0e3110463d98410811b1ecc04640078f66001a369c7d90da51d2e3ec87d68acb1f9c2b2471d8fda1c72366c7ed0d991c063f687008dd71fb437546e58fd61b920ffc77b03fd068e3bd81a280631dec018473d8ef61cf2397c77b0e951be63f486f88e5b1fa43c347218fe61c8237ac7f30de91cae3f9876689bb1efc26e46ed8f7e1bb2394c7bf0f1502c63ef80b08daf1f7c36b47278fbe1f22391c7df0f1116fe3ff85be8df71ffc37d40cb8ffe032a31fc7e50c7d1c863f1863e8b7f1f3c2df45658f86159226ec7ab09b910463cb841083ff1cbc0ff46fd8e5a07fa37dc72703fd1be639581fe8deb1ca40ff41a38e46068a378c7210345032e37e80ca81631be405846ed8df602c2046c6f501191b96376808c8dbf1bc404640318dca00c236bc6df0061001e36b80068da71b4c00346d98db2001a524ca491639170657d85c0956f012c55b479188a61e422afc3c10abd28d62598a34943b0f0c50e4a4985ce2c3a0f8c4c103e128961828a248c030be45244565878215922ffc4530c01119e226846687a70eec1e9452d88a617fa294c4510a590fa62288528809f013c1f443e7809e0f9a234c44d08d1119622684648a57114429541238096048a572c45b15cd0f7e1e183de80df0144037406d80a201b223cc45508f104a6029812884930154124424780aa091a29ec4590a790f861e183e0840b0f241024573879215ca308c45b0c210fb61e283ec80e301440384a61858e2b920bfc17f14c1034e02980d2966b2aec3474b338a661552379c6f30119294e091800714a61c0a577c50115dd27be17b82f504321b423d6c529082227bc3d646cd8d9a001a509c23f04b51dae3bd876a8ecb1ffc3b240bb8176284a598c7f50d2126ee3ff89ba965f0ba4170809e965b09dc1ae4b2b8d020d72594c1590d9f001c36787148f2310442ff87910fda1f4a593c351053928465088314964b111422382a29497292c3474b238c0a1ae2590c43d088a189258fc0a113e12c76587867f07160b8c3c7815f06b60d7c1848ae50d712c6e30386228e4b023437687eb0e492c662fa862292e31ffc4b84aef81e62bba52bc6630d1d1bce3ec86f286c3181c52b8adc86b70d84322835a962f0bc453544e389c613941af4b1581020612589c5eb0c492bf633186a88b832bf42e043e387860f8a588c36507652c3e1c583b2835b)) (q (ReplayFast.packedGroup 6 0x6321dec087167105b618380ff064903160ac80c5023e04da072c13d079e1c3439183f8813717a434e40078b7a001c3a1826c810f1a6434e86750cee17cc00740318062021c04d80e51181026e59f809b114a0396087818d00760c9c322869881370d9c407876f0f8a1d944c48699168617b2043c08710e2229c4738851038e21dc074891309fe246a043c031003a021c426885f10921be448b408786ce0be4043886d116a071c54d8aeb01d2244c3b789ed1235021e043887701ca21ea043c09b0bda1a541b382f9101e1dbc4c48a6b0cae05b404385a912a222044ac84b50c59021e1b3880f0ede262417c8a6b010e2b9a0b6c61d0ab5026e1b3880f0ede1f143b2898905f21944336860114d21a9c354811f0242114c291816d013621dc072409b86ce0be4407876f131229ac3b9873705ae155432b80870b520ef448c8abe810f021c04d84b5123d05b643a84da8137231c43d4087929a21f4364891e806300c45a08413012a026c20d88cd010e06340c480ff02d92d065a086990d3a19d433b85e711bd2d065a28b3f909a21544048367101e1dbc3e2876513120be40b786990d3a19842f685cf167e18045a080c9032e085c26d4b4b8b4a19625a1c367105e0be453586510cda180435386a9023e04845a14b4586ce1a6434e86410cc219d433b85ed168a26243b7880f0bce2d2600b80190ed92d16328836705f229ac3008333023e048411b823b168a22ec2d285e70b2e005c00c83c4968f16942ca4b45901e1dbc3b287c50d4e2d0c3544a0782b2281c09148ad866622b419a4b438cda05bc59f8a4f09ae09ac0ac87170e9614b25a0c2d7167e0e8c0a8877103121d1c039828e967f0b5c1d183490e561dc2485c98914d5203e16b83a28063242c0188817103e203c4058b3d86ce21dc364862d123d2cee1be865105f2180437b833296731a6434e86750cee17cc595c019002e1efa58ec6990d3a19d433b85f311bf006400b88de95eb03a409e813700b6018458e84f70aa2125c22683bb0dee2bd41994b1d922224e44ae86f710651cc634c869d0cea19dc2f9807980321cc2018c90b006201e4444888b10d6228458e890f11192c7642580e909620d9c0e38a9b0ee21dcc3bb897b0e161ef409e84c1097e224c44d84f70aa20fd424b40798062242c03c88bd114a2134575890f11512bae43684b10982247a03cc031121601e44338851109e212437c890f10a51be6260836705f20b5c1d1876f131229ac3b2882f0eee1ef43e284b110b21be4555c4bf10c11be6432836710aa13dc0e685510a96117c29186f910d217b457546f985f219443368a4f0d4e1494135879080f3242c43b80788def08ec37c40798dee0de403c88828def0de437b8079898201e24c1c3650d751bde437890f10e50de646d88ef121e230203cc0791262210448e8945120a235c19d86590b360de4376c4bf12b50de603380e909ee072438887070e121c344c487650e361b840ba8b3700ee0de21a2c5230d7501e625884bf15562c7403c80670dee1bb203cc1c909ee03a409e87070e121c3438589890eca1c6c4bd86e10f7605d424b854b0aa201dc03c83bb08a20d14464881913050d1619d86590d320ec42cd85ed06ca2cdc1a2882f156d2c760e484f701d2208447988f911ee019c38887070e121c3438589890eca1c6c4bd86e10f7605d424b855100ee260e1f98b3706f3260c1bc882e955723fc55586ec90ef130416b84b1123e21c4406887910ea21dc1b3806707461dbc3b9877713121d943e2870b0e6e1ef441784bf10fa074c48d813b01be03b409084db10af215c57dc121156e1b4423187af0aa2153c276852889b70be4328866d149e0d24354826709ae2ca2018c90b09b62bec58e8b2b006212dc32d8a390ded2cae44488f511192c7645288f511512bee42788f510a500c651c8030957f018402d82f913121d94199882f0df308e455b43bd8b36097411f85ae868b04e43ac8600838b0f3c24b4031838a00c443788f510e5071646d88f5118100c6018890511ea235a0abc70b157d00c607486570cb61bdc0338157039206ec0e28aab0ab600c409c870713122caa018c45d0b360d14018837d16390d1603387330f062cdc1fd83fd077a113c1e78ab704760b4412e40318096019c17c80e913121d944178a6b009e0fec3c687850e7a25ec59b834500f20f3c10b8030868b012c37c833b118a232c1a246f9809623cc47c834482af196c37b80670cae166c074813d0e0e1c24386870b13121d9438d897b0dc21eec37c8aab09ee15442a5849702e6118c0cd83bb079e05540ab8b3715f6180429487af0da216ac41c4afb81d213dc24b83bb0aa211340258afb06f20d1259bc239041e096a37cc0e900ce04f438687230e0e1d944c4859b0ab611741fe83cf0df22cae3008b1d8bda187434a46f98e46019c1fd844f077a1b8402581210df20de4196825d04b60b641078ab68df30be44178a6b0df12aae468833b11fd1be639183fb009e0b6403b80b08def23dc19d88c8809f113c37b804e89b7242c26d8aab10da21c4424886b05ae0be41b384b707461be443b4aab9226212c25b8a391125244e48988a7109a0be41b38a9b096e1dbc45789ed931229ac32b85a91175244e16b89ed122621424f6c4b70d92238454088ea8d93071c25b87c913da195c2d7c5a90b5e) (q (ReplayFast.packedGroup 6 0x2adc377852703821bc25adc38507061bba5acc061039e04f2595c85d0cea19dc5954b57841a09625aac1cd07492d4e07f810f0f7d2d461b6880e969f0be41e04b4d89da152a5a4c04b009204ea214c42b0852125a5a3c3c7079219325a2c44d08a2153a5a1c433092d10c6248843109251df63be83e896830efc1dd8492967f29c409e477d88fa135424843d38dca1bbc3be86cd08fe1244249843107a506560c981950d51076639281d89673114c22886a487830efc1e089ba870319b42938380806300c459c88a0967b05d424b80730796011259cc69d0d3219d433b85e715eb225c57a4b338bea165258ec6010eb22a5a586c10f15f708941944af5801e006400b877a95d70bcc27f4ad78ee20e8a55fc47d09da12421c0c3810d5101e600780788d970a3c145807b04d61b2c37447db91f61f6a54ec235138e29fa48fc9a106da247a54dc2151171288e54288e88d2b178434a49ed8096012409c491f940a0e92489c57f12f62a221bbc37506ee1b7a487c4bf11a1237e2f4891e90ef233443b48ad83a6071c43e461592f6125a2a3c4b501d213dc24844498ace2a72027c4ed09e61e62018c031009e254c482886711de151c30a8969115a11244ad48ad90ce254c477853f115a083410a88bd12c20b9c2f285ab0c4615e4314857f0cae1814305856b0876100c13f8479016a0a82456c0ef05f20c5c3a986e1115a2a4449848ad9086251c0338a6312ca25842d2860713fe159c2ca8593046e128c12b86bd0d6e0b3c517838d0cf619f4313846f0032091a364c4c11501185607782f9128a2474328866d06fa18544ad84b50d9229ac1998965046e169445688070d4e17d42ca856712c122b617c86e70eae0c4418b821916751b26336875b0eba25bc4018a6d0d4e22f42fa82e712c2179430ec5ab0c4518561be866d0ca20be425f85550a461aa440387630d91151e48288d706760de64ee8960809f00c402788db11ce214430e8379114e0bc40778215062e1d343a989890dc2151c43886510c29187e00788de8c2b0d9434e86990766190416788ad066e08dc11f88ed0c3e18542ca48ad865a095c12c80670b362a3c47045478c3a229c10a82f101de0c5c3aa872914e21d343e2898910e229ac4768651066a0ccc456811d046e238403384b714fe1a6432086430cc21aa435385230bea12bc56b859507ca23a42cd854707f509b604686f30e861c5c136874b82b20d32398c5250a4e27c2188c06103a204f2027c031009e243c4898310819711fc08f80ca86230c444384449897e2cca188c2f90ca219b43a58087116a0854188875b100229ac3eb86a712a208dc2fa86990c822d1a188c937061e25bc39583110892039c43d4087926e021c398474b8cda194417c809b09fe1d343aa89890eca1f1453887a70f7a29ac3eb86a90d4e08dc2fa874b117616942ca856711711d2e32887d704761804090811f05f229ac336869f149e0d24135852d0e96135c3d8871707d227b40ac491f9166179c48f49ed896a14fc0e48af4923f003c5a4491b802e1e2248bc47f0921244e1be8870921f20bc48788c7919a1a7434c85d90bce19dc43bc019002e003c3d548718bda1a6242bc4c111ed20be47d869d0d3219d433b85e70fb7006400b800f0f65013e429890f009e0df42f686950bc2218a027c84f009e213417c89b30e9a26243e28a6b10ca1a6432086610bda194435387d70bea08dc5a344498d3a1a6433086750cee0d240a88187031200e42248017023100c601882f10fb6254c43388ef01de0d9c4d0874d12de26243b88a6b074a25940e984db12b51f6e17887db11ce2144077861d114e13fc16b821512de288c3b881d3074623a41b2837311e217b451e461d91ca18723edc2f106ce026c3ed882f09fe26cc45a482f86ce1d344b789890ee229ac40783a51176074c26d88b68fb721343a0c80f0ee225bc4d944ff81de0c5226dc4bf13d50ef60ac874104d9022e5a58864809f21741de40318062254c43388ef11ae013c45e808b167a220a045c86706ce203c3b789890eca20bc3bb87bd0ee61cdc38587c505ae251448e884112a605bc26d84b1098212fc498895b00ce074c09d813d023e03b4045885689b70d9c17c880f0ede2624364408b89b6022c59d404f86ce0be44338953009e220c0e380e915361dbc3b989890e1629ac53f8965126203162d48a8e809f13fc4a9836705f2219c4a2891d108218b425880c514d6259426084bf1262256c02789690b4a181c14c818d01fe1f0c2b789af12c10a66040808508f2189c14c8620809f074c033836705f21944300804f06660e9c11d82390ee61dd4385813d01b603b40c68ab700e61be623180b0818b031437641658c821ada062c9890ede1d840b7836710ce254c0e983a7059e0b7416a80c512d214fc3de8a710962251c4a2891d10821304498806714fe04ec06d80df01da061c0c68afb010202140f984790f862c340b28016818b1d74401876114e21d7c370875b0e5612c417c8945123a2104328866d0d521a9c2938525011a1bcc26087db0e2e24c4062806714fe0d3409d80ed0b7a2adc29681f714c51b2653589eb12c918b632b824f8b562582072c305043e0c8a027c4b700ce0be41b38651066608ec300812114d60b741278b3b009e03b40724031813600c230ec087163913fe0418413821e) (ReplayFast.packedGroup 6 0x229c1678bff183a2f8447788e50b1e0d941b988f10cae12c425e84bf11ce23a427a8ad311d623042f289af174618a4320856908761aec29b861e8b1f2ffc557858e8e771aa44fc854a8dd7120425e89cb0ffa300c0da849b09be14f22c7c3f905ae229c5ff8c1d17c223bc473858f11da08fc54286eb11d1163e47388eb183a17942b38a85089226bc474820d1182074c54e43f9983a019c1f78bff17c223bc46e88e307f2167447688eb150a23a425c81d31822239c27a858f17ce1dbc3b887730eee26244bd870b0f7a04ec09e855101da0fcc231848f0dee18f431783328b1f0d941b988f10b1e195a1fccbff0cae12f41fc837311e22ffc60e865709620d9403383ef17c223bc40f881d11ba238c4738b690f8223ac2c788ed07da08fc12e873b14e22a1447481d309ea04ec2a5811d0a4612bc32186ba87f330740338bff17c223bc46e88e31822239c25b8a8511d2074c27a8be70ee21dcc3bb897b0e161cdc39687bd07f204ec12e855108c61bda608cbff155d2dfe12e89f506710fe660e80ed079e04e41fc8493182204741f2847b09552da61b8836f0dce1cf45bf825d16d2073c19686ef027230ae06f80ed0d992dfe373873d16fe04ea614cbb5066d309e29984bf0959309661087fb0d1d308e11f83730d86194433182f10fae30843ad87fb100e25bc346868f0d4e2bf44d984370bee13542084c2185e21de43ab876307460ccc1258312983f194433182f118420ccc12583130e9a1b743e287f5183d3086331875b0eba265c4018c1f8d1e150c57e4c1d90a223ac54ac5ab1529306e1d183a9178a0dbc0ea89f098330b740ea83a8982f16945574ab195620c6a60ac31b062603ac3f24c13898e28e20abc15702792b4e0778ad30ff61fd43ab87a314212b4e0778a470d1e13fc31a8ad2982312c45f088ef092e13d425f88e8981f17d435749ef863627bc18a47f18fe21a3a606c7c515c1302e1d28a6f027530260e489b48f4b1e941fe4a0f867a283a603c06705e2194c11f8a6317c608641088ab6980b08341934c038956129c0da80cd02512fa65f489a693b327642a74beb89820fb2374cbeb0aed01ee37286e900f5300632c8bff8b5623aa4e3c0e7138d2a760778a9c97fb16ac2bb843b17f718a431082c10c212fe6073871097ef18a431082c115c92fd629b86b697e717b434b4bf18c7a18bc5b64bef898627aa5f6c59704020b2a5f0c8eb0b562f825f5c04307bd2fa6502831497cf074c1d349c78636271c388411b867e196a08bc1170016046a5f2c2f1097208fc329806717c61d343aa8753131229c43708a6b0622298c12e821104320abc55b4be3866e1d6409c4be191ca2f4a5efc0c511c12f762d18a8497b7179c34e4bd981de1fca5ebc1c709222a6409b4bd58b4a23b25aec98913222d724ebc33f13ad2f4e2f08697143a2f463208576979f143c34e4bcd8b5615da5e5c221045210825e4c98504b92f1e19d89dc978b0dc40e183a4978712d417880ef17832af44e18314931b074c56646eb83a6194c4cd83a50c6e2632012c9890665008e0758023027a1c244b7897b062e00bc53c4023804600943754b2d86122cb25dfc30b02c60d7a5dec6570b4a16c41f649a78d8a269a5ddc2f106e60cd25dcc4bf145b14cc25384ad0c86121451e81b302511bae516831680fb05cc0ba819900fa1bac3774bb78932126c02083e08a17142c5464bb585f60bf43664b1385d211bc5894bb38c8e12724edc9db0d25183630686b896bb194c11f85870bea2d741994b8b86762e2a5d8c70b0f752ebe4d982150ea61b845314bad85ce0eca5d3c6570b1e0eac58d4ba186762e9a519ca330c0e2e825d5c20d04ad2ea6033859d0ca608fc5318b37066e097410b82d9156d2e9e17383b68597165c2c982cb048d2e9654c81389747089c4e2458f8c0e163c5d0c4a30d792e7e23884cd0ab52e761a480c9068e0d242dc81590e321e625cdc0e9038e29fa5c8c47d09e22e44347458f8b46159c2cb85930c1e091c00682010892163c2bd4b99864a0ca41838305044e08ac3b64b8f9102043c5c74b9781fe0c9a5c9c4b509ea2e4c34547a58e461e920ddc5bb1375054e0a981bb02e52e5625a8abc933713d44cd4b938fea1e8c24b4b918fea1e8c2474b7592722dd21f5c3eb12552e3e44080ff0f152e362b389ae936f0b944db4b8b87620edc1728a2e970b0dac5c283a49713043c07f8796970f07e412d4301860211fc3904b85831e0d22588c2cf16211d2e2de874a94e70be4539437b85f204841bd4b838c0a19ec35b4b81901a21d44f84b7f865a09725bec2d506ea0e8a3e8c2270645175617c8a6a8823175420887d096f711f42474b798bf61a9a5bbc845124227c25bac835122227c25b9c2dd039e0ea25b8c1c1024204ea5b7c19706910d3643e80ff021e006a0fec9bb03fa0d324f6c3bf0776123a458c9ed168227c240ac8b1102a22ac4f8479596de1b4402d879496df083c11c825896db0ccc37b833496d7073c36f46718c6a19bc33884310f310116041804496d3097c0fa825c86f70dec19a4b2b81be25da4a3c9470032003c00b87c2926f19dc03cc93700f1217633b867510ba003c595491b8bc2246a5b3c2d904bd246e49f85e70032003c48d4b658bc2234a5b1c5e111712d862f0887e96bf19d433b887696bb0d9435c46f196b6)))) (q (q (ReplayFast.packedGroup 6 0x148622b845b0a4120ce1788373106530063618ad793f226645284aa586062a923efc5190a1200622f8c4f513b50d564a780ef10c50a6e3ef801304ee0a6c1aa82df0be12816502897c94772cbc2f8435584ee004c51d835519060d6a51dc7df04ee0a6c2f8c5eb05450d563ef827705360d542f582a486ab004c05d82cf06ca1f7c3ff800d147609dc14d85f1043e30041aa8189030a13ac28880db12ae240436388d318f62b5a641c15f165d092615e82488fbf004c0068a3b04ee0a6c00c87df02be320c009800d1476176c00c43398d862942198c3390c620cc255ac0ef09ea12d434587fb0fea1d5c3d18ab4991726243e28bbb190f2ba435447ff8026003451d8277053617c44b086790bd2300410f82a48537004c0068a3b010a0a6c3ff45f1844217c41524c01861209dc1ae8363035e0a6c009800d1476321a4dcc309137209dc009800d147630043ff835b010a057c643cb2f190d3006009829b180202ec64581af165d322e13b8013001a28ec0c487df0a2a00622f8c5dd0be1300614d8309137209dc009800d1476321a14dc2770026003451d8309010a020400c8a17148215c43ef8681035e0e5c60082cd05361732644c5f30bbe0062643c2a30bd608ca4dcc21f137117c62f88018990b234c49e891512be308c4804c83965e0a8a640c67318ff1a5c222869898fb0df44194af388322bca63dc96f132e291c18a4c7986060c92078c0f10fc928ee0b386830fce28ea63bc0ef092131d606f89168fc70e2c3f14c73870e0d6a638c5ab0afe18a432b843b080611e2637c627087e188a636c67f187531ae1b28bac98d313d424b4c678d520ae43524c6583a2018409d4c638c821aea036c65f067e01b2591c67b16452f964bd899717c931864bd8ab48fbf1a043ef4c5f8bae15e2571c66915c6268c3484c5d8d06059c1af4c5b8a121a6262cc5d90d2d2c162428b04881316c42044c5786e6258a606c9a7181a1dba342c4f90d2510865a38421083e1a12307c21904221b422b7c5990b2619042b7860f048d1c962f185d7128d075e39281d698ab1d6419a458f8c0e27f45198567001a163c2ca4c53843e08943e14c5186ca0d9c35d867f07f1313e5268a6a939304ec3ac8338836b12044e48c03036a0f840058128977719445dd4bfd8c16188a5f8c9eb07d92ece11b8b32948b17ac2ed89468fd709ec2ed86030b9913260b387ea87af29141eb84c917652f5e0748bd697bf178c5fe40cb81be032a0b4c01102d1187e33f867b0cfa187a1e9cb4107a52f565a28bde975f0bc45d748dd809a23725dec3bf17e125ae329896a93371b1c4cd473188a21cc2519c5a114652dde4a48b76970321e45c047ff86121ffa05cc6c7017101b62d8806c972f015c5de4b918cce2e42065c2fd019505a6341816897130c1c5cb43d58bc60f525b1c5e117a9044e0898b8896a704145a948e58bd22d8a30fc8e50c3d2fae02b8bea87db015c1f64c4d831a061c04181630f0d312e0ea86de988b252c0078c4497af14045eb4c4984f60d8a623c5df0d2d262e4c587d694b719a41b38a5a988b252c00c80170f0d1f3e25a86c7089713d456942978ee60e9a03fc07f0016010c01a8291052e0d7c060844b02f605aa162c38706c6080c13e416982d20c2c00a800b08461f3c16283628f4b1e942474c438a321a72620c46303aa154261fc163031530f643f810f18792b7656e860715f3128c35b449b92f6265c57c43e1893a126c22083e08bfb27744ab43758c9e0dd42fe86a6987b1e2407f887e8b7f19e4616426984d216fa162c2c504f930ee1c68c398c161ae250ec65116b61bbc29386a8855707541cd834703ee0aac4c0466f8de61c5c4f881590cde0d222bec5e1143a1a5c320857c986f074c60840eb81d6017409e4c358cfa1aea52dc2f914d6296c3474c3389ea1a3a1f1c03707c530c63aa86dd0f4e1fd459a4c2f81e6039c42f4acf8cc62b3a616c30306bd30764b78997062618dc3484bb7890212ec2868bb68dff069437f4c1180ce12e409e4c01858a0b241054bff8032005c0078425061a2d1a5f2cabb0d15183e307838d0d712f7e15785510a9602bc0d086de855b0ac4156858681c3038418a4bd58b42289a5c6c5a117192eae28c85e70d3507760f281dc974f180c2b6859483bb077404f4b698c0e1adc0db86b882c30584274488b94621a9a1fcc3f91115297624084bd0935288e33285d10d1928660e986c7075127e63618a5c93631b54478c7b10a5123b64cb897b09ea1b1c50c8b9491c313bc27c871c91bb08ec11c8980903f06d409443f9903e23b45ef881f11da16945118aaf183a12e41f783f911b6238419d88c111ba207c4768be111de239c27a88eb15a62f0c27f86c10c6a1b7447887f513622e9a471c2e70bca15dc2bc8629045210ec1ef48e18cb2207c5ea48dd85e22374460481f9522207c5ff8656903f237446082f1103d23761fc88db0676300240fcc1d11c2167425f88e9097a239c46e88e301de2f9427f43f997c223bc1fc86c711d212fc40f48a78b4a0d8240fcbe111de0fe436188f10d8e23a460e812b103e195c2d885a507da28b240ecbab064d0fe61fc88e117fe2a3a05cc1d3016f12d427a854a80db13342388405080e00dc03680b701722e7c2ac84df0b810d86303836115ba16642b7858f8592091a1fcc3f905ae) (q (ReplayFast.packedGroup 6 0x23864c487c5189d0dde1bb832681b3121406c486d87c2010c24e483d91c21bba1ecc5b1080d01161ec8229008916b6028814e8557003c1ef41db8ff6295a070c961127a20e448a887f0d8a2b3c3fd87790eae03820e5c6c503b506f63628965037a072a0edc36d0555072e3fd8ace837b1d5c3bc883d1232250407040f182be076a070c1bd01e20bdc07041bd96fa06f41d281cb07510f5e2d683d68a9f02bc2a7476b90da2b3c45e42ab85e61de43ab876b05560e922a2c54507492d362928b4c83af0e941d180ad05a6075a665c10301f6006a1bac6c50d4e0dd42fb8730999328242f486750cee1a7428c897e998f1794662cb2f054d330e33c8696942325bc4bd8a1099830b5c1d1876f0ee21f144b78a4d1365076e0ed8184814f029c0eb4cbf8a323112307c01102c62c5404f4377844608ac3d940f9818603e20e5c2dd06ed06f60de81cb0dbd03c630780f0997b17944ab40f181e20c4a633c44118cd0aae52a89a1074608641554cbb8386152a633cb630bc20f7c02184489897024403746a598ce1e4435242f58ef20e8a063c6630d8a13d434787fb0eae1fbc3e283130636031c17a80f50d9a1b4437783770a4e2b82155c0e305552e76362866d05e60db41a487690eca1cac36e876f10020c4c5be83a50702183c6254b6f96de2e7206cc16301b1325e64b86ba997301042bd4bef801e00645f74cb78cf619f400c4ca98a761af264bc53b013d184e23782eb0c51046e33f8bbe8117022c30984c3023528ce19f89dc8237046c309c613192e16944de8a330c26218a519cca90b46159c4ff86c9097a28ca65ac65112d132a63098b4b067e32a22c9c6b70946164a5fac67d17e932ce05f8478805310d4014807c808b040c0224c978ca621925f7c0170f7d022e0458bef0986195c2d58c9697df2fbc0454cb1801e005c00c87888117184c18783410ca6022a657c6730d7132b631080bf0c450aae0e182aa95b3194456c4cab8ca2241a654c65110d132963b28a4e923f073448f4c9987b6289a649c4a10c99300e601849c8fd319ec3f44af182ce25fa0f7c1870316069c05981ee92ff005c00780190035259e007822c87b70f741ed8425002e00641e14943802e0064007878a8b4f181c2d38620927f00643b3462f80a6015c25546138c5e184c4b38a7d1939184e30989670c5e196c25889951936250c64c461392ce24fc6528612927f259c317865b0982324a309c97f0ca217b434c84eb0c5e19645788613160224fc64c4ca78ce6184e34b86990c26176446f84df0d6d3296317899495e319444b1497f8c5e27724b3c62f169506760ce813a8c6314dc4bf462f95e212c43178631194e03bc27f87550f4e329455e8966994b32945788655150a255a4b3cca701de2bc425886310c5e2b542758ca512ce28dc4b04ca7994a31dc4a74ca595e219542588c7712ce18bc3188ca5193203bc56a8a8509d628dc64d84f5193932962b3812b061e0d04578865518ee259c5478a338c0e28cc2c78595071a328e100824699430b3c1d04c9f8c0e1652578c657193e194c578889e993f327c4f58c96993f31dc4b3812b0c5e18c454089ff07da324c5168067193203bc27f84b70eaa2b5453887a709d604e408e84ab0c861a6464d8b95193b194c4ac4c9b8ca6259264cc65312a131de25e89eb0cae04ac60985ab18ed325e329895e9927194c49749d983a627641d24c7787da06d624081b5095528665808a9b110d207e40f84a692cf19444518c970ca217b44b3895d192622fc31889b30eaa1e9c50c895512c62a0c4998c7709d61a5250cc5ed0a1a1a544b14967992e19442f6862f0c62259c4aa80ef096a2b1c56a49678ca2258c32886531432259a649c6511926325e328865312ce136c32889690ca6259c317895d1786305c4aa47df8b562aba036c06d0fbd0a6e036829a947701b451d4c8980da32223ffc06d0ffd26e603689b88dff01b437f457d80da15f25ffc06d17fd077603681dc971701b45c54bd380da2f4a007c06d001d005e0368016942b01b450a42df80da0b7a119c06d046500660368018817701b405d4a4180da2902517c06d145d29260368a48965f01b4597478f80da1e3a4dfc06d137d0a260368288942f01b450b409f80da027a64ac65312050a76042829d164a00fc0c64c938bda2822648c06d09c6005c0078425168d2a5e0778a96991f1a5c2f4888698fb12d425b892a927f18c4077893f18ef18bc25b8c7695e3168c44e47518ea20c4a3f5c56d0d021faa50cc4bd13fd252e24184c8928703bc27a8af0927f270c18b493b950e257a376c6ed0c59249e47285e5117923ee2f28448919b239434b442b8a9610ac2a748b392a6220c28a8507128d225e33c869888b70db41d24455821e020c0c542c5858a0d7a078c0f106350c5630787e501c60c52036c93f00da115422d85ab0c41148610a831a88b3089c565445785ae286220ec1d50db50a5614a8184883708fc198403980720a9a04ec2f918f9025608e84ae80db225c2e784570836107422a845b127e246c2f287250b5614844598943047e02544a586631802323c47d88cd042a0bc43138313059e1d4c36e86e10fea0964346859d0d82249c036893a812b027404a845508b2116c35e86590c4e0eac1764c8f8b5630044e688fa98030b5c6004c8d86760eba641c2db13e1) (ReplayFast.packedGroup 6 0xd42a1886a806b01bc01b86c5006a041c45086630986120452e84eb01c222240d580f98fde1a3a037c037006a130c03780f906e61b14240810d0ede0ffc3ea854310de1e2c440410d829e2d54437810d067a297456d8c7909d6220452d83f881f3130c01a803700de0dcc08386c50902297428a850701c221dc46b80f90ede26243e283ff15fa2354291856d15da283c32682f90d020fe207cc10714ba141c28a88770b66232c40c84eb0902127431783730d8a203c45283a3074a2df4167841d0fba03e41fc866306e6296c347852d111503e666689b904f60f0c041823281c30cf44ca406f86e600dc03782f10d8a00d4243812b02961dbc3b8898912de265c6698bbb106608e458b89b3062603843b583d7041a03e447d81bc82971b145aa814b110503e6178831312fa086407c43d7923a198c1e0414b8d8a0e8c60f83a480df0dcc01a810714ba141c28a84eb0986120424e862f02de00dc362848700de145c1fc866d03561dbc3f783a5143606e445989610e4a16ac1eb83dd0ad215e45e58125160a052c625853c8a2f041c240849d0c5e33344dc83c30106003c021827b0bb60a92037c2f10d8a01bc3b78771035625bc33189b3117901be362880f07460e9460f88bc806f01bc01a84c30a2e2a9c43580371111049e1ae812706c501be2618aa7006a130c28b84810d8a01bc1b98ae70ede0ffc6754ae796aa21ba1ffc98911c22ba420d41ab86e6322a037c4c3006a145c57d8ae7006f0dcc24086c5039a0e943b78771131225bc5dd897d023a036c25584a914ba127426f853d012206ac0a5803707fe01ba57dc3730d8a2c5c4c4876f0cae16ac5aa887e88c314b43c887dd08c21b6a507c9890f8a0cd45748afc8a870734362854293ab18846598622806b00d44c5c4c30cae245e2d589008b53168c4ea4035806a130c2d448c788fe048a448c0e3122d197623d863509561aa408e88070ec61f622d4c657045316ac44e4035898608a401a4543874a1dc44cb8ace8453150c11486c506e62d543b78989162e22422a1c6c5039a0dcc5028aa706eb195c2d588d2824f06bc0b54035898600d4093422182122bea093c9e710fd011633c8a08806b0dcc36284c3006a01144a98663024e2bf435382210453233c19e83bd0cb908862928953126a24341b986c5184630843fd833914ae16d427c85430e3a262c3e981cb847614b2093c3730d8a201c3bc880f1842233c082833d1732253a022c0350396130c02282210faa13d43318523160a0dcc362812704520cf456d895e84531b141b98523160a198c27a88d3024f16ac32e833d1036235411485e50892049c5134229914a334434742218a4e149422885230d8a053c33184f514b60fe466b822111a6296c1fc8cd7160a04ac1148ce30eb508a6462881906e629ac20d82fd023a048c25487030c8e120c5da83d5003a21dc3d585b305361c7445285d31801088646288190b02148c1b986c511920fb425984ad094e047423d841b0eb61d843ae897b0f7a200c2478c41079a0dd20a7caa711ad0116362837305e21d042d488bd1086149c292852309862c1402289650b4a25842b389270af215dc093c22904420f0a022c523160a0dcc1788741117a160458b875d12c2200c02283f90cda053c353404590860a6c3e180830452011466383ed024e12b22d4c3730d8a30920e5c03503960dcc36284c30b5233943eac8d712ca1e2e19e8ada8b530dcc362823f11c21fbc3c583f919ae16a446b478b8cda02744e986a88b5313d452b41cb8d8a1e2c1b982f10e8222f44a28841123a072c1fc829b098633343e18961117a17942d48229089225923c5c3731842201c57e45a98b56160458b875d10062bf43548843117a249c33683f9199a0a6c3e18083045201142bc8cc707da191c09384aa806b130c01a85658cae0ef62d5894e829b19e434c8c7f0d2e14242ec8078806b1b1426180350a4605341de83f905f20dcc2b289890ede2d4455388a514122d7c463456595da29ac6758105067a0c921dec14d0cf233a20a6c0350a4e149422883730d8a04ac178814d07f219b461088070d4e053c6698601013a29cc5358239077a18fc1df847f140e2e721dec5bb0a5a15943ea414f8cda0dcc17887410eb626244b7872b0ede268455c8349068e2df407182110b7a0ef20a6c6790d8a0dcc1788741119900d61b986c5098633041fc82f90cda1aa440387630c0229ac08e8c2119d6041419e814d065205b4192814f03c60c1401a806f0f1616a45074ceb93d623520a6c105067a0532660c679198233a666b8bab0d321a5c28485d910ed33063628373198219e434c86970a12176446f4ce78616058c6248016862b1b1433184f50d1e1fec3bc8b7d0eae1b7c18a80c699cb13d457e880119c7265c52b4cd7820a335a670c47f15a9072e362866d0d52072c4034cdf847e0272515c21f145528160798a0507492bb6177864b15da0cd2035c225064d0116035804499bb02ac2a84ccd81f6333266dc5ab17a533661e5855d0aed335e19e8c7899ab0cf44ee441d838610724cec99d14ad2bde57b86a699a7012c026833099a31fec3bc880e999f168c1654ccd8616049406c4c258cc613d46124c4f861603620d4c1a9072d2d7e28c8b5e8a9f1a6463f86970a12176457a42cb8ace0b2c2cb800d040227f2056c0ad0a9d))) (q (ReplayFast.packedGroup 6 0x12d4362804f01d213dc057cb55015e0aa2027c39707f2074c36284b5074a1ddc3de8b4d0ee61c2c5a4866d0ede1f14353838102961d944c482f90c0202745278349056e09ac0f8811f02b21c5c38c86f3015e06bc447804e83e3074c36283a50ede1d9417c8a4f04d6262404e81fb0cda1f141a484b50eee1ef45a687730e162d241c0814b01da037c0ac81a90e2a07c444786d085531ddc3de81d3096a1b142c282a8872f19e40e984b50d8a0e5c14b82d7035e0e9c3b987770e161ef409b8121158e0aa21cbc679052e2b1c0f841fd82962db42a28637143907c60e986c5096a0b5c1d387770f7a1dcc39b870b009a07f40308c6504ae310408e8237047e0a5448481f112310a5e2a7886a83fb12d410e81d3009a03b436282d7074e1dbc3b8877313121f144bd8737029604bc37789ed0a8902261b98088835f074c18882dd0e160a5a0d4c76509da13cc27b80ed01be12245a7804f0f261b4438c82ff02b207f20abc87501fe043c1dc412390d6221c14d80ff0157043c3bd4089806a0ce4296808909d61a6433b867511be1a72044c1d3096a1b140558089015e1ab42d98122815f1dcc3bb870b0f7a337409e40898d8a12d40e9808901d202bc03082dd074e1dc43b9877712f61cdc3de8c4113da0a52057c86b110e28242f4869d0cee19d428c8af4815702ac1fc86c503a6269c25a866d0e76149c29284510ede1dc43b9877713121d943e2897b0e161ef43538b49055203a407680df015e19dc33a89ed11be2cec4358c4315e902be33682f9013a0adc37781af000a103c13640ab83a612d436280ab035216141cb80af0152055a2d9cbb1027916163628527037a1cec3dc845b92f62aea1cbc0ab072e10a63e08779134d0e5e0d481d30d8a269c154c4b50aa22d343b787710ee61f144bd870b051d06a633c81d3096a087402681a905ba323a026c04b009201344e4421d83a61b1429381bd02421cec3db863712e106a633c81d3096a1b1410e87b70f8a052c0d48c8e843b0c0c06d832701d219e40e984b50d8a2d142a585230352221c4358a25044a087422d8ce70ef506a607682d50dde0e943b78771131225ec4f681ae815719e40e984b50d8a0e9c3b787710ee61ddc4c487c512f61c2c39b87bd169206f42a881a9188202ac09e89ed191e0a5612f8257047e08e461587cd0b3d06a625a8551169a2d240a583030cf20a3c06d80e901da06a419389ed0b7e0d740698203052a151409786ee852b0c0c443886b044a03643bd428f896a2d240a5813d092e10a41dd828e835312d40a583030cf2036c07480ed064e27b40d486ef035f151464741a981b619e41548397035206bc1b1812f110e0a54435412f8476095c09783308a8b2ed45b6428f87ea1512051c28f051601d4051826b04ce2cac09e454588ce1e743cd871d0dca19ac5bc452d817e145e66d88d28a2b0b1c308445b8a12252a21bca9111910ce601a80dd99b6218a05fc035017e214c47f88fd096a037448286c108950ad615a8586856313ac44b4233823e1b6210dc5190a121f6a06ec0bf018f336c48040bf806a02fc063885f129a254c1b980dc8427288c64140dd8cc61b1449a890d1062269c606876f0ee214943e2896f132e1a9c19c8a570b6a10dc3cc8793182a1044109821b0db21f9406e8be8818f02fc063823312b60dcc077897d0cc61b0c3a686dd0f8a1dcc3fa86a7074a0e8c19c8a570562073c0df84370b6a13c45ba43158d8621f44568501133908ce05f80c706e608ca0eac5fb0f2503d602d813c818f00d4430886706e61b1427a8a570fde1f1457e85270ff21ef43fd87791012215442d884b16fa03dc09180c704320c5205fc03501ea217c4a681d30d8a07541fc866d06da116c3b787770f8a1ef435385f5129e16ac2f086c90cae188431184b108ba02fc2a8847909d610ec5e8869483ab25340a6887b01ce0dcc0ea45078d2a319c5b143ff88fa11fc0ac40f581ea0f7666d895687af2a4449540f586e603d4119c0ef03ab0bc45f440f586e603d401a823310a207544248a090bd21a7428c885c83ab1b14617891e81eb00d442681d504662144362880910aa216c07a41d58d8a0752119c0350d8a08cc0ea8848846719e45d586990d2e142411942f78ad215e2119c5d917dd087628c85f30d35075e4b78c60829f0bdc0a74195877e0eec4868a7910a900d601a84c313ce258a032c06511b9038e361866305e22bbc0eb874d0ede1fbc55c897d032a295c01580e309e213f410e855f03ea18fc3b1883283af0bc41b989890f8a26ec41985850d4d06561b983a503ae06440ca89d3177503de36287ef0ff61f143bc854515f900b636284f514ae1fe43de81bd0fea1e8c4f683730cc61fbc3e286a702961fec3bc898919a627e409182b101ee1bbc31e8bb5157a00b424741d5839a281207ac1d501e903de19980f70669075633682f106e626243b287c517760d241c086a90192135c50340f58e9a1dbc4be8bc501c603d20dec5271975053e0718ce0824707541d380af0aa103de0a580f7092218d446386a70e0a0adc37940f78296030c09187030e0a1c0437980f7056e00b457b414b88a6114435540f58e9a1dbc4be8ab9074603d410982db05a62602086c4c3154d00d601a8107898601be4f38956806b00d44c5403793121f1464387d8806b01bc1b980371142) (q (ReplayFast.packedGroup 6 0x198c36180bf11a2244441a893903e6087c17c80a30157295c34684fd09e202ac3b789890eca02be5b786008157173c36183a3059e0a7c10489ab12ad028e17c86630d861fbc3fd89890eca1f143bc860114e60dec527834915fa1a9c5b980c90b7a135c136403187321a7c01a801d10c20dcc243804f12b60c540b786630d8602fc468891112720c0c018880f0ede1dc44ab89890f8a265c3538a5714461a3427e84f10e3a173c3e985ab01120d34193822b0036013420d81cb066102261118a42809b047406c403187321a7c01a801d10c20dcc243804f12b60c5445b829b017e23440b7834d08b2255a016c4c1081100761cc869f090e02fc00e802d005f145c46b401d803a00c401688a10146083401783f9015e01341938645052d013600e8031005e0fe4057886b005a228407f810f0ef621ac14b86750cee0222017c03106e6007401688a10cf2052c14b401d806212d40e9837301460834362802f07f219b405780ab064e0bbc0268525003a1dbc3b9877713121d943e2870b0f7a1804539809d14d62ce435380f5169a047c11c824d027a2d3c0978551091206ec0d4412f8da6118438b874a803b0dcc00e80a3041a02ac19386450d8a203c46640ab806200bc1fc84b503a60dcc05180db134e1dbc3b989890e160274126813c805f00740188373014608341818679064e036c56384b503a60134097802f027a0eec30a8708803b00c425a81d3003a0dcc01680a3041a1b14420891d128a151405583f90cda0be4292815701b60c9c0b68489035e2f9c3b787c5035226ec2dd86a6835f0be433682d505ba1bbc1e48c2b03f21c820b6c6490d8a0fe417c866d03a6152c291816d0ede26243e2809d15da29ac35382370caa2ccc4b2416d841a1b1440788bd135625820abc1d30d8a12d42a28b4d035e00bc27981d517ce0944125813d0eb20272055c02d0d8a00c41b981d3096a24744208545169a2514051820d06060c9c06d81af005e13cc2a7402f8d8a12d40d781d3025e0aa409e8be70e0e1c244c487c512f607f4017849680db060c284806d191209e4152403187321a7c01a802d01ba219a00ec0a3041a00741918329060e0c1405583990d3e00d40b683f9003a212c057886a803b05b40de83f9015e12d40e98373005a028c10686c506460ca4322864b060e0c1406d8157163a01342a2811d051e007408783c5095e148c563854a803b074c36284b5009a15145a280db035e00b405183990d3e00d424381ed022a00c400e84eb167604bc59f8760851f103c44141bd82da0fe41b980a3041a0e6434f803505f22154404866d0d8a0c8c1948307060a2d4c3df8849003a2d543b789890eca1f14199860106920e0411c80c914a506064ee886282db028c1068a5e81ef17942d5857f14ea0a9c01e83de805b00b433180f6805b1a1c1cc869f090e0dcc016412f896a1b140d7825105522f9a07bc3731335028e34f8399090e03dc05183730301028e34f8399090e013c07b88a10d3e0e6401a8487009e02fc29680f710ce06f41fc80af110604bc27684f3014622f4165816c81470fe41b984b503a6251448e88410d8a028a0b6c323064a05b401f821f0f8504be34f8399090e013c07b803510ce02fc29681bd07f202bc4418373108604bc45e828f059705b41828b0d0f8504be48e88410d8a203c16b87770f7a04ba147c323064a05b401f821f084106f634f8399090e013c05f852d01ee00d443386c506e612d40e98945123a210418181bd09ee13b4279888302da0c8c192803f01b61f0c0d787ff117a0b5c0ea8be6837b1a7c1cc8487009e03dc01a886706e610a434f8399090e02fc027852d060603dc01a88670d8a0dcc25a81d3169a06f42a882cb117a0b5c5f389a9051d0b2e18187d112c103de1b9869f0732121c19c80f683df198c31386290bea173c1cb86a6830302fc027852d01ee00d42c284f7110613ac36284b503a6247442088a10a8a2d34548862d0caa0b2c16b82dd117a07bc1fc818100610b2e450893100ce13cc36284b503a624744208545169a25141d3877303aa1cdc39681af08c6298c24683f712ca0f9416589608b0b22840e9891d1082151425a86c50aa22d344a28a91025e24c416e845f0a9f07544d3454583a612d436287b70f8226243e287790dce2f9c07a81fc83031b140578883117a13cc4a28841123a074c0ea8be7059e25844938227052a0604153452586f6274c1c041d5896a1dbc3b981d50e1603d2051c2f90cda0b5c407876f0ee21dcc4c487650e8e1c2c3008b6f01ea028c36543c98eb61c2407a8b3a852b2a7c32489ae83fb1b1416e82d503f907be14d852505360c0c56582250f86058c0f780d8843b0a6c22c89af021e03fc1e440f581da03d20eac7c513122db40fe863705fa0bec35386d103a904be25a821d03a61b142a88b4d074e1dbc3b989890f8a1cdc14780ed025e07f40308c4105290a3e3b9870b0ee225ec3b787c503a612d436281af051d03de1b9804f005b00d405f88670a8613d43628a5701ee00b2296c373006a235c331899b109d149607f840f821e1f0a1cbca310d150ce6331899a856f0b3c50485e90cf219dc33a869d0a3a07ee5928447164207c6163899e809f013c1ee40af89ee03a41b680ae829713dc07480af83a612d436280ae811301b45ed8018809f0ce4044837303a6) (ReplayFast.packedGroup 6 0x2fe1b980bf0cc61b0c0b8803702561a7c1cc8429088e0fe41b686eb07da168c2b38adb06822e3422a89a701561dba22ac36d113622dc055876f16a1111e095869f0732120437583ed0b46159c56d834106061934340868307b61274190857a885312f405f40ab8ca202aa1b9c0bf13d205c205fc69f0732103c1b9808b017d0dce20786630d8605c401b837307f20db4204894d1132074c1d2876f13121f1432882f9013a1a9c53582370bea16a44a8437386e6102449488cf129a226403384b903a60c0c36189a718161dcc08e870b186e036c2a1887b189e0c9c111822b0f2d103e543817084cb0a6c089845883f317ac314411187821d32080c1010222006a0b8c17112c1063e3e289890cda321c3004171913a029c24084bd125a00dc095869f00ce315c0718651056e255c25c81d30d8630345748c0a828713144f540e3897a06d2053c6510851024626d8ad880cb15a462f404380860f0a01bc091152a227404884c3088e07e4048840f11a6022c34f8399006a00dc4b082f118ae143429f84c3162e1d6c39580e307f219b41a4834700ca17a44ba86750cee209c53d81431961019658b875f0dc21d6c4b7823f05e224f445c8a9b05ae263c132831b04ae063c0b880a680bf017c03241438286142a223c9eb12bd00de0fc8091081e234c2618036881f0e6434f8091081e022c01a8a87011610a600e894e881f07e420488ce812307e420740378cc61b0c2408037012213ac07c40378cc61b0c045848114ba036c01b440f8732103c1a08a0110c5103e427808b003a12f442f41f98812103c19e885f0fbe07e2210c9e703f1103e207869f0732194453d8034881f10244ca885e8813194400e440782c60d4408c803f10510fa662a829687c7003c00c8b4687a30c9c65c892287930f4424b43bb8f8a26240cd8197149a0cd21d3c47d09b9084e1698212835706ac4ff407f882e01fa0d5c6c90b1d024604581aa80ff024403f404d861601321cbc6c70be10e0614d8c4c8673022c3f943238d8e2d520a6c9e302990c563608ace85eb022c5ec42cb81161f5a160c5e914890aee2f08724856f12fc5cb42a9976a0cd214bc1c701d204da053c049014d0a3e2e1857284db0bcc1fc403786e600dc4be404f837e013a119c2f109fd038e33c8232803b007454380e28463005c007893e81c7007407182330cea19dc48d8bcf196107be33c830303de282434c869718fe140c2ec8017001e00641188115064d092e2878a7684671a5c34c8c7f0bb2140c65841ef8a26225a071c01d01c604c629f86ec81c704c4071812b061e00741cc824a83ab0b3c311414988322f7a071c23302621b0c00e84871096038c2d884711506052402b837304da07bc3fd886b0ef20752071c01d1096133c4f58373003a212c2678895111e2044361853f113e0fb4071847b094e148c32e426d88e216c45288a570b9e13ac3148621173e0b044df414988e213342d8865f080a101c0a483e316062e7a119c233026100de01b874c8467007454285a50b560c3c1cc8c84826304c400e8229150904c61198130849b0d0432c41d5874a07540dc8505173d075623884cd0b620e8c1d282cf037217045cf4131803a2a1c09840f7844e03da098c13103a9092e1a08a7c82631b0c49e8839122a04c44af41fd987e02140a5412f838e03a409789c083ab07542d581fc83df198c3618501138207bc3fd82cf05e908ce2d281fd950a00720eac8d303aa07e619e886283ab29f400e41cb837e2daa0dec88301fe0a3a091c1231595055e181887f11720a6c61e8acb044a055c3c441af8d062efa0d4c06704b9055e0088156826308fc1b98663003a14fc0d48b7d074a2dcc0df86db0f021ed409881af0fde294434784fd13e216d42db86a7100e20143b1872712d616340ddc59d07cd06be1f488e0826313c423e868f0fde262420d8131025a292a0d4c6630ede1dc44c487c511c2265c20d86a70d1e04842fb84fd09e21eb20b6c6390b0d055e0b18157187e061c042808105121a0c0a541578a0a14440a5cce70d02005a097c70f026d03664cc89c0819313f438e40af89e21a3a051c4d908fe0572018c887044a087c3bd401d803a00c444d404f839e1bba018c01d12ae00c436180ae80630074018804f12ae083c10b820d014602be66d895a815726243e2809d17661a9a051c2d706e60e6434f8035003a2184488883512720e8c56b876f0ee2173c2e885d313121f144cb844915fa295c4ac84d5083608cc3cc404f803a1a7c1cc8487006208341b9803510c222dc027895b199217a450488ad056e330c34e867707f2147417c844707420a943b782611949013e00e88b70d3e0e6424380bf11a200c41068373006a218441a883712721b0c331831502de2e24027834d00362b2c04183f90146295c34684eb0b9e11540c682a5054e0aec37f404f87321a7c01a801d10c20dcc18a816f0cc61b0c45b8031041a244441a893905360fe417c80a3015500c634f8399090e00741b9803510c2244449c804f12b61b0c331831502de00c41fc80c9101e1dbc3b889890eca265c52b868d09fa13c417c80ae8193007434f8399090e013c4ad803510c20dcc18a816f017e234445b80c9069a255c2d5829481471fbc051898904720272064c01d116e1a7c1cc8487009e256c01883f9006a21841b9831502de))))) (q (q (q (ReplayFast.packedGroup 6 0x13c26e86db0de61ec429584dd05020c0c01c888f11460d7c1ae80a902a209840f9802700970db4057808d0ff1009e01380af1446032434940278fde1fec065872f0da20a34013828a8053012c1d48771132e02bc3bb87bd003a02dc1818365003a00a402583a90ee2265c0c7835f02a2011c26e807d144602bc3b987370ede26441b78371019601d44ed868f0ba618ac319871d0f2627c43bf87cd0fa61e5408a85ff096e0f9c2cf823f0b1901d600e802900960ea43b88997031e0d9426e807d144602bc27e8074831f19fc099c95d01632a1c4b1407586e20dbc1d487730e6e1c2c3ba876f06060d9400e835f008e05443cc871d13e2032c3ce8061022a12dc2458465026602c4196807504ae083c36c411580c20ea43b9873707e62b2406d8498816f12d427a80b7098a0684478407d80960ea43b88997015e1ddc3de801d06e201f425a84f5016e1314478407d803a01f2054c303007204541ae404b80520b5c15782db003a0dc4054804b007201f41818365031e0d72025c0af0096174c349418f896a0a041b287fb0fea1fe437387a30f7a2d244f680b70db61bbc29187b50a522afc61581f314c21afc451407d807201f2097c0ed0791045653086b8815300a416b801d007213d403ec365113628f4451404b85ae223c4088212808f244451e892080530d94023804b0ee200a415783a8809703a40254029808e03a41b2804b0ee200a41d4404b8a021c6c4cb8173138205443308c2c806328f445b402986e200741b28343008e012c25a84dd096e1404074803105ba0ee4379871700fa1fec3fa871f0f4605cc0ba80a30052125203ec501015e270434986350cca10442198439141a1252018c0470a0203a41b2801d00621fec38f817302a230b401cc67f114500c60238887059e14040b78365090e04ac4e0869300fa19842e78c2d019e0454018803880fb011c02584b509b1012e28080e900960ea43b8897b132e2aec4e0404b825e012c28080e9031e1fec3fa86e70e3e1e8c09e8175092e02a400f843500f9063e097804b0a0203a44e0869315761ea4373871f027a05d4054801f087201f2097c12f0c6a2f5a023c36f06e2011a0abc8ed0f7202da023c047096a12c44f3812382ae255a046c66709e20e9a023c047003a0d940468b490e1223b426e408d808e00741b2812307e61bcc37286db0f621e6c3c0840d09b202343f787fb0fea26443bc86e70f460ea409b813d01ea29fc5a0832f065a095455b83e7091207cc61e81bb0c6618e42b1818f086227c20ddc1f30b122e345c7408d808e00741b2812307e61bcc3d886e50f36103426c86db0f0202bc04683a90ede1dc43b9899112f61c2c5a08137027a03d453f8489065e0cb41958ab707ce09440f9866503fe158c61e868d041a094c2e784490b122e3a046c0af0db61e041b28123059e023409b87070e1226444bd8b4109120944332868d0b9e28ac61e822708922e3c11f86530375023616780af0db61e041b2812306860cbc196832b091202343838709132225ec5a081bb04a327c427e8b348377199434685cf0b6e16d45158c3d044e11245c7858d0376161a046c0af0db61e040468743027a03d453f825107720f9c55b81ff04de27c427e868f0c662aec3d386fc83ff07cc3328563187a1a3411385cf0b6a16e422481ff171e1f2c2c6440d87e6007427a88ed0e121ee453f80b90aa214a4206846687e72d645378b72808f0dc400e836501b6135402343b995222422023c4c7003a0d9409180470ff61fd43fc86e70f461ef45a486f30f620ee4206848d0a5210aa1dcc6e716921b943cd86f30f621bbc3de873d01da037c1dc89ed11ba2ed461584db0aa202dc233806702760cbc294866708fa2e443f083f3170d136e1b2848d81b612321dcc0db06ca13d42464047803a0d9406d804709fa1a4c219842d09361ee42a8848c808f02bc26383650606136c34786930cc219942e7835f06ba2e0440a815f02c609dc2308047077227c226ec84508e220d226dc4f501b613661b2801d0919131e06d8365003a131c26ac4b50919131e00e836501b6048c5b987730e6e0b74030830309322b22262c997015e25ec3478693093627b433284330da91266196881c824721ac451811b0062048a246c30309122a7c4b1847112ad122645f88b708e319fc51e40af8cce02ba17fc2ff04ce293a048c681012111a63408c4888c3002404182251989111e3748578881319d4658424b89e22dea0f7c01100121efa05fc333066a090c1208ab6803b2a4400e40a7898e2a02048c5c706c500de1a089dc803b007466d80be803b007401b812b081210a444c401d803a00dc095869f014e12f44f58446803b02fc25f809103de0074230894e83df022c3278cea812302fc542859b097e27ac01b812b0d3e0244230801d049624a40f78951116a019c1fc82d713ed11862408bb70a1a279424c424b8496282433a893688ab039c558444787da1baa214c4bd036b2fc40da40d3895e034c274440f89de0db62e985d10f31063e278847d149505c6372879b08d102fe05f840f12b61b140b8803702561a7c1cc88a108520fe41b68cb5003a254c25e84810dd6063c1f6876f15b6203c1a08b8d117910a6095869f073232d400e8953097a120437583ed0b46159c56d8341060619343408683057632621b9c5e30aed) (ReplayFast.packedGroup 6 0x55e29c86ba817f083410a89c511750236025808d017e054601180b911a208cc3a68989059608dc07ac9eb0b4a181c2cc85950946059205fc2b7114d023601183990256023405f80b911a22564119874d13122c5c44d40bf899a0d0432d408d804602fc63e80b91256234464e8959122224e441a80ef05e20bd41198121023e1d343aa89890e521e9c02682cb158a090412181cf104a0f3c04640b98d8e02e205fc3ed02562ee2046c49709fa05c41fe858307ed017611982f10e9a2b144c4804d80c6017405f404b809a012c4418131011a2a44477895b03a60e6407a89eb0b4a181c4538bf50946048c35e86410cf625e42ca82c3128e0b24637824705da080414c82c1054903d64988067090e25942ce87c913ee22f416780f712c10236548801d009628a4026813112b612d40e980231262048c03388830606259464d823f0b3a272408e806f05ae22f414d8047037a313c3e1406f97920e82026c8a1009704ac0268879009621f436384b500dd0136046806b009902e625a8156809b008c1cc8a9118fa01341fc86691336244449c883512560be40338151193a256405c823f026629ac16e82d5073e1d6c3af876113921cac3708a71068e298c07a81f7156d05464f585a50c0e0d840918bf50946190433d86bd0b2a0b0c4bf89790592091c637820105da17ac55440b9804619a44cd82f9106a24e44888c9d12b2296c0998a6b09e213f416e82d50eb6262439589970ede2e14337868d13e216dc180404d952231f4011867f0606048c05c86c7122224e441a8837125632744ac8067047e04cc16b839f116e272414d8047168e0d3402641338b3a08fc033802304ba2dfc39987350e6e047c4c4899112f61dcc535896b074218f417d81cf025a1244249843109e20f3c55b85f912ed02e633f8123152231f40a880b8824727ac2d2860715f20d8205cc0b902ae048a05cc023017212d409941518cfe008c2d589e70962055c0a880b90c0e159c2c94157804601bc226845113b1054645b8837043904ce011880f0eee1ef405c81d3168a01ba05cc92b12b2019c11f859d05ae2f24407408d8256023425a807c811b04ac04686c700f90236095889500de01f6025889a80df008c00e81d309ea266c1d286370c56199c3b787710eee262426287bd066a1ec405c81210a51009e1798ad480470074013802312d22fcc2f08962804f009c00e85ed06ca1aec1b28537195e181448d8696804f008c0378367004d01be0118365011a12d403782330eaa29c41b28023011a2a5c196811f05e226340e987a70e9a26441b8836f128a2104077808b157e18b462886b9098214dc2fa86050c0e24c44a3896501d6018c213855f0db61e0403e411586ce23a2064c5e70a322882054c425015102de23e84908153005c1f1406f86ce01ba046ca3d12b501d627b817280df0d94011806f004e0fe435d86b90a6e1814046830300ea036c07480b718fe02a205bc3030d72181430586bb0c5a220c24f811b0c9a0d74193820918a609f2046c8d7190221da03ac6b90c0a181c2fa86bb0a6e0c0c03a81d3011a3204054c69900323242046ca910c5a24c464d89651142127c608823f0b3a1934383855d035901d64ad86bb0d7231fc29b860512fd01be51e80278ce619fc4774023803a008c01388d90f9e04ca01cc46f05d207e2011c367004e01d41b8836f07f219fc1b280230c6e18d401c86c70d1223440778ad5096201ba01cc6670cca1aec35c86050c1600e43e788370a6e14ec4bf809f084e02845ba40398a46206c4658819118a234425a84f501721ee44cb849b0a761a4c04f8433163d008e013807506e20dbc1fc867f06ca00e4363839d0d761ae446888370bea182c30389590a76027c0508023096212dc51c892a804720d449c86db0f0208cc3aa8a710e9a264417880ef01162b1409b832d023e01f431c85610046209203ec58d0b0e0fc41f34039804e01d41fc867f06ca01f446884b5007101f609583990f9e0d042fe403991a2074c01c407586ca11c41fc4027804e0d9c1fc406b8256012e25f82b7145900e627a83450fe1009e1b2801d004e11444a4867f0072012c49c81d300d621e4074815680d7012c49c801d129219fc1818bbf06ba074c416845102ae036c193893d040608ac5a3404b803a11c44a44027803a009c363818f00731b1c00e81330d8e0d9401c804a809f139c4f9404b86060d7c1ae86bb0d72139c0d882c70b9605ac00a827d019e035c54f83270c9a181c102403986ca05bc01c830306ba012c35c832704062982025c30306be057c1ae8c5d0256043c0be81770d761ae416385cb14c228f44bf80130412027c326846f1522127c03889870cad011e087806a806317ac2304029821e08ac1934027803a0d9401481b9038e074c01380310cfe1a04341895d117e2214622829b0a2202141c08189019e043c3c3403186060d74018895d117e2214596827b18ba2efc62280470f0d00c601c8030808f1444042841280732cb41818a3d10fa20dc1a68bbf00d62d1a013c03900520e6c0e981cf037e071c0dc8365003a0dbc26e86f30dbe1b6c37787b10a56009c33f86810d0625744428c45097e1444546402789ba0c0c023835f06ba0544130804b004e0bec107823905161d143a486fb0fee299a01cc36500520e6c1b7801d03a6073c0df84dd0396)) (q (ReplayFast.packedGroup 6 0x17144ea40e9920e19840fc8905015f13d4360868e806314fc06389030cae00b43ad8709100203a44838cab015e230c26088f7146a21cc01886410c8a198407b88db013a0df411b8ba70b2a07e42fa890502171b0435340f7864e2fb42528c4f021500c643980c71206195c01680f70bea180c0fc89050cc61b04353836506fa236c1818c5d064e0d7c5df835d0fb6057c1018a6100621eca07bc4c1090e03dc667890081ef128448085670c9a16541818237013a236a074c0c71206121c32b8607114e128c35b80c71206181c320867b0cfa327c3ed8c6f057a328c0d58900818f195c258802d01d2230c0868853047e066c54788f70b3a019c25e88fd097e23fc06382ef0c6e18f417c88db01ee1cd4602825a81ef25ec4cb854710e607e448284f50d221a3c24785cf0d820f2c4808907174602240588376818f195c07488c3151e12fc47f84bd018e043442988f711fa08fc47c88f30eb61c2439a8a6b146a06a41578873059e2ea445480f71201031e32b80e91186043454788f7097e12f40cd84b1005a031c0fb41f990e6086c41741f7932e25ec47f885311fa160464a890509ea31d40fb868f0d221b042e7820103f207fc4804201920a174c10041f992f613d40e28067104223e447981f90ba208064808295115107e62ce81f90821071607681c483ff25ec23e824b19b21c820fcc23f0e3a157c4bb87d3166e083c39986f51322098c2ff858683ef13d463a882111f223cc31a86631576199c33286690a8e123c48380ed11b621cc1e6830312ee240454f837703e602c20e9c46b17f5066e07488c3047e04344298657033619ec34085c50b92241c46d8623013a0b3c3af86e110ae06a62ce81a8833703a4461819b0cb20c740328900833700b40cd864d0ad224020cdc48502170ddc48040e98cae130c0cd89008083290402586bb03620d7a016c02d11ee16c432b8857005b24043ef89010b5600b44f381470cb100b648089dd111a042c48380411202066c461885311fe23f425985ab07de00b4190831f01d227f466d80ff01a203341f6890510e61b0451a84af0e16148c3dd8c0882170104480819b1186214c47f88fd096616ac1f7802d01b61964190831f01d206ac032892319b6042c07f83ed0c8221cc28f80d3146a1f6c38485e31225066e2d5830f0499042e27584f5146e2412057c30f015e0932016c02d11fe01065438900805b010401f802d120a240451f85ab0afd00b601688fd021602e2016c6870a7e010401f8487122e066c086810f10a621cc28f802d12021b04032857f0af62a4448385e30c82159c1f680d3001d067636e86351661066e48089e713ba051c1a041358eae08ca097c5ab138903a61bb87b3064215ac1e840af821a067203ac82111e600b41be82f90cc613d425a8a570fde1fd44c487650f8a1e8c1bd8a7314d60d241a382ff0d4e2b8463a84d704d62ca40978790805b072425a850101d223e447981d30f7215444da802d0f521e8c38f87f500ea05d418a80af0d1e066c2178665136100b607484b50a02125c0e985470796072425a87b9136a148c280855108ba1c2407481f7023a04d402c83f5005a23da0fbc47b096a154425484c111ee0fd409e41d392f6265c59a41cf88ea189a0e5c21505e208fc39c8312838f09ec16f82a2837f077413a8c72837b07341d441bb896a112a0dac01d12aa008c43441a186fe0d1c15986a6833b00d404588c2816319fc5df81630161064e02985ac831f0d9c2ea418b8cfa13a20b8c193033905ae1b782d30745059623785e30c5105862ee82f682a31b1c1b38ad113320c8a099c3db06e504c650d89a3134103660118c77113102e660984bd13ce06d2059c4bd129902c61c8827d06c501f6141834680df267c040809e80d714e40b0405d831602cc0c3404d817a18a2011c01d004601344ae80b912d205944b1404d80460074058404b813e290461c402380ba01ac00e802302a201342f681228047012c02e8023073216944f580f50c0e2fd409188a70cc219cc33f867b0946266c4b089470d7a2e3463782c912f20bb2025c05d00d6012c0e38023025616943038a9100fa2fd44958123173619ec385897f0ee63284637405d80d6012c1cc812b152201bc1a089dd12be31f4496805d11a501be548804b003a03642f68cdb141224b44af81c70046227445c80670b3a08fc16b806e81b301ac5488c7d009603a40e38023026605ac098895701b225820b5c92b017224c2099c95901722592098c5ab15220fb40358c7d009604c409940d98d8e0362098c5ab00d62a4463e804b01d2071c0118653017204c445082bb0e22019c2ce823f0e0e01bc4c48991059e2c644b5413381d2244449c883512b6327444d850102662e6c16b8709116e25ec5448ba281d7270c119405d81d2071c011805d09ee28443848297027a03ac03180e909ee28443ad82f105962b541208243077e24f455b405d8116244449c805c826314dc2418131095e151c08e816a81b314041d280d908b61dc20b5ca99052d04c6011847b0c7a12bc08e83e881b303641d240d3890614dc069404b8262007402585ed16c21a5a098c04b003a17b40984165803a17b44fd4131946e1a5c284808d8bb2246a025c04b011a013646b813112b6022c48e894500460bc4119898d0e9a26241658a91046e24c407a804d12c9) (q (ReplayFast.packedGroup 6 0xc76261829483a30f744ad406380c62b02093c59d047e019c178808b12fa2b143a6875303a226443708c07055a06a208cc01504ee0a6c0934009801204620bbc00902ed07d600481f4835700240d5417f801205fa073c00901cd068600481a0838f00240e34041801201020dfc009037d010e004804280970024025406f801201ba18cc0091475077600481dc862b00245c5430b80121f9a184c00914290c0600483c285ff002420f42df80120b7a177c009082902ee00480ba85130024520424d801228ba121c009149107be0048b2e82f700243c7409f80120a2204cc009142d025e004809e811f09540c9857a80ff002421e84450106057c0bd8a15053a0a9c4b6827506b20d5c03f809e80a312f4028405780461e5c25e800900461e5c09583c707860f146014051903e12aa00dc60b071a1af2008c50101e6004418c87550dba1e9c3fa801395761a42008c6370c7a2aca004c24300220024009801b0f7e130c0f7865680370934009801100121e2400880090026023c04c80971406008c3d9833b0f561dec02b86c905ca16ac009800900221b243b38067011e026404b8a0301de0bbc00d84b500a22f4c3e140518026002400886c90ece023c04c809714060bbc00d84f505ee083410a80510ed90bde53181d70e69014600480510d920f7c09742ef802600240088a870f11086e2c0821a85db160428a40bf97ba02fa061c0c3017d0ba664f80be81eb03d405f40ab815602fa0a1c143017d0a3e2c0828e85cb333c05f42e1969602fa16ec5a7017d09262c0824885b71fac05f42d595ba02fa169cb8d017d0b262c08bfa858f16045f542c5944e02fa161ca1f017d0b065b180be856f2da405f42b3914e02fa0a4c58102910abe1f580be85332c6c05f4297889202fa14ac9eb017d031606280be851b27fc05f4245848a02fa145c609017d0a0e30180be84ff165405f427d8b2e02fa137c607017d09ae2c880be840b160410242638ada02fa12ac567017d094e2c0861083a716041f641938b4202fa02ac5a5017d014602885e31075014e1c5867f0d710146029881300aa014441540558b36015c02a859d04a620fa029c099012e023c02981931406098c0e9882b108e00744118aad00ae09542d5865709761baa131c08f0132025c0c98c171405064e02b8055032620fc2d282538b2e159c41d419380a6211c00e8823083202642c0861104a6206c13180db01de202c19f819284c7204c11f82630c3a20ea129c053108e0074411833b049907be2d5883a83a710642d881d28327130c0c9405384a6014c19f824c80a7004c004801100a6094c028882b1026015c45380bf047e023c0f780b90f2e20ec4ee833b10360bc4077826318e20834583825084c70bc416782e7102e0854584405188d6130402842538026004400487b30132025c047883b13ce130c129425587de015c071425383de008c05c8a0280a3015c02883d880a7015c0298c26816f13c405b425180ce284a126c9dd1075090e02b8053097a1ff2120c01904fd08ae33f86b90d7608ac530835d06b60c2c027422b802a0c24027835e843b0b845fe421b859a1842109c501142104660c68119034102fe05f893b12b1083e27a8a1a83f30dac1b4883d1435046608b8177019e057c0be8119142a00fc59383b282ef05dc0df41f5876e0ec41728a16835707d40f281dd142e06aa0fac3b1076e0bac50b417f945e325a073c1dd037e09d40bc82a2817f257c0fc890303ea235404589411232039c440820f12a205fc4b284f50426219425a80ef029e28443ad87090e6a16ac4f382f112fa2f0c44f87550dba18d423e831109821e9c3fa892f092e1a440338a7f038a0f2c1e68b7103722db405f88dd06ca095c5d682af11761744458421383f228cc481417f8bc2310c0bf8696841f257c0fc80b9120616ac4eb420185e60d2a073c0e712bd02fe0fa80bf11a9039e07386c9125d039e44f81f9120607d446a80e712a203cc27b84b314221c245fc8a8b10c9039e0fc890303ea23542d582f113ae219403381c901ce07d446a84b9158907fe25c806708a907e60ff8201099607e2100c0b903ff25440118865098607e64f3895e8213042419341f583ea07de07080b883eb25440fa8903004607da0fac33b03e9055618187e28197262453986df0da20554065417f8cee19d44a14091860631e452f838902fe024416241f7821a21920fac9dd12bd06ae17183ae834306fc0c4419b8d1e103c34641478392115209fc08b0906129c2978537006904960a3813f0955048e24281250955030e2d286070add001e0d0802b06fa180404e8a4f0d4e030c0fa800681ef09b418940e98cf61832063c3cb07ed00c610a8258805b240401888c3111a2a4447b85ab0cae031c48184bd11fa2f7401688fe80630c3c018898b068101d603181d1027500c648b8658805b240432b810d10a6031c481802d171a22a4243810d07de214c01881230a0e236c4838cab120a1b0403a4031890e0fbc1818901199e159c649402d8a7e195c09583ef0062265c4bd80c7120612c401686410c8a19641a0819b0356241c074867901ee241418a887281d3241c03388f911e6236c07484f7146a07240e287070e1a24044c48b8d167622a416c80770df106ae24386570c0e229c64f84a30d7a240416481ab0446091a0cdc4190c06) (ReplayFast.packedGroup 6 0x15040634107820e2c5a1b5c23f05f209444fa833286d30ef44e688ce809b0134137894f06d22772026c36b049a0bac1de862708ea24a463786590cae01340618bf509462e0c03c436b877a0dac33e867b00f20db435e8c6f0a7605ea1b6c36b0cf619f403c864106c209bc026894f07aa24a21b5c361031a0da6026835b86b624a21b0c3bd0cb10d6e364894e809b226419f885f077a0cec4678067129e0d6c61d817f05d62ebc1b088b5161e1794026436185d6019c1f78baf116a179447186290ad202d44cf435b87de19044718baf11690d660a1865685b7050c4f342838cd22692101c5eb0bb601e20fec1b30d7507d62eb85e300f1027e0fa83af03d60262021c29b0606044c02181fd008e1e5a021c68302ce027a005c2550506019452c85d70d02173416d800b0406010a1abc4e705790d360c982c4824f05b455340bf817e049a0cdc0bf0335032e05f80ca83f302fc0fc434b817e0db2182c0bf08390ba605f88dc854b02fc5de407b817e01ea149c0bf183509e605f8b6e84e702fc5d44261817e19c20ecc0bf03b1092605f86f0848b02fc5b64241817e0f4a116c0bf16b5087e05f89f0841702fc2084209817e1b6a103c0bf0de5062e05f86ee830702fc37b417d817e1b7a087c0bf0abd005605f8ab68017002c00a822c820f27d41284105823a0bd207fc87b09fe2122037c01912cd00260048bad01020262035c02d020a0c84035810500461794431406d82860a52035c06b021e03fc08280230f7e0c1410f801d10d201bc433867300da1a62037c02305362144425801d10d2041c152818300dd041e33482f906ce0984103820905d101be149817d010a020465b806f0416191c2b880190a6e062a037c249048a041a035c1050046043c07f87bf0536087c00e8869053e0a9c53a827304f2060c1208cb700de120c03542e9868e1da43ae8a6b00aa0ba2190c84d004622a205fc93d13ba02fc19088ca868b06cc5c1432f86760cb60a1865a86430cec19e88f910b6008c05c893485170a2c313411583260452128c59d04a104ce20b8132863b19441dd405f8716017a031c4b900c501d625c807485bf14fc28e42dd8a7e146a165c53f08f107b629f81ec857b14fc29e42af8a7e147a01ac55900690a462ab8034851b155401a427d8ab600d20f4c1e9006907ae0f5803483bf077c01a41e183c200d2121c4bb006908ae23b80348437154c01a421388e600d20f3c535006907462988034836714cc01a419f88da00d20b8c511006905b62678034828712fc01a413183ce00d2083c2b7012d02fe08380550262216c05f88f900462abc49a4135828600d205fc13110b605c449a80bf026a1e3205fc10702da2254098885b124a05c449a893d017e00d40c98255096e03bc033844f089a0fdc1e5857b05820b1410689450b9e13d4569874f00222b8c36081b910f20fe4121894882e3041c190416d820e0312098c31d020f041c54a893c820f041c01a885b08a6113c226808b112a2a4449284b90b3a019c1fd8783132208fc2c54107897e279c49e410193ce22e2055c37d015503a623582dc814f0954326403592ae1f7c01a409d85220b7a01ac107129a00d4430802311fe08ac01a816d129a218401188ff05ce21f40e886870366234407780a7013a23a40988b0f07660404579821b197a188a04ec1b311a2226c11f803505ce26843a68989162e02741b2895d175a03a40ee416d82e225340838861014e05b45478c7c82db09f40cf894d01e6074410987c7020e218401a802311fe0b9c045889b12ae179431182f1047e17d40b680b284fb25340838861004623fc01a822b80aa08aa0cfc94d020e218401188ff006a166c0cf822b92ae0b9c2f28255051a0b14314840311c5067e44d859d07ad061e61d817e82af19f40ab4131806a039c0df85eb0bb62bc2003c2f30cd2022c50d81310ea21fbc4c487650f8a001a04fc05d013e061a01ac03502e306cc468405f98da017c1154115814a095414c8579057a328a02fc1dd048500d645b805f006a05c4053c5ab12ad00d644d80a706ca022c47f8035022a0b5c33f818d0396255c2ce89e709a224aa0b8c9bd014d02ce079850115a9029e4ab88611136085457f87530dc2029c4a686c901de008c0e88aff0ea61b843aa87a714e2085449c8911106a24ac63e8a9d00ce05c405b8139065a095c16c82d10db607641b68010814f226c4308487014e24ac0338a6301660a32074c60b17ea03a43058c6f12fd02960c9825505d1017e1a282cb046e0bc402f801d12ba226c535826f00aa09fc12a895680bf23fc45b834512ae0bc4165832f0ea61d543d38a710e9a1f1411b889b042a29ac0c9825504fe017c137895c80bf0bc45358193059608dc12a827f0bea09f411c823b01160cd40e88939122220d433186af033e1964146833f0962218408f80b3055e03bc53f805f0efa1ebc3d886d10de60f3c05286d6868b0bc445b875b12de0cbe4d9889a831b09bc35c410190fa0264040829b03ca06340d0834d19960404203432b85be0c24149815f034106ce0d9895718ee25340118bc711fd06ae0d583f882ab0cec552838b02aa19fc1d786b904060a445304321897a0a520d9c10d10c10426112810882af09340ab8096834f1ae435b8623195a06dc14482bf072904a609481b3034e0eca18fc09906bd)))) (q (q (ReplayFast.packedGroup 6 0x45611f859d14c6097410682d7025e03aa017c4bd0986233c011884e804b234c012826f022a2fd42f185d710ed0096444833f109e243c01784bd119e13d446986c91192195425882c70ca608fc0df81c70bc6175c012861f05560fe429b8a0a838f0f2c11f86531192019c46781c711820be40bb81870c82190c2bc8447041a01e412886b10e6612bc4c48b0a82ef194c2ce82eb195a18a42fa845d0f4a0ff431c81770f05071e33f838b00a631b435d860502fe14dc30982aa837f29640df83f90cfe0e2c63686bb02fe14dc175816510ed06fe52c823f0ca6167417c80250aee15fc2ae8641041a09445ae8732804b0be433485cf0bc621dc33e85370d221aec3f78365004906de17380ea807300e407541b1976a08b20d7c2b9056906b615b826f0c4605ec0d341a58cf22f820d1c1c1070a068a04ec087051a09f40f3809c8347048418e8527034506860d88356831304c41db4179845a09120bbc23f0359058e27e8b4282c310cc21683fc8257006c043829082031ac40f3817b0c4903ae443817702c204ac45280ef0202058c45e84f5096a2a444578067117216ac0758c6915760f2c0bc820d05ee1e8416286dd0b9e2cc20bcc161025622940bb810102c622f454888af117212d407780eb18d20f2c27a84910c7222ac05f808e81d705840bb812b01d62292095c161025605dc190833b13ba22e20bbc8b518ee05820b8c4bd0902300a0b1ccdb117104060a1810081a3074c0684161909a130c080414d810e0ed20a5c28f0c99044e572844681f70f3410f40d18486120408940a783d2077c04b409d8426025a042c67f01f62efc14483910726078c30740298052088c3df4081912e330c271808c80ff2d9434b4071976a0aa4199811f04721b32019c29b00661064211814b0f0e020c2ed81c6806701c4195807f02ee00cc622868302ce0684040808306160c7a019c29b010a06240b1815f0f0e00fc14e8033054e09d421f80c1012d01fe0388381037e06940ee817902ce09d418c8c4480e301c42f2896280e301c44db809905ce0532038c07f037e0a6c04e816101320e2404082a3030a0d3c1a9803f0f0e03ec06880cd014e31140b8843d057a03042008070814f137c25484af058e029c4b1407f82ce01fc6224161813a039c1d9407f8536058c03f8786829b0a6c53a82a7053e020c13d8787035e311208dc19304aa09fa08cc08b158503a607485d917e503a64388509197d035e0c787ed14a9031e33e84e101a503160d98143094d01e62bb843b0c41010e4a782db1522010a023c34b0d09010e49480c712a601e447e8047129e010c45a8cd51132217c16b823f08ae26140d4404780f223f406b8079008e253a03cc30f06d1011e137804717ea07d2023c26f129e09540c98047058a188421d8446808f09bc2d780e9034e19f433d80788087011c2e7804311ce013447e801d12aa27844a982f906ce0314169894e818b2264062810d10bd031602688fd14d626243b789ad0299011e18780c5008d033e0f081eb061209341d740c5819e03144a741138366129a067c30f019e255400e8046819f0c3c023804311ce0d9c17c80cf13c2254c33488990d1a1fbc3fd89890ef229ac1d1805504de0752084c1f10545033e2f2894e80870c3c021804786d223f2021c0d70cfe010c35d8289008e253c027c5ab139d011e113894e80870c0c02384690086013c33f80cf03a230b403c8b130511013e08c816080870464023804f02c219fc181836304ee044c08d804303da04243cb833d01f9046e08c8047009e058406781130cfe30b405d868709be2c8416e4113808e046408d88fd0a460c0c36381610cfe033c1b18c2d04ee0d94144811310f60c8c0e684fb0ee21ddc4cb87bd0d2615342e7845d03de1892089c1131629058606b88fc823723f418181b706be19fc06b408783c207ac04b404f92a6013c26f808682330c0c19d87d1129d011e27381b1008e0af406b88fd06120cec04f40d7803a2552027c9530cf2013a067c6b50cfe0c0c1af80478cfe139c18181190362011c14486b506a2080c0f78625016a0a8a027c9530d2e31fc2ef8078808f19fc18186bb06ba0d7c13d8161009e011c08d8796809f1aec02780cf01ae0c9c3268205031905861328459019e013a062c01d018a254c36382da818b17b42f74065847e019c12881a9166e085c16882d900290136026895506d20d8419f885f11320bc406281610e9a1d4c4c486e1162e0e0c0ff88b505ce2a444948251041a253c2d585e500ca188c176829e83ff2434139835a82c3159426083610aca19540a680c511320da402681ff041a085445a894f05ce058447189c50bca2fdc311843b04a6024c16541ff95720da20a6c1430ac9031614a8143009a2554062866d00aa0da41788899018e254c360814d116a0854189874d129e0954055414d8d820df433682f110622434140800709f613bc27c814d0e9a1b744c487650fea180413c8972829b0bc4189820d129e179414b40c799b6253a062c36111320cfc42f836911ce01b406389530cf228240a68cdb143221ec0e481ff018a24a2063c94f0d92253c12a806d009a2554360866306d20d8414a84b100aa0bc444c833f10be022c486892900ce0b9447183e5116a085418987510e9a1d5436e84ef09f21f1439487f50d1a288c2e786a5058a) (q (ReplayFast.packedGroup 6 0x33c0c981a0835b190c06241a1865a0cf455584210659064e011802c8007000c48040cf81d60cec067811a81d70cbc07581930059066e324815a82e319d40b84193932a196c0b681b481d70cf40758183817206d2075c33b005901ee03d80ea819f033c0754033806603aa042c08501d5027e04f80ea82130424075404f809e03aa004c00901d5017e140805e82ef0884075406f850201ba072c0e501d50246140809082e3311c075416b843a03aa073c0e701d502c614080b082d328940754045808a03aa0adc9ab01d5054614d80ea82932a7c075412f850205a2096cbad01d5046e18a80ea822b2e840754111936e03aa085c281153503ee0f780ea81f32b7c07540ed94ea03aa071c27b01d5020e04180ea81ab0a8407540c7850208ba057c5db01d502b62f580ea81570894075409b80c22d9a047c67718b5021e33482f9047e29ac3ad875f0e56265c37083470d220a1c1428258804300844754081810e30ec00d821b020101fe609842880f717cc17381fb013501e6363820e80eb064c2f1807880e3089c07540418fbe0102023c5e501d50106425885f1522216425988530d8e13ec0e6880910aa01046178c7b186227bc3b887b907522f5419140418b560074434800b02a20fe433f8303008e03ac11389cf0081011e0a883f90cfe16ac25986c709f6073416b81bd072e1dc43b987770b9e126c39b87bd035a0f2c2a883f5022900864b088d30606020200fc963003a2402002c67f1415000e011886280031b1c60c821505ae001400f80010e92000c52a40058d8e05aa000c04905ae1b1c1d481c318320e8c0de8215003e062c0be87490e7e000400287e50626000e36e87f50005007e10a87531571000e36383a30752070c024818b0e7e000418281bd1446000c002819b0cce011c149400583161cfc002840b00f609c2001c6c70116295433482f3022207e2000c0490d8e000c0008021003e0c6c3a986dd0e921fd41388a2303f100ee25e89530986219c0118905049e196419d800b01de00ec0dc8c110e1225bc119403b897a254c26188670046241412786590676002c077896100ce130425880710076085427584f70f42220c3aa875314e21ca43708a7f04a2152417283e5094612841fb84c907960aec16240718016219c4b0895300462414075803f110601c4275800880e303ac17880ef0116008c482891d04661d343aa898914e21e9c18881c518d60912031c0ef1122047c5d2403f81de2fe427b870912f6075c24b820d0796249c2bf403b8046241448e80670cb20cec005808b05e203bc10a831703ae1d543ad87090e6a1e9c09c8311038a060c1228b1104ad005617782ff05b9002e469802511b20074461800b1466213a005c88913ce01c401288d90ca216ac21b83ef118a12f4467800b03a600ec01f83f9002a157432086470c9201d4031811d095e148c0d0807f0e661f145e9835f11ae0d94570407f8b3a019c5318065041a01f64e280ea80eb16ac52c802511b208fc21b859d00ce279c25880710ca2231440c875f0ec21b84391872714e2298c0d489d116e2083416782ad0bea17dc4e2862718de03ac22e887705b20ff426980fa807f08fc328866d05f20df466f836b0eb61d7c106872b0dc227140d4807d01d500ee444802511b2002c11f84370b3a279c03384b100e219442d583cb007619b41be8cdf06d61d7c3ae820d0dc21c8c40181a907fa0b3c22e86270afa17d408588d680770f2c00589e7097a233c21b888900ce12c4038802511b2007446185ab07de0fe400a85690aea0b24661843b11ae0b2c27a8176802b10dc444800b0b3a279c25e88cf004a236400e88c300e216ac1f788c511c6052407584470b9e2d9446b86630d8213d434587ef0ff6262439e806500c5002e4f384bd119e10dc4448067004a236400e88c3096201c42d583ef118a206412a82e511c60f9425080eb19b6235c36084f500ea198c1fc800b01f22624031812100fe1fec3fa87f90dce1cb43d187bd146a0714437803b07960fdc247824b002a118c1a582a50706082201dc02511b20074461825513ba01c42d5843707de023c1a685e310ee059c341864d061600fc01d8185075a07940ee82cb0515005627a81c51312198c360806717260fdc247812d08c6117c31c854b054a0e0c351873104d2005203fc02511b2279c25e8cdb11ae198c46780af00e101d6360866d186602ac3f74071921e279a031c8891032231401288d9086e031c03a870b0f761c3439186e10e12265c383899100ce12dc24383ef11a616ac038846300c6167417283e507ee0f2c16282c10b9e235c33186c109ea1a2a031c3ef00c60f94172841b047e18ec0d486a30d4202b2038c8d31032231401288d9086e031c03a870912f61c1c3e283f9096e038c03883cf038a31a4275889711ad01c640c88c5004a23641fc80c7086e01d438387c511a6038c384897b0e1612dc03880d508fe2af446b867900fd01c6328833506620a9403882fd05f608ec1248547157e1b4438a815a81c7194407680df01aa0cd4198841b0c6e08dc174811b0a4e303a06ac651070a08b41748c2880eb019c25b865100ea04e45b880ed01be0ba419881b1066d031e0a1837480a3031c24087fd00a2038c0b880d50fd20f6a012c02506e900be0bd86191951009601289dd11a50096012802f1185) (ReplayFast.packedGroup 6 0x1de402b83a30cfa14dc4c14053808e000a028c26f000a00b405c829501ea2fd415984a304d62e0c001807500ad00e610a82d706261d4c36e86e10ee60006000825e805f02e4017403586822774001402f800a336c001402b8d8e0d9c407401b90ce008c4a9401790ce01e442f400f95220cb40078005002e0d0200cc859004624a200bc01703fa05b414a81d30359005e0b6829503a606b40b6829503a6003c0128005027e0d140b689e7002e067c658401782da0a5400b800f000a00b400c81b9014e02ec16683910c4a0fe45ff87c9015900660d98034802f005c002802d01b20a540b6884a802f0cb4002802d01b2074c425816d018a06cc32186b7095a195c30b81410069003e0938005005a02e402180231556001409389e700050016002800f178e2a8c496400f802e2a44007867d0cf60014118892d033e003c32085ab0bc615dc08084410255005e012800f0cfe0fe43398641000a2a444988a8b10b2005c05c804c802f13d425a80ef04660a0c3aa85cf0f4e31a41e58bcd1259003e00782eb030d003e007800500c9003e548800f13ba00e2007c00f04de074c3028c3b000a0cfc19d8859004a08fc028817f007201342d582330e9a262408c811d0c620594118400f8d7209341c7817b002e001444986b9071e05ec007801b0071005e2d881ce801f014c00b80250d720e3c0bd836507f22c5c3ad896f001e16ac3118a6d008d005e35c838f02f62f1c01c4005800a009419d865905c22f1c5458039113a00ac017400f8d720e3c0bd8038800b017c01c85ab000a178c314846f087615dc3208186800b017c01c85ab061e024c30280050c8219f465b809d001e005c18080470aed0016049860500be00e42d5830f000a02a400780170032192418085770af601bc02340058c160fbc04a805f007216ac0ab80050c5202f411580b50036074c19f8cdb00a2034c31882af09ca04a40668184800b02041f7809500be00e400d859d03a60cfc2f080470a6e001435d83f906ca01440698631009a13ac08e82f5010e219a049c09500be00e400d80810b560cfc18780530c46175c02382150126027429b8bfe813b190433e8cb7001e005c03783010af5024e35e86b706ca19f40838bee8037279c061826f014a024c25186b7003632dc123408180be00e42d5808104de0a6404985d717ea2bd2040c095067e212c02f80390b560fbc0e9809d06ca09340408b83015618a423780a0815702045c183651096178c050caf500a218c4082804c810316ac35a86230bae020204ec05f007216ac591808116461aec631867d15ea178c314843b0aed020629d853701562bd202fc095067e0eac175817b036e0b8c591815700be0fe404e808119b6028442588a115ea14ec2f189e7096216ac59186bd18c6186c2bc81330aee083402683cb08822954077812b0eaa1e9c63440a1859e08542ce80f70ea61b845324081913a2c04040409d84de32a204ac9dd05c222742ce89dd007222740db82cf03960b82032ca91112500e60328039191a009201cc89d00ca2a2c01c89610ce60b0c4668b0101022a444964081819e0bc44318b0704a100e6545889d007202e402688630116019459180df1962024c11f80810b6211ac2e08c6f0c5217d430585cf015a110c04e8b01080a13d460e8bc307ca1f1c31c858c810322740328b231516218c01c80b9009a037c6588093047e0bc41aa808b125a074c03384b717c6047425684ab036611ec5e14039897a019459180df1962024c163803915160d5402684b1113a218c03282f101a202b404a85b10caa24b41da806703722b340404095815a2274049823f05e22a2c431808b02d618a404b846b125a061c29d80670c8602545f1409384de0154637403980ca2c8c54588630126028432a80df196200e463780d104dd037e29b8c3481a322741788b0113661d4c3708251098224b2050ca8b06aa0134258889d00ca218c48a82e1029a2f0c31c84c1017e24b2032c89d07160fe41268a8b005609bc02a8aaf053231bc3138bf5009a173c1158cb1011a19ec13180af12c20b5427a88f5004a033c5808ae280570e2c1fc82f906ca29ac3ad896f00560cec032402b87160fe417c836514d61d6c4b7802b00cb009406789a080570e2c1fc82f906ca218c535876114e21d7c370823f0ca609340508839122a1a7c06888f515421964258892d0b36019c1b581a900ca04e459b813b00560b4419780b9009a037c36881c102f9033e05c83548157178c63786290c1611bc04b4051897a014202bc01900ad01c61e0879f13d901ae055806b06760604035833b0cb601c40a28114815701ac19d8aa1019e07dc02184b500d60cec072807101b603f44968c3d03920b8444e80ab07f228d4552870d041a1b8412840fd978e01aa068c06b06760344075c9dd12c50346035833b05c2033c0fb806b067601c4021811b154205541fc81b9096a036c4ee80ab925a227403382f9036e04f41d7870706ca242a035c02d003a01ac2f688cc80d707dc021802300e201ac08680cf0082218a038c07106760ca40558325060e05a45cc878880e301c419e80d102d203f40bb878881a301c419e8b9880e307dc001807101a1000e001894e81a3066c0a4404190ce01044244057802e003c02b87be819f04d407580cf008612f451c80d0826b033c09a8042819f))) (q (ReplayFast.packedGroup 6 0x219c27a86c1000e08543a8401780060372009c3f9002e000c00780050676002c008804d002a0bc404580ef096a08cc3a6875513121d9453887a714d229cc1bd8311157e06540c582090e260984009837d0c020d2408f81588027003c25a80ef04661d543d38abf01161d344c4837b0dba1fd43b2800101d225a427a8bc300260ffc0b182010b722dda00bc00100060014007833b00160044026801505e22214336837d109212d4077880d011603fc19c874d0eaa047c09089890eca29c43d38a7306920c4455f81590e26062a00ac0050676002c178800f0002000c002833b0016013400a8017039212d4617801100320034562806715250066026800100060014007833b0016005400b824f096a00444b086c91262006c01f401790d2219c17886630d822bba00ac00301ba001419d800b000630bc0268cdb002a336c00781c9009a12d40018005067605bc08b800b185e13dc0088343008a225c66180c71602148422281d7028e053c3aa82df0e12012402c805b0dc61e9c269812f026e2cf40b9819505fe065c0ae81f30d9d005600781c9096a13dc00880050676002c04583f904da2bac0138acd0e9a1d5431c804900ce016c03086e302ea054c0398015002e06dc00c817111ca16c40848622802f2c0413382390df500561df80ca802322742d5801117a62282008c00f000a000445186c10006212c19d800b002206ec02640118fbe2272007ca9105b622740a1800f002a01ac0058011002e0134077808b0002258c41c892d05e2019c25b829503a608fc5f1811d023e12ac23d8643119a258433180b310fe04c40968365020e2c5c10c875b12f61c8405b8431021d005e001842880230004016801d0022258a00ac06d05b60014000801500160cec00f401585b60c3c007800500060d041ac85b1002a10a40264015960208d43a9889d0dc209444964011800600043ef81b4801f000c16d8862800b00140018180800b0014170400d8d8206ea002c00504521962002c015001a00443608029001e00b44ca89dd009a13d400281da8023003c01680170cb200a425b800d001e00b42cd85ab00aa227441c891500ce008c01580ef16022ac411a87550ea629c43d386e1027202dc12d809b032208f410481d906960042011c0290b56227403389150b3612dc0068015001e00b403581b700460094005809f10fe03bc1fc85010166284427f8ac5050611f43c2874d037205841058765076a16e41b28a4e80570cbc00540299542277a012c00f005a06dc0c44023801e00b403581b7013e09b4005400d8cb6050c4ee889d132a0de44ee800f005a008443f800310c601341708015154224b401288e50036008c00640258006218c010887f19860fe4011ccdf0eb228d2010c08f011a1a5c6218408800b000c431800f005a1b9c3b18a3519be001200dc215138d006602288cd02e219dc03d8230802f26540264015800203aa007c001000626540da4003952a000a006c00b00d61a1c1fc81a50042225c0488cc2800b06ac43f400380022a2c00f40018002000c08680248007000c54a8000800722741788019001a19fc548892d000600040078005005a00544b0801b002e21fa00dc005005a003c001800d00022a444968019002a258402282d713661b743b9889709d61d54371874d13220d0c41c808b039a03cc0b983a102ea008c0cc836500ee18e405182c30e2e16740d78206802b19fc24386c715de006c43f808502a21e240818083002a03c407c804a8033000c0078a91125a12cc31b863500322f04011c00d0006003c548892d096625841588ad4803318dc006867f152224b400184870002003c002802d01b603cc43f8ccd003200544b0801798b2005a00ac67f0d0e006c0a88015010603c402580fb03c601a40c280c102ce11bc16e4019801a000433f8a91125a003c002802d112e258400c815f009603e400dc6c700721d042ce83650319006633f80190a76017402540198cfe1aec02e8288802f032444b85091961003600084c307f200140168003001e195c14a889d01ae063c085875b132e01e46538960800700045488005002e132c4c980e113ce0a5401281d300322c8c0008017000600144bc8a9109960a540e980e1004a279c4c9800f0902049409189cb0a7600641f086b50d66025c20c800d057e0b2c186814b0c49000e00b800109960a5432b822913ce08fc070802505e22a440e9859b13260014016802314d61d7c370801b07261204092801910da0f8424e803d000603ec05780e301a9006e00b800109960a544c989e701c2009454881d3000a006a011c0170002132c14a89e701c2009454881d3132600141b2801b964600662658481024a04fc52e849d088232c200bc001152a253a001c2d70061000600280b90006001405c8001008600da000c005005a003c01780b9003613d4011884b00a22a4400c859d006a000401280530d8e00ac00b868f07f2198418180030b56022402081a716a6181456580b1005100ae002802d001e00bc05c801b09ea008c4258051152200642ce80350002009416b80530d8e1fec3bc873d037a212400185ab011200ac5a983f9047e2d5c565400185ae1b1c10a8039148e1fec3bc873d000100d600280b900d600d2029c5cf000a00b4011884b005e02e400d800f09ea1b1c029869305ae000c3fd85e30bae) (q (ReplayFast.packedGroup 4 0x5400388850006212400780050676002c0268cdb001a220a003c0070002000c00780050676002c008804d002603bc25a8017198600643d087550f4e065400e85ab003e002400d401f896a03bc6348b95001a0f2c31c82c50d9202fc499401d800a0cec005804d001e004c000801d001a258a00ec007002e330c4b04019841a085408881b70132039c1d940178b9e005c00480190bc2006e36489308033173c00b802112c1002602680050676002c00980ef000e003c0088009042a1e843a986e104a20a5401d8cdb0041002600380450012258200bc04d001e004c25a80050676002c077800700020044178808b09ea00640198009002e198c3608067156a01c45f280631072084410c875b0e121b34188817880332bfc0ce8ad4802f003c02684f5002612d4002833b001603bc003800100220bc404580330012198c3608ab500e21a2c5f2821104321fbc3fd87f50eb61c2441c81a30f460c441228383048100260db8007000a0cec00180010b56011c07386290c4604b40048099070e10f423a81128027003c000800310d2005c43386c1009a13d400380050676002c17880110ea20834431821502b6013c2d586c9008e01f40db86490ad202640768c5d0555001e0008003001e001419d800b0022013417883f9002621a44048855002e) (ReplayFast.packedGroup 0 0x8003000a060c01640058006001403f87df000b0054003887f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h43 h50 h58 h84 h91 h94 h107 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),Z1853,(R Z2830 u56 56)⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,Z1076,(R u121 (R u107 Z2093 107) 121),(R u121 Z3149 121)⟩,⟨⟨Z473,(R Z4073 u50 50),Z473,Z473⟩,(R u57 Z1254 57),Z2348,Z3413⟩,⟨Z689,Z1569,Z2594,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R u101 Z1899 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z334,(R Z3997 u84 84),Z334,Z334⟩,Z1125,(R u107 Z2198 107),Z3220⟩,⟨⟨(R u27 Z499 27),Z4101,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1328,Z2381,Z3463⟩,⟨(R u7 Z725 7),(R (R Z1627 u28 28) u30 30),(R u120 Z2674 120),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z932 27),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z386,Z4018,Z386,Z386⟩,(R u71 Z1165 71),(R u124 (R u107 Z2257 107) 124),Z3267⟩,⟨⟨Z578,Z4122,Z578,Z578⟩,(R (R Z1441 u84 84) u91 91),Z2437,Z3522⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,Z1023,Z2026,Z3105⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,(R u120 Z1212 120),(R u101 Z2307 101),Z3335⟩,⟨⟨Z629,(R Z4156 u50 50),Z629,Z629⟩,(R Z1497 u94 94),(R u57 Z2503 57),Z3578⟩,⟨Z794,Z1761,(R u120 Z2790 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),Z1870,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z303 7),(R Z3981 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1097 u30 30),Z2124,Z3161⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,(R u121 Z1279 121),Z2365,Z3433⟩,⟨(R Z702 u94 94),Z1582,Z2618,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3914,(R u1 Z42 1),(R u1 Z42 1)⟩,Z909,(R u37 Z1906 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4002,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1129,(R (R u107 Z2219 107) u123 123),Z3234⟩,⟨⟨(R Z540 u91 91),Z4105,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R Z1340 u94 94) u122 122),(R Z2404 u43 43),Z3479⟩,⟨(R u71 Z739 71),(R (R Z1632 u28 28) u30 30),(R u124 Z2681 124),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z968 u84 84) u91 91),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2264,Z3317⟩,⟨⟨Z589,Z4130,Z589,Z589⟩,(R Z1470 u30 30),Z2450,Z3531⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),Z3789⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,Z1030,(R Z2035 u56 56),(R u57 Z3112 57)⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,(R u120 Z1224 120),Z2325,Z3372⟩,⟨⟨Z644,Z4167,Z644,Z644⟩,Z1555,(R u121 Z2519 121),Z3593⟩,⟨Z802,(R Z1791 u43 43),(R u120 Z2794 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3899 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u71 Z320 71),(R Z3986 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R Z2140 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,(R (R Z1309 u28 28) u30 30),Z2370,Z3439⟩,⟨(R u7 Z710 7),Z1594,Z2636,Z3663⟩⟩,⟨⟨⟨Z61,Z3921,Z61,Z61⟩,(R Z913 u84 84),(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,(R u7 Z1139 7),Z2223,Z3251⟩,⟨⟨Z553,Z4112,Z553,Z553⟩,(R (R u27 Z1362 27) u28 28),Z2411,Z3488⟩,⟨(R u71 Z746 71),(R (R Z1655 u94 94) u128 128),(R u124 (R u120 Z2690 120) 124),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z422 65),Z4027,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1183,(R u124 Z2269 124),Z3322⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1487,Z2461,Z3566⟩,⟨Z776,Z1730,Z2762,Z3816⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3964,(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1049 u5 5),(R u120 Z2054 120),(R u57 Z3124 57)⟩,⟨⟨Z457,Z4064,Z457,Z457⟩,(R u57 (R u27 Z1239 27) 57),Z2335,Z3385⟩,⟨Z653,(R u27 Z1559 27),(R u121 Z2532 121),Z3615⟩,⟨Z810,Z1828,Z2798,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,(R u101 Z1892 101),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z328 71),(R Z3990 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1118,(R Z2164 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z490,Z4093,Z490,Z490⟩,(R (R Z1313 u30 30) u58 58),Z2375,Z3449⟩,⟨(R u7 Z719 7),Z1606,(R Z2645 u123 123),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3927 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z919 27),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),(R Z4011 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),Z2241,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4118,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R u27 Z1366 27) u28 28),Z2424,Z3512⟩,⟨Z758,Z1659,(R u37 Z2710 37),Z3759⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z436,Z4033,Z436,Z436⟩,Z1194,(R u37 Z2294 37),Z3327⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1493,(R Z2486 u128 128),Z3572⟩,⟨Z782,Z1754,(R u120 Z2781 120),Z3823⟩⟩,⟨⟨⟨Z264,Z3969,Z264,Z264⟩,Z1056,Z2059,(R u121 Z3138 121)⟩,⟨⟨Z462,Z4068,Z462,Z462⟩,(R u57 (R u27 Z1248 27) 57),Z2343,Z3395⟩,⟨Z680,(R u27 Z1564 27),(R Z2589 u122 122),Z3619⟩,⟨(R u1 Z821 1),Z1842,Z2819,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z843 65),Z1855,(R u120 Z2833 120)⟩,⟨⟨Z290,Z3978,Z290,Z290⟩,Z1077,(R u121 (R u107 Z2102 107) 121),(R u121 Z3150 121)⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,(R u121 Z1268 121),Z2358,Z3424⟩,⟨Z696,(R u27 Z1571 27),Z2604,Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,(R u101 Z1901 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z3998 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1126 u94 94),(R u107 Z2201 107),Z3231⟩,⟨⟨(R Z515 u43 43),Z4102,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1336 u94 94) u122 122),Z2382,Z3467⟩,⟨Z728,(R (R Z1628 u28 28) u30 30),(R u124 Z2675 124),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z935 27),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z389 1),Z4019,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R u124 (R u107 Z2259 107) 124),Z3268⟩,⟨⟨Z584,Z4123,Z584,Z584⟩,Z1447,Z2439,Z3524⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101),Z3769⟩⟩,⟨⟨⟨Z159,(R Z3954 u50 50),Z159,Z159⟩,Z1024,Z2029,(R u57 Z3106 57)⟩,⟨⟨Z450,Z4054,Z450,Z450⟩,(R u120 Z1217 120),(R u101 Z2310 101),Z3337⟩,⟨⟨Z631,(R Z4157 u50 50),Z631,Z631⟩,(R Z1498 u94 94),(R u57 Z2506 57),Z3579⟩,⟨Z795,Z1763,(R u120 Z2791 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,(R u37 Z1874 37),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z304 7),(R Z3983 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1098 u30 30),Z2130,(R Z3179 u58 58)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R u121 Z1280 121),Z2366,Z3434⟩,⟨(R Z703 u94 94),Z1583,Z2619,Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z4003,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1132 7),(R (R u107 Z2220 107) u123 123),Z3235⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R u27 Z1353 27),(R Z2407 u43 43),Z3481⟩,⟨(R u71 Z740 71),Z1637,(R u124 (R u120 Z2684 120) 124),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3940 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,Z1957,(R u121 Z2944 121)⟩,⟨⟨Z410,Z4023,Z410,Z410⟩,(R u71 Z1174 71),(R u124 Z2265 124),Z3318⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,(R Z1472 u30 30),Z2458,Z3534⟩,⟨Z772,Z1712,(R u101 Z2742 101),Z3792⟩⟩,⟨⟨⟨Z182,(R Z3960 u84 84),Z182,Z182⟩,Z1032,(R u120 Z2049 120),(R u57 Z3116 57)⟩,⟨⟨Z454,(R Z4059 u50 50),Z454,Z454⟩,(R u120 Z1228 120),Z2329,Z3373⟩,⟨(R Z647 u69 69),Z1556,(R u121 Z2523 121),Z3596⟩,⟨Z804,(R u107 Z1799 107),(R u120 Z2795 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3900 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,(R u101 Z1889 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z321 71),(R Z3987 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R Z2141 u58 58),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z485,Z4090,Z485,Z485⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3443⟩,⟨(R u7 Z713 7),Z1595,(R Z2641 u123 123),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z914 u84 84),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1145 7),Z2234,Z3253⟩,⟨⟨(R Z567 u28 28),Z4113,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R u27 Z1363 27) u28 28),(R u107 Z2414 107),Z3508⟩,⟨(R u71 Z748 71),(R (R Z1656 u94 94) u128 128),Z2700,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,(R u37 (R u7 Z1974 7) 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z424 65),(R Z4028 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2276,Z3323⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,Z1488,Z2470,Z3568⟩,⟨Z777,(R Z1735 u50 50),Z2773,Z3820⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,Z1050,Z2055,(R u121 Z3132 121)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,(R u57 Z1242 57),Z2340,Z3386⟩,⟨(R Z675 u30 30),(R u27 Z1560 27),Z2537,Z3616⟩,⟨Z811,Z1830,Z2799,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z881,(R u101 Z1895 101),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z331 71),(R Z3992 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,(R Z2166 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z492,Z4094,Z492,Z492⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2376,Z3452⟩,⟨(R u7 Z720 7),Z1614,Z2647,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3928 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z922 27),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4012,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R u107 Z2250 107),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z571 u28 28),Z4119,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 Z1433 124),(R u107 Z2427 107),Z3514⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3760⟩⟩,⟨⟨⟨Z155,Z3949,Z155,Z155⟩,(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z440,Z4050,Z440,Z440⟩,Z1196,(R u37 Z2296 37),Z3328⟩,⟨⟨(R Z624 u5 5),Z4151,(R Z624 u5 5),(R Z624 u5 5)⟩,(R Z1494 u94 94),(R Z2487 u128 128),Z3574⟩,⟨Z785,Z1755,(R u120 Z2783 120),Z3824⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3971,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,Z2064,(R u121 Z3142 121)⟩,⟨⟨Z467,Z4069,Z467,Z467⟩,(R u57 (R u27 Z1250 27) 57),Z2345,Z3397⟩,⟨Z682,(R u27 Z1565 27),(R Z2591 u122 122),Z3620⟩,⟨(R u1 Z823 1),Z1843,Z2821,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z847 65),Z1865,(R u120 Z2834 120)⟩,⟨⟨Z293,Z3979,Z293,Z293⟩,Z1080,(R u121 (R u107 Z2106 107) 121),Z3155⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R u121 Z1270 121),Z2359,Z3427⟩,⟨(R Z699 u94 94),(R u27 Z1572 27),Z2607,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3912,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u7 Z336 7),Z3999,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1127 u94 94),(R u107 Z2205 107),Z3232⟩,⟨⟨(R u107 Z523 107),Z4103,(R u107 Z523 107),(R u107 Z523 107)⟩,(R (R Z1337 u94 94) u122 122),Z2385,Z3469⟩,⟨(R u71 Z733 71),(R (R Z1629 u28 28) u30 30),(R u124 (R u120 Z2678 120) 124),Z3712⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,Z956,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),Z4020,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),(R u124 Z2261 124),Z3274⟩,⟨⟨Z585,Z4128,Z585,Z585⟩,(R Z1468 u30 30),Z2442,Z3527⟩,⟨Z769,(R u101 (R u65 Z1698 65) 101),(R u101 Z2734 101),Z3784⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,Z1025,(R Z2032 u56 56),(R u57 Z3110 57)⟩,⟨⟨Z451,Z4055,Z451,Z451⟩,Z1222,(R u101 Z2311 101),Z3338⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1553,(R Z2511 u50 50),Z3589⟩,⟨Z798,Z1765,(R u120 Z2792 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u37 Z1875 37),Z2847⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3984 u84 84),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1100 u30 30),Z2135,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z482,Z4085,Z482,Z482⟩,(R Z1282 u91 91),Z2367,Z3436⟩,⟨(R Z704 u94 94),Z1588,Z2620,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z911 u84 84),(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z342 7),Z4004,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),(R (R u107 Z2221 107) u123 123),Z3236⟩,⟨⟨Z547,(R Z4108 u50 50),Z547,Z547⟩,(R u27 Z1358 27),(R Z2408 u43 43),Z3485⟩,⟨(R u71 Z742 71),Z1649,(R u120 Z2685 120),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R u37 (R u7 Z1962 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z415 65),Z4024,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R u124 Z2266 124),Z3319⟩,⟨⟨Z595,Z4133,Z595,Z595⟩,Z1473,Z2459,Z3563⟩,⟨Z774,Z1723,Z2748,Z3794⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3961,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1046 u5 5),(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R Z1229 u84 84),Z2330,Z3382⟩,⟨(R Z651 u69 69),Z1557,(R u121 Z2525 121),Z3613⟩,⟨Z807,Z1814,Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R u101 Z1890 101),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z322 71),(R Z3988 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1108,(R Z2142 u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z488,(R Z4091 u50 50),Z488,Z488⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2373,Z3445⟩,⟨(R u7 Z714 7),(R Z1600 u91 91),(R Z2642 u123 123),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z916 u84 84),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z364 71),Z4008,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1146 7),Z2236,Z3257⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,(R (R u27 Z1364 27) u28 28),Z2418,Z3509⟩,⟨(R u71 Z749 71),(R Z1657 u128 128),(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z989,(R u101 (R u71 Z1988 71) 101),(R u124 Z3098 124)⟩,⟨⟨(R u65 Z427 65),Z4029,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1187,(R u37 Z2278 37),Z3324⟩,⟨⟨Z605,Z4139,Z605,Z605⟩,Z1489,(R Z2484 u128 128),Z3569⟩,⟨Z778,Z1750,(R (R Z2776 u50 50) u56 56),Z3821⟩⟩,⟨⟨⟨Z259,Z3966,Z259,Z259⟩,Z1051,(R u120 Z2056 120),(R u121 Z3136 121)⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,(R u57 Z1244 57),Z2341,Z3388⟩,⟨(R Z678 u30 30),Z1562,Z2573,Z3617⟩,⟨(R u1 Z814 1),Z1831,Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R Z887 u50 50),(R u101 Z1896 101),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z3993 u50 50) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1123 u94 94),(R Z2167 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z493,Z4099,Z493,Z493⟩,Z1316,Z2377,Z3456⟩,⟨(R u7 Z722 7),Z1616,Z2657,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R u124 (R u107 Z2252 107) 124),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z572 u28 28),(R Z4120 u50 50),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u124 Z1436 124),Z2432,Z3515⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3762⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,(R Z995 u28 28),Z2011,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,Z1199,Z2299,Z3333⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1495 u94 94),Z2488,Z3575⟩,⟨Z787,Z1758,Z2786,Z3825⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3973,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨⟨Z469,Z4070,Z469,Z469⟩,(R u57 (R u27 Z1251 27) 57),Z2346,Z3401⟩,⟨Z683,(R u27 Z1566 27),(R Z2592 u122 122),Z3632⟩,⟨(R u1 Z830 1),Z1844,Z2824,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),Z1869,(R u120 Z2837 120)⟩,⟨⟨(R Z296 u69 69),(R Z3980 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1083,Z2117,Z3158⟩,⟨⟨Z479,Z4078,Z479,Z479⟩,(R u121 Z1271 121),Z2362,Z3432⟩,⟨(R Z701 u94 94),Z1581,Z2616,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3913,(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,Z1905,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4001,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1128 u94 94),(R (R u107 Z2217 107) u123 123),Z3233⟩,⟨⟨(R u107 Z526 107),Z4104,(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R Z1339 u94 94) u122 122),Z2392,Z3477⟩,⟨(R u71 Z736 71),(R Z1631 u28 28),(R u120 Z2679 120),Z3713⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R (R Z964 u84 84) u91 91),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z395 1),Z4021,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1171 71),(R u124 Z2263 124),Z3280⟩,⟨⟨Z588,Z4129,Z588,Z588⟩,(R Z1469 u30 30),Z2444,Z3528⟩,⟨Z770,(R u101 (R u65 Z1703 65) 101),(R u101 Z2736 101),Z3786⟩⟩,⟨⟨⟨Z161,Z3958,Z161,Z161⟩,Z1028,(R Z2034 u56 56),(R u57 Z3111 57)⟩,⟨⟨Z452,Z4056,Z452,Z452⟩,(R u120 Z1223 120),(R u101 Z2317 101),Z3339⟩,⟨⟨Z635,Z4161,Z635,Z635⟩,(R u27 Z1554 27),(R u121 Z2516 121),Z3591⟩,⟨Z800,(R Z1787 u43 43),(R u120 Z2793 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,(R u37 Z1883 37),Z2850⟩,⟨⟨(R u71 Z319 71),(R Z3985 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1102 u30 30),(R Z2138 u58 58),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z483,Z4086,Z483,Z483⟩,Z1288,Z2369,Z3437⟩,⟨(R u7 Z707 7),Z1589,Z2623,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z912 u84 84),(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z344 7),Z4005,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),(R (R u107 Z2222 107) u123 123),Z3237⟩,⟨⟨Z548,Z4109,Z548,Z548⟩,(R u27 Z1360 27),(R u107 Z2409 107),Z3486⟩,⟨(R u71 Z745 71),(R (R Z1654 u94 94) u128 128),(R u124 Z2687 124),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z977,(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z418 65),Z4025,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,(R u124 Z2268 124),Z3321⟩,⟨⟨Z596,(R Z4134 u50 50),Z596,Z596⟩,Z1484,Z2460,Z3564⟩,⟨Z775,Z1727,Z2753,Z3801⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3962,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1047 u5 5),(R u120 Z2053 120),(R u57 Z3123 57)⟩,⟨⟨Z456,Z4063,Z456,Z456⟩,Z1235,Z2332,Z3384⟩,⟨Z652,(R u27 Z1558 27),(R u121 Z2529 121),Z3614⟩,⟨Z809,Z1818,Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,(R u101 Z1891 101),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z327 71),(R Z3989 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,(R Z2143 u58 58),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z489,(R Z4092 u50 50),Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),Z2374,Z3446⟩,⟨(R u7 Z716 7),(R Z1604 u91 91),(R Z2644 u123 123),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z4010,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),Z2238,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z569 u28 28),Z4115,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R u27 Z1365 27) u28 28),(R u107 Z2420 107),Z3510⟩,⟨(R u71 Z751 71),(R (R Z1658 u94 94) u128 128),(R u37 Z2706 37),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z991 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4032,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1193,(R u37 Z2291 37),Z3325⟩,⟨⟨Z609,(R Z4147 u50 50),Z609,Z609⟩,Z1490,(R Z2485 u128 128),Z3570⟩,⟨Z780,Z1752,(R u120 Z2780 120),Z3822⟩⟩,⟨⟨⟨Z261,Z3968,Z261,Z261⟩,Z1054,(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨Z461,Z4067,Z461,Z461⟩,(R u57 Z1245 57),Z2342,Z3390⟩,⟨Z679,Z1563,(R Z2588 u122 122),Z3618⟩,⟨(R u1 Z817 1),Z1840,Z2817,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,(R u101 Z1898 101),(R u120 Z2898 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3994 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1124 u94 94),(R u107 Z2197 107),Z3211⟩,⟨⟨(R u27 Z496 27),Z4100,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1317,Z2378,Z3458⟩,⟨(R u7 Z723 7),Z1626,(R (R (R Z2668 u50 50) u56 56) u60 60),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z926 27),(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R u124 (R u107 Z2255 107) 124),(R Z3263 u123 123)⟩,⟨⟨Z575,(R Z4121 u50 50),Z575,Z575⟩,(R u124 Z1439 124),Z2435,Z3519⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),Z2722,Z3763⟩⟩,⟨⟨⟨Z157,Z3951,Z157,Z157⟩,(R Z996 u28 28),Z2022,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z444,Z4052,Z444,Z444⟩,Z1210,(R u101 Z2304 101),Z3334⟩,⟨⟨Z628,(R Z4153 u50 50),Z628,Z628⟩,(R Z1496 u94 94),(R u57 Z2499 57),Z3577⟩,⟨Z791,Z1760,Z2788,Z3830⟩⟩,⟨⟨⟨Z285,(R Z3974 u50 50),Z285,Z285⟩,(R Z1075 u69 69),(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,(R u57 Z1253 57),Z2347,Z3412⟩,⟨Z685,Z1568,(R Z2593 u122 122),Z3644⟩,⟨Z833,Z1848,(R Z2829 u56 56),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
