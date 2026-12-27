import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2485736 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 14698586323) (lf 139104127393965)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 6107586587) (lf 8389615723)) (node (node (lf 1677910035) (lf 138550008840236) (lf 1677910035) (lf 1677910035)) (lf 8523309103) (lf 1585320401457348688) (lf 3416479)) (node (node (lf 253975) (lf 16107044943) (lf 253975) (lf 253975)) (lf 8560262142083443753096) (lf 62129454243913) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 1908913) (lf 117112149942421) (lf 132507192058031)) (node (node (lf 5436219409) (lf 16912539772) (lf 5436219409) (lf 5436219409)) (lf 16174817457) (lf 68725987057741) (lf 1711436586065690716)) (node (node (lf 13745439023113) (lf 139650460008506) (lf 13745439023113) (lf 13745439023113)) (lf 1728707) (lf 7181492323) (lf 3293455)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 6241755205) (lf 16712016101) (lf 3522881))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 9076798002144061571270) (lf 13577312605488242360368)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (lf 16644571288) (lf 123709890863261) (lf 17114833145)) (node (node (lf 102815008792731) (lf 13423370312) (lf 102815008792731) (lf 102815008792731)) (lf 125908377215173) (lf 55531981545509) (lf 3195163)) (node (node (lf 106113677893785) (lf 16913465468) (lf 106113677893785) (lf 106113677893785)) (lf 647239) (lf 15772442795) (lf 3260747))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (lf 401455) (lf 136904298930389) (lf 1859795)) (node (node (lf 5704458261) (lf 126454307012636) (lf 5704458261) (lf 5704458261)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 16712081633)) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (lf 7896134315035445444742) (lf 61029942616103) (lf 3195179)) (node (lf 12013887651) (lf 101553901283135817486237712) (lf 68726792233005) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 14698569875) (lf 1957999)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 11215908654132681342992) (lf 14832853147) (lf 8523833435)) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (lf 1581121) (lf 1585320401323032608) (lf 3547567)) (node (node (lf 10805829783) (lf 16913129596) (lf 10805829783) (lf 10805829783)) (lf 1679555) (lf 128108608659657) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 10994520702001000833058) (lf 990910679573217476) (lf 8855513644349823500462)) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (lf 102266595197074) (lf 68725718556701) (lf 208915598770268)) (node (node (lf 1261025489527685128) (lf 12885549120) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 55530505183301) (lf 15504023779) (lf 3473683)) (node (node (lf 53328528777233) (lf 16644833376) (lf 53328528777233) (lf 53328528777233)) (lf 7315496973) (lf 16175145161) (lf 3211591))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 11068532859376786292748) (lf 9076798002144061472918) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (lf 138001260044443) (lf 139103053652125) (lf 17114800369)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 117111747289221) (lf 59930162274341) (lf 3440925)) (node (lf 123708011454621) (lf 1695943) (lf 68727060930667) (lf 3178833))) (node (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 136903762026649) (lf 17114800375)) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100905906333) (lf 140202833862871) (lf 1144052860462170336)) (node (node (lf 121508719730837) (lf 117661166649416) (lf 121508719730837) (lf 121508719730837)) (lf 40136939708425) (lf 13208337187768711561254) (lf 3440941)) (node (lf 3020202019) (lf 132505178546321) (lf 132507057873069) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 1531274456545771588) (lf 62129856897071)) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (lf 12953460911) (lf 53332555817045) (lf 16980598971)) (node (node (lf 87421443301523) (lf 116560715481146) (lf 87421443301523) (lf 87421443301523)) (lf 12953460897) (lf 15101305049) (lf 3326217)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 1925315) (lf 16175145191) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 990910679573102740) (lf 62129856913489)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 20669825044) (lf 123709890978005) (lf 16980353213)) (node (node (lf 14563877013) (lf 123158187999296) (lf 14563877013) (lf 14563877013)) (lf 55531042086981) (lf 15504007331) (lf 3277079)) (node (node (lf 53330676293657) (lf 138553766936676) (lf 53330676293657) (lf 53330676293657)) (lf 15906513101) (lf 7449960547) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125901) (lf 136903762043093) (lf 203417839222866)) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (lf 1126003273486385306) (lf 1826911) (lf 17114734785)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412634141899923931268) (lf 13134568224772871192612) (lf 3244321)) (node (lf 2617548835) (lf 53331750395977) (lf 68727060930661) (lf 3277139))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 9150593986187843141784) (lf 17114783959)) (node (node (lf 86321931657349) (lf 11543371820) (lf 86321931657349) (lf 86321931657349)) (lf 4362559535) (lf 140202699579551) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 16644636744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12101532530700077023300) (lf 9076870068535266394310) (lf 3211569)) (node (lf 6778298373) (lf 5839167571) (lf 139104396091621) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368201) (lf 1531274456545656852) (lf 110621361574202983892762670)) (node (node (lf 3288473609) (lf 16107233392) (lf 3288473609) (lf 3288473609)) (lf 16174686381) (lf 68725718605853) (lf 16846250171)) (node (node (lf 963857191877664902) (lf 126456320278586) (lf 963857191877664902) (lf 963857191877664902)) (lf 680003) (lf 1859683) (lf 3162383)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (lf 5436448837) (lf 136905372803301) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 1540278906820018198) (lf 62129454063665)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 20804059158) (lf 139103053766813) (lf 1720444884832075870)) (node (node (lf 50029859659795) (lf 16644571200) (lf 50029859659795) (lf 50029859659795)) (lf 97926681115943859833552900) (lf 57731139264581) (lf 3473689)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 15906611405) (lf 16040960235) (lf 3490121))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486540) (lf 136903762043081) (lf 2023603)) (node (node (lf 1946361877) (lf 116558702215196) (lf 1946361877) (lf 1946361877)) (lf 106115557187741) (lf 53332690001951) (lf 16980582593)) (node (node (lf 10478164982626875817996) (lf 16107724912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 98530627489893313900199942) (lf 1044961022799544484) (lf 3162407)) (node (lf 12013838499) (lf 53331750363153) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 918820095555379332) (lf 12886007872) (lf 918820095555379332) (lf 918820095555379332)) (lf 1450033) (lf 6241869907) (lf 2040041)) (node (node (lf 702645114753925252) (lf 123156845821996) (lf 702645114753925252) (lf 702645114753925252)) (lf 1040449) (lf 1843297) (lf 3285391)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3424565)) (node (lf 125905692565667) (lf 5839151123) (lf 132507057627309) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 1026915284114751620) (lf 14295916691) (lf 9298240007368016167116)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 62126769446957) (lf 14967087323) (lf 8389615707)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 1040431) (lf 1585320401457348640) (lf 3449251)) (node (node (lf 6375596055) (lf 2031695) (lf 6375596055) (lf 6375596055)) (lf 876635) (lf 62129454227529) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (lf 1044931881714614408) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 9731940489) (lf 17046683655) (lf 9731940489) (lf 9731940489)) (lf 16174686353) (lf 53332555702301) (lf 208915598884972)) (node (node (lf 10330320810210796666888) (lf 12885450816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1859779) (lf 6913024035) (lf 3326223)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (lf 5167947789) (lf 15638241481) (lf 3547567))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 1417261) (lf 8191327264458147414166) (lf 13577312604388730732592)) (node (node (lf 14161191059) (lf 16644243480) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 139103053717709) (lf 17114833137)) (node (node (lf 120407194837147) (lf 1597519) (lf 120407194837147) (lf 120407194837147)) (lf 117111478853765) (lf 59930430971973) (lf 3244315)) (node (node (lf 123705863938201) (lf 17047683198) (lf 123705863938201) (lf 123705863938201)) (lf 778319) (lf 9224444023324234498218) (lf 3293515))) (node (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (lf 7449485359) (lf 123709622493337) (lf 1859763)) (node (node (lf 1946329093) (lf 131951865233436) (lf 1946329093) (lf 1946329093)) (lf 106115557073053) (lf 105785658223678075989245982) (lf 16712081601)) (node (node (lf 103914386186381) (lf 17046683715) (lf 103914386186381) (lf 103914386186381)) (lf 8486430125394151096454) (lf 56631493189671) (lf 3244331)) (node (lf 15235113123) (lf 123709085556937) (lf 110016382146554406048989228) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 1744981) (lf 62129856929895)) (node (node (lf 1433759) (lf 14362001415) (lf 1433759) (lf 1433759)) (lf 11216124826914795126800) (lf 14967070875) (lf 17114833147)) (node (node (lf 5838659603) (lf 109963645616186) (lf 5838659603) (lf 5838659603)) (lf 4362477601) (lf 15101321437) (lf 3178761)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 1794253) (lf 15638257893) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 990910679573217428) (lf 9372026984762365821102)) (node (node (lf 11879587985) (lf 102264782405656) (lf 11879587985) (lf 11879587985)) (lf 20669825044) (lf 68725718491165) (lf 16980599021)) (node (node (lf 1261025489527668744) (lf 13893107776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 55531042054213) (lf 15772459235) (lf 3490067)) (node (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (lf 100344827939109294114897932) (lf 16712016073) (lf 3227975))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 11068532857727317475340) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846779546229620890) (lf 9298167940976811344076) (lf 17114800353)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 125907840311429) (lf 13134568226422340206660) (lf 3490077)) (node (lf 123705863905425) (lf 1827023) (lf 62129722712109) (lf 3244369))) (node (node (node (lf 9887797112474236461060) (lf 10469212167) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 385063) (lf 136904298930377) (lf 16712130791)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (lf 864795044787617948) (lf 140202833862815) (lf 1144052859925168320)) (node (node (lf 121508719730829) (lf 123158724870216) (lf 121508719730829) (lf 121508719730829)) (lf 57729796874309) (lf 13208364209916567142438) (lf 3457325)) (node (lf 6778298403) (lf 8265082710607389065360) (lf 139104127639781) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 2214731789) (lf 15301640199) (lf 2214731789) (lf 2214731789)) (lf 16174686383) (lf 68725987057755) (lf 17114816747)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 1597507) (lf 15101305041) (lf 3178765)) (node (node (lf 999887088878043286) (lf 131955623329876) (lf 999887088878043286) (lf 999887088878043286)) (lf 1925339) (lf 136904835915977) (lf 3326271))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 1761367) (lf 62129856913457)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 20669825044) (lf 123709890977949) (lf 1139548160517701820)) (node (node (lf 14563877001) (lf 125357211287616) (lf 14563877001) (lf 14563877001)) (lf 55531042021381) (lf 15772442787) (lf 3375385)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 14832738501) (lf 8255299691) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 6936768500368374268044) (lf 119311441764505) (lf 2056439)) (node (node (lf 1946329107) (lf 109961632350236) (lf 1946329107) (lf 1946329107)) (lf 9224218816401005428890) (lf 53332690034775) (lf 17114603713)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 8412670172895966150788) (lf 13134568226422339960868) (lf 3178789)) (node (lf 2885984291) (lf 62127843418185) (lf 62129722662989) (lf 3342675))) (node (node (node (lf 112711552868493) (lf 12482723847) (lf 112711552868493) (lf 112711552868493)) (lf 16040452267) (lf 9150593986187708924056) (lf 16577781975)) (node (node (lf 117108525703317) (lf 13892943916) (lf 117108525703317) (lf 117108525703317)) (lf 4362559519) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12101532526851584983048) (lf 9076870068535266394278) (lf 3244337)) (node (lf 10773348923200854310916) (lf 6107603027) (lf 132507057823949) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 1908903) (lf 119311307530437) (lf 132507192090855)) (node (node (lf 5435957257) (lf 2031623) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 53332555767885) (lf 16846119099)) (node (node (lf 963857191810515078) (lf 131953878499386) (lf 963857191810515078) (lf 963857191810515078)) (lf 811075) (lf 6913040483) (lf 3211535)) (node (node (lf 35736342749209) (lf 123159664394326) (lf 35736342749209) (lf 35736342749209)) (lf 6241787981) (lf 132506789388489) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 1540282755446259734) (lf 13577312605488510992464)) (node (node (lf 10109185061857406386195) (lf 123155503644696) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1581209) (lf 123709890928845) (lf 17114816751)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111747322053) (lf 57731139264549) (lf 3490073)) (node (node (lf 106113677910173) (lf 16644964464) (lf 106113677910173) (lf 106113677910173)) (lf 14832738445) (lf 16846266603) (lf 3539273))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 8707709974640019669132) (lf 119311441666201) (lf 2056419)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472891) (lf 69825498701855) (lf 16980517089)) (node (node (lf 10478164982626875768844) (lf 2031683) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 98531217785703672605851654) (lf 1062975421309026468) (lf 3211559)) (node (lf 15235063971) (lf 62127843385361) (lf 62129722466349) (lf 3473749))) (node (node (node (lf 918828891648401540) (lf 1597447) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622125) (lf 6241869851) (lf 2040025)) (node (node (lf 954846693886673028) (lf 125355869110316) (lf 954846693886673028) (lf 954846693886673028)) (lf 483375) (lf 53332690051153) (lf 3293443)) (node (node (lf 270367) (lf 14362001487) (lf 270367) (lf 270367)) (lf 8560226109437932765320) (lf 1908841) (lf 3473717)) (node (lf 11611185285) (lf 6107586579) (lf 139104127590605) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 14698602707) (lf 8855504637150434525356)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 62125695672337) (lf 14832853203) (lf 8389615675)) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (lf 1040415) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 778271) (lf 2031823) (lf 778271) (lf 778271)) (lf 12175328519692063703106) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 119311307415701) (lf 131407411994799)) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (lf 12550824099) (lf 68725987057693) (lf 208915598884956)) (node (node (lf 1261025489527685140) (lf 13087801408) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1613893) (lf 7181459491) (lf 3358995)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 7315628109) (lf 136905372803273) (lf 3178821))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 26941055082509) (lf 9076798002144061571222) (lf 132507057856721)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 1414197357163397146) (lf 121510330736797) (lf 17114833121)) (node (node (lf 102814874558611) (lf 1695939) (lf 102814874558611) (lf 102814874558611)) (lf 125907571875973) (lf 59930430971941) (lf 3277083)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 909391) (lf 1941613) (lf 3342667))) (node (node (node (lf 13490135177) (lf 3539327) (lf 13490135177) (lf 13490135177)) (lf 3154468903) (lf 136903762026697) (lf 1728691)) (node (node (lf 5704491029) (lf 16644276252) (lf 5704491029) (lf 5704491029)) (lf 139101174472877) (lf 123710025195735) (lf 16711950529)) (node (node (lf 121506572230797) (lf 17047249022) (lf 121506572230797) (lf 121506572230797)) (lf 8486466157489704943750) (lf 13208364209916567371846) (lf 3309867)) (node (lf 8338730055520019054755) (lf 132505178579145) (lf 132507057873125) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 51132995625029) (lf 69826572574827)) (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 9224371956933029675162) (lf 16980599019)) (node (node (lf 5838725143) (lf 12482895930) (lf 5838725143) (lf 5838725143)) (lf 175926222913568) (lf 15101321425) (lf 3211529)) (node (node (lf 10671579287) (lf 17047347326) (lf 10671579287) (lf 10671579287)) (lf 1925325) (lf 136905372803303) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318601250) (lf 972894631594852500) (lf 1974385)) (node (node (lf 14027071633) (lf 105563317338136) (lf 14027071633) (lf 14027071633)) (lf 2523172) (lf 105180088500219139439820828) (lf 16980484317)) (node (node (lf 10805780631) (lf 116561118134336) (lf 10805780631) (lf 10805780631)) (lf 46734143692805) (lf 15369789603) (lf 3178773)) (node (node (lf 35736342700049) (lf 139653010145376) (lf 35736342700049) (lf 35736342700049)) (lf 14027432133) (lf 9150666052579048063176) (lf 3293511))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 11068532859376786243596) (lf 123709622509781) (lf 1007699)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 1126003273486450858) (lf 8265136760400524181660) (lf 17114800321)) (node (node (lf 120409073901723) (lf 14362894422) (lf 120409073901723) (lf 120409073901723)) (lf 125908377182341) (lf 13134568226422340206628) (lf 3522845)) (node (lf 8265006124671624741008) (lf 1958095) (lf 68726792478821) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 10470088732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 909359) (lf 123709622395033) (lf 16712130775)) (node (node (lf 117108257235091) (lf 11543273516) (lf 117108257235091) (lf 117108257235091)) (lf 1135012671898615964) (lf 140202699612375) (lf 1135043461647171776)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 44535120437257) (lf 13208364209366475784230) (lf 3522861)) (node (lf 3020201989) (lf 8855446076609906966672) (lf 130307900350637) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 1368229) (lf 1531270608053633044) (lf 110620845065368920025317422)) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (lf 12953460909) (lf 53332555816989) (lf 17114816731)) (node (node (lf 118208171548823) (lf 123157785346106) (lf 118208171548823) (lf 118208171548823)) (lf 565315) (lf 15101206689) (lf 3195149)) (node (node (lf 1318945) (lf 16644735060) (lf 1318945) (lf 1318945)) (lf 1053962173398220994) (lf 16712016103) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 1540282755446358086) (lf 62129856716849)) (node (node (lf 1812111379) (lf 10201194520) (lf 1812111379) (lf 1812111379)) (lf 20669825044) (lf 139103053766869) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926090784102505085681668) (lf 8634112179769926238370) (lf 3408153)) (node (node (lf 87046200935750735069642768) (lf 16644882534) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15906480325) (lf 7449960491) (lf 3424585))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8707709976289488486564) (lf 123709622509769) (lf 2023651)) (node (node (lf 46731190509587) (lf 10469629980) (lf 46731190509587) (lf 46731190509587)) (lf 1126002723126591642) (lf 69825498701915) (lf 16980582641)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 1062977070778040516) (lf 3195173)) (node (lf 6644080675) (lf 62128917192781) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 95118293049477) (lf 12483354682) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 1794139) (lf 2040055)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (lf 532527) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 139651399532616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12101532530700077023240) (lf 8781695141208057757862) (lf 3375413)) (node (lf 11611185315) (lf 5704933395) (lf 132507057823917) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 1351817) (lf 121510330785989) (lf 140203907735787)) (node (node (lf 3288604689) (lf 2031751) (lf 3288604689) (lf 3288604689)) (lf 132504104607917) (lf 68725987057749) (lf 2072701)) (node (node (lf 1253401) (lf 16644522042) (lf 1253401) (lf 1253401)) (lf 1614019) (lf 7181475939) (lf 3244303)) (node (node (lf 53328528793625) (lf 131955757547606) (lf 53328528793625) (lf 53328528793625)) (lf 7315529805) (lf 16175145189) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 122610110882003) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 2040001) (lf 139103322218709) (lf 17114718431)) (node (node (lf 10404369013426501156891) (lf 139650862661696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 125907840344261) (lf 59930162520133) (lf 3522841)) (node (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 15906480269) (lf 15906726059) (lf 3195211))) (node (node (node (lf 10268778629) (lf 3539325) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488437388) (lf 136903762043033) (lf 2056403)) (node (node (lf 1677893637) (lf 123155772080156) (lf 1677893637) (lf 1677893637)) (lf 103916399599773) (lf 69825364451415) (lf 16980517057)) (node (node (lf 88521223397517) (lf 2031811) (lf 88521223397517) (lf 88521223397517)) (lf 98531217821735768159698950) (lf 1062977070777794724) (lf 3227943)) (node (lf 11476983971) (lf 62128917192721) (lf 68726792429645) (lf 3490133))) (node (node (node (lf 253969) (lf 1105987) (lf 253969) (lf 253969)) (lf 62125695688749) (lf 6376087635) (lf 2056315)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (lf 483359) (lf 53332690051105) (lf 3326211)) (node (node (lf 6375612447) (lf 15033172047) (lf 6375612447) (lf 6375612447)) (lf 8560262138234951729288) (lf 62129454243941) (lf 3506485)) (node (lf 15369347237) (lf 102157552558725185994768402) (lf 139104127590573) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 62126769446929) (lf 16846135515) (lf 8523833451)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 11732696719620588290078) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 10805829787) (lf 16912449615) (lf 10805829787) (lf 10805829787)) (lf 1695949) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 58826892337187) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (lf 12550824083) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 1261021641035644936) (lf 109964048269376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3391763)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 6241755149) (lf 16712081641) (lf 3227973))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 11068532859376786292772) (lf 9076770979996205891734) (lf 16175177937)) (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (lf 102816351084699) (lf 139103053717661) (lf 17114833089)) (node (node (lf 120407060603027) (lf 14227767363) (lf 120407060603027) (lf 120407060603027)) (lf 125908377247941) (lf 57731139018789) (lf 3326235)) (node (lf 123705863938193) (lf 1712335) (lf 62129722712165) (lf 3490125))) (node (node (node (lf 7379382255801213173892) (lf 10200743943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 385067) (lf 119311307448473) (lf 1126035161941164210)) (node (node (lf 5704425477) (lf 138548935098396) (lf 5704425477) (lf 5704425477)) (lf 139101174472861) (lf 140202833862875) (lf 16175079617)) (node (node (lf 121506572181645) (lf 13422420040) (lf 121506572181645) (lf 121506572181645)) (lf 1646665) (lf 13208364209916567371814) (lf 3326251)) (node (lf 1351717) (lf 123709085524113) (lf 139104396091627) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 15503515811) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 1187857) (lf 15033171975) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 1810525) (lf 16980599003)) (node (node (lf 84023517438318590189256710) (lf 13893058618) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1581217) (lf 15101321377) (lf 3227913)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 1794243) (lf 132506789404873) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 990909030104334484) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2523156) (lf 105181121517887267174711324) (lf 16980484285)) (node (node (lf 10268876937) (lf 117660629778496) (lf 10268876937) (lf 10268876937)) (lf 55530236715013) (lf 15772475619) (lf 3227925)) (node (node (lf 53328528744465) (lf 16644866148) (lf 53328528744465) (lf 53328528744465)) (lf 14832771277) (lf 1925227) (lf 3342663))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 103915460059301) (lf 119311441764553) (lf 811091)) (node (node (lf 1677893651) (lf 10469531676) (lf 1677893651) (lf 1677893651)) (lf 1126003273486450842) (lf 9298167940976811278492) (lf 17114734817)) (node (node (lf 120409073868947) (lf 15033172035) (lf 120409073868947) (lf 120409073868947)) (lf 7822338331541218279556) (lf 13134550210374361710628) (lf 3178785)) (node (lf 1335331) (lf 1712209) (lf 68726792478765) (lf 3227987))) (node (node (node (lf 95117487743109) (lf 11543085063) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 136903761928345) (lf 17114783975)) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (lf 532539) (lf 140202699612319) (lf 3162371)) (node (node (lf 8117288054694580748428) (lf 131954818023496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 57729796874249) (lf 131407143526599) (lf 3178801)) (node (lf 6778363941) (lf 1728595) (lf 139104127639725) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 1450151) (lf 12544200348022960848916) (lf 110621361578709332567638062)) (node (node (lf 2214731785) (lf 16107044871) (lf 2214731785) (lf 2214731785)) (lf 11879686289) (lf 68725718605909) (lf 17114816699)) (node (node (lf 711652314142883974) (lf 125356808634426) (lf 711652314142883974) (lf 711652314142883974)) (lf 581699) (lf 8302034753247350751392) (lf 3244301)) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (lf 1679437) (lf 15638257865) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 1540282755446358038) (lf 62129722499121)) (node (node (lf 5570207763) (lf 116558433779736) (lf 5570207763) (lf 5570207763)) (lf 319511) (lf 121510733455517) (lf 8523735135)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 97926681079912863791333380) (lf 1876069) (lf 3424537)) (node (node (lf 87046201075363972919820304) (lf 138553901154406) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13758931085) (lf 109412288176133265261609002) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707655931444491223180) (lf 136904298930391) (lf 2023635)) (node (node (lf 5704425491) (lf 13892812828) (lf 5704425491) (lf 5704425491)) (lf 106115557187757) (lf 69825498701911) (lf 16980582625)) (node (node (lf 10478164982626875818004) (lf 16107044931) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 56630687899719) (lf 1062977070778040484) (lf 3227941)) (node (lf 2886000675) (lf 62128917192777) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 12885426183) (lf 112711552966797) (lf 112711552966797)) (lf 1071953480082866342) (lf 6376104027) (lf 16712016089)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 532511) (lf 9371954918370892693662) (lf 3260675)) (node (node (lf 8117414157133615890572) (lf 14227767375) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 119310502125705) (lf 9076843046387410583718) (lf 3391797)) (node (lf 15369281699) (lf 6107619411) (lf 139104396091597) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 1908901) (lf 121510330785941) (lf 140203907735783)) (node (node (lf 5436088337) (lf 16912449543) (lf 5436088337) (lf 5436088337)) (lf 12953460881) (lf 53332555767837) (lf 68727732019293)) (node (node (lf 18143619768341) (lf 138550948364346) (lf 18143619768341) (lf 18143619768341)) (lf 1630403) (lf 6778806307) (lf 3260687)) (node (node (lf 53330676293663) (lf 16644751446) (lf 53330676293663) (lf 53330676293663)) (lf 5436448781) (lf 136904835899593) (lf 3506497))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 122609976631447) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 2039961) (lf 123709890928797) (lf 1148555360443678942)) (node (node (lf 10404369013426501148690) (lf 13422362691) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 112713432342661) (lf 59930162520101) (lf 3162395)) (node (node (lf 88521223381137) (lf 139654083887216) (lf 88521223381137) (lf 88521223381137)) (lf 663631) (lf 16040943787) (lf 3244363))) (node (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (lf 3288719399) (lf 123709622493385) (lf 2056371)) (node (node (lf 46730922074117) (lf 125354795368476) (lf 46730922074117) (lf 46730922074117)) (lf 139100906021037) (lf 69825364418591) (lf 16980385985)) (node (node (lf 103914654638235) (lf 16912449603) (lf 103914654638235) (lf 103914654638235)) (lf 127008023060679) (lf 1892455) (lf 3309863)) (node (lf 12013854883) (lf 101553310987325458780586000) (lf 68726792429613) (lf 3539285))) (node (node (node (lf 385041) (lf 1597575) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 6376087579) (lf 8523849851)) (node (node (lf 17044108140563) (lf 16644407340) (lf 17044108140563) (lf 17044108140563)) (lf 1040443) (lf 53332689952801) (lf 3350935)) (node (node (lf 253979) (lf 15301640271) (lf 253979) (lf 253979)) (lf 8560262142083443769480) (lf 57731273498697) (lf 3522869)) (node (lf 15369281669) (lf 14430150867) (lf 130307497500845) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p2485736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ec3544b6987e210e25b3c3d70c852d96294857096c7166c2aa4b61855e2d7e3bc8abb0d492d7607e84d1088928c6268877914621ae25adc5bf047d2d660ff855696af07d4118825296ab08c40f24b53828a05c25a8c3f709a610d25a7c84d0dde00123d3c8490f4d2d3615f88ac8e1f21243874b4b8cde14c43334a698b020d5c1b884350fc21ec23f2ca690fc929be06c812290a729bc4294b4981ca0fc45a3c2af168b28342094b43894a1a923e2c7c50709284e070812b0557284c1554b41825227ac1864b3f8b8a1aca59ec0e116771cec0954b398212048e091873b8e76200c3be82ae86ef0ffc1bb4b3781b20aba59ac3ff089e10aa599c3d906e90dde222837708952cc62e886a888df11bc2d58b2f80ca0df2596c581065a2cb42b48565040e182c4ef4b2d8a42148c4ef4b2b893a104a594c64d08252c9e082810113d12c0e1958b02964b13442254b23901e152a590c6a3163f28dc3214b1d83ce07bc4d989cf8b42156214dc3570ad10a3e14d828f01190a2614489cf01012c6e408854a96330f5c543c1a50a11204654388108e6f1cdc42587fd160d2c5e2e886a2962b212c39b473d8cf6270a384c7090e791c6e38d808096270d5c588c51b0ac92c3e15f89c2961b03341574b0b8b0a155a584c6d713592c1e1eb85088f7f1efc1c247d78fae2bea582c3f108212c0e28d854a89fb104c21b84fd02492bf619585830aa51c1e0728afc8e0b0abc3be87070fba1dec3828811065628f2580c109024928f651e854e95ff0af44e14afd893e2bee195841895f30afc4634af785060c3257ac68b13861b6449e869105de2482579c1fd0aad2bc607084148f831fb437cc3850df21f02577c07704b92bb6401873a95d70d142ac49eb93d61cda574c2df046a096a568c5290b162b42573c5290ce60d7c2c4857695cb010402182b895c71534570c64b0d452b7e0d889f50d452b6625a8ad895bb038415a47e190c21f823c8c71f105a1e42396c00501d21bbc426872c95b70d1c2144ad9880210ba56bc529068216242ac4ad583fe0d342ac4ad393f22afa568c1f70aad217e42f88610ee92b3e149808c959b1794565c52b0aa92b2607a842c958f14c41078576958b082410389e895870a1c560c3dd0c852afe33f86a2957b27e43514abb9096215a55cc5b90c5609cc1664ab7831e122c27a437386e6026c1b84ab581c20aba559c64b13c7278c2a74a8b90ae1f6642587d88e071de43be87030e0e215c3ee8a8a95630d042aa4aaf8c1e18ea556c65b0d652aae1af844a955314b42ab4aa78f7a0e123a5c7070e952a9611882d295470be41678aa18d221a5c4e24187830e0b3a54fc28d01191d264ec874888ff1984215447b88fe11ec2824a49893a142240bca49102d2a7652b88ad057a230a54dca0d08292a6650682b2952f14a42aa4a958bfa155a549c5290ab11dde15a87018e021dda548ca7706fa0dfc19e83ec94770d7c33984468e031c0451d4a8f8cfe177c3514a8d8d0a1a92545c417150719343524a6b950629aa544c6550aad194e32982ce950f20ec42c4a8586821562541c37f06fa0cec1f64a81803229fe18e831f06f929f615889e70a9d29ee401885a94f307dc2ac4a77878e0f241bf474d8e121d323b5c83b0ed529d6148808c94e720d4406c855101929c64068701106a190a537c7010ff61422536c401085529ae1bf837d075a0d4a534c7030ff9299e252815a94a719842968a53085929961f8841494c713a4530c67108891d0642787408ed31da43bc4a3d8c9e10523b4c84b0ed11f5e2848a3d0fad297e52f8295053224da52fc8eb054223f252ec1fd0b46088a52dc9d30f311d8642787609293252400c4a5988de119c4ca4a57857e0aec49c4a55911225e40464a5381da0062528c4030195203e425880e9213242443a8018949f1c0c3ec8418949b26444cc86cb1329292e237845b133d29264308832948f02041c2871b109e1ef2522c393099d106e330841b0ab127d64fa830c94871e7c400c803100129062818a3f90a628f642a87fa94771e641864a3987fe111a51bc9f31069206e425881a8f171c243c54a358b42155a519c86110bd28c64258862945f1a443334a2d8a52162c2b94a2b831a031408b4a2989ae140a513c70105571ddc1554a2589a21ae2511c3ff0889288626386b2943f218c3c2c84b0f0928764318a1b90961f9250cc4010ccd1dfe384877e942f0ffc2204a15824e1ddc509c8550e6928462e286a290831944352884110c22142507ca0f10ae1c0c3bc87d9055a151c2084a0f8d5215142a182ad082228364fb877c941703b4201842a941321043284a078102015c38c884d0e152816038825c8e471ebc37fc0810dfe1c8a501c4a50a0528060f782ac93ff077410949698b3217d42ab445d88ba25a24fec6a713f70abc4fcc9d910ad27de38387dc93eb1e644f9c85510a527c6204866693df202c4f6c861102d1e06430878093d7212c3cd49e9800a0204378884f0e351bd600286f38dea1bca4f3c77b13cb20ec40849e390221c143bd82ac8f431c243d049e190aa1f5a4efc005070a1bcc42487be93bb1e6c4edc2ad13b31c0c3bc49d7800a1bfc37e49d58d0a1a8a4e9c8550eed2746040828b139f1c64426876e87230e4400c49cd821210e24e5c2090c22159a4e4c3d5094614224e3c3410851) (q (ReplayFast.packedGroup 6 0x10401f81268e031c041574bcd8f560d6415885650f9e1dea5e5c80d0f652f260d881a311b92f1e3f08732978b29cc31e4bbd977a19025e1c0db093e104a5e0c5290b0e155a13ac5710aee09d43154bbf85ce05da50ec6b9143a10d25dec83d100214225ddc6fb0f560d6a27ec10907e21dd43be87e115da27dc27e4abb801a2aea5dcc5930ae52a460068a90976f135426d8a46976b0fd40808724900700344014bb387ea104a5d8c6d9175f1b0449e4bad88b2249a5d5c017002a003441c4ba98baa2bf25adc7b70e712cb61ea8a46964f16d400287650455200e00a801710052aee00b80151211208e00b801510452a9e3f983ea9523005c00a883a94d71b6436b8930940b0424497432d865a10624ffc2830c8527ae2ac8557076a0d3a4bcc9eb0255046e33786230ae103160c680c50235259616e807104a5258632e842a825f04bc111495d934a07ac4a7897d111e27a24acc27f0b92291a4aac205057203f44a8c2190269253616e8a0492931bfc3fb4945869a00e4301825c928708c43de801692830a9c55d8014924b0a9c5c084c5028a005434c82ce91df274c3c148d18d361232458c443088a19cc1b148998a56199a44ac2a7054a0e3a446c3b9076a10ba444c69b10e20b3a442c05b015d194e32c865291070a9c5284111854e100c088814b019522060a082ca90ff1aa4351849909561a043df487d8cba10b243dc665085d15d62ba86550af121c60a7838e90db25e41188235001a005441648618cca0a9418e842e8feb08bc11887f5011921560198078909f2d3c37a87530f7e17740f9484d925608d4006892b046208d400a883890972a44535401991320062423c891108d21164508844908721a4421483b913a20ea41cc879107120b64448948904b2234416482390da209240ec8951045201e452881c900721c440347e99102200a1cac88507291e5644187e8807b00f43ca431f809a0c7a189c87d0625212602589fe86cb0f241b2436187920d821b1c3c906c51fd644287f486bb0f041ae435b87820d6a1acc3c106b10d7618b835c86b70c5c1ad4359862e0d621cac87f0729005e00b8394801b00341ca4015802a0e5200cc9590031211e4a88018908b258400c48439162006241dc95d003120e64928018905b253400c482591a20062411c955003120764b28018900f23bc00c4803928200623fac94500311fa64a180188f2b21ec00c438f871e006218fc31f00310c4e189801886430c8400c43898712006218ec31d00310c8e19180188f271e543c947678f2a1d9a3a3c7950e8d1c463ca8710870b1fd41c240818fea0202002c7f500091eb63fa87ac8def20b437b43fd90920ff23aec8490eb91d5e42487568e5f212439747ab90921eaa3d1c84f154d1bc642786f08e2b213c38a4719909a1c623acc84d0eb11cfe426873e8edb1e8c3b647c790961f1a3dac84b0f691f0e42a87c28e3b215438e43ab90060eaa390c8030e411f4e40187e88f73200c3dc47d1907620e23e7c83b10391ede41d87b68e572184395472590c21c92328c8470ca11f1e42286508f87210c32845b7904a16da395c8230b6d149e403852687fb1f3c1fe47298fa60ff2393c7d107f90eae3e383aa870b1f0c1c240bb8e5202ea392c72501751c8639580ba8e3b1c9c05d40818e42020238cc71901011bee38e8080800b1bec00246f78dee001253fc327165929ae53f8a6a95d301045934615878a185255cc3cd1571294e1918a52940f00fc50346198bde2ba2105c04304150ff618c83fc8a4f0c6c2934617878a185a1f0c3bf07c10cde18a833689c70f1430c44e18786138a1f5c3c309c10ce618a8338866b0c5419a4057807e015a02ac03f00a90d76022835c86b701141ad4359808a0d621efc3bf07bd043e020810e869f0c741a74067808e019a1e3c3c707d50fb61e383ec8237012408d41178092045a08cc049023127fe13889fe8c530f3431442138096084a27ac3cb09e90d4618e83508c570f343154535864614d2279c3cb09e513de1e584f686cb0c7c1b24361863e0d821b1c31f06c509ce1398b5a956f0f2c55b4a2b809228aa5d3cb290d492e96339835f0ae12e8e1f88ba1821210da597c35f165d0b461688080889312a42244b9f87aa18ea5cec6090d7d2e6e08482b89527162c5494b998a52155a5cbc21104ed2e5608489128de31bc4002485f90be0aba120c24104a52e4e11982549723134435f478d90c21e3254fc297153d1bbe00281f30dde21343a94b77893a2ddc5954a0990c228225c7c13b0589202610282b88dfb001429386fd0f2a20225c6c23105991ef634c82cc8e8708cc0f246f38276001437987428c2b0e1430a87bd109e20a25c5c4d108812e263528b8793f20ad255dc699046a0b323bccabb0ef12e16493835f12692e0e2fa855c89bf137c26e8a468e9f020438c884d0e9d2d862fa879183fa1572224c0e516c1110e221865708911d5642787548e3f19cc1af84488cbf0c1c3c8808085a320b438f42cb85a2197c1654abb95762a325c0c48709120b3a5bfc9151242135c4894b7d8cfe2d821a9c31d06a52dee0728b4696f319fc3524b778c9a1a825bac11308892dce0fe8a9296e30fc42094b5f8cfe2d7a5b7c485090611021d7c3b3075e0de2512c609144929d614f8a7496db16745b5c5e514f714ac2ab47dd8fba) (ReplayFast.packedGroup 6 0x31c21cec1b1061a1e7c400879b162a1e644f9849d199e1f0428489f50d4a0e7433f86810d061be4638c7f309c12e565ca81288ea71d4c6384c8f8ba22afa3a9c75318ae324448f8b2b893a2d12541c9f313c212745418b2a942b04240708a1515691d4e488875318e324545bfc6cb191d2ce604380668ea7336c62b8873120e243415e890503622ce422884651676244c48580dd019e042409487330e6a1ce43c089d30f6e0ae415682f503a21bc45a78cb10eb61d4c0508281041607cc2bf8c9a9673315c27c82bd120a06c466d8873120e2434638891302122ce4670812901ba0fbc39987350f021f844e982b9086e0ab417a81d116fe32c41438cdc98e30af4482866919b60ffc67080fd088a1344671891b0d9231c2671cc91123e0af44828873120e2434143827f19c63394662895899c7217442d877f1002338a672c6a30d52172434184a1148d338e15e890518ae06c4483890d055a0abc0138ae9039e2422670cc57057a24140d88cdb02460334215848f19c21cd40944ce19922247c4398907121a274c4f98cb50d5219fc34189210d92246c66fc28712b3175c4ac4cdd8d92246a43ac5950b4e21d448d4cdb85ee336615e890499af064408b4cb5855e32d43524cd58f0227b415c856901fa0d542234cd3821233461ab8cd10872193c15c8c390ad133463f5878b05712aa62e285d11552245a667c49d0a0533361ff84510cda310451c8c8b032210ac24184f49997049c06880df0de1332607984309797152c5e5837099731a0c5a88cb90d49325e648891f0b4e168464b891a998f195c2164cc58926330e34186a49983128465fc5d70d5132f635286a3074a124c3df4b218c862c7c590883f0926128434087a119770c3417b82f50366291a65cc9f30fc5326664c8500996f13642698a468f9f1f3c3ed4cb5819a32ce247842a99631c6c3788caf819e0aba58fcb1f0d51328e2ec86a8968b03844fd80e10d4a2ad43268b4489bb0fdc26e860f06ae28722e4c5c9194532b613f8959148e328e34086a29213324448f8503190e242c232848f094a232c651843108560d0c20189089957184c3068a46995317144fa4a4194821a92653c3d7194b16045574ca381de03dc4844ca1834a280a64fc5950af129264f986a8947f17442c18b20923328fc3544875923215ec648891f10ea16ac2d0890b06c6245c2e8851b1492244450b83ff09a2321c3fd880d13e6152c3548325091e10a2524c5d107ae2c0c5248801102532762c08c9b86ae0dd264cc7e508692c462be860f16212c4e3078b12992f174448b4c95855e0334215481190221aa2649c49d0d5132463608c8f9242323615e82f91209322e22384410322322605e8116990f0f5c2834c85850e0c3263ec68718f9320e1f8843499030dc42b289ed0f612f8e2e38be298ff0ffc2144c7d8d12291a63dc64f0ac931e625a842a98ef1a2435c4c7586862b22596c3dd165931ce13c86408cd319a4638c2f9124131be1aa843a98db0364635c73b024914160d5850498d3274c1574a5b94b60c32633c1ab01ca1c0240bc8170ac931962b2881f10361f4c43184350c9a30b23ebc3d701b6069424f87d698c7038427e8ab491df23bc15c4c6183de0ad262fc34d006a157262ec437178e049262dc1a5024931661d9855c98af0afc4554c558b421552629c1f904020e42628c5290aed313e332842a989b0d3456c4c4b88ce10b20a8c2d5059a0b640a84c498f8e215a623c0e11656311650682ae988706c459e4a5b94b62ad2620c66d08a2285a4bcc0dd0eee0c3400f897883bb09c40ee4c3f83e20ac254dc01f00422a6a5c6c2a517192b3e1538145059d07760ee823e85470a8c5674a9b95360ac238ac15702b605fc03687150e3530f63be8c3b95da20040928b5d0a051c8e391835898731f3c3c34c37885230d6215803706a127a611d81e48207041c08189e898670d042ac8c318cc210b24fac9f50d5128de55f8a370c7930be58a87fc985b135c35c4c2b8d4628dc31d4c298d46309e4fc82ac984b10645ec8327148d308e2a5864f082130861f9849718321a9260fc7d30f11293e24e8a4f0d4130761ee81af149116c62d88a0898370bf417d86fa949f293c42b4c1990ae1f642084c0f92fa303a60bc3f50829305628e854a98271efc28f86f4904f1d8438d45e38bc60e144134c119146258c5234c0f911e253c5234c0d835a0c323e0c19d020a04a2256c7c10959302e2eb86a09813027c3214c07877e0f0c2804c0586320c542084c03877e0f1431d4c018a5216242ab497f979e2fac523489392fe254c4498a46955719cc5554bff8c1615925fec52d06452f965ed8be50ba61e8a5fdc5d30b8e15243e289d707ea034420a468f9312005c006801510891a36346868f175517de5d585f7126d2fe618283030e3506a60d4850897ef0e6c1cc841897eb20042834bf386420c8c3334bf1877e0f0c2834bef88260e8420a4bed87e628225f5c319062a10525f4c5fd0d65060e0cd8183024906de3a781b697cf0c6418d8a0897cb2f6c2a983310f452ab6556855a97c7174c3df4bbd834a127c1eb8bbc97c31f443bd4bdf89a22f7630786b897b7171c28e854c97b30fcc248841297af18342e3863c96c70cf45b14bd5867a16242aa4bd3809e04aa5e8c68d0bd61aca5d5c92b1755208e0068822979f))) (q (q (ReplayFast.packedGroup 6 0x5240ba461b846a17a430d85c2996f127c5a44cad8d3216f416a4cab8292234264fc6610aa932466188554984b2ac41a08467186125161a4894496b7014c5ad4bb581a22ed2444c00f111127a629989e8921f1a5c3498695121d0f261e483cd0ae92ede1438cac8c6b0efc31a4b2d965a3092512c6731449246e5f8891a928b00cc4a24a9b862a33da1e2c3c519550f0e1e18cb6820701040814a7781ce2a6a26fc3c309bd25661e18bb6909729dc42548538cc234122c2c58510a51a2618a895889bb1a2426e4c11931630424a1c2a512852c4e2be8b12920f17e44834c218d063082430c2a710c12e4e2f68b92960715fc5814bd58b4633aa585c52916152d8e3358c9e93d30a944f44abb8a522f52486c5f316c523ce66c8c908b1f163c486411b8a5e046a401c8f31005243e4878aba95232614548411181da044242ac3b710a90d96026836486c701341b14b9383f22e4a69ac30d05e206cc37d4d1b931a003468d4bff87e60fd44eb87af0f8a0d645ff4a15809e285253fc7750efa27b43dc8a7f1a492d6e1ec81af06ea2d6c0944d33846a0b4a698c6e1137d34be1a0842c9a5b06c414189f49a572ce4111473b8e76349a694c1ab160d349e0848c5a9a4b0f5c2c083709a470af449e4d2193f21aa2524c5d91491347e08480d9034631aa68ec58119a5346e4c68017002a201a31ac6370c6934664ca83ff133d063628d857f0a99054616a818d02a1222615380130012222268bc58106ae31ea68ac09f013a18fa63dc7e113da31ec21c4d138bfa0972687c0f71075245e07089168e47183c2be8d011a12202c40783dd13da20dc5888d0f0e4534462d185549a1f175413e863c9a1b0d04565c5a315952ab61a6855b155a14ac25a84c3001931462c58c5095e707ac5794d0b8efe2012684c5d51a0229cc5574361809a0d82683c2e10d653416214842b006e02f41914d038cca1102680c1ef0baa326a50ec5810c1e287267fc531041e15ca67ec3d90366142267dc2dd028a05d23f2c7e5087533e65ca8cbc99ef0ca419789de93df27bc2b24c238d4e215c3ec880f1845205e40b863a824312940d5812099db2b541a68ced0a5633d626284b700192046216842b064a123c408854a99e710b421583b306a133c61eb81a5094a0482677c1fd11d533b656a80f70cc210ba675c05f068a0dea674c5d9157d339e19283cf009e0dea512c35f174a28942204ce58ffa2722671c9bd0d8226fa670ccdd05062ec449d4cdd92021b044814cdb925a0a0c47a46e399b61b8c36c89bc99b724dc36a893a992f325c49e86c9126d336637086e5126d333e1af837c998724b436c8996951f215c5474cb58ba2326e28d857d0a99325e36686e3137d324649886e3134d2cb618c8315082d18d659686350e55323606e805102550d4e0168352974f1df44ec89f710ae2e9a5a1c0e501b222da520c4a51481235e33f8b429047235c4114c658c9a1ae250ec35709ae3194325864f143931c64c285eb0bf62a422bcc6730b2e0d7c2bc4c57802a003407c4c1396521a825cac6810b9a1a8a5bfc415169f193c2a54af38a922fec1f9841495df125426a85028e4f1efc393868714112aa61eb85009507147460944998932330a53ec49509aa14024accb4f0f4a0cd248ec42b085203341928a7c9237098428485030142061437d456784c6097c2b349178656105248ac1eb03e21bc406982ae922707ac37a491183de0a2a439c1c510e5243630d852f1749242630d852f0ae5241e14c8aee90e706ec04648538a5217d457947c18132026c321475380420ce22b1c01d1239149604d80970a0d0e7638481268243214c354401d991a248466c8753121a241c4398c91123e1f041ce8099024200744fd887482431e0c4f98874803b0e7400e8c5703621f0404c8873120e2434484885110ba216c3bf880105ee0bd437f871b0df61c64503875d0ede048428483d705160ab40f48cb08243315c1ce8121003a0334648891f10e6241c486848f093a124c25089110f8a1a044858913057214941fc86f103a20ab2292c7e1141227342b185250415242e1ff8451085524261ce8c91123e02644398907121a21d617a82f70dfe1c643b788750926128465687c50516232e34085cf0d4521d638c876f0d4a1aa4340868312b2291c2f0828a8f830e7462b8c91123e24343e087990f3e27844f988010d9624540d888751222127454186a50a12037c326809b08220bd417b836d140d21d662b87c10f32274c3cb8781073a21cc483890d10ea114423289131216042417b805300a20ab415c82f503a232c243ac6cb122a21d4648891f0f821e644f989d30f2e1e041ce8c57121e21cc483890d0d92246c2e482ad055e079c01380cd01b2033c09088cb121217142e889170aba155c1a3852b08fe12dc55d490995be1aa434184a105721efc0e886f490eb324448f8873120e24342bd85a7192e16ac48d8b2107ae242a3e0cc570cd21d4e36589148cd306c4186439d96fe0af4482875318ae24540d8830d0f362c545ca8c91123e0af4482891518ae06c43348753120e2434219839d1222114443a890d120e324448f8c570ea60af4482891508660e74488845107fe06c4186879f10021e6c58a879913e6274c15782ad196a03340f3867f0d021a0c2158921091e1b244fa891b0bae2aa437c89090f82) (ReplayFast.packedGroup 6 0x22b258dc5d11635375600a88429ba71b2436589a69ba312dc6d84dcf81e203ac41d4cc9898e33226e4c433093a265468c84531b912e765ce863e9b9b22646d84a4394860c3258dc5831635372e2ca85ab06c5372624784a5085603cc4724d0f81de343a6e3c5ef1521371625c84c91521370e2f5855a9047322c216468f8816208c3474dc18d2a36fe6d885589b7b13646434dbb93ca1542052c17102ea062405281cc9b730b841674db7802a003400b88469b6b0c742ac4db387c214026d8c34d068e0e546d7c015002e0c726d6c3470bfe15726d5c4b7098a2a426ccc4c51b312b8e57182ac8bef0d0c07b84308bcf24dc2f385f6809b012402684469ac308641bf46e59ac21b9436689ac961336ac58489c49b571b0436589aa9b530a0c3344da789862eaa6d1c0cd1b4534161ff8d05088d3696330841d0ab533be2e285d919de2f026d1c48f1215335e66b84409b43142423b84e09b3f0a9c4224d8b8682327c6ac4d6785d2131c3598d91085218041a84cf587fe362a1c3c38719e929d61c38a7499db0e1c6b34231870e08c2556c3871559315e1c38c56999f0e1c6764873870e21ca151c387054500361c3800c802b0e1c00a4925870e24924a0c38712810a3e1c3828e802f0e1c00b408d870e0232508c85714210cfe02f833f199d35a6311852f046a35a42b94d9d8bde346a5a5c697054a2d2a6cdc16d02ee12240a9434b8bfe0d2a6ccc0f7069210c21a5c201069615725c0c38717020054006839517e5365e2a883250861213e0f5884e9b2b1df457688011b2704945ae8c869b2310a401b842a9b1f12d42618a9094b70a0c52d4d8d806e00cc0ba4b5f96be0ab230dc52f0d32186a6c5c44f138d36264ee830c9b0f11946c2c3410861360e4ca88e5098e27026c0c5030736141a347c99711ce131425b868e9047131c25a84c3104535fe5818a7394e618ea6bec2df0d6535ee1ab810918f535e61928d7586ae34926b8c1eb196132160d98c8483530f740d4498587e20394209439d819e03744eb4387930a0e1c1ce4d69842e094a6a9c46518650f261ab8434870f0f241c386751309352603a817499b7175c5fac4ab0d512f162ec86a2951719345ee498d8d221aca1e6c40306410f2e19585d108222a2c35043c985f226321c3c3cb070e0f341e44aa183f60972538c1b30dfd28d61ab84e0931307ec6a4492b83f600bc12e490f88a6285a391c0b3057111be1408a4687930bbc48786be84771e8c13d82810e35058e08082b882c30f240b0816304760e7615e892a84770af45d782bd126a1a4417086d7126224a443b823111d619d41ce843308de08ec26486b30bf624cc2be8d0907ae0c14391446f85c21a4421fc2a51ae10e7615e86b5126a08c433a869105c21b5c152862d06ca24bc6b4843f0b56183c47584c90d6617ec1da83b112660de4237837b1a022f1423288ad009e205466d80e102120e720b1c2f902c51ef62968a34887f35c411d443d8b060f5c538423b84620b8434882a50016004c00b814909720b4c6ad81e3143210f20b1c16105c21a44152800b002619d411d823102c61b044d9852d03ee168433385570bf617ac00b8a191aea10f615f80fa84771b044c6416382c20f240b186c11371058e0b086c11aee240a0b0c1611af226c20b0c98904621ef416c893b05f219d455089c50c5a14b40fb85a10aae15641da860705b224ec0fb89e9041a14b42d085570b7208ec1c982a50cce26240088cad0d7e05040af816102c61344365808d135613cc21e83ff087e265c4a882171aa623140578ab503620f3c5fa877c978b17545e247bd931208c448083c9136e1ef42968d7713611ef64c48231054a18b46bc89b103ee16842ab8559076a1ef43034d79879226dc4c48231120235de68088151ae71dfc5004bc59a0215f45e24a3583ee28d21e4c62d0a62250c335820f0b2a0f242b98577057a0afc6b98901127623141418d79054a35dc3334d7985f22a826bbc3551aee26ac36582f9138935de1f781b1061a1e5c3cc87e113a6273455a89a107fe265a6b9c66b0a620a9434886670d820b8434882a51ae535d61c58149090a356a6b9cab9054a197435984850992005c6b8c23b05992e962c98ba4980b06040924ae38ef627644f2885715c52ee63358bb88567038424e82b297170fc44e64b5593da28cc5888bdd06aa2e2a137c26f0c552a9660280d70de12a7e07088c29287083c5aa4231846200440058aa505ba250c16580770282004454f8b569adf096412985c503ce15326b6c9af137617444e04d6b87ae25d26b4c931126e249c49e8a1d1269359e30085ef002d35961a180f70859358e06c81a30eed358649e8d5f8d9624c26aec9c313521b3c4dd4d5b82e205d4052807a948b0e345224aa585ba052434d88951549356623289c695e7038461f8af30561355e070841281a303445d94d55869a21ea6a9c52d03ee08640f24d51856a2a3e4ec8a8e9a9f05240b94d4d893a10626a5cad30569352603a825c9a8f09b435c4d458d32350e11c82cc982727844f98c1285670acc4fc86a69a8308bc1294d3f8d36052416747bd8b7a1ef25bac40716e934f62ee8d3b89421aa269cc9d3055934de2f985e50d1d1d3e3a781b496ab0a9429881f516a933d62158cf519e534161ff8a17191606446798009022d33de16e82ce99d7)) (q (ReplayFast.packedGroup 6 0x124c2e7c5e10b9e1f12732c6991131398e0f78c269cc317cc2aa4e5f8d3636c2290c5210ac934ae695862a9cbb07f44b44e579cae10aa51fc0f702ed0f6e14383db147d396e07780f7108d396670484309caf10a46c880ef0639395605b87c29bf703b46fd4e318682168c5428e311865394e7298a0b107535f63488d7c9a8f1a446a34e53869a03d42184e518c1e16042b24e4f80720c72724c0ef01ee210a721c4090b831314022c4b71b15010e02280430ad114d62e081e30a6938f6006801717e535fe04f8642980f373c72449158c3200bc48a4b4f8662174c5a74bff8b16393a5f8c3f117fd2a960738aa4965f165c597406d84c201b238ecc070e392eee5f88bba9973124c65c43bf8b0235fa04fc3bf013d24561c6891495070c6c5414d098afa3422597c45b165d0cfe2cb833e9bcf0ba471e4db385be390a1e0c045078131d62338c749b170b746d94b738b3e362a429c58b16e501260248852958f19ac5634d378ce2379a2f8c5f11a6d38261db8e089c9f14a454a4e4d81ae0aba725c287034f069c1864b998b162e62724c17700ea20ea709c2bf11792f1e0cd8bc69b7336e43ef405980b202ba0ebc1d70415383e18a831b0a9536de6dc885c9b67384c34c80149b1b06b40298b409a9f02544e84b4f969e105a655c4970d492fde045823e890312041fa813e88df09ec2374bc7835a1c6a5d6c5e91b6d10260a280a519f6032c03b865d0812384a1a7c033069d1c46264871096e32da45e3812692a70c6c18a855112a52d662d085fd0f210db671782f9115a24c4496836d14272cac49d47cd81c2127451387fb035e383c509471f948e2a645ec471d8dfe25643e68db286db0be434e836d0e3e38bc17c8e2d15fa24c4456892d0e3a233424f81a501c231a449487350ff6049409585090302007c1ee83d70606281a38ec69105861a74456892d01c221dc491892902aa0b845678b5902c224cc725883903d607c40f7898d11d617bc3008075175611d40a48d4f060a0c0c16781950cca32ac0c581cd011e1c6c57487410de2049409e83f50e3a1cd257dc60117551c7e34e82f90e3e1b8c49c471f9c5e0be4498892d15f6123c24f88cd12721c7c57ec2ff12091c7e1708b5912661a7445680e112621a445678161131a20e42e282b10ef6279464d8afd126a249c2ca805f09fa24bc22c835f0e3e0df4515803701492bee17c89311c5e24b445680e1144e24e440c87fb15ba1df44fb841316e20fbc497866d175a1a7417f89050d220b84567816116b220e457d893296b30b845ac4afb88322dc457d8325125e249c2d5805f08b20df41aa835f162224d25acc5a10d3a1a44567816110722d640ff8e491b1a1aca388c5fb0d650db63718e2c81371064284812b01362fdc1b683e100ae1c443e64db98efe2ad26c6c5a10bd617ec5d58149111220e46dc86631b1a15626dcc5eb0bf62eac0a486911b71392e34881e7099212e47248e2b126607bc47586191c2601d441c4e2b8b4238aa5d6c8cd034a142461d83d71759392626484b9175511be465846e8a4b14940944e47840a013c1114e4587ea282209dc3f307ea04ea721c5ef046a09526a7c4b91a9d390619884189c7f31a43fd4e3d899238ee30086b29c73230c59589c08e1b1bc438680569c6f0c6418a894715e222ba703c3a11c0d38d60ac80d3027d08ee17b823a97fb167c2ae8557068a2ff2717ce2f161d08ee11d8cba9c6728042ef8d209c17197434d86991c1538c607a8a52988b035c6224ac78b2a2b1a6e1c1f5041e088a63cc52b1b852d6629585eb16b12a3e5478a00986b100463c49158bde0b7c11a861904aa0a5c03c421b843627a2389cc3518fd0e7e38d8915055901b628480a1055a0b4438c87450e2604fc0ab815901c60e7c122806c9c5f0afc71649ff8b0617541eb89fe9c5b0be449c4e2b8a5617ac2ab4e2983a2082a622cc45182d389e07383331c4a283420c4ab781ae2ada712c0e7187d305e06b8c16975307a40f6872c887b07bc2ea8283087a2ea26a0c28d1a81388e0f482ac9c0703b47014e21854e199a70fc4d71551385e2998e169b3308c416e86650cba10042018321059a366411a800c9c3b257c33f8be69c3714c470b4e198b3e2ac270bc2a5145d38561a2855c9767035c5d949f1854e27c2709c2a7028a34cc00a4ab787ea2d1a38fc71f14762adc708c665059d383e04d85089a0719646814e0d81ca0aba538c19f14e1382e6d8842e9c1300cc1a84e07874a154a04fc09f0e9d37de04e8df69c0b0634317856495172a2c21b4e0381ea20e2700c0651bff0d042d1837c9bfb2d641a785549bf703d441d4da7896a369a6fcc181086d37be0a08dee984b166c6124df78142141a6fac343007537ce6c087be81670fe405984389be307442b44def837205b2520c4d9087526160d58a40904f127c4c2422b8f1a2824162851d05e2209c1154ded8a5224ca0ccc199034e1bea6a3c2df17d11eb63d6875e9777140c6c084910f450f061e08bba8c2b351c30a86b89bd710046554de98cfe112209bc137032a05b26eac00d002e3752564c34d1591379e34a84ed0d7d37964618de38612295a6f0c697159d08061a682010ab517e647f85f90bd22a426efc5f30bca2a426e2cdc511c937760ff81f710752a560fe8a949bb717fc2f68a909bb30bbc2b14dd794ae) (ReplayFast.packedGroup 6 0x60e643812b03060bd44a445f1834600fc3b78c6c8737046401f8e7b0cea17c4316839b09f206c4464886f132e24041418da90f361e7c58a88011cd603646b189b11a4e079c2d089a108a20ffc6c9897319ea0d04522855d11db0ee4303486f894a23f447888ed10de03641578c6913b21e64580c857100523f62ec8d2c9193239c467886b11aa23e4464439b91fa068c1cd48fd8d9623722f8ce7b0be239ec58086c911f92c0673d8dd30d922faa4c8c10918d9247e4c88451133523ee32d8dc08d171efc3418cbc82330464360811911fe23ec500868b135d23ee36289a913b21e6c6d488f78d8626ea345c155007e1a746c189950d162274177856305c21acc6388d3f054a22546878c4c8337066c157468f9c461efa0cdc0cf1c45046608c890103362d2c47888ed10de1a3c47d86c911fa1744445879913a627cc15782ad172a2c5c35480dd019e23d60f586830942277a445c2f705ea3214401885d0efe0abc15680dd1ae120ae4e989f3055e368c354468f85de158c08c890103362d2c47888ed10de00fc47a81b1023a14dc2d08ccf0d1e23dc0848a6310ba1b2447e88030f2e1e643c089d305720abc15680dd019e074437748038cd2321443a468f8d2e19d422883ff009a20ac26284b71006226415382a5072104660cd8b4b111600fc4cb811d05de158c48f8119136207bc15689d90f3636a42f8c6c91379046633a85a1199e1a3c08c8161054a1ef429689bd143217c208cc845080603bc153814514a2399416a8bf70231298e3d0877f0e121e2c18682ad02520ae413c81e71c8d1a3e2d08ccf114219d40aa845107fe1b2441589bd0d1e05846cf88989493171424787bd1cad23e61418a6291172eec44586c911f229243cc848f13a62c34485488b9116042417785630d2e19d436488f917d629243cb87990f3a176414187e113e61f44351864d086e134427d8b9c911725ec4a5888b1601292647c8beb14921e62415ccf510552fae4ab8981112e2c0247ccda90cd2255c4c0889711f12eee01f8977110e251c5804b4b8336226c4c1895b11fe2704580c8f914c706c452dc6690f32274c4f982ad055e232c0f481ed019e1bd44eb8cbd0d06173c4ef84a113e923e617b82f5050221d44fc8910905719c41ff842b1cae322c5a58362833720ac73d8dd90d6a2c240cd86cb11f1066e16186cb111e25f44a781ad03360bd4185871b0ec224443bd89d90ed61e6c42b8dd307bf232c2ec86a90d460f7c1d38249049a074c1164911855a07a415681ed196120ae73d891107371ad452d86cb1356253c4be888f11f2176414189f5061a123c3cb87990f3a1e044e989f30fa20ab415785c90d4607a40f680cd019e1a0c48586f513be266c415839b0212190c31f82f5057215842714a5b807e244e36589909223374c73d489f83de2b8a442cb01055d1f2608e82c08edf265407e8109133e34642268a628ecb07c4489440f893612442078d8a8c6b1014276844480b7016c0fd803a89c32c0c4b843e182b60ea435340578936390201fc2f907c200fc442889e807f221417c803f138a0f8436a8ce31612038417782f505ee2ad43ba877d13b22bb44fb88010f3606c417c898b114636a43348c8500ad0f8601f82f913850dbe0848c5c807f00fc3608764807f00fc0d88a5a807f3a1c3b286c517d6296c3b282ef05ea0bdc0708ab50efa2bb4092810113ee2f6408e840b1c6e27643cd88010e962cec01f82f9061a260c2b180990e361bfc3a087f7027e138465f85071b022eec47282e11bc20dbc15286c3107626ec00d8d9a86df0b842d7803f01321c643e4876f156a0be457a8d3f059a2a4411287110c6a26bc1f089110a3a0cac1b789e294b71d9436289a89293321c02989488ecb221460682f90eca227e6318b088ecb2ad44ec879b0efa20044fb8aed0eea0bdc17a82ef05f230344428987113e03843b281b118860c3404c86c9137a296c02b463583621df440089f715da1dd407082f90c69366e0958bd9140e1384643494992921382698cde70fe70e5400a8e3c8ecb26ac36589c08e1f07346cd405781021d9416887f30df61c3c0958bd90c6a13841148c870002015a5f5c1b1135118d616887f317b204ac5f584e10a0e321c5038021082a19343278634997f127c0ab4c0d910a270248fc68b0d2e247a442c2f9181a270c17c8c0d165626b44b1898b11460bd417b8ab513b23a0c69843b187622212602c17b1809303e65589de981b3a1417b82f51d122cac55a897d129e223c4ec879b10ae172465f8cab176e30346074e899d0a2cac6e989a887bf1a0c34083de9d0b3a1417a82f70d96256c44d8983156a2764741c79b10ae3a0a743c0e116022ad2742c6cf0d9626ea6edcddb11fd3a0e65585c9197e0f7e5238bb7181901ae2538e7280470924123802300d50dae03f826d0c7e18f41b583de9ce717843544cbf894e32fa655c6831955362e541854e841b08340f24d338d3239ca67dc6991a650ede67d80771b150d3e1db834e9d03388c73fc0e703da0ad2711ce230de939a619e8e689cfb31e46c74e7b823a0c241604e7993a62cda357c6af0d622dca5c3c8d701b22e1a73bcabf16f217142478b7296031df45768b009cdf386c7374e7583de34e2739c5bd05a539c629483629cdf28bc736c2a7063d39ae14181ef1ac539a62f9855c9ccf)))) (q (q (q (ReplayFast.packedGroup 6 0x7f471540199cf61b046ec804d031239ec33a81190d2e006400d846108ca2f241b08047007600f4020802c807b39ec0c4846508c200f401dc461007e237468f891e8037006434b804d1cf6062408c86b50d92006c3658bc9009600ec016c02d01b2037406788e7119e21ac46a88e311be1744445879913a627cc15685c9162e23d4354403b91ba036401d404b8cea07f42d08c3306c221b401e80418b4207f40c588530a5215dc6d88a1900960d3444a403d979200b406c80dd019e233c43588d511b6238c46988e102120bdc2c08cd308122b1200dce7b0d92006402680cd00362f24016803b979222144cd402d808222144d0401b8d9639ea00cc697009a062473d81190612047411882dd005a1184232803b0036011402380830032001c0fd80751a820ea401e800d046a094c14b8881011900f616e81fb00ea35040038349098a016c43d8177030e023200cc01906261e5401e87e9108a244c40e4083808a0b7411881fd0b4236b40c58803010602241ca81cd096e05240b8413783f601d44c48907075217a400640478d9239ea022c2dd054e390a00dc46508c20b7401f8309023a247c4d5894f12fa223c4b58109008a2694023801b00ea0ea41ed89a70ba2160c57182f505ee07ac204895d1962033c1fc877518d604dc3924409850e36321edc1fb0532241c5d68988875312dc675404785ba08c41d48847098a0a9c204404583fa16846d68ccf075100ee4128e5a805b06240268119046239ec364886f0d960f6c41281b10cf200ec01688a1137a26844b9810914c620146cc8cb3160d00ee01d81fb00ea23c201dc231008a100c190831f00750116118842d08560ecc022831f063a00ee0238083109500b60c4804d023208c473d86c910de1b2c1ed88250362221c00381fb1b3201d416e842d08560e1c016848f046a00ec12d82791951221e67988870806006440e85830fd119e633c8e7a910f33cc20183130f2a00f400c881d0ba2232201dc2dd00ea00ec4a2823504a5209607b882487b70b7411889ab1122253c4be888f134e396c4d285d105ea0bdc6f08d99108e10ac00d8d65091e25ac354858310ba2b8c408877f03d6192c1ed8cb090df08c434b8675061204740fe85a11b5a333c0c586cb07522094416866508021fca416c42d1ba210aa020c1b118d60abc020810913b226744bd894b10dd20960d880cd01de221441243a985ba08c472d8847054e0114204404d809a37620c5c5ed14f5013673d811d0d6a062436584510d920ffc33a8119048620b45e4886d110e0d9c46c804d019a322c1d4835506be261c4de88e7136e26c428d857d055e0bd417b87750ef627644f689e50f3615942b4830d190a18bc15b8c9b14de07c4503404d87fe19d4228804d121610b452283b30686133c2768489112a062c62043a9823a0334645835f11ee25242528c690f320c341308c85055e0bdc3be89d90e96215c0ad85c90d5212641d485d111252526467886b11aa237c47085d10afa232247bc8e3112e260415784a505ea0bdc3be89d90e961e6c0ad8d4f061923662d5882d0d96114436483ff0cea07f46d68d59150a30cc2678a450cc6322c244818a910f1ad473d811d0312114436486cb023220b44368bc90cea221c2d088d8910f0ffc44389bd11ce25cc06c8d95055d221e1ff888711ee0364467886b11aa234c46f89138ba2160c46448f7855e1dd43be89d90f022bb4400879b15ca364c4b3893f111625b246cc82d0d2e1b2c1ff84510cea07f46d688f7191623644a1836291ef1a5c1ff867508a20134485842d099e0d342768895143239c4620418b8d2e062c69b48d9809a322c1b188530a5200dc33382a70639221e47180d9094a30f4157486d97922c244a7897d111e269c47b88dc905b0ffc33a8451009a08c472b84c5008a20b46b2831d063e208a416c3ff0cea114402682311cae131402284b705ba19e44018d05063e0d8c0fd800d00ea35a2401c1fd199e0c8c6da456f894a2c1a0c5c66705aa15bc11786288313200c066803f1cf6046408e8189168623646ec86b5007e062c0d88a4c83170b741188697007e265c4c78109128e221c35a86750d9229344c982f5159e20b40fd80751a8221b452a8141059605d40b68235091e062c35f86290b2a298c402885d0a12140c2e483dd07aa0f0a436c07503f600fc16e8997052e25344b2805b10da171411a83b50292180c0ba85a1091e298c42e86a88313200c73d81191bb200fc08e80cd1686236416e82310d2e19d4567882d00ea045c33d8912822f28ac08b818902d9244e118869705ba2b3c41681fb00ea350431a886d14aa13c40a08e1114c121b603a81fb052e253402d8965076a21b2401c03f132e39ec01f82af13b2215c3cd8947110e25dc48988030d92264a441c2310292220c1c7490183fa31e247ec6011b8d23de06c82af05ee27643cd8857061a126466f8bf5176d23c602f8df491932b8c0f581f105ea0bdc44587990f3a274c3e88ac3196121be3cd8b008edf1744678473b9b6239822f8cb25190d0e6e4fd8a8c834704945ae8ca082330e6c36081188307036439d41198736046435a803f1136260c4ca88ff11ca23dc14185f1135236a43cd8b1501b2358c7358d2703ce26bc4cf81830ede25c20c1cda90f362c54693879f1002068c583849503051dbe67a83411cf9) (ReplayFast.packedGroup 6 0x22fa312c625117d14c629888be8b0f161c45f466f8cde22fa339c673117d19ae33588be8b23164445f458b8b1622fa2cac595117d165e2cb88be8b27164c45f45898b1222fa314c55f1091187e2af86288427157c10945758aea22fa2b9c573117d15de2bb88be8ae315c445f45ad8c3e22fa297c52f117d14a629488be86cb157c1b2458d8abe16b21b1c55f06c500462c688be801f0be400c8806800f001c45282f9129a21e2003c89d0022001c007894d1072006415f88688f5b0d6c3d6820a8a4b06bc292495d81ba30fa4a7c1af0a11253615e889c92931a145e24945974e0aba49aca43160d247e24e8a8c92270ba4510491185d234c42f78a2091e71bec4798a468adf06ac2b7490788ce380247bc2e517d123d60a48d5a91e71d945ed48e78eca1efa471c3c5023218f2470c5d111bf27ec35448dd93f6235a45fc8bf126a0af44da48db87fe114c21548bf936a0be445f48d98d06124c3504197820a065c09248d5893e2a1a469c075147d233e5e8834d15b20032441c0f3177d029625b814905ba029444148bf93720afc00c88be9193167c6a948a18d4a399c35148938eca0ab2448c5d10b06152a447ce4d181d222e2c18887808e24e2440c8cb00d632ac3df487b880a11042768e2e90df168c70a486d821203843ea87df0f021f843bf870905722da41588127024a3014135801f012e281c04083570ebe38a2435c4070226111a432c4a51945212e15c8181021d069e2e4849919b6291c5db81a6908f0d0c19d8dae908b38c42d18e0115aa07dc18f432d865a23aa1cac395002e003400a831d064210a2412c7e114662a2a40ec63d0c86183c1eb86e48fd3168441286c1103a1b5c3f44825904a19842958da71ab120961a08ab1150a17ac0618da70861207636088790a5220741e686ad15612076294866b008e24f43168ad5103a0d841ff8e6f15f92076294866b18a209d410a8e2a8fd3249c717893d1262011c49a8363143a333449747b38bfe17b45d547958dae1b041b6479181ee0d3421847698d0a2822371c053035e04a227dc0d91a4d0f6e3f187b3086a13ec1ba432d8bde2bea06fc0df0659016e02d88cc86db0db449e419b8b322e0a023cc9719b224dc364804706d904de05f82ce808f325c17f89050336090c66c89370d9238bc3718a5f008e233411882dd00960f6c09b88388ec314b44b4419b91d6336449b86c91c5e22b464b86e30cfe23cc43c836d151e24cc2cc819b125e11441ff8047119a1d844ec88570d4a292455f4761855e0ab406681e716d620b20cdc5990ec2119473b834103362174216877f16191d8608484330cfe21dc4948923124e0d843b089350cd614a42b885770c1208146168a1f05711d8618183050212135c33f835708761fac50d877f0f16218c48882b9185a15845ad47258d32397a33cc23111510f362948ad7138e2b540fb83cc8bcb135c21d45218c7a190c308809e897b131c68344278d5212843df44238c16148220fc1ab061910261b984de87bf006446143db8462012c07b8838862716843c8421f85f2266401f88c68407038406c892d098e23320edc6750ccd030e49c82bf018624dc0ed80c3040624cc64b88ad03ce087c07788cd170e1b8a10fcc97006a03340f3883903ea23ac6a886e28407030c49b8035019a079c0fb883901de233415a89d910ae24e464b86d51276235c0edc6e11261066e1a086610802327c48685e51755030e10181f70406066c4938035019a079c41c80c3056a1dfc49c8d59043e076a101c03507b620e410180ef062623321edc1e71266295c456819b124e033443b8929039e07d4475893905621dd43be877b13b21e0457689e510ae340449a8ac706be24bc08482b904d6082c3af83db024a30140d78080862724cc0cd8927006a03340f381f5056a20e43be89d9017a030c0768aed10ae22b449c8465062624d451d892f1a4e0f6e53586e5191e24ea189c0cd056a1dec4f2877f0a3615f465a891d03b724ec25e804d175d066e49c819b03b624ec10fc0cd03ce0ad44ec8857006a07f40fb88eb107217640778abf0d52233449e84a51abd076e0cd8035019a079c15f81f7115a20e405e80c301de233415a877d15da20041898a6a833724cc2c18367006a03340f382bf043e0854158877b13ca076c0cd88cc83b718b401a81e701de20e40fa81db03b223ac2ea8d010aa624d41928ac70cd615cc1b083ff08a231fc33384c7097e1aec375419b819a0ac43be880115da22b42c1815501f202f4061831314d6066a189c36710f206946938c87125e134422888b0839b287449741ad817e030467d404d898e109c02688cc833724ec2e88ae283130e2c1c98604830f114463f41198d72098463e408989ae10cc40287eb124e0d8470f8a1d190e24d40ce81af174219ac432881510ee248c326864f08f21ae430483c507420e94044854b126616545b240898af6160c6f68570810703dc02dc0ef1071013649886b51c5e22b40d28805091e28a4497848f02aa2014498811d034a2c1c493866d083e108c2478821100a24c42848503079e1344620844506aa0d7c05e8935162224cc2cf8381005603e2025c0ef0089011e49e862d11e6235c717885d115a01063bf8b36807b100425b8695091900ee0cd81ed055900b617782f5061a2f1c17b81ad0ec224443b483de8037)) (q (ReplayFast.packedGroup 6 0x13dc01882f91c5e087c4e1869d0dd60db4316857f1c5e00c417c88c715c622ec451898b043e066c474804b1bb103fe03684f700620be4717821f118e270c34e86eb06da240c31689631146262c45d81e700fa26cc2bf81eb03e2098407f88050ff61dfc4f9884f0942001a07fc1b112c6228c4c583d107060a2c4e887730ee21bd43d18caf01fe033c09c83fb0e421df21c1c1b107a20d9c1b189631146262c0298df719fa13442498c4113be268c65783f906ae274c1ed419b894a036463487350ff609846028cfd13a101f645d81b112c6228c4c5859903362dac6d8842508ea23a425280d918d21cd43fd8261180a0f4467e8a4680db13dc01882f91c5e087c46389c30d3a1bac1b689030c5a22ec0d889631146262c2d783830d02169c0f3807d13661d840cd834d084a201c47480b1094a03644c286a5073631a40c2885d0ff61dfc3a6806c80fb0e0c2bf8b9510ba215c42d877f0f6a20041308caf11261dcc3f8828b00fa37dc51a82368b4f1a042d7803105f238bc10f88c713861a74375836d120622ec32b88e90b4e26cc2bf85cd15c5195e25280d91711169e01882f9138638bc10f81fd084b066c6e8842489ef00c417c8e2f043e231c4e1869d0dd60db448188bb036219a43cc879f13a627cc40083d1000e16bc5ca868113661a9424784a511d207f4212c9690ec2066c32d86610cc60d346d88a5f100e11442128147091a29440c884f6800f38bc01882f9118e32bc481862d043e270c4b188a3131622ec34582ad1126079c15789b30b4e2d8406680d916d60d346d888e908ea001c2f189d50ac50f461e884a10a110db646388bb0362258c451898b14b60d9c1b189631146231c4c588bb06da0dbe66689a286db0a0413d81b106ae32e41b6803b0df6041c26c843b0fc61f844f987f9119637ca1b6c2810111058642b8874811327e443a404b918e17142ef85d1120626fc11882dd00960a644c4800e806324e4023862d00621baa026c1cd124d00c60188691009900c60268e2f117624e41b6893d115a058433282a7054a20e41b788cd01b2022432b8d9111d6369c2f780308113011c2328451125e02243848d2686df131c33d8a5e82c31a7449c804706da0dbc43884c70cf6058452f4871922a0dbc1b689391c5e233447388eb065a0b7c25a867b186a364454b8871059d239e71788ad01b222ec49c804706da24f432b846508a2249c4978a1d011219ac3bf8a2f056a14a4473491586de0db449c803111d612f4466867b0caf38bc45688bb034a036449c804706da1fa449981ef0baa060c15a892f0efa1dec3368aed100227946c98c9b170a3332018c36d05be244c018436f917624f4717836d115a0fbc1ff892f0cae233406c81a509ae0dbc4564657917624f41b683ff125e135c201865707de198434e8939008e18b426382e1131a19ec55c8161010620e42188343064a249c1b083d714d221562ca8570809b158c17f893c80631a441b68d7d098612d46d3884d009a36cc12c8031059a0a9c1528838809b24e41b688bb1c5e24f433d8d7d096a130c6d3848f115a23340d280d9008e2154158877d0efe20040268b071452249c49783ff0cda10b470b834312820c7242ac84d0d22079c30c80a710aa24542168a9b8cca0b32473c1ef1265178e47385e2947f0d042338a3e952f004c00580f8851b0a5c146808c94ab19cc1af8c8a935b0abc15680d30ec9096e11a85ed04b526a62d18aea92f7165c4bd49078682019452a890703ee07fc1b28a4307fe03b421649318a5a0c8a45dca97126226a44d688ba952f0af44d4441b868230cc20d842e952714a433349ad85f200644d64a8b86be21aa540c44f109129ee2f58d0c908b119c42241a18256049c0d08ae894eb206458848bb857e22ea537c5eb0a56386201ac03501f124de15e82bf126e230417c8019137d08de0298b32841b0a9411b820c94d70ffc339866693cf279c2a940a59536152a003c00701490f3600383cc908f001c4234a63800e393a422c0071089200e003880294c3001c71e4a5f800e395a52ac0071c61294e0038d98949b001c5fe4873800e21ca524c00718a50a8e00382a2948b001c5f94871800e21c244ac00711290a3e003828e8feb001c3fa4861800e218218ec00706390c8e0038322871f001c1c74a43800e2a021c8c00707210c8600383208713001c1c448b1800e22c251fc00714a50236003808c9477001c53a4a2d926e0af44dd48df8b8a237a512c5290b0e156250fc20f0ae923d617088f49373136c0bd8502936f119421649b5889e110245fc0d918b5213e5ca8caf14021a9435482ad12ba1a0c427455f99ae111a29ac55f0a690f361e688be93632e6445f49ab99fe22fa4d3cbff117d269654988be9343370c45f499d9c3622fa4cdcac7117d265e51688be932733bc45f485390a622fa4c7cb2f117d0cfe19f88be930f2e9445f4981977222fa30dc61b117d25f655588be9287250c45f497b944a22fa2bcc579117d25de62888be8b0b161445f427584ea22fa4b9ca97117d163e2c788be9213242445f496d961622fa4b5cb63117d259e55d88be92cb300445f494d978222fa08dc11b117d22965cb88be913b2b4445f487995ae22fa434cae7117d212651d88be8423084445f420f841e22fa1afc35f117d188631088be8c4f189c45f46238c46) (ReplayFast.packedGroup 6 0x100425b8c6911d21cd43fd81a2817b231c4e1808908a2100433a82af0efa02f42478c3a817b1144200838b121631fc6c88a5506a1022606680d9121612dc474402b80620be44d98e2f043e00a400d88c71176268c015808910a221743c087a10efe19a413080bc81132e5469e8088817f199c34d8562817b32bc4b188a3055a25740f586f10eb6082c5cd408988ea0be40d889631146262c3df80bf0eea1df44ec87e110021e6c42b866904c203fc24784a511d202244ea86a30ac619346f584d11741022624782f90802177c481808905de158c44a82dd029203dc6a4408985f2270c33a86670d363762015c03105f226cc23a802912c6228c71788c7131622ec32d8663005602f42ee85cd0f7e02fc3be89d910021e6c33482f9134606c44b188a304c2022407fc5090a0602841e140bf995e224a05ec2f908ea06c44b188a3131602f44ec8caf112602fc42e885b0f42200407f891b0cd103fe17c8089894a23a40448dd8817f2e5421340bd85f2215c4ea86a90ac612944748089829233da015c8bb1c5e00c417c88c7136600a44b188a31316240c0f785df00560a040448a00805706c433489f512f21ddc56f87990942033c34089d30d1d00a601882f9138a006c4e186751c5e087c45d88c703621b544df802b11d2036405583ff08a200a405f89b31cd6337407f800f048225d467980bd088a134471f8c8684830d7c666419b87fe0304063884919e503fe06c81b11b22123c35686b1055e1df44ec874b0f36056c334806904f22a8205fc2f91386087c2288af507fe161c2948a6b0302201c6c8834d0d5a25ca055c2f9118e06c44d18087932223a2015c03105f227144e186d5137e006c33a8e2f043e231c45d84c70056242c57a80bf0012002c0cd89b301fe337417489130bde01d409c88d3075205d456c814314c61c3c04380ab0481066e36a806d0b0e14a41a683610ae209d42dc89728273244c6f38d9c817f0be410f89c3138a131c4858af50daa26fc33a88c7017e003c201842f0856119433b8361027206044888dcd120603fc4d94181854e376209cc38b07260d442948274817f2714263890b15ea02fc09c838b14da2b6423283508273271436a89bf118e02fc4d980ff19ba33b448940ff9b5239d43cc40bf80da0d844cd402b85f227144e186d5137e19d40d880cd15ea03dc07788070a6200a43328401084224444818ce1163a1dda014c2f9138619d44ce8dd8803700c417c89c30cea38bc10f88c7003625d42328029137e1b542d289c501fe26cc1a08acd017e17cc3238d1b06f20e0420083651ab226dc25b8483005603e405e8376817f0d042328b731c3232442ae848f0cb6198c29680cd18be003c1cd80ef017e158c16782d5049e0bb207fc03105f2270c01489bf0daa271407f81238b9a17742ef803105f226fc45d8e2f118e06c4451898b043e048c3cc866905ee098417789d10ac6025402588e901b2299c3a482ae8247274c4f9800681ff00c417c89c3003625d47178029137e1b544e288bb118e06c403e866913ea2b7c3cc84a10d02274c4f98a01000d01f601882f9138638bc10f846512c6228c4c588bb00fa276442b88750d522754140848f094a158c48188e9014b08c45298a5e80fb00c417c8a01120600c471782f9118e0abc06680d911d200c417c89c31c5e087c23282ef0ac601141188a531aca201a014c03105f2270c717821f003625d445d88c70362258c451898b0c5a1bac34e8af500da26cc03e8ce1050e09fc0528029195e0ab43b282f70df500a62be851b0ef627942a58c9b05ee00a40f5871b140e1bc457480cf0245029613f8287036217142e985c70c6e244c47480d9055e0bdc3be8c110e96200423d849502ad01f657a869d0362102c451830d0f321e744e9880d0fa234046578cdd00fa17144898b3711d101f62be851b0c86152c64d83d5005207ac344406d88ca1abc537806d0d5a17ec6ac8401072901b653783410b3e11945b98c911442130c25a8c56803722ec0188e2f05f2231c0d8821f0816270c4b188a313160d9c1b1806d138a1b544df83d70b02006c1418da9126a25e43cc879b0f3a1e7c40687b50fa2200468086430c82321c2ed85cb0c22134423b87bf18821e9c4d1833906ae0dcc1e1401b85f2270c4e286d5137e160445d83d7118e087c0d8840b12c6262c66e801b126a0c343ce879f0fa220043218641190e0e9430584770df21fb438080d9095d006e1b3836311760be446381b11386087c143827f00fa26cc2d08af50bfa2a5400d8b59122614641928db111d211d41b780d90b020f5c1ab8c6b1a4a320408387b50c163394608407d84fe0a1c2c088bb07ae0d9c1b188c70362258c451898b0a3601f40f581f1199a268c1ab810301fe04e43fc88050ff61f8463d877f101a2d443178caf014903fe28d85c70c16205a03ec58107ae01f42e38bdb0c1629ca03ec51b04fe0a1c2c081b112c6228c03e88e9098e03fc066890b13460d5c09c87f90ff627b44068e0482730f5c6438b0707860e841d28bca81ff09fc14381b1056a1df43bd8aed100227940928c87160e060423b8e07182101f613f82870362036415a877d15da20046028b0713921254608406d80620be44e18e2f043e1a74375836d120613dc036807d01fe26ca03ec0311c5e0be446389c3043e07f403e40ff81fe))) (q (q (ReplayFast.packedGroup 6 0x129448c8a029177168c54248b586ee23a2450c1010e4d223e7268e80886b10d421d83f7020e0f12441c5cf1a75180e1c583930c05220634289fc90ff006415f88b690eb018c1114871855a1dec4ec89e510ae2b842a8486d8eca14fc50480b7055d213e24584ae90572dac6df481d880211844e347f1872a118468d46cb833a1b2a3f6c51317a21c4400a44f38ce60ffc2794335866a1e9c31b47d38f7e1f4c00c87ed0f8a047417c85131146258c48185db0b96048c03681b10cd225d41b1879b0f3a1e7c3da87d11002143428384d11882268c64e805307851fb608e82f90fda00fc17c881c8fa71efc01f82f90fa61fc440ec01913311fc608e82f90fdb0064289812300da35aa3e9c7bf0f8a190c41f87a10cd2048a3e2c2f905060fe600c890280a30d5c1eb87b90fa6327421c843b00a20fe426c86f50c5d06de2058516812f025c0db47bf8a2e1a2e33d87e8805700ac34545e38056178a0d0c02b03411e8e01588a08f2b00ac47947778056223a3b9c02b10d91dc601588808eb700ac5f14119805604620d3c02b034d103e015840e805b00ac01645cf8056173a3a7c02b13bd0e7e015839e8e3f00ac38f47498056274211dc02b04751cee0158c7c8e4f00ac5414721805629c2115c02b0455066601581988e3700ac3a7471980562fc238ac02b15e50a2601582888e2700ac69a470f805629fa380c02b19f11bfe01587268df700ac5db46f980562c82376c02b19611bae0158cba8dd300ac43a465f8056197a373c02b0e291b860158b2c820700ac08146df80562fea36dc02b183506de01581b68daf00ac5fc46d38056291a256c02b09591b3e0158be48d9700ac4bf438580560e12362c02b0df11abe01587a28d1f00ac3e2467780561bfa168c02b05a1195e015871a810300ac040464780561c6231bc02b0f7d18be01586fa8be700ac43f45a780562ba22d2c02b140d162654f89948a2f1b643ca45138a262bd228ac0e507ae38fc46a45138d22144617f856281f3055407c450f893a328a286c61104fa1902285c02b0fe21fbc3d587a306b2108a27cc3ff0e2513de6138ca289eb16242948ab089e70d7c4da404b8a62083c02543ad86fe0df41d6800c89d7300c47141a3834a068a1b5c26106d513a62c0881c89cf0e2c47a44e59326011a1e6c58b079907060e08882899f116c54544cd8b3a2d82003c6dd000d132e27c86ea898313e4374447389f211ca25fc4f9099d12ee27c84cc896713e4265447189f211c2258c4f90dd90f1e27c83c687db13e41f644af89f213d2237c4f909e511b628b88ba8397072c45d41bd837a22ea235c4e51175118e25988ba88c312c445d444d889a22ea22ac4551175117e23688ba88af144c45d44278a2a22ea1f3c3e71175109628788ba87f7143445d43e589d622ea1f1c4e711750f6e27488ba8753142c45d4395897622ea1c3c4c111750e0e1f188ba87031b3c45d4377897e22ea0e1c1c31175071e0e388ba86df1b9c45d436d8a2222ea19cc6e111750a2e23188ba849f1b1445d42418da622ea0e4c4571175060623088ba82c3072445d41238dae22ea05fc6cb117502f636f88ba810f117c45d407d87723162003c6c30db6001a027c5fb12cd012e339835f0aed01260fe89b0808b11ac45d402b93060afc0154031821210ea015c983057a22d449482f90032262a014c0c71b99006e233890680230abc156802703e5001e45d803105f2262c4518963138619d400d8029000e16bc2ca80bd121208545b589b305de158c30d8903140238cc4ec849309421e6c11d4007917638bc01882f9118e00444d181b1110a00c417c8e2f118e006c00386610a3222ec10f89c3005200ac04389b31a36033406c804511d21314217832505de0ab42b1877b009636ea022c007003614c47178031043e0be40158d1b0cc2270c06688c701b223a4262842f06920c8c45d8029010e26cc0f78903008a3762008c00700620be40158d1b0036270c717821f0022114429886610b2621241af83af0091004601882f9138638bc10f8451000e198445d88c7003600a4015808713661a740d8897500221bac3168b3b00620be44e18e2f043e22ec01488c712c6228c4c5805302460abc41589d90f32215c43a8668800f00c417c88bb1c5e087c46389c3003600a40158087136606c44b188a3131602f4316800707fe1144666812306be20ac4ba87990cd200441578b3b13b2014c0b04011819a03641c388e8800f22ec717803105f2231c4d189c3003602f4008862d043e00a401580871366346c0d8800706c2119442383e507020424091804f00fa2d02003c8bb1c5e00c417c88c71386006c05e8011043e00a401580871366346c1cb86750aee081408482b90f06274c4f98a01172a001a05ec0290d3a1baa043cd1b12c6228c4c585870a5236c439d8973137e17fc47c8902805722ec01882f91c5e231c0d8821f017a268c01584b7010d00ae45d8e2f00620be446380bd1346087c4e18401003600ac0d88d5906c22214066842f069a14a417c89c30cea266c00782ef030202fa05ece2f0062087c17c89c30cea100400d802b0a5211d445d80290d3a231c0d889631146262c228808904820abc3758d590efa27644ba8aed10021e6c42b83d10cd230142378e5d120500ae7178031043e22ec00d82f9118e06c405e802a8483) (ReplayFast.packedGroup 6 0x14ce299874289c718ec35786d310521f0464e84e29223114c488422f845e0fe2488c3ff18fe282c6c8831c8037168c00d425384a60fe247bc3f906ee0292432c66118ea28fa3a9cda10a0d1c4e47b83f88beb3214179871304fe18ba1bac087138d07f65f483f8824322b40fe812106e915be2fa83f883fb22dc2528b7b0c9a11220d3c857034d0486456856f05060fe40fe84a5024222cc232834112220c4c06688de824322b42b7828307f212940d583d70ea61144284812111721ff42e287b5062635e4024456f894a06ac1868c670f321e7c45b89f310021aa443285c507f20c4c1a0856f116522f643388af0ba21aa41cf885c8ea722b43a9837586ea23023a9c8ad10ce22bc3a9885d10b61dfc400856f11660e7c15682af117a079c06689108ea722b425286a90ba222f443283f90b8a336c0d58867115e16840fe831303160d046d888b308ea0bdc37d893486eb0be436488c684c7190c131863a86e30dd43a9837093bf26cc17c89329227176461448cf8802271a0fcc1f907f1220e6978d850cca100c20083b914c10c7e00b800d002a0c7a431c5630ef31de41564849821203845b847e791961e8c34188830dd51c5622c835f0b2621244898576855713ec06c82aa89d7038426b83f102122e8c3b984fd060a31743f38a1b056210545f7871517b206bc3e888630a8e13aa439c1fd07f1213e26c817b0a0d208e26c8df8903b2d9c6bf47ed894239ca38cc4a118151c465c183f88d570c94302468b8b7215c2302c66d08a20ffc41145e7834a036c46a8c2f0249141624e86a087970cac33f85d107961a843278b1a846f1f94643405186ae1ee411b8cd30212081c104805087930d5c211856707860f22273c5d116cd0a7614e83f885af0b5c1fc4273894a1412138c4a5035627d211ec273047a09c42b942e585ca0fe221dc51b06560cc438c43f793b2215c4ea410d8dea043431743c986ae0f2421d83f7020e1b4a23ec44d142d11de23b850888f311f423c850089ab135463b447788ee141a25ec19f0366195a225c491082110d620883f5079b0fcc3a743bd8682021c6ff837718fe0d941e6431187fe24ba0e0c285158106260fb899c81f7113c21a402f805e03ea041c083132a0af4496415391161754388408387f2020c17384c702a624e40c487bf1265062602388ad06ce222c0f785d51aee280433587750ef61e044f285950aa615341928519030e24bc1b08109101215da0a9c939008e11a466487e9064a24cc44581ef0baa279c5004103885e207421840838106274408181530a2628820a9c4c706ce1b640c48153119e2f440e08db109ce1b1c2f341c1898e233c5e88ad9085e1fb400b83208313131c1da83bd111a10c40e0881c82a70d9c36e81890db2131c3028153085e10c41ff82bb08e1054e2dc85bd06ce1aac36c86c7098e38241a8817702ea070400481bb10e60c4442781531a8619643328c4f145611c422583631149040e04182bd01de03dc41d808313a20fe408184bd0a2628842b182a5135e34fc63844bd8d8e12f2081c6c70206179e2b184bd85fe270a0c6c6dd1375040e0f78537039e03cc0668691000e12f41528a2d0b8a0f5c2c18c610eea1df43bd87e115da27943e889530e220634321863b06520cbc2988a6b050a09f444d89c31186040c4cf408393a20fe42f3893901061a2c499888b008e2ec41eb85d51a1219ac2ca89ab0c1228045f0863a8d171a2c49c45e793a2131c4fe85e713be10aa388c1ef0aa5179e19284c706ce1a741fc865d07fe10045108711125e17142f389331c120f5c44581ef0aa605dc409880f032a200441b8c870c86135c670893893fb131c21889df8cf624e2388c71117a22eaa4e8c0bd024624e24dbcbd90e9d20761ff8470887f1a6421f448b894a2a1a21ac3ff14aa30d421a418f8916063c23744358ce610d22d9c087103916c62d985b0873f1dfc3d08e4b05ea0bdc1cf484f831e213a458c75d0c5d1c2e29682a50ccd191e51588b080ab0f5c31d826306ea1f0402a870b0c8e043452049b58a96305428d84e2935308141b08433109523fe34086830c6d0da631e83690c75027604e8c0887d71ae418283ea89bf144c549443587fe113c47f436981420a22081c60d09be10d41b48103024d245648a84308097165c025499d8a5a22ea47fc35f1092285c0c884ae91d7161c4b948a98ee6245a1fcc8ff057a0afc47588a905f20fe205cc0b902120ff24c9c2e51a251f263e488c2931b14bc2e1498b8efa1dec4fb89e516fd26162e586d29307306448f445d949611744b8497f9bf626524bcc0d30eca246a4b4c5a30835072e3a0813e837b072c0de808c92cf100c190492993e6223c3b842eb84860baa13dc28104f618ba48cc69705ba2b3a48ac40306860c82489c20501fa0ae2488c5a3186505360a682ca9157074415c46799156229c33c8e48826f030409b490983fe26a2483c205056e31bc2ba49038a52155a04bc125012e049a47cc6c5154d02ae4e280ab1611227e2ef889e81570d9c29b8bb10daa26fc47c867b1212240c4838bb111d206ac33a867b0daa26fc15f88c701b202ac15783ff1b2924264ff8d73107d241e57a81390802359a47ccbb1057e087a47ac2a7059e052c04648f3898a12dc68d42b3893a03841598a991651239e2d38ccb0cad238e58788c691a7)) (q (ReplayFast.packedGroup 6 0x1b44e2803b0af600744df89631146119415f82bd118e24f4265879103460ddc05589b30afa17dc09c80fb03ce07d43e283a68273259c52f40fb807615ec4e1801d0cea14c410789ab05de24844f4820d0c5502ae1bb8ccf077a271c10e899d12cd01b64e1869d1612270c33d806c8133266c4b3406d938600ec00e89bf00da160c4d982bf057a24f410f8581134e231c3e281b1126a123c186879913a60abc15680cd03ce30d4055843080db270c01d897515fe24f407d82bf13862bfc49e869d003a26fc463821f00da06c423289b30afa026207dc9c3003a26fc14180fb136628044ec879b057e19a446340fb938625d415f806d8a26270c036821e80771cf458788c7007621140d888931332270c00e89bf114a271415b80991b521e644e982af055a280406681e7136630d44d280ab9c5636c204cc9c3138a231c09c89a7136602ac4ba80fb01310ade45289c5108a0c2458788c71386224c4cc801d137e229c4d985a10fa6288409c8519056d229e4498999161e231c4e1801d137e22944e2851b1aee04e415bc9c3161e231c422803b055e1dd40d88893133219d44428c6b13460ffc15b8cd482732bd406680d9186a04e40d148a58076211418489c3003a1a74265403b93862294372803b0346228c4b189c3003a26fc57c8791966e106e4ec81a785ee0bd43cd81a68077270c3728893133222940c0801d137e258c451815506ee229c49088f70506227c1d389b303ce1e442d082bf118e00b44ec82af019a00ec2158a6d1216106c6d88967134625d41b089e9133604241028cd0805b0a0c3cd88570059229e4e182ef0dc9229658489c285c70b8c0d1489391c600fc422cd23138506860cb81f303421f042d247e7835e1f0409541fd8a2607f23eec345131d1cde1a0884501da100c62546d588b60ce633983388d930bdc317463d891639e43fd462186ee068a302c64d0b332af415743a78bb20ab4489877b13b21a0c340876b10ae093435483a7095914ce342891284c30814299416182c2068a0f9c26d04c218f20a5c3030512190a001c1f3000603a2039c2a7059a0b3c117814f029602344a0828d00e60972267c56f12d90f461ff8a808673165c032804b099e290a191c621045e22920d1c1a311c907e615381da805319b422883ff0c0a285c51c855f191610ac39284830051068e15f82bd114e233400c82f911d104a639b812a819f225416740a58462373c5a98a3e813322144d1403b819a036445a8430803b1b2431682bd008e0be400e88e9057e231c59b877d10022bb406c8339036219d410f888513460ffc22886d50346271200ec6c9057a02644ef83390c5a011c17c8007138a0afc46381b1043e258c451801d0f2e1e643c089d3195e0ab415781e7019a03745b688c911e625d448589a307a2042445586ee803b0ce431682bd008e0be43648007057e231c4e281b1061a02644ef859912c6228c10f8ccf05ee0bbc00e803b148e07e416e865b159e0c8a01dc28104f61ba44fc803a81330ce431682bd008e1b2417c8007138a0afc46381b1043e258c4518099134611440678799061a0bbc13c8749003a0a0416e8231014a23cc49285e91312003a067c9d3195e1f7204cc04705f2231c08489c5118e06c44b188a318d6033c3ee87990e6a0c3409480990e930bdc17a87491cc61ba23eec9d313e6224c38047618e82195a390c0e1095236e420c47018e0234f447f43d18f321e6c3cf89d313e62c544008caf198a232c64683d11c4618da2e9c7210fcd104e342849d108107e60fc87608823231445b849d07e21f74208401787e222a200ac017002903561fa80d5082510ee4628121114d10d6199843a881f2f6c2a98a3d0a9e174c207851f08692976084882494b706945148c2f1a4d005600a800d001d264e34a8a18801f003c42148fb944a161c0c58db111f6286248ac91508550ede69f83b684870ed41dc8428847b090c11e40838486020a1fcc99307f11f1612187c48fa7090c3e9491992320fe2529ce3b07f1080610083f8876f0edc1fc40a5814a0fe212dc25b07f104e609c83f8851b0a341fc404980920fe2429c85307f126864d083f89287250c1fc461b8c360fe2476c24311d91d863b083f886270c4c1fc41ad835a0fe23d9c7b307f114ce29983f894a335041fc48fd91fa0fe22e0c5c107f1240648083f89007200c1fc418b83160fe2266c4cd07f1292667d83f8931326241fc4a479cba0fe2520cd4707f128fe60383f8946b35f41fc49a7934e0fe2517cdb307f128b66d683f894432a541fc45858b0a0fe2118c23107f124ae49583f886970d2c1fc4a1b97260fe2503cd6f07f1280e5c683f883bb090c0ee49ff94920fe2426c84d07f125064a083f8851f0a3c1fc47f58fea0fe24fecb5707f1186630c83f893cf29741fc407180e20fe2037c06f07f1094612883f8846b08d41fc423384660fe2303c2430c0d17be2f783f88bdb17b41fc407580ea0fe2174c2e907f10a5614a83f880f7090c03d423f848608fa12bc25707f1096612c83f880ef01dc1fc407380e60fe22ffc5ff07f1180630083f884ab09541fc425d84ba0fe22f4c5e907f117f62fe83f885bf0b7c1fc41fb83f60fe20fac1f507f10a5e14b83f885330a641fc42e385c60fe216ec2dd07f10bb612182ec926f1a441664829926e26ea3a1c7810571) (ReplayFast.packedGroup 6 0xf940164241848200b205fc0bf0059188e311802c89df13bc01644ed89da00b2278c4f10059189e313802c8c3b187401645ad8b5a00b2328c6bd005918d6368802c8bf31aec01645f58d8600b22f9c6c7005917b6366802c8ba719bc01645c18d2a00b2273c693005912de338802c88d71a5c016444b889e288a04bcbcf012d10ee336871483370c6c37e40098012066a042c49f01090cd618a83348823160c273434b87e6112a178c69b13e10b7634c85c084070064101429b8a5611aa13ac01d0bf109a62cd8e6884cb00746ef42318a261c4a0ebc1ff10dd04ee13281d6824317b4661411b857a045e2f6892c8193219439b4093855a27643cd82f510ae1dec3b58019050609346c482f70126174c38d403d8952039470689d90e060c540d3402793a627cc15686a903ce17ca001c2bf0005008e0e881d50535003e1348b2680070be401680bf1bb2168401185ed00320c2417c802d0fa610ec33a869700063924296870b084229e2001c01905f200b434b801d11821f4c46280030bb20a0c01185ed061210ec45788670cea333c007852d0e160a940fb88bb139e264c1ff88b31b620d841eb80270235003e00c82f9005a1a5c00e88c10fa6231400185d90506008c2f68309087622bc4338675001e259c1538e650cce20b4294846511660f5c013c5810df1000e01185ed00321f4c4628309024210ec00182c305ba08c433c82750b42200a001c0190fa623142b18685004617b418482f9005a048421d801d118222bc43386750a6e1684439818b145a375423a8401096e3564459803d0942000c3dd885d13aa17242e2802b00921ef4189855710060c9428c80b11aea0ff4328400380321e843bf85f5055e0ab43978757004e000a01ec01d118221cc2d0818b145a375425b84011ab222cc1eb856307362a34066885710b610bc48587b510020c9445c83610a0235d4268852911f6266c01e80c90551008e00c87d3118a0c24090801d118222bc43385370046127408b8563123e1a143bc839b10a2217407380d70f1a1e8437782f3190a074c0ea82c508260bc43b0813a822f006418482f9005a1f4c21d802304620b7443985a10316102c33a8de1108601d41a58dd51a7e198c2ab89cf0b8a0c9401b8411022e19ec31a88b88fa70be4360c6c100591b2617a86c88f97127c7068d0b1a5112ae4b8801d12dd0f8625583e08f8b226c00e88968f232e4401643a5874a2a321f1c3e300591db617c8751805a1b04461401985f20064016473d92b600744ab43df85f200b436083de8e2f130c529424f849e00b213ac2a704e919a64ca8589093a22020ecc0e301a61d3a0adc6c705fe00b2042c0db034a056a01ac1d9081625fc01a406f810a0a3403781fb04b917b62f689948c8f18a412b45f785ba068a2f9c5c5120517b617c887f0059170611a898c87030e0401645b58d0a2f9a256cc490d450f6e1ed802c874b27541d284ac81070364070808303451176413870708b91186200828b08c210aa0bbc1770345163e2ec8d4a87ef0fdc15745398572307c2f241cb83961b5a25ccdab034500d60ec8d0f018200d2235c5ed040110f618183050781105625c81a2874712dc0d1437788d6191c246436b872a2b6a0e1c5231be1029634e889b12b614dc49c8249137635b41778563014a07bc15682831c66244c438877b05ee0bd46c486830d020e843b586d301260932052c9391c5a00b412489bb07be1a7429b8d6d1136256c1b5885d0d52123c05281a3034e17cc4ec89ac814b0b740e180a486d7226c4ad877f073e0abc0d180cd05ba08c40e18919014a20ec231838700ea00346f78327846a0dda136c0dd1c45099e2308a6c84930074316836f1c5a35720dac9ab143e19cc1b0417b864e1d3a011c02300ff230400e88c2804723142ec8283115e219c1de8799106a0c340bd841510ba1dfc3b68e7f1c9a388c38b807f04e23214317826704da008c1ea863e80ff105442e877f1cfe22bc4338e4d1c461f2c3a888570fb21db414183bd0f320c340bd88350bb2102c03f81b50c5e12a45a182670c0a105c12483a306d501fe20a885d0efe39fc45788671c9a388c3b1876d05060ef43cc830d106a176403f8d150126093412481e90b6a0bbc11644158bb20be401686a9093a02fc46143bd93a624a21dbcab516990eb64ca8971087a26ba1d3c4e9124d0dde14681fb04a50ce62c88572856f07ec52842758b820eda137c3ff089e34ba10fc64f0a72105210ec45b00ca16a42c7867306be0ce443d83ac836306140bd8c868273070c0d140fb818a0b2a079c18506d102ae2e285d910e62a22044c01d105101561eb835717960c94197806d0d522c7c428885710b21f843da87d100a901b624784a5086200ee07981a2805b00b44498998805b01b44e2803b138600744df8963114602ac4ba858313660afc463808903ce21cc15689d9005a348a044c03b138600744df80ab12ea160c4d9857b0b0214a456a80fb100e259c33a894d144a02242dd8899054e248415e82ef1279022607d89c3007600744df80ab12ea160415f88c70b0626cc2bd852915aa01b44e2867512c6228c13a8db106c2022422882bd055e24f426589d9034e1fc409c81a281f700ec4e1801d137e02ac4ba8583136615ec2c0852915aa0afc33a87bd03ee083c4d585b904de34aa055c9c30816))))) (q (q (q (ReplayFast.packedGroup 6 0x295c456877d038e249c02383d70f7e24cc445877b0fa21a440db859517621acc2e2867b0c76182419d892f04870ffc12184f886771f843c0810909ae241c15c41c790022bb43f08781002e045c52b88ad17620d9c0e382c9125e042426b8525087a1792164c4650591071e00b811714ae22b42638da709f614bc49783ff087506de52b88ad0f7e24cc5d88047062224140e389270d6206da188c2ff1761071e1eb888b038e1dec4f2877d10022bb443b82df05c207bc2ea815314fa22fc2a68329065e22820dbc7bf1266005c08b8a57115a071c3be8aed1762119417f890505c206dc49782c987fe2954485419187fe0f442798a55032230d425741c7966e071a15bc0471aee295c456851b008e15f415b8bb1002e045c52b88ad008e0b2449784d702120bfc41289050e66202c34881b71936131c59f42c987fe0b2415880cd040610aa164c51b0afa1dd43bd89ed13ca2c442a783550d550ade00b811705d21ac448e82ab0621071e50082e8830f02bc499851b008e15f400b811708ca071c52b8675056e2ec449d85d1059224bc1ff8187166a0c94645854b06aa27ba164c18311590ade0e38a57115a19d400e84cb056e086449742b7802e045c23283ff030e2cd46c8833b0d1a199c06080f88433011c0e4c4d70212209439984fa838f295c00b811708ca071c05789330a36011c2be856506aa0ebc45681a50cea07240d18b6f132224ba0e4c48f0cea005c08b84b51762072449783ff1882111c0c884ae8393011c26b8a2914ba1fe20e3ca57115a010441041b7857e13ec45640af802e045c23287e90682167c05580af1c322a140618431085a12141dc81a2815f005c08b84650fd224ec05584a50b3e0d0461880cd0186237c2ae40ab8b3e005c08b834108ca16cc055837906ca33d4137839501862eac29585588157005c08b85b30b3e0d042328383175614ac54280c308ae10c204bc145149101162d38c05012d005e02380ab1266102c00b85d1038d005e022892710ee02ac4998a57115a005c49780470656222c07080af0cea248c4c582b11c4a07ac0db880b10261ee44fb8917182e0fbc32689d70de21ebc0e486e516aa1b5c1ae8372836f02ac4998a57115a0384022892711160cac4c582b103d6389443b8017008e02bc33a892316fe1f543ef87db0f021c243db87d10dca0ddc0db81f306e6169c0f2c305012d071e28b893a836f0d541958b030a9616541ae85190f5215dc378820502c506b62ea81ef13160ac2022c045015f06dc22c4045815624cc15f88ad01c206b419f8377008a051405781f503f620e2057c141051a05142fb81e50432280c41c8075056e02340e383e7015d08660a485f70d320b245d5807704a5079602f8063043220e43fa8a03054a196c0f243778816145c3728de912750cfe02381ef024624ec2c786e4835b241417f86e4808b011415f88ad0b5621dc19f892f07e21dcc5788325035a0d9450a837c835b0cfc49783f1057e22b443b80450ee6355c2478af1064a17dc07085ab12861b941da837706fa0de402f8383084e0fec41c817111a206b45d54377821219bc3f58303060a1c2404b433f8bee011415f85ab015624cc20580470cda145c372893b076e250c1bb8665080e10141908a49067e2eaa1bbc35f14aa0ddc22043b78ba219fc2be851b0c1e0ed45aa880b106621442a5863b0d420c941e7840d06f21f0c1aa8a74876b199432e82ce86ef0ea4212817081570edc35a8377008e1a5c30782bf115a03841da85a10cfe2de455f848f095217142ec80ab0aba155c0c585190cb619843498a4d067a2eac0a382af14621232349c3250d260afc45680e106ee102c023892706c60d3c35d892f0392111c2208c8b145610940b746bb86ae29943e78e508d6b0afc6db88ac8d2f1a4c372469580ee0972349c7bf08b324ec15f8b2b11590ede3df893a876b21cc02387bf127617640f382bf115a03841da4377808e1efc49d84e5057e22b4070837703ce21cc1dac58f15ba276442b8c930dc90dde2948377121219ac2d0801d120628941da83b706be1164434804b130e084441c85b9080e2eac31584ed08810ede19282bf115a038443b892f0ee629921bbcb4d0f7e24ec02380e106ee079c439858f14261b921bbc5a10f7e24ec2728903144a0c941bb83b70f650dde49d80e1023a0abc3be89d913ee215c20c8d4d15e2299455f848f07de24bc2e081c906ed19c655f893a8cdf0d541af8b8b125d14e61f2808c876f24ec02385d914261b9456983b689c7042429c44bf8282064a02ac11d00a9068606c81a085db098c271415582aa0bb2175c15505d512ee0aa84ba8347055425f407982aa01e20b6c16d034505ce0b981a282df05bc0d1417582ea068a0b8c17103450ba617481a2838f071c0d14387870e068a231c463034506e60dc81a2837706ec0d1407180e2068a0b5c16b0345059e0b381a280eb01d40d140f181e2068a07bc0f7034505a60b481a2838b07140d141bf837e068a263c4c703450b8617081a285b30b640d142e785ce068a075c0eb034503be07781a280ef01dc0d144c5898a068a264c4c9034505260a481a282bf057c0d1416582ca068a0a1c143034505060a081a282bb05740d14147828e068a0a2c1450345130635a84c089971ad426544af8d6a12ba315c6b50c5500b635f802c87cb) (q (ReplayFast.packedGroup 6 0x2004280850909b206bc08482b90412197a05dc04d1276011c624871880b7013449d89050d0a12b2009c04d1276004400b8117008e00742be851b0ba2004c15f85ab115a227c02d86e50176217442b88590efe203c3e88b37196a152c0f38325020e0e5c1ea80630c860d9413c83ff18fe10b41d1816702d22eac50385bd04b9041e023804d1276174428d857d0176215c407854b196a07ac0098017057e22b442e877f12ba0d9c43b8caf0d1102ee02d80130b56005c00886e5008e013449d82bf115a0d9c2e8851b0afa0074491887713aa23640c0864d0d02074430881070fc227b40f181cd0ad2081c05d8cb50a9607c419a40bb8d1e0e743a3881513ca1dfc59b895d0e9e040405d817f0279078e023804d1276016c66086e4820f013449d81810d02005c08b8047002616ac2e889d5120a016c00886e511b215f415f889f115a0d9c28d801d0eea202c4198107166e32d42a5839707aa17dc0f383250c8609e4031836507fe31fc21683a302ce213412941d18d020d9c2e8851b0afa07444198b9f020d07461b385d10a3615f43f089ed139615941aa81cd072e0f5431d8835101a152c192806386fa0de403183ec839b1a0432688ff0d1e1eac3c9835910460c1a0c0c047009a2c5c49d41078eea202c4ae83350a95016e023857d009a24ec44f85d10a3621dc33f805b01e7183c428885913da28cc3e889cb01e62f7202dc04d0ce1015602d842a8027249c023804d1276174428d857d0022005c08b892310ee004c0c080f710220fbc1ff84ad125e19fc340868306ae1b941eb8055102e2f2c45686110652041c0848b5b0da50606023804d1276174428d857d0022005c08b8877030220441f783ff095a24bc33f86e50ede01544564181809a24ec00b8117008e033407a81808027249c023804d1276174428d85370022005c08b80131072259c0c78cf3019a03b40c0c181115a06de67886e48027011c026893b0ba2146c29b8011002e045c00981b7039a12b41f78cf3057e03e20e6c1b7124e011c026893b0cfe1b943b78dd6836f011c026893b0ba2146c2be85370022005c08b81b7095a19f43428905113e071e2fb8a02836f0fbc67980cd0c09063e0088017022e20e44b380ef19e5060633f86050959049e1028d1c8023005c08b845108d224bc45681090022011c00b81170302119449383d7009a24ec23488ad08a224bc1b08877031e06dc09389330ba2165444f81c7039a1e1c3c487d115da200432186e3051206746de41cd8b2a0f5c15c820512d6182431d8833107e20f419d870910021b8c427865e838f1a144ea8c2b10a218243c088090ae9049e00b811708a211941b080110b0e19ac2948577040a15c430481b7008e060449383d7024e18ec3a18832836f00443358017022e11442328361124e222c4998977040a06dc3c282b8836f004400b811708a211941b0899b124e222c49985290af62b5441c8967024e013449d885713aa241455f846b03f1063e0c7826b0571063e00881270b2a19ac0238017022e0604232892707ae11441b087830f0e27cc3e88263111624cc294818f0ae2182413e863e831f004400b811708a211941b0899b0b2a14a456a8839024e19ac026893b00921ecc4ea82f11209049e026893b008e17442728932820f041c09341878c221ec43da89ed106e15ac12f8640824f067426c82368247063c0164011802e045c0c08451125e011c2328927143a0d5c2c083d7009a24ec23488ad124621dc0848cd300a22d6c1038209103e216c41e877d1026108c09181270cbe195c4a487550021049e0c287e5109d048e2c0851b0ba2104444888d906520f241e186d30fc206743fc8c86809b005c08b80471762049c091818708ca114402641879762048c0938017022e1fa449982b703de06dc0e3818705fe0b7c48241c78d222bf20dbc675024e005c08b87e91762048c52b80471b9616ac4938d050399061e33a8127002e045c3f48bb114ae06dc49782ff120a061c1b18d04830f06dc4978127002e045c3f48bb10246011c30781c7030e198c29a82cc838f005c08b83ff0cea1fa4499812702460adc0f784c7146a242c6c8832d01de22540a488391432078c16941b7824e005c08b87e91762048c4998a57115a0adc0f780470afa183c43b82ff09ae042410c8905060a0c0c41284c7106628d42e28368824f048c09383111209049e0db8017022e295c4568bb10f7e24cc43b8691038e1ccc3ba87f910162574101892f0212135c27d8525060a0c0c26380810d661d7c2e2867b04860f042d284e3024e082c066851f03a2365a121c691002e045c0db81c70e66295c4568203125e13ec26386b30b8a2ec40238303060a1fe426b81090a4a20cc3ba87bf126621dc44583d70c8628041444203838e1dd434881b7002e045c52b87bf176211440c889270406090c35941c78b2a005c08b8a57115a2ec43c081c7067624bc1ff82c9087614bc6d3433b94661f8419d41c7838e28cc3f08691036e165400b811714ae22b45d887bf124e080c359867b048624bc19dc10909ae0cec21b860918c9080e02383d70f7e24cc4458691002e045c52b88ad091e131c26184b51b4e080c0d28a010a5e0ac4583884d065a079c3ff85c3145e1f443048c72838f005c08b8a57115a011c3be8801038e249c19f848f1632131a19fc017022e) (ReplayFast.packedGroup 6 0x11d400983671246181415f88ad05920abc497877513b204243c087e110ae0ae4647816713aa1a8c13586e5007307344e64029808e013449d8017022e009c1a089330ba20024423848f0071009e004804d1276005c08b8047004e24cc2e88029091e0ecc5d58039874602ec35440298012004400b8117005200dc1a48a6d175500a649380271266011c026893b0ba2004c0088017022e00a401c853108fe063c70180bb115a323c0db4039924e24cc44580130cd6013449d8017022e011c01c8905113e250c4b3818f0cce02ec647846a8073249c499888b008e013449d85d1002619ac43b8595113e275442c80bb0fa2063c17e81f3135618241b44029804e24cc023804d127617440088017022e313c06080cd10720a941fb8904804f0024009866b009a24ec0088017022e14a41a68db1004e29b401c80cd0b8a0abc4ec8857157e27542e08905112a2862013c009002e045c6d880130cd614a41a6804d1276123c24383a31432225448281810735002600b8117005200241a683410082107424780130b0e013449d802700aa188c2dc8b5f03ce253202ac7fb0f06123c49380130022161c297866b008e15c42b98361040a0ae407e844509a22aa41d440418026161c297866b002e045c01c85b90ae215cc1b08a6b121603040ef88388073004c0088017022e2534061842b113a259a004c0130a5e0e34192804d1276004400b8117008e24cc2e88009091e0104493835109f23824445803900b6182431185bf0b7228dc647827910ae095c4078152808300242478933002619ac008804d1276005c08b80470b260d0c15f88ad059224bc084804110ae323c31186e51356129402a404193b21e1450082ad192a0ae40f3866504c2259a004c029002614bc3358017022e010448280090cce29ac17f862300b6164c1a189ab12cd016e009866b06c22152020c04112660c94014838d0022013449d8017022e011c05589271662215c05d880f02a608d402d40bb90ba1dfc15f8b371159016e2fb805a81570104023804d127624cc2e880290022005c08b83430d5221743bf82bf115a2cdc64a8e33038e259a02ac96700a9016e54d8c368083005c08b80130a5e19ac014841d0cce011c026893b1266007400482a5054e298c41c83430066249c15f805b115a132c64786210082217202dc0130c4614bc335804d1276011c15f8595115a1b942b9876f1c66085c11a85f704a50026023804d127624cc2e880130a5e241434286a710a21e0417f8623002619ac0088017022e0afc2ca89ab115a15cc15482050012281415c40298d322bf42734013809a24ec0088017022e011c4918877002624cc02d80ab017616bc014865d0cfa1a644b0887d09ce34bc482848f064a2de4493836310a2215c2c08a330f6a0c045ee84d1188224bc1ab8408817702ac00989330022005c08b80bb086210b4618840117560ee462a40bb8156016c00989330022005c08b8047124621dc19283411b62249c1b18a6d02d2099c2c0848f09060f5c620892f06ae35d43d887b5030e27b43fe842303520f0c2804029857e22b400989330a560e4c055804d1276005c08b8047124621dc2d08675015e02ec42e88590efe1f4415782ad01ba079c464818b0aae249c1b181e90b72160427481f3050a1bb40bc82fd060a241401686e5005211ba05dc047002e045c026893b002624cc29585a1015e004456a80ab0d5227542478905121610ac6c3892f12ce249c0fb812713d102be2e285d910e6155a055c675002e045c05782bf0022004c49980cd055e1dd445680470156249c2c083630176100464586e5125e183c6bd40af802e045c05d8401019a0044023892310ee02bc49383630cea160415f88ad19160abc49780510ef902be00989330022005c08b80af0746233a05dc017022e030c0668013126602ec295817f01de03dc41c89cf084219d408380131266013449d87bd0b8a16620bfc013126602ec2958017022e030c0bf834d0842004c499852b002e045c06182bf01f203042d085570b76076a0bfc013139e24ca05dc017022e004c4998bab1b6202ec3d98312817707440f18927002e045c061817f017603d445641e3802602bc49940bb809a24ec02385d9002624cc0088017022e33c405d836a82ff013449d80470bb2074400989330022005c08b817f12ce20e41b580ed115a02bc678892682ff005c08b80c3002605fc49941d1802e045c0618013126603bc07b883902ff14b44e74169874629b202dc17f072e004c4998011002e045c02d85a102d221cc0c58bab14da0e8c0c0c0d91699016e0238017022e004c499817f00b60604026893b0bae059c42e885910b61dfc3e882ad03a2079c1d588c90942249c65286e483a3005c08b8013126605fc026893b008e175c15681e7048a23241d34181802624cc02383d307aa02ac493417f819a05a6026893b008e27ec0b3c5d719822afc372405b802624cc19283a100b61464325804d1276011c2eb86a710ba1dfc15681e7139d016e02d8b4c820f013449d867d0d0a1c2c482405b80b6010442e804d1276336c023405b8742013449d80470bae348419280131266016c0088017022e10c421480c3017719844e7405b87320e84192804d1276011c2eb8011002e045c3108b0d085a0fbc1ff892f00b602ec33f86a9058621dc428885b0f02))) (q (q (ReplayFast.packedGroup 6 0x15ec24e86a910a2217442b87810efe1f6440782ad1c9a38940f381eb0a8e001437b8b050ebe1cc4425820504460bd403284e10415020624e87c50e7a01fc4148299010212ac03285a9016a17342ee80ff10a2217442b87810efe1f641568e4d1c4a079c0f585490dee088c5828731040a212a07fc49d0f8a1cf40c78cc50d4a1c043ba877d13b20e1432587ab13da20043cd882f0dd602dc18582f501fd02de25580891052267c1ac821d0aca159c30b40b5893a2b8c35481f103d6217442d877f100239343b286f105ea12f448d89f4810312741958e27156e308404085cd0bba178c39389e281031aa461188570c962c8a00ac029014a074404085830afa02dc45980b5022e005425288bc802b230c6ec846510ce22bc2e882c3128619e40b48915091e1314354801510a2217429786230f021e843bf8981190a1b2415682af040a1c8c3b240b590ce22bc2e88c9310ba1dfc72687a1190a02d205bc0a50c5a0afc25840b585020ab2040c1d1014a00a404085d1094a1aa442b880f1c1e2174428878115ca0e7a040c1d1005202942e88ae303d607c40f382a9081602d44578867118608ac2b18679042a02044598465016e21743d08c850d921d94058884300ea23c205bc867115e174446c86a919822e543a7848f016210c41a1884281030f5c2e88ae303d61be413f8287058a0adc428885d10b21e043bf87d105ee1b24157863b0cae02043ae87650e4620bc05b820b136a16c428d8329095a1a0c35740b58052074405282a905ba174457181eb03e2102c14d856313aa21443c085b515ca02d214dc03b03a200a405285d115c6079c10a82bf12b625c4233806505e6123c354885110ba1e043d08c85053602c441d80751be90bce2fb803b189e061a16ec1d1014a174457181eb03e2102c16e856313aa21442da80b5057e226a16ec0a5042a0afc44d895b07ae0d9c0e885d115c607ac0f3862d0df209e413f8287058a214442e87810efe1b24157875d0eca1c8c0588205041620ec2c6805d04450b1614386e8856f203c42b82f711b2330437d42a98ba2045c64988590fa22b0c42b880f1c1e21743bf88510f022b8c726829b95ca0a063b286c8815b02b41f6415988f60562133c66518e9098636085f51375097e31182dc830f09440c3422b95c607c40f580b58d0a2754428885d0f421dfc1798c85055e1cb405b80b5045509460df81668157226c4cf80ab1329091615e89c0814b09040524243857a379211bc3fd0db502fe2738a90814b093c0e880bf0149063e11b82ac82cf17dc0c781670119029605289c0847f0afc4e0423783d607c45ca8776843302fc6ae42178bee158a10ac46b038d061e0c78167030e05da101c79b10ae107c14086e881f703ec09a41f98bee05b416783bb00ea225425941e387ba06bc162847b0de507464d781d11266006470941df8c021a520edc14902e605ee12882ca81bf038441988351466278451384d51766106406f81e902f5074615e89ae839b131403b8176836f0b3c0a0808c83230714046418f88d6063a0b3c46b02cd063e2fb8141059d061e038808c830306540bb417f905226bc2c1897082f301d407b866503f60a6412e8253111a17a4163800d074605d20b3c22f0599054e2038909064105363ee86d4824f03841f8810916d221243f58a770efe1e2c19b82b105721e9413587591c51041e15380c3828a0b3a060c621089a058472c8176817705140b84041875e0102055c3f10ee6355a04cc3db096e11f202dc5d30cb61704273831f0ae101562278190809b2f4c1bd40478726022c11f814c80830de41a9837e807305241674029801224e2013c6d90099005e26880fd12f9004e145803b0c4210aa008c03b11b5002601380090022005c08b8029091e31fc1b0892f0852198401c80cd002619ac15f8595115a15dc08482af040a23ba014c0090026005c08b80290073009c00480130022005c08b842d07fe0d8404c8027002e045c0048011085a0ffc1b08401186210c4009866b007201541ca8bab0082011c00b8117009a24ec0088009007210c424780bb1661015600b81170012004421684010862009c4938013009a24ec02381a3077223ac499876f1699010649985870d1623aa01cc017022e0024008842d07fe10042188c31004e249c026893b008e188426283d71756010414d8039126624142e8888b0d0a30ac304805a8073010400b8117001200442168401086213145d586650bee00e45244041802e045c0048011085a100421884c51756013449d8621004e0ffc1b0892f091e30c449380130cd6011c2ec86a910b6200470f862310a900e60048017022e00442188165028210b420084c5064e2eaa013c017022e004c004866b002200e443e8c31004e24cc27a8a25110616e410a8980804f005c08b8009002200e421683ff125e0fbc013848f00260d9c026893b008e1744354885110ba0afc3c087e10efe22b408482ad057207ac4e6826b0f5900e6013848f002e045c00980090053013449d8047019a030c51288e11265009e00b811700260d9c004804d127600440238923086210a463f80cd01860fbc4978a251266174415f88ad055e04243ba89d90f021f8442b82b9191e059c4ea86a90d4609ac37284930071002600b81170012009c4238011005229b40668047009a24ec1a089330ba2) (ReplayFast.packedGroup 6 0x21743bf8caf055a07ac4ae88510b6a1bc43d487650fc21a14316857b0afa160c0bf853b06b612b41f78031011e1b6a018c5d307da03ac02d802d09a200c44cf8579089e0d7c6b040eb8bf219443138623011a2a441d180ea830f00140c0c635105105661218004823f03f408f85f08277049408085a70dea1f9c1ee84770eb5005e1f78016826301fc00241238afa146c158877d0ef613f44fb89e500ae2f645ed8bcd0c6d01fe2f685f3138101b61dc8172803b270400e89bc804b06ec0c8400180da07440f78005014a0aec15e82ad12b627043be877b13b2177c4fb876b13ca215c03f840b113e1a8c4ea8d3d172a2364325868f0aa218d43b388290b060cd40008025049a092c13e822c822f0bec36940ff893e036c06a89b680ff16245bb899480db17cc00240598b120ac2002c02900b2001405281d1003207bc036807f0506277420f406d80b2001405281d101fe01b414185d504e208fa07fc1ef03560ab44ec879b15ee0982040c28318cd01a62d288e680b300a402c80190eda01642fa81d1000a07bc0148059105217541418081098e00ec50082ef0ef627642b1876b0f360b84126830d00d20602040c029000a20a414180a503a217540f7805915ea35dc50082ef0ba60afc3ba877b13b2158c44d83ad0f021dac3cd82e100ca165c123824d190a0c3411280690d92065449b82cb0eba0a9409d80b7057205dc07e84c91b8a02043118122818711ac061405983a20294002802900b201b6044873d0f8a270450089d91c661e6c42b84a109262e5411d4059800a07440f780290032175450087750ef61e044f28ae512a6024c02c4005800a0984014800500da0b7c6ec406d805200141ef8029014a03fc0d5800515ea0744036857d05ea056408b82bf12b6226c1cf8805102a04c4359848f02f2376415f86b31b1e12d438b8a03030d063e25b899e830f0afc11a8941126e099c41d4179960e25c2098c2bf03a215f428d85c511fa1ab42a58401064a2b64098842882b306ac24f80e51c1a319c17782f70eea1df43bd82870f021d2c4fb89e515ca32fc5a786570dce1d041998481082d01b601480a501fe001457a81d10ba60afc4ad889b073e1f7c0ac811702f21acc6c7806d1bb105e605282bf12b6074444d839f107e205440287bb0356171447e86ad02f2250c6ec417988ea226c4ad862d014a07446fd8911186a2b644cf8a59064a27240bf8971182a0f5c64384d905d9056615f88270e0e319c22e899f12e209e436a835f131e07ec019887b11fa097207fc029003200143a8800505d200a457a80ff057e37143598dc505d218045488dd9016b085405b80b481ff3764174821501fe0e4404bc2a7012d03fe03a81fb0c3103ae0a1848c816f03c4075883a816b05240c3817500ea2252056c471186d02560df81b90119020622d835f06fe02b409a406d8bde097a002c0290032001402cc23f1189005619587df102a0d2c3ad87650e0a039c2074005805202940e8801510520a64044807f0e7a1f14002811700b215ec03685c50b9a17742a282ad0efa27644e9874b10021e6c42b82f7198a1a3c375874706160bbc3748563011e028404a846b010212ac11584a51c6a299a040c46b198a15ec14c83670afe174c2d68943005a19244bf84d1078e09cc262817880db01fc04084ab08ce02dc05a806d064a21c205bc7c50e7a1aa4428885d10b61e043bf8801055a0abc0f381f103d603fa040c57b01121f1439e807f10520d9c2bf85ad036a25fc040848f0942129424980b5055a27644e98857172a05e2040c6a90102309a02cc005022e01fc10e84ab08ce016424784a505e6376202cc005022e08740c785dd0b9a1f1439e807f016e214442e885b0f021e843bf874d10020ab415781e703e207ac02c81ab083e07643a480a102b102de41484ab0b5201942ee85cd0b8a045c04487c50e7a0a645468cc50d4a1c042b183850cfa192c3d5882f045606ac13f81e703d6178c11181d9040a31a43cc878310321bac15c810b016d09fe1568ab30efa0cd43a580e3004a299a115c46705e613141d18a910c3a08d42e186490cc60fa40b3421d831e17742e687c50e7a01fc414821d091e1294249869f007618dc115817910a221743bf886d055908ae2ee85cd13a634e4157853f1caa178a0bcc7990dd61ba4177808f0ac6059c2fb817910c108760c785dd0b9a02243e2873d10520a6410e885110ba216c3c087a10efe1d3440082ad055e079c0f881eb00b206ac20f81d90e920f640acc09502b108762ee85cd0f8a1cf4662822b043a31a469c81eb03b10876662821c84572a342b18cc50bba17342e287c50e7a08542fb822b03ce178c12e80b104a301d441d422b998a34e410ec7990ff61bac67e86e8831f1f1439e8ae303ce07c40f580b50d52214442e885b0f021dfc40082af01ff01640d5897904e102d60f581f103ce02243e2873d00fe20a425280b510a221743c0877f00b20aba05ac4a50076123c4ea87010ac61d9410a85f7016220ec0bc8186810307ac0f881e70f8a1cf4354885110ba216c3c0877f10020abc02c827119fa1d2202cc0890f8a1cf403f882905321cb40588723040a0bbc2b182150bee20ec03a805d02f20974111825102ce191402c400581121f1439e807f10520a6424e8081000a151415689d910ae1a943268a0e800b)) (q (ReplayFast.packedGroup 6 0x48e04e869d00020be4014836f1ada230c2b180e107ed042e0bb817100ee01d40a281491522042c41d4119800237a404ec00105f200a4122800105f22742022c1f3008a1f0404e812a814307440f580010eca1bc43a7875b0c1a2f5c31d80a10dad043600e800103a2146c30789cb06d1042e34c8a02820f042c086404d800204f4000804d01a30be4014404d809a021c068801d00020af446180ff020e18840b0851101b70a5416b80c1001e036a083c1d100022cdc4fc8c8e81ff02f44e040db82ee10c40b88075028a0c72026c04d01b60afc716800081b70aec026c00105f2013408c8028809b013401440d58182003c0b88177028a0942007c0ef001d03060e389fd0d361a6403b8a90809b0074068800103a2323c428885d13da1dfc06a82bd05ae230c4b882af166e0334310816102ee0734060817100e2267c0a48141011a2c4c0268a9081ab144400040d18112000404dce2d00af0dbc414401580d2005200bc0f3162d005600080150cfe046c0e88995093a026c2e8850510b620044dc899511861744282885b1002307424e88570fb2034442c87d1101e226c4ad858900ae2f6400b81f30f29026e08d88c3132a226c4ad801503a2162406a832b0135035600a8995093a074408d88c31c4e000444d895b05fe19fc2248589149e35342e685dd0faa1f7c3bf830500b207ac29f8bed0261026e24e81d11c4e000433f80d503d615242a085051826214442b87350ff639143ec809b0de206bc36b40d58002074415985cd0a7a0c0c24e81d11c4e000433f833101aa07ac2a4850510a2282472283cc81ab12743e68a270e6a1fec602871c802f005c5278d4d0a8a2a6200bc5470a860aca00ac00105f200a415e800105f200a400e8295023607444ca89c11186005436e8829002e160c3eb80e105fe158c0c381e70e09005e4b8859700020be401486dd1052265408d88c31136256c0e880e109d6267c1af8107093e0bfc06d8e27002e07ac091805701aa183407f4123834a1f7c3ec87090ffa22fc09581a902021c3206ac001146613540e881eb093e389c070801d1786015c06a8b290dbe193c07f87650e561d8c1818228802f127c0d280e10562289c3be87350ff627dc45f8503002e2f0a083c11b1186265400082f900521b74414889b03a2256c275899f02c6041c2b140cf8292033a083c04b003a0b9414a8691030e07ec083883a802b265408d88c31382226c4ad800103a20564414857d0c1e048c19583d7077e03841578c450efe0052091c0011382056441482f90052046c461812313290646046813b845e0b2a091c0010c1e07442be889b12b6007414a80e10246079c0f881eb02c6158c0c381a5093e04ec5e1841917b21b7c21a882113da1c2441981a0827715f428d87d50fbe1f6c3ec89ed0e121f443fe89cb0275061e17281df145e37145488a3503030c3c0ed416385fe00020acc00105f21b74014411b827a000205fc2bd12e101b62cb845506be012c4bd837d080e017c190401d80d20072026c291042208e43128276803b02fc4e0800105f200a405e804d12e20074000862d02fe226c4ad82f90052090c0e8801d07ae000468481ef0baa0ab44ed87750efa1dec3fe88370f022bb44f281c104c606c42a9854d0dae0cbc28f811b0de101a60348000809b000403480bf009a270400082f9005202f403681d103de00040b18159023a0aac02a899e82c700746bb81d081b7069424f80db0e661f543fc812b0832339c46a404d9382000417c8029048602f44ca804d02c501b605f806c823302f4122406d80020be401482bd00020be401489c1017a000417c8029057a04642058d830816000417c8029003a0744121811d1aee28042cb87750676267c0368b34823305640008119030201a617c806882c703840e881ef000200742ea82b1035a1dd43be877b062a1e0457689f713ca1f4457281628303265408e85891136256c00e800103a207bc2ea80590efa1dec57689f713ca1f440b1cbd90fce1b3c36b411982b2000417c804d00d30af4014404d83a200742be857b000204740f783670baa256c44d89950b12016427587750efa1dec4ec899f14662bb44fb880113ca1f441af8057043e15441928333023201a435b863f079e13fc02641198232058c31883dd0d721a1c18183050e3d058e5ec863f0a0e184c30681af0d9501a626d827d050a18cc4ac80690e76089c2db4119850a18e43198507033a04620acc00105f22a7209ec2f914ad04c6362874f0e8a04f45da411b82c6040410586e3116103ae35786d6814b046c4ca401d814a007405fc001151e0742052c00105f2221c037c6dd105101b64ca899f1a32113c52a40058b8202fa000c1310002056400280a503a2036425288e10301016e31a89ba80630574165400f81ee20ea000c00502b2061c316800f0ac60c3c000821508d600141718295057a00c41678167059a05140a48071046a20ec54883b100dd00c60028001052a085417181310d3a0a9c41d807503f609741298603046a0b1c0368a90801f0014187813103a217444ea88510f022b940e88131014a17444ea885d0efe32bc15681eb12ba21442da86f1055e033442d880110b21f443c68685000a0004171811d06120af433482fd039a00c40f983690cae003c0f1403183a204c408e80a50ba2001415e866913aa) (ReplayFast.packedGroup 6 0x2222005c9c1053a230c0058b3713b2215c55f85c50091002e0f9801701de002c112829503160b12077c1f30416089409880ef10750b1611281b513422ce431540ef81de096c112818b03420a54105813105c60e8c0a3817103760714033808d0422088a057c08d07ca00b2000c0af0001054e4988000829b054c0004127829a000200ac015024d09a61348000856f0dac00042b39aaa0002001c00300010ac65b680008557133c00040c9819200020cdc015033509be137800085532404000429d90e6000214dca7b000109961328000852327fc000428f8bfa0002143c9a700010a066ed800084ff00541b8404980920002100c201000109de516800084eb220c000427394820002133c375000108c6118800083fb07f400042639a5e000212dc853000109666ee800084a31c2c000418983120002126c3f90001092e26f8000848f13d400042459176000211fc82b000108e600a86ee845b25a4000422b84b60002114c9090001006e00d8000844f2b34000407d80fa0002027c04f000108962c58000843f265c000421d93620002105c529000108164b9800083ff227400041f792ca00020f9c879000107c66c2800083df269400041eb9c1600020ebc1d70001078e39280008317062c00041df899a00020edcdfd000107665b5800083a3394c00041cd9bfe00020e3cc25000107064f5800083732b2400041b19b4a00020d6ca21000106866d88000833b33d40004197943600020c3cacb000105fe688800082f72ab40004177950a00020b2cc710001058e5ea800082b32434000414b802a149a0a0c711000104f644c800082632b54000412b93ce0002092c5eb0001048e2ac8000824307dc000411d83fe000208dc59b000104661a28000821b005419b41018bfe0002079c5fb000103861a38000817f0d3400040ad8aaa0002050c557000102762ad80008113157400040698a5a0002026c52b000101162b78000808716740004041867a0002018c3410001009e2d18000803b188417940178b0a000200ac53700030004068802700820054034800101a2090c0e8804500020344021818d0afa010444d8017034a0364026899f02c6158c00e897100621ccc3ba87f9106622fc64682b115de2724653810103d6171c3a7404d800201040e48016803b0d9c02081d1003a0004068818d0afa183c14a889b05f210cc02687750ef627b451987d1162213541ac87ab0eb60c14086404d889e0ffc348801701b2047400e800101a20b9415881e7145e363c59a8d91026e03e2021c00101a2005c020804313810116000851100d2000406882430002034400e82d7008a270434887170082005c08e81a501b201344cf84d709f6042452d873318ba123c19d83ef0b2e02b2026c01701b201040d2811d0002034402289c1031a1b7444d81d10866015405f817f07ae00c439987750ff220cc092812b032e323415889c915de040402981eb078a1d3c2e3863a8063010400080d1003a06341eb801701b2069414a889b05f200c45838129100a1ffc029877f060a1f44158814b03ce17145178d8f146900c602083d7002e0694000801d091e128c24a8a350b8a00c439c8b150fa21ff431d86b7190d00c602083d7002e03640d2800103a20be4026801d024a04ac0cb8c8d0202014c393814b107e1dfc01882b0808b000406880170082010e46b885d0efe2cdc12140178002005c068402792b61cf415f86d903a222bc000804d128e0c6c18a8319062e257c70e867f0ba2202c42887c30d42152c44887e3091e15f449f89cd0592252a00bc001002e007405082ff098e0b8c18485630d22009c51a81c711fa003c0a4817b02e900c60f587650dee1bfa00bc245000200740228309013a005c04488290a220a7417180c1001e010c0dd81c50062023413a822f02920b2a021c29d05c6042c07985e9046a09640b282ca802f074428d857d002e2b9461c8042802f00040e8857d0ba2146c33f801d002d027600e80450002038404488290a220a74171861b1286003c04e80f3821607341d18a9081c30af4020862d09820002018c2e303760714147808d045e00c412c40a18d3a01340908994813b06ec0e28323011901b60e380b7021501362058045802a0106020804d0149010608d800105f200a415e809d0d3a013400e800105f200a408c812306de35b402b889b118619fc0e880a1008a02ac35088511466010428d857d01e5010622a801d0002013417c802905c60a5406081610b2e0d7c036810b08ae0102022c01d0232000402682f900520b8c0b08123091e042c05088c301c2027434e836f1ada015c4ad81d102621ccc3ba87d51066016471280450a8e2994578899f07de11542be8a54808b07ac07080448263007408c800105f200a417181610246123c085809d094e125c050836700ae256c33f81d113da28cc098851b0c1e28242be83f10a160faa098ca330fc21e040508367003a046400082f900520b8c09182950182230c04e867f03a201b44cf83f1021210e450482b90606147c3d6406d88aa0d7c3398c8b0cc2199432e840700da00dc52240a18002013417c80290232048c46180e10586027434e836f1ada015c44d895b0cfe07444b8817f06560f2c4c58497094e016471280a10faa202c5bf40a183a207ac00081310a3a3054722880f106e0282098c3050261)))) (q (q (q (ReplayFast.packedGroup 6 0xbd418682f71039019e2fb80b4809f01240008995009624e44e08007070226ec44d803d000e00044ca804b127200fc461845f00920f8c09c846308da0f9c1c9838b13820e044dd895b11360bbc2b1814911a219940b385d90c0e024c0f381f68097012400382408093001c02480bd1c59012602789c1009619fc71689c1057600044ca88c3009217646db86a280930a04024404f938219fc7168001132a001c033844908c6013c2884067809600044ca89c11c5a176455f885d0efe2ad4121404f8002265416b844903020122025c007013500de0228066802b1824057400780e2001c4dd8001132a0a1c01b8015010224e200ac071002a17ca01bc04f002a00d4112804b0ba601c4000820b05c200dc0b2841502920bc42f982590f9207bc0e08095069e03c40b7404b8096013e2b1801500e217cc061404b80022654027849f00e2012c5a4899e809f01c4170804f000200542e9899504160a1c01a8229009617cc4cf87c9012a01f40b28415014e02e203ec513041608740bf86b303ce0c9424782ad141a2c1200ac5111c5a0aec00a40378a2601f43594015802a25c400080711c5a1b744dd89951186145411280371b8a049403e403785b6144c00086b302ca005c01c814904b222540f78037069e05d200ac5111c5a01c40258243133e135c000899507e2165c1b3889b01561dcc19d810909362bc439987f906060c1429283c10029012e10582290ce6012c0a680c7107501f6000820b040a0ecc0ed40719382048c49c8001132a00fc71685d3093a256c44d820b00fa25c455b8071077a1e643c187fb05ee0bd40988cfd13760b442d6859101de1cc44d4857080e300044ca89c1024624e424e894501ca03347168001132a00fc4618225006a0a7404a80711bb101f609189390002265401f88c3138238b403e812f024e267a097c001132a256c44d83bd0fc61e642cb820b026226ec0978159000904c624e894505ea0bdc28784f7190a215c0f486570fb22a92097c5d3041616b42b883550f22320a03ec123127238b42cb8001132a00fc46189c1093a256c44d8035024e0a744cf83f1196e251455b8095019a039c038856308261de40ea823880e317dc085807d091205b403a8071112a059a03ec07d0965048e4e08001132a2cac6f240ef8ba6082c2d68338814f0894289820b05e2052444a8a4502e605c4090820f014e04ba020c041011103263d3810c806b174c3138034818f0a9c12540b980f602340a18172815b07140dd819081470b6401c406782820d3c12e400b888e031c2af400180020afc05180c9001605942e980ad0a26082c1128067043a0814125825903420a9c05c40c98146174c00584010496000425a80c9112a03ba051c0a31c59032607a82b28173188c2e1820b044a07fc11e4011898e0042056c287001502a626382e903f900d6108821e801703bc01a800b019211ac2e9820b044a04c405c80a90c4604844b38667112a0a9c0d083890c0e02b2064c46b0ba616b42c880b9841615c400080c9026226ac05c836081ef03840d14035806a03be2b180a301870bbc49c4035801600d200ec28b003900d62e9820b044a04c414e825b128600d4178831c817339b453540a385760002005c00b12be19fc18d83191c3a12b43ba85c5055a079c10e40018002020e15e800880ff144c26382e70d65015605f80f7020500064ad800100aa01fc3e4406784160894098840112ce05940ff405b854e030a02ac00b1c5a02f400588c305f20a1c289820b00aa25c4041822500b6079c12c82b50eea0cec4cf8a6b05fe0a9c2b1405b8a26082c112821d0262059402d899f0676042417f8733117e158c17080ce80b7082c53588950a2101564618031048e165c0f9805502ca079c4cf8ad9067603343ba82b48003256c34e80008087010c414400980060022000c0010016090416040018582002c000829d03ce174c1058259080618d44dd85331226158c33e8e208003230c00581f312e20004112821d0b8a016c03380ef001d016e678805a80cf07cc4b8889b0ba6082c20582250262087409180e1000a019c4dd80a90c0e0f5c0da85710b5e0e444b38361016204f421982a70ac614cc342894903d207b442b885b0336275c3e3880108f21ca2033c20b044a04c42d68265036a0512000c1f312e2230c15589bb000203341eb889b08160abc3ba877d13b21e04576880110ae122c6628cc10b92003c35783850056073c10a814b0ac61da417e80b90dc60ae4135865680030aac4dd81f312e2230c2e9820b044a04c414a800104ee00d4678800508020b8c0a286671342078403380a304a505164b385c1074605a41c78471028e13b424640ef836a16b4054400b80160342054c2250416087409185b901c2181a01ac12303160682005c2bb1382002c05481e701de00d44dd40ef8cfe244a01ac1e7055a276442b85910c5a082c55f88cb0b8a1784056836f017e079c5af848f13b2215c3ba8a330cfe082c66282ff0c2a158c26b81e3133e29ac01a88608153002c46180a9166e276442b88d706de33a44dd40a9801607cc10580a9044a04c410e812301c2181c2dc81b5063a0bfc2b18145054e0b6469940a98416164409180bf047e0e8c0f982a101de083c11180670152028c28882c585b205240b940ef8416164409180bf047e0c74288801785b2) (ReplayFast.packedGroup 6 0x2c2f98039138200244b888c307ae18f40008039138200244b888c30b02256c44d800b002e012c028899f096e00fc2b1894913f2003a025c9c11186256c44d885b0efa33042e482af195e09b4015403f80020b6423582c31382230c59589950bb200244b883d70b02256c44d83091002014468c825100b620ec02a848f163e1404583803f04fa05f432f4017800200244b888c3007216044ad889b00160d8c00b8563009e01440c7804a809f270434288c312b6226c3c7885b0efa0bf466085c9198a0abc65782ad0d1e0e743a381d3171d012e00089c111860f5c2c0895b11362004028804b13b2215c17e8cc10b92331435787ef0ea606bc08b404b800227044618b2b1136256c2c080511a32267c4008aed0d0a0abc65782ad01ba047c11c86e3040e148c15c878313e61f0c6628236802f000417188c3001600241b1846b0096005c14081490302194c24783a3090a07e42398c8b0155012e1718a03052a0a7412e807300ea054c18e809c809312dc46d890f085a120c07b40399376002c31a403584ca0684044400f8d0a256c44d82ad055e32bc0f681e9073a388c3fb87a310ba216c384880105fa1b6c1ec81af0dc604243a9400b9bc600040048971001e012c46180490816162401c85150b02183c4ad889b0016123c6e285af01be217c01a400b800201240048971001e012c461840b0a2a0b9c2398a1d133e144c1b186b302ca101417f8563014619640054039800200244b883d70b02183c44d840b061208c4247804f034a179c5de812900a6041401c404f846200246e28295053a0aa41a7824c80970634024c2bb1c72003a01fc3d9129d00e61818288806f01a40fa80a0801f0aec00740358002183c26a83d7194e19042ed85cb050a03aa007c00f001200d444d895b118625c44ca806f006e00042c083d70c1e069406c82af18d62cec3ba877d0ef604140298a3310021f4426a89c9155e14344c2403784620a5414e8d8f145e144201ac00f0a261a7400482e7132a360c03f805502ca0bfc0678562801f003c4ca4031853a20a40218036801f0aec007402d86ae09fa007c00f0c5a1302012c5d91855005e14e802500960574528400f801e270446180d911b9003e0218829138219fc007802d05fe158c16c8016805b123c26283a316be2a440f382b0801f033400782af00d204844ec8a110141005e004805502062184070801715220ac46a28259004a02ea00bc1eb0071002615e82bb001202f400485f3006200fc44d88c3132a162400b849f034a38346348ab7168e31ac3be87fb07e604143a581a905fe00b200bc00905ce00d40248165002e056c2b14049804e16244ca85130d66123c6e2804d030e028419281e70832283402c4035804e00240d682310082195420a8034807f20a436e80088063002414d86dd105200c4000899f1186072401f40318536009c018819d089e12d4261831f00c5002615e89c105760022010c06b01921dc2004c0210012230c4ca84a9168a2652010c04900420902024c0010042013c1b280090cfe012424786a5010e06240e6805f12ce098c06689fa8093021c13381f10cc2100c024404f804209040ce848f04de03345be4049845203e2010c2bd0576002401088c30306267a010c021138100b60e58cbe804300242528367005a2d0c44d88c3132a069462382af0e422cf432683f507e61df44ec8c6b00421d2c42b8105010a0f840ab810d01221e943d3873f0db604fa016c26f019a002425280491052013c01689fb194500b600084b7004e09bc0ce8009053a0104122818b0346196c276844b1912022c30f802c809f09bc06688dd0011012613780cd0012237431a402f805e1a6c09b4009857a0aec00489c11186012412489bb0bb2013c4ca8ab513b2215c55f8240809f188400a8189001d012612080490a21002615d8008808f046c01884670076071c113887d198e09d2004ce390011005e00b8047024204741c740478292005c1c9802705b2013c023838f1476017c11181dd0595013e0a4869b0726009c16c8069041a0a940db829f10ea0774169402f82920b64162802f02e1012e16c80ac80930b640138295053a0104060818b15221a6c0a4813b0002009c1098875044623d402f883a801300244ca4041853a009c0808040806b196c331804d0fe500264e08009004e00c401f8035044e26ea00ac1890062005201ac189001e00fc01a804d091e09140f384f6807f062400784b9006b00c4116842f0806096200ac22d085e04744b340098312009c14e817704ee062c32a865b0cc61fcc1d1800f045900060008009057a0002003c11903f60222000c0070002012412740018092001c1c089bb009624e400089951382019c0038001132a012c49c803f118604e402789c100920e044dd85d312b6226c177856308d601c4548838700da176414183bd0f3220d417a830d05ee1c6c01a808f002a3452036c5f700d901c6024804b127227040038381137600044ca889b12b60bbc2b1846b009e00fc2e9862300e20a0c1de879905ea0c3417b871b005a00d4047853880e30124140825e809f270400380490702012c49c8001132a26ec0278067913600f2027c00708c6013c4b8804907260e2c0008995009624e401f88c313820e044dd895b1136082c177856300ce17641418607077a076c3cc88350af6)) (q (ReplayFast.packedGroup 6 0x32a009c00b096e10cc041802b12e20064022829d03be0a640098081063a095c03b80010076088a00cc017007e020c03d803500e2256c44d808b0f061fec17b82f519fa0b4432b87310de2012400c4013808a077c14c8012800f002c2198059007212dc041895b113607641348a91080a13b403584451076012c02780070546022c111878300bd003e007803080230084008400380da000a04ac0950005027e05b8002813b2c14008409b801e12ea04cc139000500f601e80108123223c008408b877a0042044c7cb0021021e6338010810b260c0084081801e0d3a004c009096101fe22f8002800318a4000407d86ca000203dc945002101e6211800080ef21ac00140198032212a03ac0190a420002039c019013d01c655b801080df006438d406b96ea000a033ccb700210196552801080c70044387800080c31b84008405f92aa000a02ec70300210166525800280af148c000405589360042029c491002101461f88010809f0454001404b825a000a024c2070001011e0898002807f1274008403b8266000a01cc065000500de06b8010806b039c0084033826a000a017c56d000100b62b0800080570d8c000402986ae0002012c5810001008e00c810e803f0394008400d8bee01d4115800c803b013401381870142048402d8a628037000c0b88175037e0fb40b1807a802b13b420288d0800f011408d80068027000c000829d00ba00cc323822280230294007c01100120344007824e8023002400180831272256c44d89c10026033401d802b0021004e0048003010624e44e0801112b6226c007828b002a0a0c2ec82f5003602c42018a0b0026123c0d3802b13ea27640718e230331006e000800900060344007808312722704008801500360d8c04c82ef0ac61764141862d08c20a2c12c801d003e07444b3848f0c4206c4476805d13ea05542de819501f5007e00080090006199433080d1001e006c1b18099051608340de801f004627a44a880c51959008e001800f08c20a2c0d088ed0861007e0018661001e1184050809d0436068200ec0030012003c145808300260adc0dc8155152210fc41d40158012000c000808312722704008895b11360344007828b003a100c0098263034e0d8c4b889d91036005404c8581055a008c4cf401d8012000c007846101060a04145802912720044068883b039e005400e8dd8802b002404189391382256c44d81a70056276407180d304720ab2008c00f010609244dd400f800600040048083127200440d5801f005e0a0c00789c10a26256c205801b12e2107c2c083d70f361e743cf87b50fa220043208b6702f2182c2e285db091e1254359863705d61e9c016800900060344041840b133e346448884b704a100460018001003e020c007840b1b0600ec00a8971138200444cf8357005e256c44d80250012000c01d808312720a0c289830d05de06542b182e10d6605c40a48164804b00643cb87990fc2274c012402f8012020c00789c11272376414e828f0152020c13982df1b1e130c0bd822b145e0a5c03c401f8012020c00789c101a20982007c0030012003c49c889b12b6007c066803b0057106c157401f80120004001893912b6226c007869d0816006c1b189710b020f5c00f899f1b9200d4015802e806b17641418b1e803f00041ab858105ea0f5c65c82f7006a214442e88570fc227b43d0877f0f6a321415782ad193a195c059801f03861bc201ac00107ae16042e48cc10df618dc37587a70f361ed413f402f80120004001829d00360d8c068840b133e346422988db096e00bc0dc842d02d2131443584f1063a0a04548828d0466065c0b58256805b00041eb802c801f000c00780cd007603d40768153001224e44dd895b1136010c12c82af0142276410180448057002400180d10816267c68c84530091003e4148039006e003c0d5889b12b6010c10189d9055e0ab407180d303ce07a471182b113ae00d423a85cf04e2234c0c2827a801f000c0008019007200dc00588290816011c44d895b12e2010c007899f06ae00ac428885d0fc21dfc012c2ad004a0aba015c7ed0032232c65c802b04761cbc3cb87990fc2274c15682af03da02cc074400f8002000c0238363096e0ffc22981b910d605a42168153001e0c7201bc001000600e40058829008a010c14c81df053a0bbc01b80e1017e0ac405085631076001401a86630222053c16a822f0c52023403082228073002449c402f896e285a014c0bf1862080200cc019002d00960598ba88007002400b80030581005e004802880170344004c2bd0016090415d800b01fe230c4ad800b00ae00240ca816101b222140124009800200244b8800b00ae160430788c30612005c4cf8cd30212082468b84dd0e661dd44288b3719d20a54171802f0b120792017c95b0816188406a85630b920e9200bc00b00ae230c4ad8433004a005c2c482ff0ac600bc4fd8ce8805f000416c800b00120d8c017838708c60ea41b68a911282340c2218699046a0542017c2e3053a0a54060810b005e0a04495825d107601dc4a0401792b6015c2198025089a005c2884025800219fc59b877513b228cc42b8bdd030a009200bc001001225c402b85810c42005c06d40258932172466d88f8802f0004307867f0bb2009455f83cf10a211b45198bde801f048411f400b8576) (ReplayFast.packedGroup 4 0x20d40f382f5061a0bdc039806f00ea18fc0478025005a25c415c803900fe03f4019809f00d2083404683e5097d000e005846b013208542fb800308c60e1c54880970522003441d400580160864000c001010618b400440018106270404189bb0086004c0668007133e000400b800b00a2020c4dd8013003e00d401f895b113625c401482f7000a022c40c87e30ff60bd421c8cfd020e19dc02b80491062210401786810c2d001601f81df0532003c19285f7010a158a000c0170106267c0288013006e007c01a803f12b6226c1b3801901161e643c182f50002079c156877d13b227dc42b8011013900060058017010609a4002803912b6226c0ec8a910002088c13c829305460c3404a814309de12f40c986f101fa012415c4001802e0004177856302920b5433182291129006601c803f008a0a740ef829902560c940008085042e0952009c017007e020c4ad889b18d20abc3cc89d900ba215c1928cc50d4a1aa40ef86810bc208ea003c4330086020c4dd803f12b6226c00381cf002625c400c807b00e20a640078035003e08e42fb88628027001c090800b002e020c134800500d212dc0508265080a09446ec40078026005c005843300b200e401f808312b6226c00381e7053a09641568779008e101c4ec85630066080c02d82a702be))) (q (q (ReplayFast.packedGroup 3 0x21c000800d091e3714356804d030e028419281e7013a2834156400d802e000c04180050506021c00082e1001201f431685130d3a1acc0b280f30292006c04f82a51545002600b8003010600141418087000200340048562801b0bbc00b400980160b840038dc50d5a0072003c00b05c2144c359816502920052002c0170016000414780030a26020c14e8005010e019c04482ef04f2267c4b88563096e01040eb82df146a28bc5018b81112a026a002c29d051e0ba40fe8dc50552062c013808104420972001c00b04c2000600b800b0106256c44d89c10002001401e809905de158c00182830bb2022c04987990f06) (ReplayFast.packedGroup 2 0xb84012851312b6226c247805300aa1acc2e28b67106620fc4f687a100f208ea003c0170106000c004897105ea001414180870002256c44d8433000e123c6e28071126a16bc0cf81b3097a0b4431787310122008c3ba877d0f0227dc15c806100920192004c0171bb2005c0418009133e000c00280270506)) (q (ReplayFast.packedGroup 1 0xf5c002828312b6226c003899f00a200a417b800d00e224d464c81b309a618bc0318090801b005c041800912e2001c4cf80290006001414180870002) (ReplayFast.packedGroup 0 0x58001049e005c6ec80170106000c004897105ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485736 : (runProg 6 (evenMask 217) (s2485736,get4 s2485736 0) p2485736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485736 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,(R u121 Z2096 121),Z2799⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨⟨(R u27 Z496 27),Z4015,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u31 Z1568 31),(R (R Z2456 u44 44) u64 64),Z3331⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4124,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z1870,Z2653,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1014 84) 92),Z2152,Z2839⟩,⟨⟨(R u7 Z344 7),Z3936,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1226 84),Z2343,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2499 57),Z3388⟩,⟨⟨Z769,Z4145,Z769,Z769⟩,(R u37 Z1910 37),(R u84 Z2688 84),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2217,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z421 65),Z3956,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R (R Z1443 u90 90) u91 91) 92),Z2370,(R u128 Z3291 128)⟩,⟨⟨Z628,Z4080,Z628,Z628⟩,Z1752,Z2551,Z3443⟩,⟨⟨Z796,(R Z4165 u60 60),Z796,Z796⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2745 101),Z3666⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u31 (R u7 Z1137 7) 31),Z2261,(R u121 Z2942 121)⟩,⟨⟨(R u26 Z456 26),Z3975,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1536,Z2404,(R u128 Z3307 128)⟩,⟨⟨Z684,Z4100,Z684,Z684⟩,Z1813,Z2601,Z3519⟩,⟨(R u65 Z854 65),Z2034,Z2773,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),(R u121 Z2109 121),Z2806⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1203 u20 20),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨⟨(R u27 Z503 27),Z4052,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1606,(R (R Z2461 u44 44) u64 64),Z3339⟩,⟨⟨(R u71 Z736 71),Z4129,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 Z1890 101),Z2676,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1044 u5 5),(R Z2164 u122 122),Z2855⟩,⟨⟨(R u71 Z365 71),Z3941,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1282 u90 90) u91 91),Z2348,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4068,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1724,(R u121 Z2516 121),Z3407⟩,⟨⟨Z773,(R Z4150 u60 60),Z773,Z773⟩,(R u37 Z1915 37),(R u84 Z2692 84),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1100 u30 30),Z2221,Z2908⟩,⟨⟨(R u65 Z430 65),Z3961,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1493,Z2375,(R u128 Z3295 128)⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,Z1756,Z2560,Z3454⟩,⟨Z800,(R u101 (R u71 Z1997 71) 101),Z2755,Z3689⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R u7 Z1145 7),Z2265,(R u121 Z3026 121)⟩,⟨⟨Z462,Z3979,Z462,Z462⟩,Z1546,Z2414,(R u128 Z3311 128)⟩,⟨⟨Z697,Z4106,Z697,Z697⟩,Z1822,(R Z2618 u59 59),Z3530⟩,⟨(R u26 Z869 26),Z2056,Z2783,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z950 84),(R (R Z2138 u44 44) u58 58),Z2813⟩,⟨⟨(R u7 Z335 7),Z3926,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1213 84),Z2330,(R u121 Z3138 121)⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,(R u128 Z1652 128),(R u128 Z2473 128),Z3359⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1899 101),(R u84 Z2680 84),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,(R Z2169 u122 122),Z2865⟩,⟨⟨Z387,Z3947,Z387,Z387⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2356,(R u128 Z3200 128)⟩,⟨⟨(R u92 Z588 92),Z4072,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1729,(R u121 Z2529 121),Z3427⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,(R u101 Z1934 101),(R u37 Z2712 37),Z3652⟩⟩,⟨⟨⟨Z156,Z3873,Z156,Z156⟩,Z1112,Z2252,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z444,Z3967,Z444,Z444⟩,(R Z1497 u95 95),Z2382,(R u128 Z3299 128)⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1761,(R Z2566 u58 58),Z3471⟩,⟨(R u1 Z814 1),Z2022,Z2764,Z3703⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,(R u71 Z1167 71),Z2274,(R u121 Z3037 121)⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,(R u31 Z1555 31),Z2427,Z3319⟩,⟨⟨Z701,(R Z4111 u60 60),Z701,Z701⟩,(R Z1839 u44 44),Z2641,Z3546⟩,⟨(R u26 Z884 26),(R u57 Z2067 57),Z2790,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1004 84) 92),(R (R Z2143 u44 44) u58 58),Z2832⟩,⟨⟨(R u7 Z340 7),Z3932,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1221 84),Z2339,(R u121 Z3149 121)⟩,⟨⟨(R Z544 u91 91),Z4060,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3382⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,(R u37 Z1906 37),Z2684,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,(R (R Z2194 u44 44) u59 59),Z2878⟩,⟨⟨(R u1 Z402 1),Z3952,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2365,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z612,(R Z4076 u60 60),Z612,Z612⟩,Z1737,Z2544,Z3436⟩,⟨⟨Z785,Z4161,Z785,Z785⟩,(R u101 Z1939 101),(R u101 Z2729 101),Z3658⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,Z1126,Z2257,(R u121 Z2938 121)⟩,⟨⟨(R u26 Z452 26),Z3971,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1529,Z2389,(R u128 Z3303 128)⟩,⟨⟨(R Z676 u30 30),Z4096,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1787,(R Z2591 u122 122),Z3498⟩,⟨(R u65 Z845 65),Z2029,Z2768,Z3710⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3910,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1182,(R u37 Z2281 37),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R Z487 u90 90),Z4010,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u31 (R u27 Z1560 27) 31),Z2435,Z3324⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,Z1865,Z2645,Z3566⟩,⟨Z897,(R u57 Z2080 57),Z2795,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z915 u90 90),(R u121 Z2100 121),Z2800⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1197,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,(R u31 (R u27 Z1571 27) 31),(R (R Z2458 u44 44) u64 64),Z3333⟩,⟨⟨(R u7 Z723 7),(R Z4126 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 Z1885 37),Z2659,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1019 84),Z2156,Z2843⟩,⟨⟨(R u71 Z361 71),Z3937,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1227 84),Z2344,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z568 u44 44),Z4065,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2503 57),Z3390⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,(R u37 Z1912 37),(R u84 Z2689 84),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2218,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z3957 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,Z2372,(R u128 Z3292 128)⟩,⟨⟨Z629,Z4083,Z629,Z629⟩,Z1753,Z2553,Z3445⟩,⟨⟨Z797,(R Z4166 u60 60),Z797,Z797⟩,(R u37 (R u7 Z1973 7) 37),Z2748,Z3668⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3883,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1139 7),Z2262,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z457 26),Z3976,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1540,Z2408,(R u128 Z3308 128)⟩,⟨⟨Z686,Z4101,Z686,Z686⟩,Z1814,Z2610,Z3521⟩,⟨(R u65 Z856 65),Z2048,Z2776,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u20 20),Z2117,Z2807⟩,⟨⟨(R u71 Z330 71),Z3923,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1205 u20 20),(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨⟨(R u27 Z509 27),Z4053,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u31 Z1614 31),(R u128 Z2464 128),Z3351⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 Z1891 101),(R u84 Z2677 84),Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),(R Z2166 u122 122),Z2856⟩,⟨⟨(R u71 Z368 71),Z3944,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2349,(R u128 Z3186 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4069,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1726,(R u121 Z2519 121),Z3408⟩,⟨⟨Z774,Z4151,Z774,Z774⟩,Z1931,(R u84 Z2693 84),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1101 u30 30),Z2222,(R u57 Z2923 57)⟩,⟨⟨Z436,Z3964,Z436,Z436⟩,(R Z1494 u95 95),Z2376,(R u128 Z3296 128)⟩,⟨⟨Z637,Z4087,Z637,Z637⟩,Z1757,(R Z2562 u58 58),Z3456⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),Z2757,Z3691⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3897,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u31 (R u7 Z1146 7) 31),Z2266,(R u121 Z3027 121)⟩,⟨⟨Z467,Z4002,Z467,Z467⟩,(R Z1547 u90 90),Z2418,(R u128 Z3314 128)⟩,⟨⟨Z698,Z4107,Z698,Z698⟩,Z1830,(R Z2619 u59 59),Z3531⟩,⟨(R u26 Z873 26),Z2059,Z2784,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨(R u7 Z336 7),Z3927,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1215 84),Z2332,(R u121 Z3142 121)⟩,⟨⟨Z523,Z4057,Z523,Z523⟩,Z1659,(R u128 Z2475 128),Z3372⟩,⟨⟨(R Z754 u95 95),Z4136,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u101 Z1901 101),Z2681,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2170,Z2866⟩,⟨⟨(R u1 Z389 1),Z3948,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2359,(R Z3209 u122 122)⟩,⟨⟨(R u92 Z592 92),Z4073,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1732,(R u121 Z2532 121),Z3432⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,(R u101 Z1936 101),(R u37 Z2714 37),Z3653⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,Z1123,Z2253,(R u121 Z2935 121)⟩,⟨⟨(R u26 Z446 26),Z3968,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1498,Z2383,(R u128 Z3300 128)⟩,⟨⟨(R Z651 u69 69),Z4091,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1763,(R Z2567 u58 58),Z3488⟩,⟨(R u1 Z817 1),Z2023,Z2765,Z3706⟩⟩,⟨⟨⟨Z289,Z3907,Z289,Z289⟩,(R u71 Z1171 71),Z2275,(R u121 Z3039 121)⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,(R u31 Z1556 31),Z2430,Z3321⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,(R Z1842 u44 44),Z2642,Z3547⟩,⟨(R Z887 u20 20),(R u57 Z2070 57),Z2791,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R u92 (R u84 Z1005 84) 92),Z2145,Z2833⟩,⟨⟨(R u7 Z341 7),(R Z3933 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,Z2340,(R u121 Z3150 121)⟩,⟨⟨(R Z545 u91 91),Z4061,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3384⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,(R u37 Z1907 37),Z2685,Z3616⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,Z1067,(R (R Z2195 u44 44) u59 59),(R Z2880 u64 64)⟩,⟨⟨(R Z410 u25 25),Z3953,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u92 (R u84 Z1437 84) 92),Z2366,(R u128 Z3239 128)⟩,⟨⟨(R Z621 u5 5),Z4077,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1749,Z2545,Z3437⟩,⟨⟨Z787,(R Z4162 u60 60),Z787,Z787⟩,(R u101 Z1940 101),(R u101 Z2734 101),Z3660⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3878,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1127,Z2258,(R u121 Z2939 121)⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,Z1530,Z2392,(R u128 Z3304 128)⟩,⟨⟨(R Z678 u30 30),(R Z4097 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1788,(R Z2592 u122 122),Z3500⟩,⟨(R u65 Z847 65),Z2030,Z2769,Z3712⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3912,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1184,(R u37 Z2285 37),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R Z490 u90 90),Z4011,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u31 (R u27 Z1564 27) 31),Z2437,Z3325⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4116,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1867,Z2647,Z3568⟩,⟨(R u84 Z902 84),(R u57 Z2083 57),Z2796,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u121 Z2102 121),Z2802⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1198,(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z499 27),Z4050,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u31 (R u27 Z1572 27) 31),(R Z2459 u64 64),Z3335⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4127 u60 60),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u37 (R Z1888 u5 5) 37),Z2674,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,Z2158,Z2845⟩,⟨⟨(R u71 Z362 71),Z3938,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1279 121),Z2345,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4066,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1712,(R u57 Z2506 57),Z3401⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,(R u37 Z1913 37),Z2690,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1088,Z2219,Z2897⟩,⟨⟨(R u65 Z424 65),Z3958,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1472 u25 25) u30 30),Z2373,(R u128 Z3293 128)⟩,⟨⟨Z631,Z4084,Z631,Z631⟩,Z1754,Z2554,Z3446⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,(R u37 (R u7 Z1974 7) 37),Z2753,Z3670⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3886,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1141 7),Z2263,(R u121 Z2944 121)⟩,⟨⟨(R u26 Z459 26),(R Z3977 u60 60),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1541,Z2409,(R u128 Z3309 128)⟩,⟨⟨Z687,Z4102,Z687,Z687⟩,Z1817,(R Z2615 u59 59),Z3524⟩,⟨Z859,Z2049,Z2780,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z944 84),Z2122,Z2808⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3924,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),Z2325,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z512 27),Z4054,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z2469 128),Z3352⟩,⟨⟨(R u71 Z742 71),Z4131,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 Z1892 101),Z2678,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u5 5),(R Z2167 u122 122),Z2859⟩,⟨⟨(R u71 Z369 71),Z3945,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2351,(R u128 Z3198 128)⟩,⟨⟨(R u92 Z578 92),Z4070,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1727,(R u121 Z2523 121),Z3412⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,(R u101 Z1932 101),Z2694,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1102 u30 30),Z2250,(R u57 Z2924 57)⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,(R Z1495 u95 95),Z2377,(R u128 Z3297 128)⟩,⟨⟨Z641,Z4088,Z641,Z641⟩,Z1758,(R Z2563 u58 58),Z3458⟩,⟨Z809,(R u101 (R u71 Z2000 71) 101),Z2758,Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u31 (R u7 Z1149 7) 31),Z2267,(R u121 Z3028 121)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,(R Z1552 u90 90),Z2420,(R u128 Z3316 128)⟩,⟨⟨Z699,Z4108,Z699,Z699⟩,Z1831,(R Z2620 u59 59),Z3534⟩,⟨(R u26 Z881 26),Z2061,Z2786,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z998 84) 92),(R (R Z2141 u44 44) u58 58),Z2829⟩,⟨⟨(R u7 Z337 7),Z3928,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1219 84),Z2333,(R u121 Z3143 121)⟩,⟨⟨Z526,Z4058,Z526,Z526⟩,(R u37 (R u1 Z1666 1) 37),(R u128 Z2481 128),Z3373⟩,⟨⟨Z758,(R Z4137 u60 60),Z758,Z758⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2682 84),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,(R (R Z2191 u44 44) u59 59),Z2869⟩,⟨⟨(R u1 Z392 1),Z3949,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2361,Z3211⟩,⟨⟨Z594,Z4074,Z594,Z594⟩,Z1734,Z2537,Z3433⟩,⟨⟨Z780,(R Z4159 u60 60),Z780,Z780⟩,(R u101 Z1937 101),(R u37 Z2716 37),Z3654⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1124,Z2254,(R u121 Z2936 121)⟩,⟨⟨Z447,Z3969,Z447,Z447⟩,(R Z1499 u95 95),Z2385,(R u128 Z3301 128)⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,Z1765,(R Z2588 u122 122),Z3489⟩,⟨(R u1 Z821 1),Z2025,Z2766,Z3707⟩⟩,⟨⟨⟨Z290,Z3908,Z290,Z290⟩,(R u71 Z1174 71),Z2276,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z481,Z4008,Z481,Z481⟩,(R u31 (R u27 Z1558 27) 31),Z2432,Z3322⟩,⟨⟨Z703,Z4113,Z703,Z703⟩,(R Z1843 u44 44),Z2643,Z3563⟩,⟨(R u84 Z891 84),(R u57 Z2074 57),Z2792,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 (R u84 Z1010 84) 92),Z2148,Z2834⟩,⟨⟨(R u7 Z342 7),(R Z3934 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1223,Z2341,Z3158⟩,⟨⟨Z546,(R Z4062 u60 60),Z546,Z546⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2493 57),Z3385⟩,⟨⟨Z765,Z4143,Z765,Z765⟩,(R u37 Z1908 37),(R u84 Z2686 84),Z3617⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,(R Z1070 u69 69),Z2197,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3954,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u84 Z1438 84) 92),Z2367,(R u128 Z3245 128)⟩,⟨⟨(R Z623 u5 5),Z4078,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1750,Z2547,Z3439⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R u101 Z1941 101),(R u101 Z2736 101),Z3663⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3879,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1128,Z2259,(R u121 Z2940 121)⟩,⟨⟨(R u26 Z454 26),Z3973,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1534,Z2394,(R u128 Z3305 128)⟩,⟨⟨Z680,(R Z4098 u60 60),Z680,Z680⟩,Z1791,(R Z2593 u122 122),Z3501⟩,⟨(R u65 Z849 65),Z2031,Z2770,Z3713⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3913,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1186,(R u37 Z2287 37),Z3105⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,(R u31 (R u27 Z1565 27) 31),Z2439,Z3327⟩,⟨⟨(R u7 Z714 7),Z4118,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1868,Z2648,Z3569⟩,⟨(R u84 Z903 84),Z2086,Z2797,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),(R u121 Z2106 121),Z2803⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1202,(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,(R u31 Z1577 31),(R (R Z2460 u44 44) u64 64),Z3337⟩,⟨⟨(R u71 Z733 71),Z4128,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 Z1889 101),Z2675,Z3577⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1030,Z2161,Z2850⟩,⟨⟨(R u71 Z363 71),Z3939,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1280 121),Z2346,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4067,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1723,Z2511,Z3403⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,(R u37 Z1914 37),(R u84 Z2691 84),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1098 u30 30),Z2220,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z427 65),Z3959,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1490,Z2374,(R u128 Z3294 128)⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,Z1755,Z2557,Z3449⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z2754,Z3677⟩⟩,⟨⟨⟨Z189,Z3895,Z189,Z189⟩,(R u31 (R u7 Z1143 7) 31),Z2264,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u26 Z460 26),Z3978,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1542,Z2411,(R u128 Z3310 128)⟩,⟨⟨Z696,Z4103,Z696,Z696⟩,Z1818,(R Z2616 u59 59),Z3525⟩,⟨Z864,Z2055,Z2781,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z947 84),Z2135,Z2811⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,Z1210,Z2329,(R u121 Z3137 121)⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,(R u128 (R u92 Z1651 92) 128),(R u128 Z2471 128),Z3353⟩,⟨⟨(R u71 Z746 71),Z4132,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1898 101),Z2679,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,(R Z2168 u122 122),Z2863⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2354,(R u128 Z3199 128)⟩,⟨⟨(R u92 Z586 92),Z4071,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1728,(R u121 Z2525 121),Z3415⟩,⟨⟨Z776,(R Z4155 u60 60),Z776,Z776⟩,(R u101 Z1933 101),Z2700,Z3651⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1107,Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u26 Z443 26),Z3966,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1496 u95 95),Z2379,(R u128 Z3298 128)⟩,⟨⟨Z644,Z4089,Z644,Z644⟩,Z1760,(R Z2565 u58 58),Z3469⟩,⟨Z811,Z2011,Z2762,Z3701⟩⟩,⟨⟨⟨Z285,Z3901,Z285,Z285⟩,(R u71 Z1165 71),Z2269,(R u121 Z3036 121)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R u31 (R u27 Z1554 27) 31),Z2424,Z3317⟩,⟨⟨Z700,Z4110,Z700,Z700⟩,Z1837,Z2632,Z3545⟩,⟨(R u26 Z882 26),Z2064,Z2788,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1001 84) 92),(R Z2142 u58 58),Z2830⟩,⟨⟨(R u7 Z339 7),Z3931,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1220 84),Z2335,(R u121 Z3144 121)⟩,⟨⟨(R Z540 u91 91),Z4059,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2483,Z3375⟩,⟨⟨Z759,Z4138,Z759,Z759⟩,Z1905,(R u84 Z2683 84),Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,(R (R Z2193 u44 44) u59 59),Z2875⟩,⟨⟨(R u1 Z396 1),Z3951,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u31 (R u27 Z1358 27) 31),Z2362,(R u31 Z3231 31)⟩,⟨⟨Z599,Z4075,Z599,Z599⟩,Z1735,Z2541,Z3434⟩,⟨⟨Z782,Z4160,Z782,Z782⟩,(R u101 Z1938 101),Z2722,Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3876,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1125,Z2255,(R u121 Z2937 121)⟩,⟨⟨(R u26 Z450 26),Z3970,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1528,Z2388,(R u128 Z3302 128)⟩,⟨⟨(R Z675 u30 30),Z4095,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1773,(R Z2589 u122 122),Z3491⟩,⟨(R u1 Z823 1),Z2028,Z2767,Z3708⟩⟩,⟨⟨⟨Z293,Z3909,Z293,Z293⟩,(R Z1177 u95 95),(R u37 Z2278 37),(R u128 Z3095 128)⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,(R u31 (R u27 Z1559 27) 31),Z2433,Z3323⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,Z1853,Z2644,Z3564⟩,⟨(R u84 Z894 84),(R u57 Z2076 57),Z2793,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u84 Z1011 84) 92),Z2150,Z2837⟩,⟨⟨(R u7 Z343 7),Z3935,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1225 84),Z2342,Z3166⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2497 57),Z3386⟩,⟨⟨Z768,(R Z4144 u60 60),Z768,Z768⟩,(R u37 Z1909 37),Z2687,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2209,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3955,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u84 Z1440 84) 92),Z2368,(R Z3263 u95 95)⟩,⟨⟨(R Z625 u5 5),Z4079,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1751,Z2548,Z3441⟩,⟨⟨Z795,Z4164,Z795,Z795⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101),Z3665⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1135 7),Z2260,(R u121 Z2941 121)⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,Z1535,Z2401,(R u128 Z3306 128)⟩,⟨⟨Z681,Z4099,Z681,Z681⟩,Z1799,Z2594,Z3505⟩,⟨(R u65 Z851 65),Z2033,Z2771,Z3715⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3914,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1191,(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨Z494,(R Z4014 u60 60),Z494,Z494⟩,(R u31 (R u27 Z1566 27) 31),Z2444,Z3328⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4120,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1869,Z2650,Z3570⟩,⟨(R u84 Z906 84),(R u121 Z2093 121),Z2798,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485736 ok2485736)
