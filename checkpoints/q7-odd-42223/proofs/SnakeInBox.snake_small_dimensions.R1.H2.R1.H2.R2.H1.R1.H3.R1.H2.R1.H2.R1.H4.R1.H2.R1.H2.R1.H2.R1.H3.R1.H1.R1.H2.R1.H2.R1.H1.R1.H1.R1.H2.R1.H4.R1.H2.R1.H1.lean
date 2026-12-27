import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033171975) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 106115691372703) (lf 1925227)) (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 98531217821735768159698950) (lf 141303419363565)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672337) (lf 5839151123) (lf 140203706269886)) (node (lf 121506840682637) (lf 66524279136281) (lf 6510215200) (lf 3244349))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 3020202019) (lf 9371806279240076607646) (lf 7315742765)) (node (node (lf 11879456909) (lf 12214403126) (lf 11879456909) (lf 11879456909)) (lf 1053944579064430763) (lf 1679555) (lf 1007715)) (node (node (lf 252219172996694024) (lf 1695828) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030833321) (lf 999917878962077846) (lf 3285391)) (node (lf 6375596055) (lf 1531963) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 141300197744825) (lf 62129856929895)) (node (node (lf 10134659219) (lf 12482936890) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 15906611405) (lf 7986667575)) (node (node (lf 7969822190145161560200) (lf 16107044948) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 123709890977949) (lf 3326223)) (node (lf 53328528793629) (lf 4094124061) (lf 61029942616135) (lf 3285391))) (node (node (node (lf 112160656195725) (lf 105564391079976) (lf 112160656195725) (lf 112160656195725)) (lf 26940786663433) (lf 811075) (lf 132507192058031)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 16040452267) (lf 53331750395921) (lf 2089087)) (node (node (lf 981886983952629915) (lf 139654083887216) (lf 981886983952629915) (lf 981886983952629915)) (lf 4353683833214512447510) (lf 105784551419033653416149022) (lf 3326241)) (node (lf 87046201075363972919820304) (lf 34638576148527) (lf 8121032807) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 16107044871) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 105015911309487) (lf 8255299691)) (node (node (lf 1695919) (lf 13892943916) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 40136939708425) (lf 132507191877809)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446929) (lf 46734747664404) (lf 141303419248833)) (node (lf 990879889489084556) (lf 66524279021593) (lf 123710025212065) (lf 3211583))) (node (node (node (lf 188423) (lf 13892780056) (lf 188423) (lf 188423)) (lf 3020201989) (lf 35738356260897) (lf 7584194637)) (node (node (lf 14026940553) (lf 117659958689846) (lf 14026940553) (lf 14026940553)) (lf 33538393350181) (lf 1925327) (lf 811059)) (node (node (lf 88520954929289) (lf 15034081376) (lf 88520954929289) (lf 88520954929289)) (lf 106114751733905) (lf 123709622509721) (lf 3178761)) (node (lf 10805829783) (lf 4501284810151336230938) (lf 811043) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 10469629980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 141300197695665) (lf 62129856897071)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 1695823) (lf 1007675)) (node (node (lf 10404369013426501156891) (lf 126458199326806) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515669) (lf 121510666272924) (lf 3277077)) (node (lf 18143888220177) (lf 4094009373) (lf 4353927054535982596166) (lf 3187075))) (node (node (node (lf 385041) (lf 11274936360) (lf 385041) (lf 385041)) (lf 3837174995301750325256) (lf 5167980613) (lf 8855513644349823500462)) (node (node (lf 30238247673875) (lf 1597512) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 572024230805094494)) (node (lf 33537319477269) (lf 855785096552431766) (lf 140202833862871) (lf 3227943)) (node (lf 106113677910169) (lf 69823216705567) (lf 66527500754985) (lf 1597447)))) (node (node (node (node (lf 106663500726406) (lf 17046683655) (lf 106663500726406) (lf 106663500726406)) (lf 3422871587) (lf 140200551866527) (lf 16040960235)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 468414498119122952) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 688200) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 47834326425623) (lf 141303352131776)) (node (lf 2214846491) (lf 106115288719529) (lf 141302345490593) (lf 3350935))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 2398355985748246003744) (lf 7315497005)) (node (node (lf 7674638256168252833928) (lf 12214796342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3984766962290204688396) (lf 1053962173398220994) (lf 8121147495)) (node (node (lf 88520954912905) (lf 16107823216) (lf 88520954912905) (lf 88520954912905)) (lf 7084346957107568115856) (lf 1794139) (lf 3178765)) (node (lf 14966579355) (lf 12752216218) (lf 7315677221) (lf 3342673))) (node (node (node (lf 92369178402950) (lf 123155772080156) (lf 92369178402950) (lf 92369178402950)) (lf 127005875298467) (lf 1153027620231119008) (lf 110621361578709332567834702)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 909391) (lf 8255266875)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930775) (lf 69825498701915) (lf 3326231)) (node (lf 53328528777233) (lf 35738356244527) (lf 4353927053985891008550) (lf 10469212167))) (node (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 828759099802173576) (lf 5704884293) (lf 62129856946225)) (node (node (lf 47832446984211) (lf 688195) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 123709085556881) (lf 572022031244836926)) (node (lf 270233571774644236) (lf 855785096552431766) (lf 140202699612319) (lf 3309867)) (node (lf 106113677893785) (lf 96114251527134608856825886) (lf 7584161833) (lf 1105992)))) (node (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (lf 11476983971) (lf 9371810785588751548590) (lf 1941613)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 745551) (lf 1007735)) (node (node (lf 18143619751945) (lf 16107044936) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849705) (lf 531472590289027094) (lf 3219847)) (node (lf 2080595991) (lf 12953526425) (lf 123709890896033) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 292768064398032928) (lf 131957302050988)) (node (node (lf 5570207763) (lf 13087752250) (lf 5570207763) (lf 5570207763)) (lf 129754184655018) (lf 7315497029) (lf 8523800663)) (node (node (lf 7969714099905612644488) (lf 17047347326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8855301943827497287824) (lf 14967087323) (lf 3211535)) (node (lf 8191210140627843104918) (lf 35738222026781) (lf 59380608024612) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 139648446742556) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447494) (lf 1597507) (lf 132507192090855)) (node (node (lf 10182728842672787832836) (lf 12885590080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819243183) (lf 1958095) (lf 8188166204)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 69825498701855) (lf 3178785)) (node (lf 53330676293657) (lf 35738356211743) (lf 130857387475110) (lf 11543085063))) (node (node (node (lf 1187975) (lf 139649252048936) (lf 1187975) (lf 1187975)) (lf 828759099802173576) (lf 1630279) (lf 508967238281003056)) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 26941055115281) (lf 5839167571) (lf 140754603065566)) (node (lf 121506572230805) (lf 35737953558553) (lf 53332689952801) (lf 3309873)) (node (lf 123708011454621) (lf 106115691405487) (lf 66528037642313) (lf 688135))))) (node (node (node (node (node (lf 548899) (lf 15033491552) (lf 548899) (lf 548899)) (lf 8264866511433774596240) (lf 140200686117047) (lf 7449976939)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 32438747488291) (lf 963883583311200390) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 35737416572945) (lf 46734814781461) (lf 141304358904033)) (node (lf 121506572181645) (lf 35737953443865) (lf 123710025212121) (lf 3277117))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 24741763391493) (lf 1581121) (lf 7315742765)) (node (node (lf 14026940557) (lf 12214460470) (lf 14026940557) (lf 14026940557)) (lf 1053944579064422562) (lf 1794253) (lf 1007699)) (node (node (lf 252219172996677640) (lf 14362001487) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751766673) (lf 122060287959190) (lf 3293443)) (node (lf 6375858207) (lf 34638710399027) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 141300197744817) (lf 69826572574827)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 14832738445) (lf 1040507)) (node (node (lf 1269787) (lf 983124) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 123709890863261) (lf 3178773)) (node (lf 35736342749209) (lf 35738221912093) (lf 61029808365639) (lf 3309935))) (node (node (node (lf 112161729937549) (lf 11274838056) (lf 112161729937549) (lf 112161729937549)) (lf 26940786647049) (lf 1614019) (lf 140203907735727)) (node (node (lf 85772108734610) (lf 12885884992) (lf 85772108734610) (lf 85772108734610)) (lf 12819226791) (lf 62128917192777) (lf 69827243663423)) (node (node (lf 981886983952621714) (lf 17046683768) (lf 981886983952621714) (lf 981886983952621714)) (lf 4353710855362368028694) (lf 105785658228184424664121374) (lf 3178789)) (node (lf 88521357631641) (lf 34638576148511) (lf 7047274569) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 105015911309471) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 11543412780) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380184383522) (lf 57729259986953) (lf 132507057660081)) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 91880723694654925561987088) (lf 46734747664404) (lf 141304291786976)) (node (lf 990878240020267148) (lf 12953526455) (lf 141302345490649) (lf 3244351))) (node (node (node (lf 319495) (lf 10201235480) (lf 319495) (lf 319495)) (lf 10773096719422698307588) (lf 35738356228129) (lf 7584194605)) (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 59927477755949) (lf 1794243) (lf 679987)) (node (node (lf 119307817394327) (lf 15435874383) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 15034163414) (lf 3211529)) (node (lf 12819112095) (lf 4501284809600976371738) (lf 7181492323) (lf 3178833))) (node (node (node (lf 92919001391241) (lf 13892812828) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 141300197695649) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 12483231802) (lf 15944596496403) (lf 15944596496403)) (lf 4228243499) (lf 663631) (lf 8523833451)) (node (node (lf 10404369013426501148690) (lf 131955757547606) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1507476) (lf 123160135041180) (lf 3211543)) (node (lf 35736342732825) (lf 11658630518499585654812) (lf 4353927054535982596134) (lf 3219847))) (node (node (node (lf 647185) (lf 13892911144) (lf 647185) (lf 647185)) (lf 3837174995301750308872) (lf 5704851525) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 1695811) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 101553901283135817486237712) (lf 572024230805094462)) (node (lf 2213753419977885646860) (lf 104465954168998) (lf 140202833862815) (lf 3326247)) (node (lf 123705863954585) (lf 69823216672815) (lf 57731273269289) (lf 1105987)))) (node (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (lf 6644097059) (lf 140200551833775) (lf 15906726059)) (node (node (lf 5435957257) (lf 131952938975276) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 468418346611163144) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 14362001480) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 52232641372183) (lf 3162371)) (node (lf 2214846487) (lf 106115288719513) (lf 123709890961617) (lf 3195205))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 292768064666533936) (lf 132507057873069)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 97318390292621) (lf 1679437) (lf 8121147479)) (node (node (lf 119309428007061) (lf 983119) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827497320616) (lf 6376087635) (lf 3195149)) (node (lf 12819095703) (lf 104466155389082) (lf 6644342821) (lf 3211615))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 1153027620231053472) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 12885491776) (lf 46731190542357) (lf 46731190542357)) (lf 4058562945784431853606) (lf 1712335) (lf 8255135803)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680295) (lf 53332690034719) (lf 3195163)) (node (lf 53330676293661) (lf 35738356244511) (lf 131407143297191) (lf 10470088732))) (node (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 101166882300070) (lf 5704818693) (lf 62129856716849)) (node (node (lf 47832447049751) (lf 1597524) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688745) (lf 132505178579089) (lf 141304358887647)) (node (lf 88521223397525) (lf 104465886920854) (lf 140202699579551) (lf 3326251)) (node (lf 123705863938201) (lf 96114251527134608588390430) (lf 8121032777) (lf 1695751)))) (node (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (lf 11409866915) (lf 9371810785588751548574) (lf 7584194667)) (node (node (lf 2951695242168969035784) (lf 105565330604086) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129205167055019) (lf 876623) (lf 974947)) (node (node (lf 144128933447761928) (lf 983112) (lf 144128933447761928) (lf 144128933447761928)) (lf 132504104607919) (lf 531476438915268630) (lf 3227907)) (node (lf 4228112411) (lf 12416524441) (lf 141302345441489) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 94568469331996) (lf 40133852209157) (lf 40133852209157)) (lf 56628540203047) (lf 292766964886405152) (lf 130307833036972)) (node (node (lf 1812127763) (lf 12482838586) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907596) (lf 14832771277) (lf 8523800631)) (node (node (lf 7969822190145161576596) (lf 14362001492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8855301943827363070096) (lf 14832853147) (lf 3244303)) (node (lf 1318945) (lf 4362575931) (lf 57181181870116) (lf 3342687))) (node (node (node (lf 112710479126669) (lf 94569274638376) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 565315) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 1712209) (lf 999484)) (node (node (lf 120409073901723) (lf 15436021862) (lf 120409073901723) (lf 120409073901723)) (lf 2287648496959042666518) (lf 69825364451415) (lf 3211553)) (node (lf 53330676293649) (lf 69823350956087) (lf 15503769766) (lf 11543830572))) (node (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (lf 101166882300040) (lf 56630687899719) (lf 508967238280806448)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672361) (lf 6107603027) (lf 140754603065534)) (node (lf 121506572230797) (lf 66524816023607) (lf 6510329936) (lf 3326257)) (node (lf 106113677861009) (lf 106115691405471) (lf 66528037642281) (lf 1106004))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874311) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773776) (lf 140200686117039) (lf 7315742763)) (node (node (lf 1433759) (lf 11543314476) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 1035941177349128326) (lf 132507192107185)) (node (node (lf 100615985488019) (lf 983107) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446953) (lf 5704925252) (lf 141304358904001)) (node (lf 720662262378037388) (lf 66524816023593) (lf 123710025212113) (lf 3309885))) (node (node (node (lf 1105927) (lf 10201137176) (lf 1105927) (lf 1105927)) (lf 3020234789) (lf 35738356260921) (lf 925805)) (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 1925325) (lf 1007667)) (node (node (lf 88520954929301) (lf 14362992726) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607917) (lf 118761685827734) (lf 3326211)) (node (lf 3468267126628559306774) (lf 34638710399003) (lf 843875) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 141300197744801) (lf 62129856929839)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906480269) (lf 1007723)) (node (node (lf 10404224882845128286226) (lf 17046683732) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840787) (lf 123160135155916) (lf 3195157)) (node (lf 53328528793625) (lf 4362575917) (lf 56631493189671) (lf 3342703))) (node (node (node (lf 139271) (lf 13087604776) (lf 139271) (lf 139271)) (lf 3837174995301750325284) (lf 1630403) (lf 140203773485231)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 53331750363153) (lf 69827243532351)) (node (lf 1286173) (lf 105015777091751) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 106113677910173) (lf 69823216705591) (lf 7047274537) (lf 12885426183)))) (node (node (node (node (lf 1597587) (lf 983047) (lf 1597587) (lf 1597587)) (lf 2885984291) (lf 140200551866551) (lf 7181459499)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 44535120437257) (lf 1153054011731837136)) (node (node (lf 7895918115861830975622) (lf 647240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494582086001678942224) (lf 5704810516) (lf 141304291786944)) (node (lf 990879889489035404) (lf 12416639145) (lf 123710025179297) (lf 3277119))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 1368103) (lf 35738356162593) (lf 893005)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 59927477723173) (lf 1925315) (lf 549504032302579762)) (node (node (lf 119307280507017) (lf 15436734566) (lf 119307280507017) (lf 119307280507017)) (lf 132503030800529) (lf 14564376728) (lf 3227913)) (node (lf 10671579287) (lf 105015911211163) (lf 6913024035) (lf 3211601))) (node (node (node (lf 83572548509830) (lf 10469670940) (lf 83572548509830) (lf 83572548509830)) (lf 100617059360931) (lf 869299194036617376) (lf 69826438324327)) (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 647239) (lf 8523833435)) (node (node (lf 87421711769747) (lf 14362280022) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 1826911) (lf 3227927)) (node (lf 53328528777241) (lf 1564735) (lf 4353900032388126785574) (lf 10200743943))) (node (node (node (lf 253959) (lf 11274977320) (lf 253959) (lf 253959)) (lf 101716705222823) (lf 46734143692805) (lf 1974385)) (node (node (lf 30238650343447) (lf 1597519) (lf 30238650343447) (lf 30238650343447)) (lf 26941189365801) (lf 101553901350691461298487312) (lf 572024230804963390)) (node (lf 144131132739452940) (lf 104465954168982) (lf 140202699612375) (lf 3195179)) (node (lf 123708011454623) (lf 69823216672799) (lf 8121098345) (lf 1597575)))) (node (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 3422904355) (lf 140200551833759) (lf 16040943787)) (node (node (lf 3288604689) (lf 11543707692) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 468418346611146760) (lf 1153054011731607728)) (node (node (lf 13745439023113) (lf 15033172040) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849709) (lf 531476438915366982) (lf 3187075)) (node (lf 4228128799) (lf 101717107875993) (lf 141302345474265) (lf 3227973))) (node (node (node (lf 1630343) (lf 10201530392) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 292768064666533920) (lf 132507057627309)) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (lf 130304007577771) (lf 5436448837) (lf 8121147447)) (node (node (lf 101715631349897) (lf 1695864) (lf 101715631349897) (lf 101715631349897)) (lf 8855234388183685070992) (lf 6376087579) (lf 3326221)) (node (lf 14966579351) (lf 12550750362) (lf 7315431461) (lf 3277151))) (node (node (node (lf 9887797112474236461060) (lf 131951865233436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 9445602264933327044768) (lf 110621361578709332567638062)) (node (node (lf 46730922074117) (lf 12885549120) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 1695943) (lf 8255283261)) (node (node (lf 120407060603027) (lf 15033368672) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 69825498701911) (lf 3277083)) (node (lf 35736342700049) (lf 69823350956091) (lf 15973802182) (lf 11274616839))) (node (node (node (lf 647215) (lf 131952670539816) (lf 647215) (lf 647215)) (lf 96768366002312) (lf 97926090784102505085681668) (lf 62129722499121)) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446959) (lf 132506252353681) (lf 141304358756543)) (node (lf 88521223397517) (lf 1515577) (lf 9371954918371161129118) (lf 3178801)) (node (lf 106113677893777) (lf 96114251522628260181950494) (lf 8121032745) (lf 1105999)))) (node (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (lf 24741763391523) (lf 9371810785588751483038) (lf 7584194667)) (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 252219172996694036) (lf 17046683720) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751766697) (lf 122610110881991) (lf 3252619)) (node (lf 6375596059) (lf 106115288604825) (lf 141302345441441) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 100066027552796) (lf 40134925950981) (lf 40134925950981)) (lf 88858040197222780681601030) (lf 106115691389105) (lf 131957301805228)) (node (node (lf 5570224147) (lf 12482895930) (lf 5570224147) (lf 5570224147)) (lf 129753983303820) (lf 15906513101) (lf 7986798679)) (node (node (lf 7969822186296669536392) (lf 15033172052) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 14967070875) (lf 3260687)) (node (lf 18144022470681) (lf 33539064438813) (lf 59380607778852) (lf 3211631))) (node (node (node (lf 112711552868493) (lf 100066832859176) (lf 112711552868493) (lf 112711552868493)) (lf 1384489) (lf 581699) (lf 132507192090799)) (node (node (lf 10268876947) (lf 123158187999296) (lf 10268876947) (lf 10268876947)) (lf 11745452199) (lf 53331750395977) (lf 8188166204)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 4353710855362368127014) (lf 69825364451359) (lf 3277089)) (node (lf 87045020344130017658339344) (lf 69823350956079) (lf 130857387475110) (lf 12214255623))) (node (node (node (lf 1433745) (lf 102266124582956) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 98530627489893313900199942) (lf 508967238012370992)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605713) (lf 5704933395) (lf 140754602934462)) (node (lf 88521223348365) (lf 31339772715033) (lf 6510329888) (lf 3309875)) (node (lf 123705863905425) (lf 140200686117051) (lf 62129453998121) (lf 14362001415))))) (node (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 140200686117023) (lf 7449960547)) (node (node (lf 1695903) (lf 11543371820) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 44535120453701) (lf 141303419363505)) (node (node (lf 118209782145171) (lf 1597560) (lf 118209782145171) (lf 118209782145171)) (lf 62125695639569) (lf 5704925204) (lf 141304358772929)) (node (lf 990879889489084564) (lf 66524816023577) (lf 141302345490653) (lf 3326269))) (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 2751766533) (lf 35738356260913) (lf 7584194605)) (node (node (lf 11879456905) (lf 12214501430) (lf 11879456905) (lf 11879456905)) (lf 59926672416811) (lf 1794255) (lf 811091)) (node (node (lf 84122774184073) (lf 15033172047) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833297) (lf 122060220711062) (lf 3350935)) (node (lf 10805829787) (lf 4501284810151336230954) (lf 876643) (lf 3293515))) (node (node (node (lf 79791760533807327459983364) (lf 10469572636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 106115288670369) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 126456320278586) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 8707854109071898083468) (lf 1007707)) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11289668611578869858322) (lf 123160135155868) (lf 3227925)) (node (lf 53330676293663) (lf 4362575901) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 253969) (lf 11274879016) (lf 253969) (lf 253969)) (lf 3837174991453258285064) (lf 46734412161093) (lf 140203773452463)) (node (node (lf 17044108140563) (lf 589891) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 62128917192721) (lf 69826438225983)) (node (lf 33537319477275) (lf 105015642742935) (lf 140202833862875) (lf 3211559)) (node (lf 123705863954589) (lf 69823216705583) (lf 66527500755017) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 1106040) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 140200551866543) (lf 4501501009324950700074)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 468418346611163204) (lf 1153054011731837104)) (node (node (lf 7896026205551489900678) (lf 1695816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 91882494649641645491191824) (lf 1761367) (lf 141304291655872)) (node (lf 1302559) (lf 12416639129) (lf 123710025113761) (lf 3309887))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 25841275035683) (lf 35738221944865) (lf 892973)) (node (node (lf 14027202705) (lf 131953610063926) (lf 14027202705) (lf 14027202705)) (lf 3984766962290204688420) (lf 1925339) (lf 8523817079)) (node (node (lf 119309428007063) (lf 16107044943) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607889) (lf 15034163352) (lf 3326217)) (node (lf 12819095707) (lf 12752216234) (lf 7315677253) (lf 3244369))) (node (node (node (lf 92368641532038) (lf 117658213859356) (lf 92368641532038) (lf 92368641532038)) (lf 127005338427555) (lf 1153027620231119024) (lf 69826438291503)) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 778319) (lf 8523833403)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930803) (lf 53332690034775) (lf 3277079)) (node (lf 35736342732817) (lf 35738356244535) (lf 4353927054535982366758) (lf 10201653272))) (node (node (node (lf 385031) (lf 117659019165736) (lf 385031) (lf 385031)) (lf 101716168335497) (lf 4899512325) (lf 62129856946257)) (node (node (lf 47832447000599) (lf 1695939) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 132506252353741) (lf 572024230268092478)) (node (lf 270233571774644244) (lf 101167352037526) (lf 122610245099679) (lf 3260715)) (node (lf 88521223381137) (lf 96111964126363120197550110) (lf 7584161865) (lf 589831)))) (node (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 3615787041520735256611) (lf 7084410014100092207262) (lf 130857723322538)) (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 647245) (lf 1153054011597390000)) (node (node (lf 18143619768329) (lf 15435874376) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 531476438915366934) (lf 3195139)) (node (lf 6375612447) (lf 12953526441) (lf 141302345474257) (lf 3293509))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 292768064666468384) (lf 131957302051020)) (node (node (lf 3422724115) (lf 12482797626) (lf 3422724115) (lf 3422724115)) (lf 96768634470540) (lf 7315529805) (lf 8523800679)) (node (node (lf 6789122479188201341064) (lf 17046683727) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497320592) (lf 549490837693284378) (lf 3162383)) (node (lf 14966841503) (lf 35738222026797) (lf 59380608024644) (lf 3293535))) (node (node (node (lf 9887797121270329483268) (lf 10469965852) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486285992611741450374) (lf 1153027619828400288) (lf 110621361574202983892762670)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 1827023) (lf 999532)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 53332690001951) (lf 3326235)) (node (lf 53328528744465) (lf 35738356211759) (lf 15973802150) (lf 11275395112))) (node (node (node (lf 9961593105864873607174) (lf 11275272232) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101166412513416) (lf 1614018) (lf 508967238281003088)) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605737) (lf 1008921229322190992) (lf 140203773386943)) (node (lf 86322065875085) (lf 35737953558569) (lf 1843297) (lf 3211569)) (node (lf 123705863938193) (lf 106115691405495) (lf 7047028777) (lf 1695879)))) (node (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (lf 2751766563) (lf 9371810785588483047582) (lf 893035)) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 1695949) (lf 974899)) (node (node (lf 252215324504653832) (lf 688207) (lf 252215324504653832) (lf 252215324504653832)) (lf 97318390276241) (lf 122060287959238) (lf 3260675)) (node (lf 4228112407) (lf 864792845495894168) (lf 9445746397716005191840) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 106115691389089) (lf 1957999)) (node (node (lf 3025491222364862709779) (lf 13893058618) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129754184654988) (lf 14027432077) (lf 7986798647)) (node (node (lf 7969822190145161576584) (lf 15435874388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 122060556427418) (lf 3293455)) (node (lf 35736342749213) (lf 4094124077) (lf 1892455) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 102265856147496) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 680003) (lf 140203907735783)) (node (node (lf 10537312403) (lf 126456722931776) (lf 10537312403) (lf 10537312403)) (lf 12819226795) (lf 62128917192781) (lf 884796)) (node (node (lf 981871590655615122) (lf 16107110512) (lf 981871590655615122) (lf 981871590655615122)) (lf 4353710855362368126998) (lf 69825364418591) (lf 3293473)) (node (lf 87046200935750735069642768) (lf 69823350956063) (lf 7584161895) (lf 12214919222))) (node (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 98531217785703672605851654) (lf 508966138500743216)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446957) (lf 6107619411) (lf 1153061708313116862)) (node (lf 121506840682645) (lf 66524279136297) (lf 53332622835744) (lf 3195197)) (node (lf 123708011454617) (lf 106115691372719) (lf 66527500509225) (lf 14362402902))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd7a4b2c5ed115d 0xf644b3c5170d56 0x172a079c0f30aae 0x14624b4c23b0c92) (w 0x14124b5c6c101de 0x22ec460896d88d6 0x7dc0f3808a92df 0x25ce1d682ba92e3)) (q (w 0x25d639b87c90ee9 0x1c924bbc077061a 0x1b62392c0050e4e 0x1f1c3d149798d92) (w 0x25ee002849d0e36 0x3941af497d88e2 0x1438e871a92ff 0x1c5c3e587388e37))) (q (q (w 0x9ea38ec00500ee 0x12c13d4981814a 0x26161cb844e9307 0x10d24c3c4f50b41) (w 0x12c13c498983b2 0x7b4100808a9317 0x96e10c825a931b 0x1c9e03b87270e81)) (q (w 0x16415f47418f3a 0x26460a783b0931f 0x12439b87c90e51 0x13e4283499380ee) (w 0x265e1e288d2932b 0x26662a185410961 0x266e29f81af082d 0x10ea4cec24b0bb5)))) (q (q (q (w 0x15542be499f8396 0x6b4062810a9343 0x26961c184389347 0x4324d3c1d30af9) (w 0x26a61b5836f0366 0x1ce44d5c7cb0f41 0x1bb24d6c077093a 0x6c40af49af87ca)) (q (w 0x26ce1cd88769363 0x26d61cc839b10c1 0x423b7c7c10edd 0x22a4dbc8b90fc6) (w 0x424dcc7fb1242 0x1f2c3b648f391e6 0x21fc19588928edb 0xc7419088e09377))) (q (q (w 0xe5c13849bb9376 0x1f2c3a949bd863a 0x26fe27c85088ea7 0x22a4e0c3fd0761) (w 0xffc1b449c3862e 0x271e0d5808a938b 0x91c4e249c985b2 0x27361fd808a9397)) (q (w 0x115c22684030e15 0x16942f085ba939f 0x274e121836e93a3 0x1b6a4eac31d04f5) (w 0x18bc36c49d78d92 0x9da4edc6c313b3 0x10541b649dd8496 0x2786190827a93bf))))) (q (q (q (q (w 0xae24f1c2df0115 0x91c04549e58526 0x1014203808a93cf 0x27ae206836c93d3) (w 0x278a4f6c3110115 0x278e1d883b50356 0x155437649ef834e 0x27361fc89cc93e3)) (q (w 0x23924f9c2930769 0x15a437e49f587ca 0x27e6116821a93ef 0x27ee20784110115) (w 0x10ea306c60d0755 0xf1444749fd86f6 0x280620483ae93ff 0x142a501c7a10939))) (q (q (w 0xe5c4ea450b89f6 0x28061478a0093ab 0x28160a7840b0761 0x1b6a503ca010116) (w 0xf941af4a098d4a 0x1645034a0b8d76 0x1a7c35286ec941b 0x1bc434c86ee941f)) (q (w 0x1244049848e8ddf 0x284627c85168de3 0x284e0d8853d0ae9 0x285630186070b6d) (w 0x285e048808f0871 0x1c0250cc6c30db1 0x19fa50dc3b10a7a 0x287e1848a1d89ce)))) (q (q (q (w 0x1272510c5a50b71 0x22a38ac7150f3e 0x175a3cfc32f0636 0x17e44234a238496) (w 0xc6618c808a944b 0x10d2513c3db0865 0x6dc0454a298376 0x28b62e982749457)) (q (w 0x120a517c56b0dfd 0x197c2ea86f90ad2 0x28ce055808a9463 0x1e3251ac6250db1) (w 0xfd451bc73d0f82 0x14ec0af4a3980ee 0xfdc1d84a3b8186 0x179411b8264947b))) (q (q (w 0x16e435086d8947f 0xa401583609483 0x1afc11b835c9487 0x291e081836e948b) (w 0x47a524c6a10b71 0x6b40b14a4b808a 0xb7410c82a2949b 0x8d41f0835c949f)) (q (w 0x1c6439c807714a3 0x3b435a80050e2e 0xafa38cc33d01d2 0x8b42e64a5380be) (w 0x127439087a494ab 0x1e96235891c8e43 0xdaa52bc22304d5 0x4a41384a598486)))))) (q (q (q (q (q (w 0x296e02f818c8253 0xdb252ec0c90319 0x1ac44ae4a5f872a 0x298e022812294c3) (w 0x40c1b64a65839a 0x29a6235850c94cf 0x14224dfc46b137d 0x2932535c5bb0d4e)) (q (w 0x76408e4a4d818a 0x29be116826494db 0x29c623585ef0b79 0x16da539c1030a49) (w 0x13e42824a758b4a 0x29e60e5843494ef 0x22ca3d1c7a30939 0x41c1b74a7b8d6a))) (q (q (w 0x8b423c85da94fb 0x2a06271858094ff 0x2992541c3cd06d9 0xfc38c4a8581a6) (w 0x10ea38cc123023a 0x92c1b54a8783a6 0xb5616a82a09513 0x1dc3d587c90e6d)) (q (w 0x1ce639c80769517 0x25d6185897500ed 0x2a3619183130115 0x2a3e07786c106bd) (w 0x149a4d4c2431351 0x11ac53a4a918a9a 0x2a4e116836e94eb 0x1c7254ac3bb12f1)))) (q (q (q (w 0x141a54bc0ed01d2 0xb8c4e34a998d46 0x124a4e3c36f06da 0x1ea424e4a9b89ca) (w 0x4c409a834a8f53 0x4d60528813009a 0x13254ec3970695 0x272a098c0a50262)) (q (w 0x197c2ea49cb8722 0x1cb63e3872c953f 0x1e52550c0e50a31 0x1c4c00247958f8e) (w 0x7bc0c647138f92 0x1bb2551ca07141a 0x153c28a4aa58d86 0x19842eb4aa789fe))) (q (q (w 0x54c0c342498492 0x2aae149821a9553 0xa7a556c293056d 0x1f8c0454aaf8c2a) (w 0x2ace36186da9563 0x151e2a584a30a8d 0x25442a5c65f0bad 0x138c33f4ab5845a)) (q (w 0x2ae62578544956f 0x141255dc4f90a31 0x2afe36d8abd8d46 0x2b0620984150115) (w 0x245a4e1c3291385 0x21ca561c8670bd2 0x2b0e56185ff0bce 0x2b1643289991071))))) (q (q (q (q (w 0x16142b5879f0d25 0x13545184ac78e0e 0x175c54f803308ca 0x22a518c65f0e0e) (w 0x2982564c40107fe 0x18fc3754a618d5e 0xdac07f89e69597 0x3f429149e786da)) (q (w 0x1a9c28185ba959b 0x2b4614a8616959f 0x27a4045831308a5 0x196c319869295a7) (w 0x15260b2854895ab 0x22e645c8999107d 0x23324ccc3fd08a5 0xf345528813139a))) (q (q (w 0x2b6631a869295af 0x230a56dc0590309 0x2b7646288cd0aaa 0x2b7e35986b51151) (w 0x1512570c53b0761 0x1abc53d4ae38982 0x2b9630c86d694f7 0x1cf2289c5130b99)) (q (w 0x28dc03b473d8f82 0x4ea573c3f1146f 0x1ec2104ae981ca 0x18fc3474aeb80fa) (w 0x1cdc3e4875895db 0x2bbe03b81dd0eb3 0x1482578c5f310cd 0x1da579c7ff0a9a)))) (q (q (q (w 0x197c34747598eb2 0x1e7a57bc70515eb 0x141257cc3fd1322 0x18643494afb959e) (w 0x156c4d64afd8c7e 0x2be44cc4aff8abe 0xcbc27a86929603 0x2b1c37f89e91607)) (q (w 0x2c1630886fa958f 0x2c1e25d84c10d25 0x1b5a584c70b08a1 0x196c37d4b0b8d86) (w 0x2c3e14b83ae961b 0x2c4634785970d21 0xda2558c8bf1561 0x1482589c0310066))) (q (q (w 0xcc1b94b158206 0x130c15d4b178062 0x4241b64b198982 0x2c761d682b69637) (w 0x194c3d087cb0f79 0x21420c47a1893a 0xa4c1d744198836 0xc9c18a808a8837)) (q (w 0x168434486fe963f 0x153437646898ad6 0x2c8e083836c9643 0x172a4e4c0ab1391) (w 0xa5415c4b258c7e 0x2ca6049826a964f 0x1242595c23704cd 0x3240c34b2d88d6))))))) (q (q (q (q (q (q (w 0x2cc630c82b8965f 0x1eca38bc7170009 0x26ae2b0849d1356 0x1f121f7ca3707dd) (w 0x3dc32987510f22 0x29142aa8603046a 0x2a94375835d06be 0x1cf403b4a378d86)) (q (w 0x2cce38488508e7b 0x2cd627c80ef0a2d 0x172a59bca990db5 0x2cee3238b398b4a) (w 0x2cf6201870508a9 0x268a59fc7071331 0x135c50949a38062 0x28ee0bc8a3a9427))) (q (q (w 0x2aba098c02f0261 0xbc0284aaf85c2 0x1216232848480a3 0x120a335c4d90cd5) (w 0x118c23b448388ca 0x11de26b857488c7 0x19a212ac03304a9 0xcc12b457589b2)) (q (w 0x966019825884af 0x43a12dc2dd04b5 0xc4085410f8062 0x436018810c8217) (w 0x13227bc4d309ed 0xbc027404d805e 0x19a62068700809f 0x3e207bc02901ed)))) (q (q (q (w 0x132c27640f98052 0x13a626584e889db 0x11fa23ec02d08f9 0xb4240447f805a) (w 0x11e01380468903 0x11d2024c0270091 0x133c2b1447588b6 0x158626785608ac7)) (q (w 0x19422b2c4cf0ac9 0x134432b465189a2 0x194e26886528caf 0x1952275c4cb09d5) (w 0xa407a465589a2 0x8f6015823c81eb 0x282a11fc02b047d 0x17845104a0b867a))) (q (q (w 0x22e645f88b89443 0x25a2562c86b1589 0x9c4c949698d7e 0x27be04389ee9327) (w 0x1e82525c3891495 0x1b0407947a189a2 0x2a5e0148a9681e7 0x1c624f3c39513cd)) (q (w 0x1c7c002471986fe 0x1639180048e3f 0x1da391c73b00ed 0x1cfc03b47378e6e) (w 0xd1e3be834680ef 0x1cda24ec7a70939 0x1f2c39947378f92 0x1cee3e587448e67))))) (q (q (q (q (w 0x1e4a39fc7cb0efd 0x1f2c38b47458f96 0x1df63e58a028e2f 0x1d1a3bfc7c70f35) (w 0x1f1c3a647478f8e 0x1da63e387688e9b 0x1eda38fc7c10e3d 0x1ee43af47938f72)) (q (w 0x1e5e3dc87968ebf 0x1da002c7b90009 0x1ee424e40778f72 0x1cbe3c8872e893b) (w 0x1d4239ac7910e69 0x1e443ab47518f22 0x1d863c887608eaf 0x1dca3b5c7910ed5))) (q (q (w 0x1e443bd47738f22 0x1e1e3c887868ef7 0x42250c4a10021 0x116400844ad895a) (w 0x1196232801088b3 0x42255c4ab0021 0x23b400847918fd2 0x1e9e47780108f37)) (q (w 0x423dbc8e90021 0x219400847b99106 0x1f1e48580108f83 0x423e4c8450021) (w 0x23dc00847cb91fe 0x211646880108fd3 0x42432c89f0021 0x208c0084883920e)))) (q (q (q (w 0x227e47d80109047 0x12c2008c9030021 0x3c258400d801a 0x12c63f684b0801f) (w 0x11fa23ec45d08f9 0x1174240447f88ba 0x11f6266847c8903 0x120223fc4cd08fd)) (q (w 0x1fdc3d34481899a 0x121626a84848f4f 0x96a241c4d50905 0x1fac22c425b8066) (w 0x119601a846488b3 0x1e6a3c8c0250f21 0x1fdc258479b8fea 0x1ede3f887b68963))) (q (q (w 0x1f023dcc7db0f71 0x204c3e347c18fae 0x1f263e987c88f8f 0x1fa23e5c8070f95) (w 0x1fec47947d38ffe 0x1fa63f388448fb7 0x220a3f6c7df10c9 0x1f3c4114845901e)) (q (w 0x2196401889e9047 0x2cd2008c80b0021 0x2044f748838d82 0x23463828b00913f) (w 0xa5c474c00d0fd1 0x1e8a476c8d70526 0x22a477c71b0c5a 0x23ce14782930f4e)))))) (q (q (q (q (q (w 0xa5c47bc00d0fb5 0x12aa47dc9210526 0x14ec1da48ff82ba 0x22c0a783b29207) (w 0x189443a4907939a 0x27be2d486ac9217 0x241e1898323120d 0xeca501c40d075d)) (q (w 0x1f1a580c14f0816 0x2cd63578a6104a2 0x2d061d684430575 0x114a5a1cb0f0019) (w 0x11325a2c3250e12 0x1a5a5a3c31d073a 0x26b25a4c4f50e06 0x1c725a5c2f50c3a))) (q (q (w 0x2d3647c89271002 0x21c25a7c059056d 0x74c0b74b518bea 0x2d5635d835c96a7) (w 0x205a5abc22504d5 0x12025acc37706f2 0x99a3a0c4cd0e82 0x19fa5adc231043a)) (q (w 0x11b42864b5d85f6 0x2d861188a9696bf 0x2d8e007800d1089 0x220c1e6854d0df9) (w 0x15342be4b65951e 0x2d8611a8b6096cf 0x1f2247bc00f11ed 0x26da5b4c00f001a)))) (q (q (q (w 0xd725b5c00f001a 0xcf41be8a0b16c2 0x175a5b6c3e50d76 0x2dc63758b6f8c7e) (w 0x2dce006800f0f71 0x6340c480df02c5 0x143b8828696eb 0x2de623c852096ef)) (q (w 0x26b25bdc5f71659 0x50c5974b7d89be 0x2dfe44188c2965f 0xd2a5c0c0df1089) (w 0x3c4744b838192 0x13f428348e991ae 0x13f407480be970b 0x2e1e01c8266817f))) (q (q (w 0x48c08e803f152d 0x17f41354b8986fa 0x75c0914b8b808a 0x15644d64b8d807e) (w 0x14bc2914b8f8aa2 0x2e4e2d285cc9723 0x2e5635f82370bca 0x2e5e391877f08fd)) (q (w 0x2e6635b86470dd5 0x16ea4f8c6b913e1 0xb6c2ba4b9b88d6 0x2e7e3678b98973b) (w 0x1fb25d0c0d30a0d 0x2e8e452800f001a 0x2e960ec81cb10a1 0x4325d3c46b0929))))) (q (q (q (q (w 0x8942dc4ba98182 0x13ac38a87aa9757 0xf741ef8722975b 0xa4013811e975f) (w 0x3400780109763 0x2ed607283729767 0x10045464bb7845a 0x1bea5dcc45708a2)) (q (w 0x1ec19c4bbb8c7e 0x11c44d64bbd810a 0xfa61f486ec977f 0x186e321861b0cf1) (w 0x1bba5e0c4fb0a0d 0x11325e1c57f0ce6 0x10043cf4bc5879a 0x3c00687c0978f))) (q (q (w 0x11cc38b4bc990d6 0x192c3754bcb8a12 0x16a456786ac979b 0x15641f44bcf843e) (w 0xd0c5e74bd18d9e 0x117c23086ac979f 0x134426786e897a7 0x2f5e3ac81e097ab)) (q (w 0x2f660ca81970dd9 0xfa636781a107d1 0x2f6e27d85510a6d 0x70c5eec1a10239) (w 0xc0c0ea843897bf 0x2f641f4811c97c3 0x1ecc2b043e98d9e 0xbc41e8843297c7)))) (q (q (q (w 0x2f9e175826497cb 0x2fa622f845b0a11 0x1bb45f5cbc10ac1 0x2fb636783e5151e) (w 0x9fc107830f04c9 0x1ecc5f6823e84ff 0x12e4286423f8ece 0x132c267857e8ecf)) (q (w 0x1c941a189ee97db 0x183435649ef8f52 0x2fbe2da82648c1b 0xb4413285b50cf1) (w 0x10e25f8c2f3059a 0x12d42864bf3860a 0x132c268867c97eb 0x2fe6275858097ef))) (q (q (w 0x2fee01480270241 0x22725fec5ad0b99 0x99a5ffcbd3067a 0x46421c4c01808a) (w 0x19143d14c0384d6 0x191638b871b0e72 0x9a2602c0df1045 0x3a00ac265002a)) (q (w 0x74c21a4c0794a6 0x7742c043b98772 0xfc0ea81229813 0x303653188ba9817) (w 0x26da607c19f0239 0x87c2dc4c1181be 0xfb41f587389827 0x305e0ec843a982b)))))))) (q (q (q (q (q (q (q (w 0x306628b80e506d9 0x2eca60dc6b31421 0x7240914bb39262 0x248447b4c1d807e) (w 0x11341c588a691ef 0xae260fc3cd07ca 0x1644f44c218522 0x309631f86169847)) (q (w 0x19fc1678a8b09d1 0x3342844a8b8cf2 0x30a6201836c984f 0x30ae1c5840306d5) (w 0x472616c7bd0cad 0x25ea073c0cd01ce 0xf8c1af4c2f819a 0x2ede5db82689863))) (q (q (w 0x1ea2619c05f098d 0x16ec36886d308e2 0x1c6c2d4821f179e 0xfa2368c7270e46) (w 0x140c2db43e98d5e 0xa1c30285a70c1a 0x11ac5fc460d8756 0x82c13446d388e2)) (q (w 0x89c1354bf984d6 0x2b0437f4c358072 0x2dd261bc569130e 0x15ac2b3808b00b2) (w 0x30ee0228ba69873 0x48261ec47d0b99 0xe2c2284c3f976e 0xcf41af4c418806)))) (q (q (q (w 0xd745b0835e9887 0x874118826496c3 0x114c344879e988b 0x295e01c8a568d13) (w 0x1142623cc450e36 0x2f1e1c58457178e 0x26b2624c98f1591 0x312e44387d91102)) (q (w 0x31365d88be91359 0xeec627c6c91469 0x934146821a98a3 0x304e2d48c1298a7) (w 0x315626584d10ced 0x228262bca430fb9 0x116c2824c598d6a 0x133c2bd4c5b88be))) (q (q (w 0x18a436b4c5d8996 0x318631286d698bf 0x1b2436b4c638d92 0x319e08c8bf898cb) (w 0x31a642880df10c9 0xd1405d8a830755 0x1db438b838b050e 0xfc38c8739114e)) (q (w 0x47409180e50072 0x247c47887f90712 0x113458d8a8c8e33 0xf94453838b1507) (w 0x31ae3fd8921079a 0x31b60e280ed0241 0x2512637c38b0695 0x75421d4c719616))))) (q (q (q (q (w 0x26b263ac30318e7 0x26b263bc80111f2 0x1b6a63cc8111212 0x31f63648c7b8776) (w 0x158427c80eb13dd 0x47409186ed0072 0x1abc62681e107ce 0x1ea43b0838907d2)) (q (w 0x8fa075c77d0f66 0xd1427e86ad0b4a 0x2fe41348c350e36 0x1a401f8123012a) (w 0x7142b2423f81d6 0x1ecc27585810af6 0x2e34534877d0f5a 0x27be1c48bc1132a))) (q (q (w 0x87c1f9827f0755 0x1a7c35a87790f1e 0x1ce436880770e2e 0x1fa432d8ad087e7) (w 0x1e3e0a8814d11d2 0x1df402287ad09d5 0x16040d085530242 0xe241f981c50afa)) (q (w 0xfce4f780d5019a 0x1ea4568c4fb0a09 0x2fe413587250b6a 0xfc0eb85810132) (w 0x1e3c04582c107e6 0x61c02c805f0286 0x32406680d5031a 0x15dc38786e113de)))) (q (q (q (w 0x233c46a88e10712 0x18643f388d70fca 0x2fe404a812287e7 0x1ea40758725007e) (w 0x143427d84fd08e6 0x234a075c3890a0e 0x13ec282878f88d6 0x2f3c39287a918ff)) (q (w 0x1abc07580cd01aa 0xfcc46e870311ca 0x2104632861f0c5a 0x1b241df83c110fe) (w 0x1f9446788d511c2 0x8fe1f4823e81d7 0x1b2463e80eb0db5 0xfce3a9814681d7))) (q (q (w 0x255c11fc6af047d 0x254c3be87a30e0a 0x2fa45d88423124e 0x8fc3d14c818712) (w 0x1c1c49789610efa 0x2ec45f48c810e12 0x1c6a11fc4230712 0x3192640c7a31826)) (q (w 0xa0c1d54c838c3e 0x1c944d6814707ce 0x1d5c4f7847317a2 0x8fc62e8b8d0f52) (w 0x1a7427d84fd0972 0x2ec4283850d0d56 0x1ab211fc38918b6 0x13ec2828c858b5e)))))) (q (q (q (q (q (w 0x2f3c38d87a3190f 0x31bc45786b5067a 0x32260648c5b1012 0x3212645cc6f14f5) (w 0x13ec4598505067a 0x204438d87a318de 0xe945524c8598b6 0xe96364855117b6)) (q (w 0x194037830f04d1 0x1dec39280270056 0x32141d28c8d8f52 0x32243828c8b179e) (w 0xefc21186c90c5a 0xc3a642c0c918b6 0x31746424c8f8ef2 0x8fc06a80cd0712))) (q (q (w 0x1b2463283c11906 0x32264978c88990b 0x2db41f280690c19 0x144558771067a) (w 0x61c5e78c6f0286 0x249c42889571916 0x322438487051002 0x32462d86c90c5a)) (q (w 0xeaa306c0d5019a 0x32143064c8b87ca 0xefc1e08c83047e 0x1baa11fcc650d92) (w 0x2ccc42a460d87ca 0x3ac11f86da9667 0x187c36c40eb8d92 0x1b2463d88d8847f)))) (q (q (q (w 0x3216564844c9907 0x1bac2aa8c6b1275 0x1646424c6b8dd2 0x2db445382bf0716) (w 0x23c416782c9002a 0x321648f87fb1242 0x2e3a648c33d1489 0x23c43fc8c850c5a)) (q (w 0x180c4268619123e 0x32164a0888b064a 0x1e841348237114d 0x1604270809918de) (w 0xfc5c681d70192 0x1bb42a88c8500d2 0xc946358603183e 0x1b241df83c11116))) (q (q (w 0x1b6c60fc94111e2 0x24f44a286af18ca 0x250464187090e0a 0xe243648c6301d6) (w 0x31ae07c812081d7 0x1b5a642cc7d103d 0xcf46454c938c3a 0x3014637881a992b)) (q (w 0x1c9407b82091416 0x13f43d484730ea2 0x14344ca85070972 0x325e41387cd1042) (w 0xf9451bc0b5146d 0x31bc40d833d1416 0x205430f8c970192 0x2acc36b83c1074a))))) (q (q (q (q (w 0x20bc41b86af17a2 0x318c41987090e0a 0xe9641387cd0d92 0x3266239822714d5) (w 0x31242264c9b8e4a 0x189441983251893 0x206440a8c650c32 0x20a43e783bf0782)) (q (w 0xe941bf881b06ea 0x208a1d2c6c90db6 0x321264ec36d020e 0x3ae075882b074a) (w 0x8425a80cd1901 0x1b1436385050a0e 0x2daa1d2c6d70d46 0x61c02f89b702aa))) (q (q (w 0x320645f8c11031a 0x30ba64fc1c301cd 0x16dc283802108e2 0x1a8435186c50d8e) (w 0x22dc3f08c130dae 0x230440e8c2f917a 0x67c21c4ca181d6 0x85c091811d04c2)) (q (w 0xb0462682890386 0x61c0a680591562 0x82460889b7031a 0x16d43d487730e4a) (w 0x1aac35384fb09fa 0x302c283850d1932 0x21f445e88b70fc2 0x196c56087009947)))) (q (q (q (w 0x153435686af119a 0x2dac28285370b5e 0x1ea41a3853109f6 0x22fc3f18725000a) (w 0xd3445e88b70fc2 0x87c567896e868f 0x230406a80cd068e 0x17c0c3814300b2)) (q (w 0xd2a652c0c9031a 0x3246528ca7873e 0x187c31688c91946 0x1b5441f887d0c4a) (w 0x23041c483c7078a 0x328407588b5103a 0xbc41ee8432994b 0x1eb40ec86d29953))) (q (q (w 0x1b1c381877d118a 0x2acc36d8abf119a 0x189430f862d1192 0xe2463a88bd116e) (w 0x22d440e88c1194a 0x183a650cca101d6 0x186c32182f3050a 0x2cbc5ed42858b4e)) (q (w 0xf2c3c187211782 0x186e45e88b7107e 0x30745e08bad0b01 0x186c0698a85039a) (w 0x22dc317861f0c5a 0x231446686d5117a 0x189446487090e0a 0x186e61784230712))))))) (q (q (q (q (q (q (w 0x1df460a8bcd1359 0x2f361ac8268965f 0x2332617c625185d 0x30bc46487051566) (w 0x20744608ca10c36 0x17c5ba40eb81d6 0x186e2b3856b11d2 0x124c07284790a4d)) (q (w 0x14b446980451496 0x186c2d0859f09b6 0x2b5418a8c388a5b 0x30ec469461b8b42) (w 0x235c296861b09b6 0x197c61b452d8fce 0x1bec3318c388c37 0xd2c1cf8ac10dfa))) (q (q (w 0x26b256ac18d00b2 0x1c6a5bac7d11086 0x1e6a617c7a30b52 0xa0c10b4c3781be) (w 0x16d438d822f845e 0x326435586a709fa 0xa0e62d85070a1a 0xd0c10f85a9045d)) (q (w 0xa0c06680d50e36 0x14b446e422f98b6 0x316c1f488e513de 0xa0e47088d50712) (w 0xf3406283731135 0xeac3f486b5045a 0x87c2d4827f042e 0x50c1048343179e)))) (q (q (q (w 0x32406681870e36 0x26b41878c350506 0x1dec3d1887f0fca 0xe2462d88d50f52) (w 0x16d404a826a84ff 0xa0e01f850d0246 0x1ad4296c09518d5 0x1c6c5e78bf90d66)) (q (w 0xfc14180cd01aa 0x1d34117827f00ce 0x23541c48c5b0f46 0x196c37c427f8fca) (w 0x18b463f827e8ef7 0xefc1e088410c3e 0x319431286db0776 0x173213fc6c901d6))) (q (q (w 0x1ad444e49ef8d4e 0x258261dcc6f17fe 0x310422b8897064a 0x31ae4508c418716) (w 0x310462c86ad067a 0x292c0c98a6298b3 0x3b46184c7f8712 0x31fc6358c31867a)) (q (w 0xcf45284c6b8712 0x31fe2d385b694a3 0x261a650c90d1899 0x2d1420289e91872) (w 0x32ae16487a0994b 0xea2656c6570cf9 0xfa463541918322 0x2ec43d1822f189a))))) (q (q (q (q (w 0x13ec34e828317d2 0x3282117c3890a0e 0x11ac117807300ea 0x141c286828309f6) (w 0x18b430f862f0712 0xf0436d422f98ca 0x22821f4c6c90507 0x14146208c6b88d6)) (q (w 0x310634e86af0d6a 0x328616782c904c9 0x14b2368c7ef0da1 0xfc38b826b0e96) (w 0x157465086d100ca 0xe8c3758aa50ab6 0x11ac3568c59067a 0x13ec28285af0b6a))) (q (q (w 0x1b6c61d8423191a 0x33430f8c41179e 0x18bc06480d50c5a 0xe2411786c918ca) (w 0x1a24611818c8a5b 0x31744438927126e 0x2f5426487f51092 0x3546448c410a5a)) (q (w 0x18b411780c9019a 0x3194364862f0c3e 0x13f4356422f87d2 0x8ba1a2c3450a5b) (w 0x3ac13f8c650c4a 0x229c30d893e845f 0x1ad435889451276 0x1fec49086af0d66)))) (q (q (q (w 0x186e06f87da84ff 0x2ee2368c22f1905 0xe408f4bb98716 0x30ee4c789e89847) (w 0x21344a2832508a6 0xefc1e08c1f1116 0x2f1c45386b50db6 0x25043fd89210d92)) (q (w 0x307e63286190712 0x180c3758a311289 0x1ef429a83f29463 0x1bac13e86530756) (w 0x27a44a282b90dda 0x28c438c8bd7011a 0x29140748231127e 0x2d141e6835f06ba))) (q (q (w 0xefc1e0888b064a 0xcf46188a510db6 0xe243648bc7114e 0x247c3fd89210ff2) (w 0x24f430c89410846 0x250460f893d04fe 0x1ef4329427f98ca 0xa1c37583f38eda)) (q (w 0xeac4a282310c0a 0xf344f4835d148a 0x61c22980590286 0x222c4268325031a) (w 0x294436d83bf0782 0x2f1c45386b5067a 0x25043fd89210d92 0x9fc0648c650712)))))) (q (q (q (q (q (w 0x3ac11786d118c6 0xf4c0c88434845f 0x9fe30c8af48323 0x9fc41b8a37192d) (w 0x20c41af88270f9a 0xc9422983cd148a 0xdfc19e86b51066 0x1f3c40c8bb91036)) (q (w 0x6842be427f9052 0x321c13f46058326 0xf341af86c90c0a 0x1ad4419832508a6) (w 0x2ee440d837f067a 0x9fe41487cf1032 0x20dc368caed0dd5 0x187c13f882f194a))) (q (q (w 0x114c1e68c650c32 0x1ad46318833064a 0x206440a8bb91036 0x1f3c36483bf0782) (w 0x1b2436d88291056 0x8be075822f190a 0x114422b832313d1 0x18941d2867e84ff)) (q (w 0x22f445b87e1060a 0x8bc45a881d1182 0x8241a38ca6874b 0x104c1268372868f) (w 0x15a42b58c39021a 0x1c6600588bf0fc6 0x1c644c38ac10df9 0x2dfa38cc8bf0fc6)))) (q (q (q (w 0x22ea3fdc54d0ad2 0x15345524a3188d6 0x16456086fa946f 0x3044640818d0cb6) (w 0x1c6645f87e30e32 0x22fc3f18c1115a9 0x327c0a480be95db 0x82464d41498682)) (q (w 0x2bb456a80c90292 0x1f8c07587191132 0x230445b87e1117e 0x20fc45a881d0712) (w 0x30820a4c757045e 0x26dc0a68ab1163e 0x1640a183471902 0x3540c6818700be))) (q (q (w 0x186465180c9019a 0x1f8c36b861f0c5a 0x20741c488c1117e 0xf1443e83c7107e) (w 0x8bc1d288c9116a 0x354609897c868f 0x1b542838505019a 0xd1c35186c50d8e)) (q (w 0x230445e88b70fc2 0x6321a3c22f103a 0x13ec4b743a580b2 0x1b5c30f862d0e42) (w 0x22dc0b283cb0f06 0x230421182a5117a 0x2d8423688ba8e33 0x3074283850d0d56))))) (q (q (q (q (w 0xf3438c883f01a6 0x3184464832508a6 0x1f8c5dc88990d6a 0x230445e88b7117e) (w 0x2eaa38cc81d0712 0x11445d4ad58b4e 0x1b5c15582ad04d6 0x20741c4871910fa)) (q (w 0x1c6c10489b68e33 0xf2c5698781029a 0x22fc3f182a500b2 0x20fc21188b70fc2) (w 0x2bb45d5887c95db 0x35441f818d030e 0x233406480d3019a 0x1a8c36186d50a0e))) (q (q (w 0x3ac1a387190d42 0xd1e117881d1182 0x1b6a38cc62f10f9 0xd1c36f4aed868e) (w 0x23140e186d295eb 0x23241608149135a 0x26dc0a686251562 0x233445a8c7500b2)) (q (w 0x63438a87ab0d86 0x324069883f030e 0x1ea406687250412 0x22dc36386c50972) (w 0xd1c55f8021117a 0x2bb43518af50a0e 0x1f84460881d0712 0x319c21d4149845e)))) (q (q (q (w 0x1c940a4887d05ee 0x12e401080cd0f52 0x1f8457a8abf0a0e 0xe2446088bd116e) (w 0x8bc45a8347103a 0x2bb436386c50d46 0x1b4e191898e8293 0x1644db814d15a5)) (q (w 0x1c940c681870412 0x34c06687a9107e 0x141c31680210192 0x1b1436388cd157e) (w 0x1f8c36d86a30d86 0x22f445b87e1117e 0x1b7c38c88c10dbe 0x2b4e0698b368fc7))) (q (q (w 0x3ac1a387e30291 0x13aa075c22f103a 0x7642c08505096a 0x214c06f87ca8293) (w 0x3ae2fa80ea845f 0x1bfa1a3c92718ed 0xf8439147e3879a 0xf945224aed87c6)) (q (w 0x44c2be4af5867a 0x1ae42aa85070a2e 0x181c3564b7f89f2 0x139c0eb85808c0f) (w 0xdf41c1889a9773 0x30e6182899e983f 0xe0c06981cb14c5 0x16dc35385049883))))))))) (q (q (q (q (q (q (q (q (w 0x319e23585f718b3 0x115a63bc62f1755 0xc9461d4c81864a 0x2f0423389ac9877) (w 0x15543744c858a1a 0xc942294c878d72 0x325e35d86ec9913 0x1bea64dc6c307b6)) (q (w 0x1b1c3d446658cca 0x2c3264fc6d70d8a 0x2b62586c703081a 0xd8a56cc32709e6) (w 0x1d143954ca381de 0xd0438b4ca588ea 0xbec51f4caf867e 0xe3c1b74cb1844a))) (q (q (w 0x18863108ad49967 0x48a56ac6a50dd5 0x42a65ac03901a2 0x1dfc3d14cb78352) (w 0xcb418c4cb988fa 0x32ee10c829e8633 0x32ea65ec1530761 0x1e6423e4cbb85ba)) (q (w 0xb9437d4cbf8e2e 0x71c21a4cc185c6 0x2262662c3d91987 0x15342914cc78d92) (w 0x73408e4cc981ca 0x26a61c689a89997 0x22ea666c969152d 0xca422b4ccf88f6)))) (q (q (q (w 0x2692669c1f519a3 0x139c2c049a583b2 0x138c2fe867c99ab 0x1aac34e8b608bfb) (w 0x1a3416d866a99af 0x1aac28b4cd98d2e 0x2df266dc0ef151e 0x1a9c2e44b7d89ce)) (q (w 0xdc175827099bb 0x338636689ac99bf 0x338e1ee82f50871 0x3382672c4f90a29) (w 0x92c1b74ce18d96 0x2df436586ea99cf 0x30408546cb8ce6 0x6d6292851f036a))) (q (q (w 0x10ca674ca8d089d 0x155c51c4ceb878a 0x1a9436b4ced8aaa 0x33c635086d699df) (w 0x3d259dc5df1675 0x7342be40f5816a 0xadc30982a299e7 0x192c32189ac99eb)) (q (w 0x33e636286d899ef 0x33ee17a8b4b135a 0x26b267cc61d19f1 0x28e267ec3dd07be) (w 0x10ec21982cd0386 0x16da67fc26918ea 0x2b246744d0199e2 0xdb2674c1f503ca))))) (q (q (q (q (w 0x189433f4d038352 0x341e35085b69a0b 0x34262ab854f1359 0x342e18181db0875) (w 0x33141eb81db1359 0x1132686c4330876 0x1b6a687c3cd0376 0x32454e4d118d8e)) (q (w 0x345611682729a27 0x26b268bcd111a19 0x32bc1b04d19896a 0xdf45e681209a37) (w 0x33406a8716979b 0x19e268fc11f1a3b 0x3240914d218c4a 0x3bc23d8aba9a47))) (q (q (w 0x87c4bd4d258d7e 0x1aac28c4d278c3e 0x34ae65787389a53 0x335a696c1d90af9) (w 0x1aac1b04cd786fa 0x1afc077847b0a32 0x39423c85249a5f 0x1c72698c3610b9a)) (q (w 0x2d2a38ec2350462 0x18c41864b4b8c52 0x1b143638b4b135a 0x1cdc3ba86db0dbe) (w 0x1b1431186d88eeb 0xf5c1ec87749697 0x34ce190868e8eeb 0x34d628286a30db9)))) (q (q (q (w 0x291411b86a90b95 0x34e6331868e9a6f 0x1bea4f7c9ef0a29 0x34ee32f86f9036e) (w 0x1b7c36286311a2d 0x1c0c37c4d178db6 0x341c36c4d3d8ad2 0x244049867e9a0f)) (q (w 0x61426180629a7f 0x79404544c3830e 0x350e1cd834a9a83 0x22ea6a2c32114a5) (w 0x9ca6a3c8cb0be6 0x35026a4c32b072e 0xb142e54d4183ea 0x6a418c4d4b8592))) (q (q (w 0x92c13c8141027a 0x6a409e4d4d872a 0x8b413a4d4f8282 0x27761ca89dc9aa3) (w 0x199e33384050df5 0x2afa6a9c1690b01 0x3fc1b84d5588d6 0x169e2d38c2e86e3)) (q (w 0x16e2617c5510af9 0x1a9c2db4d578d52 0x1b1411f4d598a12 0x1c14201844e847f) (w 0x142c27e8c8c9ab7 0x18b430f85b50a12 0x142e10f8227044a 0x2c9a6aeca990dad)))))) (q (q (q (q (q (w 0x30c29f4b278c66 0x147c294810a9abf 0x11943e985690a4e 0x149a6b0c00d001e) (w 0x86a6b1c4d509ae 0x359e16f8d6585c6 0x1bb20d3c1a71465 0x28d2519c6af07b6)) (q (w 0x212c5b44d698d86 0x277609689dc96d3 0x35ae13980a704ed 0x1bf26b6c25106dd) (w 0x6b40864d6f8ace 0x35ce3128b0a9ae3 0x305439c85590dd9 0x198c37d4c158d76))) (q (q (w 0x113a6bbc4051aeb 0x14d40a54d7987ee 0x35f66a0844c9af7 0x35fe46c82ff1115) (w 0x1c026c0c3c513b5 0x1b0c5cc4d83955e 0xf7432786ea9b0b 0x83c11e4d878d6e)) (q (w 0x183c3b485d1041f 0x26b4391861f0c9a 0x183e2d286b70d86 0x191c31285df0cf1) (w 0x1da60628d708bbf 0xdaa6b8c0c106d9 0xcda209c2470826 0x160219bc2731ad6)))) (q (q (q (w 0xf044204d89839a 0xc4019836e9b17 0x113c2028d409b1b 0x103437d4d8f88ae) (w 0x12f405684f69b23 0x1ba26c9c68f0d2a 0x2a413d4d958d86 0x36660db85269b2f)) (q (w 0x366e1b781b306d5 0x2e4a6cec04d04ed 0x367e23d8b938bc6 0x15544f886a30a29) (w 0x11a4237897a9b43 0x368e0a9818a88df 0x16026d2c4e50afd 0x149a6d3c4e503b6))) (q (q (w 0x35ac6ce4da9820e 0x36ae1e386da9b3b 0x92c2ec868704e5 0x36be0698a689b5b) (w 0x113c22883171a81 0x28f43b4836c9b63 0x91c204836a9b67 0x2b2458d808a9b6b)) (q (w 0x120e01a84829b6f 0x36e66d88cd31591 0x32e62aa85511971 0x14626ddc3f706d5) (w 0xe0c61c4cdd99ba 0x1c9c3dd85629873 0x34be11b8d2e8f77 0x332a648c3cf1921))))) (q (q (q (q (w 0xa5c1da4ccb81de 0x36fe14783ae9b7b 0x34ae01f80391a55 0xaea6e0c21904ad) (w 0x50c0bd83ab04fa 0x121601a84849b87 0x2daa5b1c93516c5 0x22245b94b6b917e)) (q (w 0x30160708c0496e7 0x29ea44fc07b113d 0xb43a04b35966a 0x2f6e3668bda8e83) (w 0x29d26bbc7051aed 0xdf46974a758bc6 0x2d4e1e38b529a5f 0x302a05fc341017d))) (q (q (w 0xe0c63a4c0b8706 0x351631a8d4498eb 0x271a6e2c4151a05 0x21245ba49c79b1a) (w 0x2fce1c28bf296eb 0x26a263cc93718f1 0xe446dc49a98016 0x32e62678cb89b73)) (q (w 0x2e3a66ec6bd19b9 0x133c57f4b8f899e 0x328e3608ca295ff 0x336a69bc6bf1a6d) (w 0x117c66b4cdb8d82 0x1c76015871c99af 0x34224b3c6c112cd 0x132c5be4d09899e)))) (q (q (q (w 0x33de2688cf696fb 0x3682676c4cf19d9 0x116c2374da18d72 0x34ae0138d2a88df) (w 0x2fc2344c7090d11 0xdf45b04bf18be2 0x1916268864496c3 0x30ea623c37d188d)) (q (w 0x2fdc5454c3b89b2 0x2fde5f48c849517 0x2cba3bac4270ee9 0xe0c67f4b2f97aa) (w 0x33ee1848cfa990b 0xcce199807d0675 0xcee31c84a50c79 0x18e626a84d90bb1))) (q (q (w 0x18f601980350bb1 0x26a205fc0cd017d 0x117465c49a98012 0x33fe35e8d9e9973) (w 0x2cba545c02b1515 0x132c3654b2f8d76 0x371e0ab853e8d97 0xa5c31986590c2d)) (q (w 0x2dbe1168b6e8cb3 0x2d5a660ccc106e5 0x283c5224b578bee 0x1d663ac81de9b93) (w 0x10726e5c5a51755 0x366c1b5821b05be 0x373e02281209b9b 0x3e26e8c62d0dbd))))))) (q (q (q (q (q (q (w 0x3e26e9c73d0e9e 0x7cc5544dd5816a 0x184c1d74aa981ba 0x376622586949baf) (w 0x1fb26edc1570761 0x377e1498ddd81be 0x13043198ba31206 0x240e1928183057e)) (q (w 0x37861928183057d 0x240c6f08cc715c9 0x37861df89d69207 0x5e46f083b51131) (w 0x114a6f1c90310f6 0xa8615082d505be 0x184c30a8ac70a89 0x234415084a5095e))) (q (q (w 0x18bc58542a18e0a 0xa84563c8b305ab 0x21ec0bf87df114a 0x2e8a0bfcde31206) (w 0x1fb2150c5410a86 0x240e65e83af053a 0x27a26f1c43d0695 0x379622b8451065e)) (q (w 0xa6e1fc829b075d 0x4826f3c0770f85 0x37ae0eb8de9807e 0x2cc16080f9135a) (w 0x1d3425784ab0546 0x3232151c5310f46 0x3284113850b019a 0x37ac4d683e70dd6)))) (q (q (q (w 0xa3404581b901ca 0x17d430f82a30412 0x2b8444c8bd10c5a 0x5ec2a285310a72) (w 0x1b4c15f8a530572 0x18645bf862f10f6 0x112442e8b0b1036 0xdd41cc844b0882)) (q (w 0x1f7444e834b153a 0x108c3ef88a51146 0x229c361817f0cda 0x1b844588a7b1156) (w 0x1bb416886e88a17 0x32361ba834a95c3 0x186464483cd0da1 0x29ec361850b1616))) (q (q (w 0x1a4a368c3250dc2 0x160415d84db05c2 0xc940dd8d410302 0x2294317887b0da2) (w 0x22c458586190fbe 0x1e7a0c0c8ab0a16 0x1c146c78de503ca 0x1b461df86da8a17)) (q (w 0x21ec6f6c899198e 0x22941928af91bdf 0x2c1c2a24af98fbe 0x350433186ff0a72) (w 0x1be26f8c70508a6 0x37ce58385450a72 0xefc30c8c3b10f5 0x331c6f986db0dae))))) (q (q (q (q (w 0x2be46f883fd1132 0x22940c088b30e0a 0xefc36e41818fbe 0x2c0c30c863310f6) (w 0x196c4f48899198e 0xa843ef88a511a2 0x60438481f908a6 0x1bac31f8b1095f3)) (q (w 0x29ec3618b0b0c32 0xf344588af91166 0x6040fc870908a6 0x22640a7818495f3) (w 0x21ec55983bf00c6 0x1f7c3cf8325065e 0x5fc2a18af9114a 0x2c46459818103f2))) (q (q (w 0x378c588865b145d 0x1c241508af90f3e 0x1f7c452817f0302 0x1c1432d86fe82ff) (w 0x1fb414c83ae8303 0x27340a781530116 0x61c3ef88a51bde 0x1e7c22642a182fe)) (q (w 0x1a42517c9cd029e 0x1b3c3684af985ce 0x142c43d88b31623 0x9ca61dc8a50fbe) (w 0x28bc1d84de38432 0x229461d8899139a 0x31ac5354a2f8fbe 0x22c442e85f5044a)))) (q (q (q (w 0x21ec0648397114e 0x2172150ca2f0542 0xe5c4588a2f81d6 0x3562535c17f01c2) (w 0x37be2f98c3b88d6 0x2a926f8c29d0769 0x37d62a68df3879a 0x2b1a6fbc62f0dad)) (q (w 0x1f7c45283490a16 0x240c5d14ac790f6 0x2bf436b490382ae 0x240c1e684410dd6) (w 0x29ec1a58b111132 0x28c02d832f10f6 0x2b1c0c382a1031a 0x22c436186e102fe))) (q (q (w 0xe641cb8a2e8543 0x22943ef88d10a16 0x22c415088b302fe 0x22c40bf80ea8543) (w 0x28be1cb885d0732 0x11346b38a2b0a7d 0x1fb45938ba314d6 0x61c02f805901be)) (q (w 0xc943ef88a50312 0xada515c2a102fe 0xd2c045817705be 0x142c2268aeb035e) (w 0x1f7c4528a2b145e 0x2c2515c2a1064a 0x18cc5d14a2f80a2 0x25cc0ab8a6b8c6a)))))) (q (q (q (q (q (w 0x22944e680590312 0xa84192817f0fbe 0x377c1d94ac79456 0x5dc15f4aeb830e) (w 0x63402f890295fb 0x1b5c30c8aeb15fa 0x234445986c3158e 0x229415083251456)) (q (w 0xaea0bfc17f0fbe 0xecc0ab817514d6 0x19846ec42a1851e 0x21741128a21115a) (w 0x12f4458834b072e 0x375c5d181730c32 0x7943cf82a110f6 0x1f7c452817f1a82))) (q (q (w 0x5cc1a542a182ae 0x3e46f5490382fe 0x29ae24285269457 0x1e7c34782e1075d) (w 0x7943ef88a51a82 0xa840bf89030896 0x1a5425e868e8543 0x1f7c45289e2897b)) (q (w 0xa860bf82a103ea 0xada481c0991651 0x21ea563c34b02fa 0x22cc3678ac70da2) (w 0x7943cf88990a16 0x2b1e0bf87df114a 0x1fb41468df710f5 0x1b3c563834b01be)))) (q (q (q (w 0x1f7c6a0850b1166 0xa8444c817f114a 0x2b1e1508dec8a17 0x2e8a575c28d056d) (w 0x2dfc148828d0546 0x187c15c8a5317a2 0x29ec36b86190c5a 0x21ec6bb88a71166)) (q (w 0x21744588cc7158e 0x228c3ee889d072e 0x1f7c0f2879f1a82 0x22ac0f8881b114a) (w 0xdd4150889903f2 0x364a150c17f0a16 0x1e7c150844505ce 0x5fc0f281f91a82))) (q (q (w 0xeca0bfc7df114a 0xff41d742a187f2 0x3246358d588547 0x22c44b286250696) (w 0x142e453817f115e 0x32624b2c0cd1709 0x55c4f94ac781aa 0x2ae62528ab89653)) (q (w 0x2a6a5aac3e516a9 0x1c0c4af40438086 0x16f254dc96312aa 0x17dc48c4b858c4a) (w 0x107a6c9c5f1198f 0xed40d78a071ace 0x2402c89cd13f6 0x1b0c4f84dd98526))))) (q (q (q (q (w 0x21c418289529bbf 0x21e46c288729bdb 0x18944af4df990ea 0x2ab418f89ec9bf7) (w 0x91455549ed8012 0x37666ec841a9bfb 0x37646ffc907056d 0xd72700c0090526)) (q (w 0x622701c6a90d36 0x17d44a14e058982 0x94410d4e0790da 0x1ad41ae4e098526) (w 0x1141344e0b86ee 0x383e20f841a9c1b 0x3824700807d00f6 0x86c16b83389c23))) (q (q (w 0xa4c7088e13856e 0x38467008dfd1bb2 0x63470ac0c91ab9 0x38662bb8ab91c2f) (w 0x11c4023872f193d 0x9a400a85b718ce 0xe7c0888e1b99e2 0x22c41c28e150696)) (q (w 0x229c44e821b045a 0x38247008dfd1146 0x23431283050be2 0x2414983af13f6) (w 0x8b46778e0a9c3b 0xd6a705c6250436 0x2e121adc3630d3e 0xd8e2f8822708e6)))) (q (q (q (w 0x63407089a51069 0x9a234fc95515c6 0x10e45c2c35b022e 0x160c2ca86f89c3f) (w 0x4e4072835a8b07 0x130400786110b06 0x38541a5818d073e 0xddc70589430d3e)) (q (w 0x29c708822d1c3a 0xaf410d8e130156 0x2ca41498dd9056e 0x19b47048e011bfa) (w 0xf34053c625060a 0x247234fc41b0b07 0x2a944a2895d14ea 0x255a705c5a10a9a))) (q (q (w 0x382c58589451c32 0x256a59ac00b166a 0x28ec59a89630bbe 0x280c1b2870d0696) (w 0x359c05580af04b2 0xf3415b821b1c26 0x186414983b5029e 0x106c31983050846)) (q (w 0xa4c1da814f13da 0x1a7c594800f1bb2 0x9645018df88d3f 0xf34149821b1ace) (w 0x1a9434c835c966b 0xd2a705c3cd0dae 0xdd45ac8e1181c2 0x387670a886c96b3)))))))) (q (q (q (q (q (q (q (w 0x86c1168b591c15 0x1a7c59a8e0910ba 0xed40a789ed0836 0x18cc30c8dd90526) (w 0x386a34fcb29001e 0xe7c4af81110bea 0x240449784230696 0x2cd617588751282)) (q (w 0x3844198d931c3d 0x18641e688af166a 0xadc175869f10ea 0x23410d822d0836) (w 0x27b421186331c26 0x2ca400783b5029e 0x168259ac2931bb2 0x28ec70c89531642))) (q (q (w 0xd2c4af86c30d5e 0x280c1b289610e1a 0x250430c83cd166a 0x384c057821b0d3e) (w 0x53c4f684230c66 0xadc4e4800f076a 0x2ca420d82931bb2 0xe144af43658012)) (q (w 0x27b434f887506ca 0x376414983b5029e 0xd96594800f0c66 0x37641498dff11c1) (w 0x24594800f0c66 0xdfc471469f86ca 0x23942ef88de9653 0xd2a2efca0304a2)))) (q (q (q (w 0x1a941ae4b359c2a 0x226c47186b50dae 0x177c5accb3506ea 0x1a7c30c83cd11b2) (w 0x376415b82eb06ca 0xa4c10d822d0836 0xa4c00482b7120e 0xa4c6ec82bd1bb2)) (q (w 0x86c16b825886cb 0x177e1498dd9056e 0x37e234fc0e10319 0x53c7024907963e) (w 0x27242ef89ed057a 0xa4c6ec841b155a 0x23822efc3650012 0x2ab646f88e51b0a))) (q (q (w 0xe1421c81bb1c2d 0x364e585894512c6 0x2ab26fccb0b12c1 0x241c30c84c11b26) (w 0x380415b82bd05d6 0x27b450183650012 0x376414985df1602 0x2c7c31a82ba920f)) (q (w 0x241c1e6841a93db 0xd942ef8b0113da 0x177e00482931bb2 0x21d234fc69f1065) (w 0x2ef47074907998e 0xaf410d863505ae 0xd941498dd9056e 0x177c7048e011bfa))))) (q (q (q (q (w 0x27b42f88906955b 0x37f41b283af0822 0x241498dd90bbe 0x2c042f688769603) (w 0x27b42ef8dfd120e 0x37641b283af0822 0x632580c0090526 0xaf44e484c11c3a)) (q (w 0x244f6890b056e 0x23641168b58977b 0x2ef41e680a70436 0x382455683af0822) (w 0xd942ef8dfd1c02 0x29e31282931bb2 0x13041168e1f0d3d 0xaf410d82eb1392))) (q (q (w 0x29c45788e1056e 0x10444f68b01177a 0xd9455683af079a 0x37f400482931bb2) (w 0x29e2ef8e091c02 0xebc4198583103d 0xd2c15e80e10c6a 0xd946ec8293183e)) (q (w 0xdd42ef8e091c02 0xdec43b4365814e 0x29c1b2886110ba 0x177c7048e011bfa) (w 0x22c0a784c2814f 0x22a1b2c0a70012 0x36c2261cd9b1b6a 0x2d522c1ccd3139a)))) (q (q (q (w 0x13542ea45df867a 0x27b6496869f89b2 0x2ab61a080e906c1 0x248430c8a75121d) (w 0xbf439c49ed93da 0x1c02580c77d05de 0xe1c4cf4b55879a 0x2d6617e89ac933f)) (q (w 0xed25dec0b506c1 0x19a449c4c1f82ee 0x136436486c316d6 0x129c25484d7093e) (w 0x1e9e10d87a6998f 0x29be4968a6f0c71 0x17726c9c46b0b79 0x249437f8d6306ce))) (q (q (w 0x1acc49c892d114a 0x136435786b10d6a 0x15f26ecc4d509ae 0x15544f88d0f9a1e) (w 0x144628885cc93e3 0xd6a6ffc38f0695 0xf342194e01846e 0x1c0c34986ff05d6)) (q (w 0x24c426984d709b2 0x1c0c49c4e0593da 0xaf26ecc6af1bb2 0x1fc06f88f3183e) (w 0xd2c60fc7f7010e 0x2acc49c4e0b93da 0x24b2702c3c71c0a 0xd6c11682370bba)))))) (q (q (q (q (q (w 0x1364294852101ca 0x1bfa707c4d509ae 0xf341ed89390e06 0xee2709c4d709b2) (w 0x19a45b54e15879e 0xc9446b870f0776 0x1b5c31788890db6 0x12a426b849f09b2)) (q (w 0x2d52663ccc7094e 0x386a70bc4d709b2 0x29dc49685b5046e 0x132426c89210baa) (w 0x17d41bd88eb09aa 0x17d451f8a6e9c33 0x358c097851e947f 0x28fc70c834b124a))) (q (q (w 0xf1c0ed8b6901c2 0x135c24f84330872 0xbac26a84a70952 0xdec190886b0222) (w 0x1c3c70b832511ae 0x22944948935064a 0x1364348868d198e 0x28fe49889ed09a6)) (q (w 0x13241e2837b1a2d 0x24a417588eb0fe6 0x37dc4444a6f9112 0x235c38289390d86) (w 0x331c4528a3f14de 0x24c43468691126a 0x28fe26c84d313da 0x40c4528e131c1d)))) (q (q (q (w 0x29be26a84d70a42 0x2484663c46b14ed 0xc844354d17921e 0x2acc1e2888914de) (w 0x148408188a506f6 0x135426b8d17124a 0x2222537c93911ae 0x1a441908d179b02)) (q (w 0x136426989ed1262 0x2da41c78e0a9bef 0x127c1dd83c716d6 0x24e455984a70952) (w 0x1a4404483310e06 0x1a3438488d700fe 0x136426989ed1262 0x63415983ae9c17))) (q (q (w 0xeec5b48b6b01c2 0x229420f8a271c0a 0x21ac19883851c16 0x29bc2ce85951bee) (w 0x1c2438188d71272 0x1fc254849f147e 0x24d42538089010e 0x24c4346869105d6)) (q (w 0xcc626c84d313da 0x18e4496847b1659 0x1142ff8269045a 0xc8443582eb121e) (w 0x2fe468e87388c73 0x4845ec81d51586 0x39448780451496 0x1a7c4968d871ac6))))) (q (q (q (q (w 0x1fcc2648639124a 0x24e436182eb11d6 0x1a44190886b0e06 0x1a3438488d71bb2) (w 0x136426989ed1262 0xcc441489351242 0x1c0c46b89391a2e 0x27b4498868d0e12)) (q (w 0x10ea31cc4d909a6 0x222417581d9078a 0x243e1e48ab28d3f 0x235c38282d51271) (w 0x24a441488890d3e 0x21ac5aa89a48d3f 0xc9419088d70e1e 0x20a417584d709b2))) (q (q (w 0x1a4431c869f1252 0x134c4f689310d1a 0x235a31cc33109b2 0xe241c3886b0656) (w 0x1a4419888290c72 0x27b449884d309b2 0x39428d4331926a 0x18e610c825489a7)) (q (w 0x141a346c5a9042d 0x8642ee469f82d2 0x15f2494c4d509b2 0x8dc59d416982d2) (w 0x24941168ca29263 0x2e644968d630bba 0x22944d189390d86 0x135426c83f707fa)))) (q (q (q (w 0x24d441483890662 0xae444449ed879a 0x127c31b8a2799d6 0x24d41c4866d0952) (w 0x235c19c8331060a 0x1fc1e683ad13da 0xcc412e866d0112 0x1fc47949ed9052)) (q (w 0x1b7a51fc7f7010e 0x2224537c62b078a 0x2cb646b8331147e 0x2cb259dc3c71871) (w 0x235c59d8b69197a 0xcc425384a9093e 0x24c44964b2d875e 0x1c042ee86b51272))) (q (q (w 0xd2c1c588a50c72 0x135404484d709b2 0x18e649a825d0662 0x23cc444862b1ab9) (w 0x32f449086390192 0xcc43fb808700fe 0x249231ccb2d075e 0x24846b180d3132a)) (q (w 0x24c60698d5c924b 0x2da40af80c51249 0x21c254849f0c72 0x18e641489ed094e) (w 0xd82414c62b0db1 0x318c45f49258e3a 0x18e6198863913db 0x235c0f8804f026d))))))) (q (q (q (q (q (q (w 0x97403f8375070a 0xd2a596c0db126a 0x2d5606d8b3b8732 0xf3c452838f06d9) (w 0xc141dd8433079a 0x29345968b5511ae 0x21c1d0816102c6 0x229631c8331094e)) (q (w 0xcc4526c6250dbd 0xce41828a26965b 0x19b4044807f11ae 0x18dc59d833104ba) (w 0xcc431c80e10cda 0x127c4528b6b075a 0xeba513c4a9094e 0x33ac5aac889147e))) (q (q (w 0x54c19888d7060a 0x129c24f88a516d6 0x3845138b3b0952 0x38459d4a278c72) (w 0x235c1e28b549947 0x2cb451383cd1946 0x22945b581530c72 0x289e25484a7093e)) (q (w 0x289c1c28ca311ad 0x1c0231cc639126a 0x2dac26b84d907fa 0x289e25484a7093e) (w 0x235c5138b0b1271 0x2da44528b2d078e 0x18e4253849f0952 0x1b7a253c3310c4a)))) (q (q (q (w 0xc1421946398c52 0x327c23885b6914b 0xd8c36b87250d42 0x1fcc26486251826) (w 0xcc449a85fb11d6 0xcc21b1c0b31242 0x129c1da44c993da 0x1fc47987f38992)) (q (w 0x13241b187f7010e 0x1fcc494829e80ff 0x19e4323892d0112 0x270449c862b05f6) (w 0x24d42fd84c9094e 0x12a403f88890662 0xd8c53788d686c7 0x1fc44443638662))) (q (q (w 0x11ec28a407f86c6 0x136026827086c7 0x1e9a03fc07f10d5 0xed415c815304da) (w 0x9b603f8c1f0696 0x1c442ca859d030d 0x107c08786f90a3e 0x13640a98cbd018e)) (q (w 0x1354044808709ae 0x9b451f83310cda 0x307c1a5838d0736 0xf1c45f88891096) (w 0x108c03f83bb078a 0x19b4254849f0c6e 0x8aa03fcb2d0662 0x2cba002c0050eca))))) (q (q (q (q (w 0x35cc19840878c3a 0x1b2463083308113 0x24e403f88d7144e 0x1c943ce407f8112) (w 0x9b61c08a8e8113 0xcc61bd83cf0865 0x3e224fccdf0871 0x98409044a78e9a)) (q (w 0x13262f885b88953 0x9e226ac5411b8d 0x213a054c0a9015e 0x25b2057c83d0d82) (w 0x1fc4b842798d3a 0x22e03f808a89af 0x281a26cc07f1399 0x1fc4f1459580fe))) (q (q (w 0x1d9603f898c8c8f 0x1e7a3d3c07f1419 0x1fc551479f80fe 0x1fde03f89c68fe7) (w 0x279a425c07f163d 0x1fc56b486b80fe 0x22fe03f88d09113 0x27ea468c07f13d1)) (q (w 0x1fc56048d780fe 0x248603f89c891d7 0x3a494c07f1591 0x1fc546400f80fe) (w 0x24d603f8b42925b 0x2f1a006c07f0019 0x1fc344493980fe 0x25c603f8a828d13)))) (q (q (q (w 0xc624c6c07f180d 0x1fc13f431980fe 0x271e03f8d4084ff 0x33a24e4c07f1a99) (w 0x1fc6dc49cd80fe 0x279e03f8db693c7 0x36c24f4c07f1ac1 0x1fc0d349ed80fe)) (q (w 0x27ee03f8d7c834f 0x3792503c07f1891 0x1fc6c74a0d80fe 0x270e03f89c2944f) (w 0xd92053c07f014d 0x1fc261436580fe 0x1fe03f85828987 0x22aa2c1c96b0ac9))) (q (q (w 0xda251fc9510d7e 0x4821b4c22d079a 0x1a6451a4a83833e 0x2a8e242851e951b) (w 0x1eda560c6630115 0xc1421d4ac9801e 0x2c7e32f8d3c95af 0x2cb6006800f0f95)) (q (w 0x15ea597cc891121 0x3c4324b4389d6 0x3c3e94b55801a 0x27c1034bc7801a) (w 0x81e0c3818b0352 0x2d52603c40d06e5 0x17cc48c4c1f82ae 0x63264fc5ed1893)))))) (q (q (q (q (q (w 0x1af44ad4cdf938e 0x1acc4a44ce9929a 0x258a674cce90d62 0x92c6ce4a7b94f6) (w 0x350659188449a2f 0xf3431f854d0dfd 0x358612182769a9b 0x358e6c688eb10d5)) (q (w 0x2a7a6bec2510bb5 0x7bc0454d8f8906 0xf5c17a84329b3b 0x36de00688229b63) (w 0x2d8a6dcc56d0df1 0x376644a86350c66 0x379637c851d0ba9 0x37de0fd81e90115))) (q (q (w 0x1bf2702c56d0e01 0x3fc4ef4e0b8ae6 0x384e1ca8ce69c1f 0x6326dbc00f1b6d) (w 0x54c0634e1780b6 0xe341258dcc9c33 0x38760f787f69c37 0x387e129840906e5)) (q (w 0x387e70f8a050115 0x3872710c0fb1c31 0x1e84374412b8256 0xe3c70846e995c2) (w 0x388e06e88449c3b 0x258c712c6c31b55 0x389e70e885711c6 0x277612589dd1965)))) (q (q (q (w 0x13e20e807b009d 0x2f3c389c7130e85 0x71c2be474381b2 0x11b623685049c53) (w 0x38ae2358afb14d1 0x149a5f3c22d17cd 0x11dc2934e2d88ca 0x4dc129804e9c5f)) (q (w 0x1c6a027c36f06da 0x33c06b8e31843e 0x1ff2719ca691c56 0x38d6014802d1576) (w 0x368622e8da111e9 0x33925cbc4cd172d 0x2fc451c4e378aaa 0x36960e88da49c73))) (q (q (w 0x63425084ab0a89 0x363470f8e21013a 0xe3c09580e1026e 0x31ec56e404f809e) (w 0x223a56ec6c3154a 0x35b40274e1f9b02 0xe3c09580e10206 0xee44db404f8a56)) (q (w 0x38ba1dcc0dd0f92 0xd2c06e84650956 0xdb46c68e218816 0x20e2717c38f0206) (w 0xd2a71dc85f07d2 0x38bc71d83850772 0xe3c081836d079a 0x38be71288508773))))) (q (q (q (q (w 0x35b40278e270772 0x10d21dcc103071e 0x38f60e98e3b878e 0x255c43c8859070a) (w 0x40c1b683cd0772 0xee6027838f1c4e 0x389e06e8e250f91 0x306a1dcc3b90a55)) (q (w 0xf1c426884f0aaa 0x3743f44e3f9566 0xdb46b68e209c83 0x38861c78d8d0206) (w 0x2b840e081d107dd 0x236c2aa8ddf0afa 0x1b0c1f488b51c42 0x21043f288d5069a))) (q (q (w 0xee446e88e5009e 0xb7412b404f93ba 0x3a0e0c373075e 0x8641d743b980b6) (w 0x2b6c04543ef86e6 0x146a4eec00702a6 0x702710c029005a 0x23c3ac4e4387de)) (q (w 0x23d42aa85149c8b 0x15f2723c45d08be 0x392e5528e498852 0x10cc21a83030eb1) (w 0x2f6404b8aee9c9b 0x393e570857d0af6 0xdac16ec2dd1b81 0xed420e4e51875e)))) (q (q (q (w 0x37042938a13036e 0x32cc1b6848505c6 0x215a20ec38f0206 0x1072509c3c71c3a) (w 0x3843f9441d809e 0x155472547f39626 0x16945cd4dc19566 0x15f434f8e4e9737)) (q (w 0x107620e852a9c97 0x22a676c2f119d9 0xb8c09b804b1b32 0x36341b6836f0256) (w 0x149a095c103072a 0x36726ccc6a31642 0x7bc09b41e383c6 0xda42e64d9d8096))) (q (q (w 0x145435186a70dda 0x4ae070812a86d3 0xdb42428a911be5 0x14ac20e8395009e) (w 0x2a44081852a9523 0x15346d487c69523 0x12140958859134e 0x255c1ca810313a6)) (q (w 0xc4418f808a8257 0x1ef432a4df384e2 0x2394095852a9c9f 0x13e548804f083a) (w 0x4ae08184850a49 0x230a20ec4db0b01 0x2642bf4a9187aa 0x4ec05287f68aff)))))))))) (q (q (w 0x39560818e53827a 0x2a466e08a9115b9 0x213a56ec5bf0255 0x2b740708dc11c4a) (w 0x215a56ecdff009e 0x13c0954e57934e 0x179463b4e598b7e 0x3947294e5b8b4a)) (q (w 0x236472a88db1836 0x13c72a88db0aaa 0x397656e88e3071e 0x236c064899511b1) (w 0x2b7656e8e5d1cb2 0x26542df812b128d 0x2b746ff80c9127a 0x12b809e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163421384845592134983488684036),(6,128657491853459),(7,128657491853475),(8,131952268165232),(10,3837174995301750325253),(33,3837359656632314044433),(35,9740205143287027277828),(36,9740205152083120300036),(38,6789194545579406065808),(39,76775054664260659010805878),(40,11275534473),(59,14942214005766452543494),(63,77378373740823015798841478),(67,172883715414954642751294198135149203423238),(68,12064467880474358890500),(69,95668115996806),(83,102815948365981),(84,941353488532947089),(87,963870386285371420),(95,382836206641291283),(115,3136198711704023146515),(117,66497783024292733092044841),(121,3579060199205120696351),(122,10256632915856673923093),(123,10256777031044749778962),(124,10256777044239291965458),(133,819742003801809042),(134,963857191877664914),(135,963870386419859607),(148,55617081717386495095152791),(149,628941246887245566039978590311),(152,10805747849),(154,139648782377086),(164,6815166954715348629109898171588624),(180,436900844995321877),(191,1085473625283469366),(192,9408924974309583626430),(200,36874635845224189064003615),(211,797232802361991302),(218,7969961822626277163157),(224,69520245232862934083059862),(241,783714856385847430),(259,554663635604186041877978603668),(263,10846928735012747804711),(279,1035916984737120284),(286,10846928735012546469922),(287,876604),(292,132506654728361),(298,819750800968704162),(299,1035923583082487970),(300,1035927981531660455),(301,126456052408487),(310,4464503913093844582425),(316,7986651209),(319,77380661164109753815924870),(321,8187764765),(322,405637685338925512727152368892453115469858),(333,129205569806511),(336,869297544165146778),(337,140200686084266),(362,1040429),(366,126455314186407),(396,1085464828318040198),(408,4464404832802799280176),(409,1080969475564863656),(411,72542633555360055442088102),(413,16108069036),(418,4501537032622934810643),(419,554629177676250378731163729936),(429,279253966913847318),(433,4353895523839958990921),(434,56523702268096275570393232),(436,30575955955430932866762024067325943878),(440,7010591510957521100953),(466,8117346603139205333137),(476,8634058100835571867789),(500,483357),(503,855786745819848854),(505,11031657420266587078702),(521,1148519072331587753),(524,1144019871287689398),(525,104466155413667),(526,14026547232),(556,10872832067),(561,197),(562,13355991186),(566,46734747705349),(567,262470492037462823641966329862),(570,11953868503918762827780),(571,1144037465621479582),(574,179226167279687),(575,179227241021511),(576,179227241136199),(577,1753287),(578,1884359),(590,14942340130748496445506),(591,455613017697510459781478088713),(592,112710814679174),(595,14647102133782165250066),(596,16926769440193059328565270),(597,120407396073606),(598,129203489095814),(600,128657491853447),(606,1153054011731583152),(609,56524071293054690715107462),(612,508966138097770532),(617,680108421227929670),(618,1013431976647418013),(619,1013405584475791494),(620,869299743993495686),(628,12396644407632368042000),(629,12396716465226405969936),(630,12396716473473078755344),(635,123159329734800),(645,869295895367360566),(648,292185285143130405016711774231),(649,292185285143130409415026720791),(662,4501537032622934736915),(675,15034196124),(676,121510666272797),(677,140203907670182),(688,12913153249393756520478),(689,12913288357932669026334),(690,12913288357382577635358),(698,1080995317913796782),(703,436900844190040081),(705,7099155350883293563325179190558745),(714,6899906537417474179206),(723,245139331487481008941919420420),(751,571989592027619366),(766,4169459609948582707241),(770,6509813783),(771,4501537039771236974642),(774,4686022498755333808183),(775,11601817857206379846466748658047593300804906385414),(781,89070979162196),(784,58830851776553),(796,7583932476),(798,15973802119),(802,153826074712310752356334116195437035700228),(803,842261651340263558),(808,13503584177088541573222),(809,13503521126143666995246),(810,13503584177088541573166),(811,13503584176538450182190),(812,1085496718316232877),(818,1153061708111528111),(819,1153061707843117231),(820,1148548761762881719),(821,1144045712696983726),(836,631422266118201452809273213062),(838,225203073663139875),(847,382851052397142045),(869,1416257952161194309489453994390389930370252806),(872,8187764781),(873,1062955626542637201),(884,21103969179244888091607775611196112962),(887,69826371108926),(888,468414498119122961),(905,10219793473103403728900),(906,14352044320389790793794),(907,14499438098204019703812),(908,102266125000762),(909,14647012050793696116740),(910,1582191373794258791636246970105860),(911,14794586003383372529668),(912,14794766178158820032578),(913,14610172612439680614406),(914,15089733908562725355524),(915,15089787958356128956422),(918,3252489),(919,3350793),(921,3219725),(922,3350797),(923,14351918195407746891782),(924,14462598659850004201478),(925,3219733),(926,14794640053176776130566),(927,3219773),(928,3763523139640452431888),(929,11145265870186437083419186146921883588806987268100),(930,3219781),(931,3252501),(934,3252503),(936,3350807),(937,3219739),(939,3350811),(940,1947304454500553425822304321011718),(943,3318049),(944,3350817),(946,1013416030708703366),(947,59929088598036),(948,117658147291287),(949,3350823),(950,3219755),(951,3285291),(953,3350827),(954,1582191376817385069480104001929222),(957,1153061708514549982),(958,14499618272979467206722),(959,3252551),(963,3350845),(967,105558821085248),(968,10872832007),(969,3318111),(970,3252549),(971,3318085),(973,10872832079),(975,1085473624947933318),(976,277332120402588647808542720046),(977,14610298737421724516418),(978,139646433140805),(979,6899906537417474154630),(980,15053020595190753755202),(987,10872832072),(988,94568872820780),(989,2555821323262962247516906628186118),(992,92369849565224),(995,139648849559678),(996,89070912028700),(997,126454710026342),(1001,117658617004118),(1005,10872832084),(1009,1153061708313116735),(1012,105563989098560),(1014,100066430959670),(1017,544751048161910062357146738841),(1019,828762947555868816),(1021,631417430340982836227918454809),(1041,89070643593240),(1044,67077793087533),(1058,10872832120),(1061,1085464828586475654),(1074,123156175143008),(1077,7010586999660439797894),(1089,423386199433338905),(1092,76773910849008106065346618),(1103,12550676639),(1106,4169256928723025199145),(1116,8634089657920746111004),(1119,77077913200373681049804934),(1128,1148524020670529670),(1131,1148522920890466438),(1140,1053962173263904832),(1141,1148522920622030982),(1142,65893984305373307922112576),(1143,2211045117290069507489452437585924),(1145,56523665410635824920395910),(1147,128657491853396),(1149,8043699253277296517204),(1151,986391133604241542),(1153,3837287589690481082385),(1155,131952670539881),(1157,131952670515240),(1159,8523194397),(1168,105015240040582),(1170,1315850145779053014503085802869068566347513860),(1172,869299743725060230),(1174,869292046472691846),(1176,59379332390937),(1178,8043699254927503499411),(1180,9445818439364641030278),(1202,5704458259),(1203,3468379733113595944982),(1204,4169432591651031146543),(1205,391858252256043033),(1206,5704925257),(1207,12482920506),(1208,532372554574101435022293860486),(1209,71333670855769177309012108),(1210,1582186420220897410657437207363590),(1211,2271823009066154195719340926566406),(1212,7248248891),(1213,2150158270771006118228631549427716),(1214,17614096571487847244258669243318452228),(1215,5571448169104933314610),(1216,828759099802132625),(1217,828759099802067089),(1218,1153027620231053481),(1219,77380144799411771899379857),(1220,3578961118364319547417),(1221,6789194545579406074001),(1222,71335257415371104779002013),(1223,1062946280693801105),(1224,104466155298973),(1225,193140408490553001469529890820),(1226,5839167508),(1227,105557948604461),(1228,9445881489759692783776),(1229,549711876443326347088902930606),(1230,127006882062505),(1231,4464404832802060869657),(1232,69825498636320),(1233,100065961246871),(1234,3578961118363514118169),(1235,53332622712861),(1236,963870936913961112),(1237,2150173131189928875084353894891550),(1238,2150158270771006118235229424582662),(1239,4686022498754260066359),(1240,1004422574141300882),(1241,101715094208552),(1242,101715093749800),(1243,102265454215226),(1244,95668115996756),(1245,797230050293841964),(1246,869289847181066376),(1247,47834460659732),(1248,140200686084250),(1249,869292046204256390),(1250,7121271975400382447766),(1251,869290396399935622),(1252,4888632708066948946571703683711110),(1253,869295345141883030),(1254,633883637574137179581516587142),(1255,72543814187518667796119712),(1256,66527366250532),(1257,828762948092846230),(1258,106114483298440),(1259,491579),(1260,8187772973),(1261,8523317293),(1262,463042169349179571497212215443),(1263,1148519072331456662),(1264,1085468676877262984),(1265,9445602261084029558918),(1266,1062952328209211555),(1267,64986884076261718455615622),(1268,631420150498008126055739801686),(1269,1148520721666203798),(1270,77378373754333814680952966),(1271,35667149065321336745279526),(1272,58337459990928344388214871),(1273,102815948365978),(1274,9371810715761507786807),(1275,1153061707440644286),(1276,11409842215),(1277,58337681387912967446831238),(1278,4464404832802530787360),(1279,1008900880973963325),(1280,102816619552941),(1281,140200283398314),(1282,102816619421853),(1283,4787126566934298380170235009540230),(1284,491571),(1285,571989592027619350),(1286,77380661380287484470231174),(1287,69825297104947),(1288,531476438915391510),(1289,824242852501921853),(1290,61030076842052),(1291,292768064397778953),(1292,8523710524),(1293,1148548761561579707),(1294,4169450606599229276177),(1295,4169450606599229415441),(1296,66527702081572),(1297,130857387352233),(1298,702628069907439644),(1299,77380661164109754017226886),(1300,725115278295793720),(1301,46192640460199994506431454358918021137),(1302,8818584108160307765384),(1303,62870636630567371377090700),(1304,102260286201914),(1305,4686022500403527557175),(1306,8188207164),(1307,122604070289470),(1308,2555776747748960717202868393869318),(1309,121506639339669),(1310,106115422937242),(1311,1035951071812313184),(1312,59380607713316),(1313,531455546046693383),(1314,3800308533151081578537),(1315,968375087236694169),(1316,67627213717540),(1317,4464440851152175808532),(1318,925756),(1319,128655344099495),(1320,4353697344563485990953),(1321,1062962223813861533),(1322,6161744002556537618502),(1323,31434137561514137889218565),(1324,855785096552456355),(1325,8117490725474308169876),(1326,990879889488969749),(1327,855784545856987286),(1328,139653412757623),(1329,2693476858882863341588),(1330,29319144602513640148639764),(1331,968378385838825625),(1332,5704851476),(1333,126458737123478),(1334,3578961115063435575316),(1335,7583834157),(1336,508966137225617444),(1337,972895730301067417),(1338,59380540809289),(1339,5839167556),(1340,2398355985748245848089),(1341,139650191573111),(1342,968375087236694163),(1343,15502729255),(1344,62128917127200),(1345,2324541972460802875400),(1346,29319587400940849985724441),(1347,3578961117264539418653),(1348,1040435979876753577),(1349,18777536198219676280431294076728623120),(1350,7986880572),(1351,3210012722792375926809),(1352,628941247698915801787825659969),(1353,101167351906343),(1354,7248289851),(1355,1582191373794443236556237485244420),(1356,8255086612),(1357,1157494381520748640),(1358,12953395348),(1359,140203907670214),(1360,680108420758126662),(1361,126458737131735),(1362,69826907979838),(1363,531478088451285062),(1364,8302025727902194278547),(1365,102815948390563),(1366,4353683833213707034643),(1367,131403183644834),(1368,837765198806908986),(1369,1040444),(1370,9408924968254215815207),(1371,4169450606599229481008),(1372,15772418269),(1373,531472590490353686),(1374,8255086660),(1375,5704810556),(1376,9408924976504311513222),(1377,126455112474729),(1378,8634089657919538003996),(1379,468421093242380293),(1380,1053962173263528008),(1381,1076430138118160446),(1382,999917878961709203),(1383,468421096061042709),(1384,6107603012),(1385,46733270949913),(1386,572022031244574771),(1387,4169256927623245013024),(1388,9445818464105129156753),(1389,6383294111765882896529),(1391,117659958976631),(1392,572024230804963375),(1393,130307162087642),(1394,1941626),(1395,2555776748051376657561661292544006),(1396,7969822190145161560087),(1397,792729753295806604),(1398,119686534117683002794442758),(1399,1582186419313723367543556622385158),(1400,92367097765928),(1401,7969885235041178214486),(1402,4685936897923196837929),(1403,9408924974859943420080),(1404,8892393607402091839663),(1405,468421095054409749),(1406,8707655931443618734229),(1407,2576128491667288936085706539925510),(1408,17614096554156082120668578286408024070),(1409,77380144857966263972405393),(1410,1153061708246114494),(1411,9445818464106203160752),(1412,76775644991596765333880992),(1413,1040492),(1414,9408924974309784903863),(1415,129205368479917),(1416,8523309101),(1417,104465954168967),(1418,8191327264457341984921),(1419,12752183431),(1420,995408229403304106),(1421,968378385838825631),(1422,7047498506056001347724),(1423,1148550411634614487),(1424,1004372544080232510),(1425,968378385838825619),(1426,8818075149170713051174),(1427,1085496714625130659),(1428,864726316652879913),(1429,31435871591491361164263432),(1430,1053968771273293926),(1431,633898146381118055254946791468),(1432,96768634470509),(1433,9482495734384215982108),(1434,12348915797),(1435,5704744980),(1436,531485236149411878),(1437,12953264276),(1438,77077913200372033326022816),(1439,9408852893623452565664),(1440,636372513937346227216120504460),(1441,101553901355202207617187856),(1442,8892344059559786422432),(1443,7121298991500185829529),(1444,9408924974859540627601),(1445,7181140013),(1446,554626153516774707917492453380),(1447,792728653582803089),(1448,1008898683628757088),(1449,436884899929210900),(1450,1053965472738410592),(1451,2693476862732026585096),(1452,144294678971646624732516993322805295824902),(1453,31434137593039335280893960),(1454,4169450606598088400937),(1455,46734143291397),(1456,19607695129203419520865495694713159684),(1457,128657491853432),(1458,633902372345231438942044569625),(1459,14966071328),(1460,1053962173263609884),(1461,1053962173263855674),(1462,2576059158259343650326785458044932),(1463,15503056935),(1464,8523143429419132960830),(1465,1053962173263740972),(1466,386269332112014665571836854288),(1467,2150098839976533167854894152990724),(1468,999917878961684551),(1469,382846105198862344),(1470,2292174757820739162940200003551238),(1471,572010484829167641),(1472,89070979162232),(1473,1507349),(1474,2109524120271635943892842774274073),(1475,31434137529985091871383557),(1476,12961311734124079252163651856108781572),(1477,34154847880976005943558169),(1478,3578920574420452016145),(1479,2576128492272046993798200480104454),(1480,1008928376751325334),(1481,531481385778069542),(1482,56629546901545),(1483,30830265051100522454581254),(1484,572024230469492798),(1485,468430991800213540),(1486,1080995317913796785),(1487,572019281995743291),(1488,46734747344921),(1489,1053962173263822902),(1490,1008892082800304153),(1491,468421095860019208),(1492,963857191877664917),(1493,486445940937695273),(1494,2271892346101135253292025345753104),(1495,119688341966159519812812806),(1496,30788003463175),(1497,1080992568060772464),(1498,104465886920727),(1499,470472527121866869048160215048),(1500,62128916733969),(1501,140754602672239),(1502,35665377961693285969993747),(1503,17614096571487847244258675841193607174),(1504,6107602964),(1505,38387564173825979718180896),(1506,869295894964731967),(1507,1053962173935091798),(1508,1053962173263708200),(1509,973046563577538991297487060998),(1510,257510570782376071020819980296),(1511,302093036734617024374298140693),(1512,572022030372134943),(1513,67078128689202),(1514,69827176611919),(1515,1947304459941199242945950717706246),(1516,572024230804463647),(1517,572010485097603098),(1518,3505133593178214178836),(1519,3505174138769000046612),(1520,2398355983548215926801),(1521,14462679751585358856222),(1522,2398346977999235440681),(1523,6530899560409315221540),(1524,5704802324),(1525,105784551419031454325391380),(1526,6510207008),(1527,32947065818045140433182758),(1528,4169274943671021985833),(1529,4464621008333893345312),(1530,46734680629268),(1531,2150145891370502493887248864509958),(1532,3837174995301750300680),(1533,30788473266183),(1534,4353900032386247475235),(1535,819722210310119483),(1536,31434764786839241808445465),(1537,2109531549725297279084583215898645),(1538,89070979162136),(1539,1148520721598955670),(1540,713082782031271991763615809552),(1541,292756517445337105),(1542,56217190686616928200630292),(1543,2324541972460802875412),(1544,837758601670074426),(1545,59380607557667),(1546,7951019038277249810684646955024390),(1547,3578961117264539418649),(1548,57430765657737620217323602),(1549,544987237797502998),(1550,2066219999784788459537),(1551,70730425507637967457575008),(1552,1062978716488294573),(1553,2066219997585563877381),(1554,129758144053359),(1555,382851052866838547),(1556,1148524020201087126),(1557,140200686051494),(1558,14462814868371346866222),(1559,69825498669088),(1560,4353697344563485859865),(1561,71334740861516989100040349),(1562,3837174995301750218757),(1563,89070979162191),(1564,4169256927622238281753),(1565,486445940065509396),(1566,807172572763133262769930436646),(1567,3854110942182333391242529085792264),(1568,3136275291040301424665),(1569,4353710857011702718486),(1570,31434137593040984816820259),(1571,65965048824849939653355528919397318662),(1572,131949516423273),(1573,425883413369146834369548369936),(1574,144294679113628446740218321935185498767376),(1575,7583793211),(1576,7583834171),(1577,100617059410083),(1578,62129655578703),(1579,819720007125975047),(1580,59380607918148),(1581,696387),(1582,794703),(1583,8188207181),(1584,999537),(1585,925755),(1586,884795),(1587,59379332751401),(1588,1008895386972848156),(1589,100061262946358),(1590,3578920582117436104712),(1591,12953510036),(1592,17046536276),(1593,2398346976349430947857),(1594,292766963879583761),(1595,57181181681705),(1596,628911625031406149845175746576),(1597,8187813947),(1598,532539),(1599,59380809400388),(1600,9445818439364708245664),(1601,12885590075),(1602,1405088517933359832415054265497814194859343878),(1603,572024230268117079),(1604,9445818439365110898848),(1605,38387896044061079367925786),(1606,1212473),(1607,122105640140007374858846224),(1608,3800322045599298281513),(1609,8188207211),(1610,4686022466316049661978),(1611,572024229194088503),(1612,468421093242339333),(1613,69825297129527),(1614,64986773395797275393064984),(1615,16107118697),(1616,4095645589514247020580),(1617,12953297049),(1618,9777152703221035737092),(1619,864791195288797332),(1620,4685765761687112507433),(1621,277332120402588647808542720049),(1622,7423673909982476873281310869028910),(1623,14499438109751106387972),(1624,4169428062209994760233),(1625,100616455266454),(1626,2066220001434324377605),(1627,819743653069250706),(1628,38387305919409498479984711),(1629,128654404575399),(1630,104466155282579),(1631,212947450041573385342862540804),(1632,9445881488110156898454),(1633,3578961118364319547423),(1634,3578961117264539475999),(1635,5839167561),(1636,118761684983831),(1637,29319661111355400597479444),(1638,1260133678297417632908114007417335278865612804),(1639,837726161378795578),(1640,9445602261633785397393),(1641,9445602261633785372817),(1642,62128916791313),(1643,205521622862499596563317391364),(1644,77380624486822979907141840),(1645,3468379733113595944985),(1646,4058752127208035762198),(1647,66498041305729713254269062),(1648,2576170576490284032236265043787782),(1649,4685981937218005360672),(1650,531476438915391558),(1651,1040432681274646678),(1652,15436791927),(1653,292768064398032941),(1654,132045344712504656465304231175795117260806),(1655,884787),(1656,884835),(1657,53332622417945),(1658,71635717793691402094526604),(1659,2576145827663652890332513010057222),(1660,7584178236),(1661,18777171050467883509459415511735713798),(1662,21103644591356310488466182758950109190),(1663,56630687899686),(1664,7248609348),(1665,855785096552390815),(1666,62129386946608),(1667,59380607778876),(1668,2150175607069896720337866078683142),(1669,3578961117264539361297),(1670,1182071540035885519341440904007363515587624966),(1671,7121271971546856669247),(1672,745532),(1673,12953395221),(1674,101166882299943),(1675,1040432681274646680),(1676,17614096561584326929975633642000613382),(1677,7971279148033720133052654503903236),(1678,118780098020886115820675078),(1679,7971197443991127203371772161359878),(1680,62129789796400),(1681,671067132951470088),(1682,3800421139085892444185),(1683,18112557052575425572899412944074358788),(1684,531472589483565078),(1685,1582191373794627758048966672064521),(1686,53332622712857),(1687,3800421132487614603289),(1688,35893516896442798820674327258998390822),(1689,9445818464107209531561),(1690,59379332710460),(1691,33249297426074484129325097),(1692,9445881516151260184751),(1693,1153061708514517151),(1694,1148550412104376535),(1695,508966138500227081),(1696,7932955736791659593848),(1697,11342651540),(1698,1085480221749354653),(1699,12483108922),(1700,132504104542374),(1701,4353900032388126613551),(1702,1153061699789250623),(1703,7969822189595405746312),(1704,96768365756455),(1705,436893148413927445),(1706,5704851516),(1707,59380607639588),(1708,486445940065468436),(1709,9408924951217289224368),(1710,7248453652),(1711,999920078253367443),(1712,828762948092846216),(1713,9408668240539964088464),(1714,105015105896611),(1715,12819226787),(1716,8523751484),(1717,101166412513425),(1718,1040432681274597526),(1719,1153061707440677054),(1720,855785096552292499),(1721,1040497),(1722,1153061708514181295),(1723,140203907358895),(1724,9445602263284059660464),(1725,10404391531424638001170),(1726,127006882062499),(1727,864785694039113777),(1728,8523358253),(1729,9408839381174296338594),(1730,69826572509246),(1731,572024229798092847),(1732,53331682893849),(1733,864776894657568827),(1734,12349530247),(1735,140203907670230),(1736,1153061708312830135),(1737,486445940065509412),(1738,69826908110942),(1739,941353489002733713),(1740,64987068390549278136361022),(1741,101167352037535),(1742,55616823408919120069165201),(1743,531481386717618214),(1744,963840145755758654),(1745,8117409651884117090444),(1746,436900845800628241),(1747,53331213426705),(1748,999917328065290387),(1749,8187813917),(1750,77682376281323830402015401),(1751,46734143365145),(1752,4169256927623245127727),(1753,64684652648381858620825752),(1754,842274297670394025),(1755,1053962173263577112),(1756,1153061708313092311),(1757,869297544769233062),(1758,129205167038618),(1759,104466155430061),(1760,572022030372364353),(1761,39216708723984610932953954258514305074),(1762,1148519072331473055),(1763,999920078253678749),(1764,38387195225416114056388649),(1765,486445941273239593),(1766,76773873933023955104612515),(1767,2693476858882863341590),(1768,630844),(1769,1744480360882367976155257424183302),(1770,10256777044239291965461),(1771,130307900031163),(1772,1085497816954896428),(1773,120409275457693),(1774,819744203160592438),(1775,69825498636350),(1776,483373),(1777,828759099936415907),(1778,9445881514501657534679),(1779,13540261456164526620678),(1780,2066220001434055917585),(1781,3578920574420452032529),(1782,8855446054062535483441),(1783,544994934244581396),(1784,129205166956698),(1785,55616971036922052636377222),(1786,122608365330550),(1787,869290396399902854),(1788,139654083772524),(1789,16107110509),(1790,1040434329870999715),(1791,12282175636),(1792,3800308533151081504790),(1793,445890451728687142),(1794,1148548761561784510),(1795,11275149396),(1796,1040434330542121123),(1797,1153061706769350815),(1798,31434764786843090300485657),(1799,1148519072331456665),(1800,12349317273),(1801,1040432130579177622),(1802,3578961116714783662109),(1803,8117490718327281189009),(1804,842259452048605331),(1805,76775312806084401725513891),(1806,12282208409),(1807,1008900883054592065),(1808,64877494984711),(1809,89070710726776),(1810,8523358237),(1811,5977447725546404307009),(1812,53332622712863),(1813,57180309495844),(1814,999917325649100946),(1815,1008892086961569857),(1816,119988322751637602145714180),(1817,982955826400177210218504232966),(1818,117655663714311),(1819,4686004472810408943686),(1820,1405100768098650123265793863191657069852884998),(1821,292768064397901853),(1822,436884902144049181),(1823,64683287305557337866510358),(1824,864780199165861952),(1825,8486358060652213633174),(1826,1947304454500553425822304320954374),(1827,963840147165290563),(1828,436900845264035901),(1829,1416263397509832551775171659419521279791923206),(1830,1070541948429184367311914293879713815221960710),(1831,14462814868921438257198),(1832,8486358060652280864936),(1833,7969822202789545296020),(1834,7969961814929762885780),(1835,702627519077793857),(1837,6912581673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119256ec3851a15 0x396608185251ada 0x389a72ece2510a5 0x396471f80e51ada) (w 0xe3c06e80e11cba 0x389e6ff812b009e 0x40c72a8d6d1c45 0x387472b4e3f871e)) (q (w 0x256c71f894d0aaa 0x389e095804f1c4e 0x35b472bc0dd08c9 0xe3c0818e550a4a) (w 0x1b0c7258ab29cb3 0x1f9446a811109f2 0x396446d88d90aaa 0x4ac0278e2711be))) (q (q (w 0x237470e8e2e8257 0x134c1b4412b8256 0x134e1e686ec86d3 0x389e28d847b1221) (w 0xda2725c02f0279 0x389a1b4c5e708f6 0xe547084e279422 0x37407d813c9cb3)) (q (w 0x3976241899c827b 0x148a72fc0fb0f8d 0x33b421a4e618206 0xfa41e38add150e) (w 0x269c2a68e61129e 0xd3470e885903a6 0x255c43c83851022 0x387631786de99db)))) (q (q (q (w 0x13c6764e63878a 0x33b6095896311ca 0x91c138892106d5 0x5046a781ef0116) (w 0x353e07083951026 0x3d406c873b0e95 0x14140d080b50042 0x11ec28c85150a0e)) (q (w 0x386c72f40f589f2 0x257412584c31966 0x12c48e80f50e77 0x38472a894f1a9e) (w 0x204c1a6811102ca 0x35843e340f5872a 0x33b40278395027a 0x3245744d4f8256))) (q (q (w 0x13e423d85071576 0x15f42a68e61129e 0x12c09a891d0e76 0x3d442c81d31a9e) (w 0x204c0278ced072a 0x251409588e512ae 0xc0c00a404f8256 0x1d3c65780f58e7a)) (q (w 0x11742ac80f70e96 0x283c01484d10c9e 0x34dc70185cd0682 0x4ae11b8a451c02) (w 0x226209ac46b13a1 0x4aa39dc3db07aa 0x1bba095c5e907b6 0x1a941ae8e370b8e))))) (q (q (q (q (w 0x21b443b83db1466 0x172a4e8c55510ba 0x2212371c6ad0dc6 0x38ac4424ae988d6) (w 0x2d42834ced8bea 0x1c5c65784fd06be 0x98c21c4d4f98b6 0x33b424784910af2)) (q (w 0xf142fa888515d2 0x2a942a6852708f2 0x10e41318e2a9c6f 0x11ac24784910af2) (w 0x397e05387b68af3 0x15e41dd88bb1c32 0x2a942a6852708f2 0x38b22bcc5f51c6e))) (q (q (w 0x222c2a68e19014e 0xeec1e28aa51182 0x4bc09983750af2 0x38de23985ba8af3) (w 0x15e655985790a55 0x2112730c2f719d5 0x232c70c8e65814e 0xdd473088950776)) (q (w 0x4bc09985791566 0x399e1128e2a8af3 0x21ec734c0a70fd9 0x386445085ff1cce) (w 0xf6c39d88b1114e 0x13c09781330af2 0x18fc11685d88af3 0x39b63a380d89cd7)))) (q (q (q (w 0x14143d1801f09fa 0x18b42a88a691cdf 0x2a9436186d70c3e 0x17cc715846b02ca) (w 0x21a4431886d07b6 0x13c43b885d0222 0x1c922bcc57910ce 0x1ea410f822709fa)) (q (w 0x18b471585050aa2 0x1b0c36b8aa50c3e 0x1f9446788d508d6 0x39c647185ff11b2) (w 0x1fa40538e6710fd 0x39c41f288b51c32 0x234c47185ff11b2 0x13c44d812f0266))) (q (q (w 0x15fe04a857e9ccf 0x15e62bc8e6710c1 0x1d2c3a780f50e2d 0xd040d0864f01ee) (w 0x37247008d37067e 0x3d61ed8237148a 0x1d3e70c80a710c9 0x177c1dd82610865)) (q (w 0x1d3c23c88c50922 0x36042a6888f0a4e 0x24542ff8aa508d6 0xf6c4aa893d0a56) (w 0x144a3a7c87111ba 0x17a46e48e011c06 0xdd43a74513846e 0x13c455812f0266)))))) (q (q (q (q (q (w 0x407b41338af2 0x1ce43918d4f0e9a 0x246a000cda70c0a 0x15e6561895b0bd6) (w 0x1d2638f874901b1 0x141410f822709fa 0x1d3e2358e2b14d2 0x33da69bc1ab083d)) (q (w 0x11fa6a7c6c318be 0x3f470c40898112 0x4ce0998e109b93 0x399e1bb83851161) (w 0x2ca67338b291135 0xd6a733c3bb1565 0x1d3a738c0290056 0x210c42688470bfe))) (q (q (w 0x38940888e738fa2 0x39d471288569ceb 0x389441c4e758266 0xd7273ac1331cea) (w 0x35c5af4e778e3a 0x39ee71987a29cf3 0x39f62ff858109ba 0x1a7c35584fd1ced)) (q (w 0x234c73c8e7d03a2 0x1bac2a885590c06 0x1f9446788d5154a 0x1a7e36186d71566) (w 0x36940b4860317ed 0x154473d4bf79b2a 0x18b430f85ff17ee 0xfb41f58bf791a6)))) (q (q (q (w 0x1b0c55986d70d3e 0x233c46a8b2911c6 0x2364027889b0fca 0x4cc73a88611082) (w 0xc0c0e784389ceb 0x23740998e2e9cef 0x8dc6cf41339cea 0x372606d8dc89b3f)) (q (w 0xf1444c887b1cd2 0x20f44548ab30776 0xd7273acdc1009e 0x1aac2364e79859e) (w 0x439c835f195e 0x8d41188e711b4e 0xf6c5524001899e 0x662d800088db))) (q (q (w 0x41ad80e50a45 0x15642a683db0a1e 0x369e00a80468003 0x1a411a872904d2) (w 0x187c3d087151956 0x1b5c312862d0dd6 0x17d400088e70d86 0x133c287812b07b6)) (q (w 0x4cc088846d0aa2 0x60278b291cea 0x3724095c0a70fb5 0x39844458e671182) (w 0x2ca473a83db0002 0x89c71b4001809e 0x38de73288948e53 0x2acc1dd83c51196))))) (q (q (q (q (w 0x4552854d159a 0x673a83db0266 0x3724732c0a70f81 0xeec1e2885f10b6) (w 0x244a000c0011566 0x36843fe85f50e9e 0x11b61ed846d0aaa 0xf6c2368ddf1299)) (q (w 0x11b46ef893a88db 0x473a83db0222 0xd742418e6a88db 0x28cc43986a50dde) (w 0x21bc1bd855513a2 0x13c000846d10ee 0x20e2000ce7507b6 0x44400088571ce6))) (q (q (w 0x1de418640019c4a 0x11b604c80770d96 0xb24365cad506b9 0x1d3c46949d1858a) (w 0x1f9446781110bea 0x2ce26d0c8e311b2 0x36844304dc9846e 0x1a7c44d4da18002)) (q (w 0x2364471804f1652 0x17d471988d28d3f 0x23542be81d10e46 0x236447187e5119e) (w 0x226c34f83eb07da 0x2fdc36b41d1809e 0xfac0e886e51566 0x238c6d0869f07da)))) (q (q (q (w 0x1f9444d886111b2 0x13c00088d5119e 0x54c6de800c8003 0x1a7e2fb874e83a3) (w 0x57a080c1010a41 0x13f407b46e5835e 0x33843754bf789f2 0xeec43e4ce199ee)) (q (w 0xd7c6648aa490fb 0x1f1427087269b43 0x13865be86530f42 0x1b961d786e50769) (w 0x1b3c5058cc90dd9 0x377e27f85369993 0x27be2f5847b13dd 0xf6c2f4851301e9))) (q (q (w 0x97c1ad40f586ee 0x11e407285bb0922 0x368428f85230d52 0x2a942a6891508d6) (w 0x17526d0c37707b6 0x368431f89510906 0x3d43618b510dd6 0x249c099811112aa)) (q (w 0x22ac1ed880111f2 0x24f446e8871009e 0x31a41a540018002 0x134426786ee8267) (w 0x350e0708d428ddf 0x76c21c80990b01 0x1604164846c9b43 0x1564714446d8872))))))) (q (q (q (q (q (q (w 0x141423987489c53 0x1d26355833f0a0e 0x211a719c5f31c55 0xd2c06480e114d2) (w 0x39ce70888569cd7 0x39ca735c39b1cd5 0x2e0c2834e758736 0x39f60648a689cf7)) (q (w 0x234c1cd8e7f8696 0x39ae7128e6a9d03 0xed46b381af083d 0x3a02741c2930836) (w 0x2132735c0011cd6 0xf6c1bd8e3d1a86 0x13c45380011286 0x2142735ce6b11b2))) (q (q (w 0x2142742ce251a86 0xe6c1e3834b01c2 0x237474280009d0f 0x1ef465640019cd6) (w 0x1d244bf80c6995b 0x24723a4c0b302a6 0x25142fa81110e9e 0x1d3e00088111212)) (q (w 0x8fc56e83d7177d 0x38f46888abf198a 0x2424408874f078e 0x2514472837b126e) (w 0x44ab804f1166 0xf1c7088858809f 0x355448e474f8736 0x13c43c874f12ff)))) (q (q (q (w 0x13e00088e5128a 0x33145a58b591a19 0x2c046864bbf86f6 0x13c4b14b01998a) (w 0x392437640018002 0x1bb2027c6cd0aa2 0x48a724c6cd0aa2 0x11b4375449f893e)) (q (w 0x39ae65e884488db 0x10e467085591785 0xe40914bc399c6 0x8b401b82749d0b) (w 0x1654193898e84eb 0x2d665a58b589d13 0x13ac024872f0f61 0x48c0498bf5091a))) (q (q (w 0x33da745c50d0b02 0x1ec45a14e8d8c52 0x20925a1c727171e 0xb843354e8f9c66) (w 0x48c00b8e8a9d23 0xc245e14e938a1a 0x4c4c94bc38872 0x1d3407c8121023a)) (q (w 0x2a042aa84e7175e 0x338c2be858112ca 0xf7c1ed81d9070e 0x7600e8e8a99c7) (w 0x3a56375863f0d21 0x1ea25abc2f716ad 0x5c2864e978f0e 0x37c3e04e998246))))) (q (q (q (q (w 0x3a6e41c885b014e 0x1fb274ec0df0021 0x1144234e9f8836 0x1bac1678b4c9d43) (w 0xd7c1ad86a5067e 0x2d3606a80cd0226 0x2d0a236ce2908d9 0x17d4719862d1942)) (q (w 0x36847148e8d0c06 0x2acc36b804f0dd6 0x1f3441a88170d86 0x2692751c8271042) (w 0x15445e14ea5860a 0x1b0c36b86ed0c52 0x2fec752886310d2 0x10743494bc383b2))) (q (q (w 0x3a9636b8619083b 0x2e3c753c4b70b01 0x7645fd86d70c06 0x1bac4d282f10606) (w 0x3a944804ea98dda 0x1b0c375863f1d52 0x2f0c4d282eb03b2 0x1bb42a8846c9787)) (q (w 0x2f0c43188690d86 0x26225e1c1d917f6 0x3a8c5e18ea5878a 0x2d0a5e1c0010e1e) (w 0x38cc30f826b0126 0x160425b86250bea 0x2acc36b8429084e 0x1f3441a88170d86)))) (q (q (q (w 0xf741ef88271042 0x3aa604685949d47 0x13aa755c61d16f9 0x1d343d880f91b9e) (w 0xf7c1ed8baf0e4e 0x17d413547b187ba 0x12dc75587b1007e 0x259462d8c2f0b02)) (q (w 0x1b5c2138bd516fe 0x7641ee83df1566 0x18b436b4b7f8d86 0x3ab630f86d69b9f) (w 0x1b0c6178dcf135a 0xf741ef8ea91d5f 0x203c482893303b2 0x22c41ea88cb10ae))) (q (q (w 0x2fec5bf889507b6 0x4825bfce2503b2 0x187c04987a3094e 0x30bc2c08eaf0c5a) (w 0x1b5c6e084a792ca 0x2dfc43188690d86 0x2fec1ee83df07b6 0x17fc135486983b2)) (q (w 0x36044344b7f808a 0x21a60008bc31d46 0x18fc7468d331065 0x1bac6d0804f1c52) (w 0x1b0c55986d70c32 0x2f0e41087cd1032 0x15442678c5b08d9 0x2fec361846d8dda)))))) (q (q (q (q (q (w 0x360412e8bc303b2 0xd2c0538c049787 0x38941c688151c53 0x3a3640c881b103a) (w 0x2f546e08c5b094d 0xf741ef83db0dae 0x7645fd86c303b2 0x36041ea83db1d1a)) (q (w 0x438788691786 0x21a61218dcc894f 0x2f0e0008e8f1069 0x18646fd8e8910ad) (w 0x203c59b8d5d078e 0x3a3e0538b809d1b 0x22541a580c91d19 0x3a8e73388ca9d1b))) (q (q (w 0xde41c388b11d1a 0x2f0e6c083751786 0x25346a0ca591a81 0x129e5e184a69d1b) (w 0x374a5e1c0d51d09 0x108c2534dd38052 0x2e0c28644a78dc2 0x129c36b85b51d0b)) (q (w 0x3a3c42b4ea98d86 0x3ac64658eaf912a 0x18b4737ce6f0a19 0x389402785b50c3e) (w 0x20844138ab31616 0x129c37084230002 0x25945ea8dd2809f 0x1b0c6e08b8d14da)))) (q (q (q (w 0x3ace1ef83dd07b6 0x3ad642f838d0e75 0x3e43a5821f1a39 0x3aac25b87b11bd6) (w 0x2f546e08c5b0b02 0x2c2c7598bdb019a 0x2fec36183b10286 0xf741ed83cd03b2)) (q (w 0x28ac39c47b187be 0x3acc68e80cd0e96 0x22dc548850f043e 0x7645fd87b1117a) (w 0xf741ed83d506ea 0x129c754804f07be 0x32f473244a78dc2 0x1ec61c6883910b6))) (q (q (w 0x55c4578d451745 0x21ec41e8ce3052e 0x1ec41cf88b11146 0xf3421183af0762) (w 0xf1c2538eb507b6 0x41ea8ab3078a 0x7645fd84230dc2 0x129e0278ea906ea)) (q (w 0x2e3a515cb8110ad 0x160430182f1096e 0x1bac4d28da118b6 0x1b0c0ec86ed1616) (w 0x2a460ec837517f6 0x11b25edc0e51721 0x2fec2538ea51522 0x3aa41ba804f03b2))))) (q (q (q (q (w 0xe1441a404f8d86 0x32f4432446d8706 0x389442884a7814e 0x13c1e683d5118a) (w 0xd6a548c04f1c3e 0x2dbc37544a98952 0x3a244a94b6f8bbe 0x329c40186190c4a)) (q (w 0x9740538c691616 0x399c4624ce38846 0x38bc7128ce31b83 0x108c3708001009e) (w 0xe0c730804f111e 0x1b84000804f105e 0x1ce2548ca910846 0x29646344ce383aa))) (q (q (w 0x22ac1c6834b1c4a 0x26aa70fc3cd07b6 0x2c2c4ca862d0c06 0x70c0ea8b4d1782) (w 0x1bac55288f9124e 0xd2c1c688ab0d86 0x387c71780a718d2 0x441783871c4a)) (q (w 0x1b84211888f12aa 0x26ae0278a9110e2 0x1864312868f12a5 0x26ac21c82eb1616) (w 0x1b0c375863f0e1e 0x441783871c3e 0x108c548887112aa 0x13c6e0804f0dc2)))) (q (q (q (w 0x3ec1b649ab9b02 0x864255815e9523 0xdac1d883af01fe 0x2c4c1a580e106da) (w 0x109436d4b4d9522 0x17dc48d4dc18d86 0x38be53a88469c3f 0x2e62732c62b10a9)) (q (w 0x9ca5ccc6c31b82 0x3012752cd9b0632 0x3634744834b10d2 0x3aa61e38d5490d3) (w 0x186440c8869102a 0x1b842118a751b02 0xdd45cc8833104a 0x2dc2434c46d102e))) (q (q (w 0x21a4418824b0d86 0x21a623688171b82 0x2c521b1c4f906c5 0x384441c4b718a52) (w 0x3aae1ba83851733 0x1b0c1ba8dab1ce6 0x32cc23c8a549d67 0x21a275ac103162a)) (q (w 0x36ac73a4eb39d66 0x39d675986c310d2 0x157c31686f10c1d 0x11ac53a847b0ab6) (w 0x3844307c843109e 0x36ac2a68b711c6a 0x179c3778aa51b0e 0x37041ba89ab1cea)))))))) (q (q (q (q (q (q (q (w 0x9743618869069a 0x2dc62df84851d66 0x37062428b151225 0x36ac73ace11108d) (w 0x21a41ba8b710d86 0x29ce2948a7296e3 0x395453989d31cad 0x215a539c5290206)) (q (w 0x36ac7394e579b56 0x3aaa759c6c31ce7 0x214a755c6c31b56 0x1b0c6d58eb79c22) (w 0x29cc241899d1d73 0xdd47598eab1356 0x1eda434c86916e2 0x77a4cec9171ada))) (q (q (w 0x2a4c5c94b7180d2 0x50602581409527 0x2172755cb2910ed 0x108c5948eab06f6) (w 0x206c1bd88349d57 0x246a75ec8691d77 0x20f275fc8a106f6 0x3b063618e111b56)) (q (w 0x1b0c760837b1ce5 0x21a64348ebd06ea 0x3972739c6c30dd5 0x109436c4e5d8a52) (w 0x1b0c1c38dfb1b0a 0x256a6c2c66d10d2 0x4441ba8d851a2e 0xe1c458838310ee)))) (q (q (q (w 0x395a6c2c86906f2 0x1b0c43483871702 0x90c1498dcc9703 0x1b6430c82b91702) (w 0x225436186e10846 0xdd41c188771b02 0x21a41c383791162 0xeec1e38eb09703)) (q (w 0x21a41c38d811702 0x360444a83210696 0x257c1c1887706ea 0x2e0643483871b0a) (w 0x31a6c2c24304e5 0x3a92082c105029a 0x65c7264dcd8496 0x74272bcca9086a))) (q (q (w 0x191a752c5410a86 0x1a9c2e54eb180b2 0x3a940c34ebd8a0e 0x11842db4ec382a6) (w 0x22743be4ec588b6 0x19c633884329d8f 0x42764c5350f41 0x1d62765c18702a6)) (q (w 0x65c3ac4ecd8326 0x3b3e1d681848eb3 0x2b22768c2cf0f41 0x70c6714ac9801a) (w 0xd6c53f851899c7 0x169a53fc4f901de 0x35642db80cd01aa 0x2a4a769c46b0bde))))) (q (q (q (q (w 0x2152549c47b1542 0xc146904aa19b56 0x7043b483b09dab 0x3b5e65e80108383) (w 0xf3476cc38f1699 0x39160138e449db7 0x4276eccbd0f81 0x395c3764edf9d4a)) (q (w 0x23240538ed69caf 0x3b2a76bc3cd07aa 0x29c76f4ecb814e 0x296e2a18a5a9dbf) (w 0x38a2770c38d1699 0x3b8e40a8819071a 0x396441f4ee19dc2 0x21aa72ccee1103a))) (q (q (w 0x2072435c3951626 0x19c436c4ee19cce 0xeec6a1883e8ce3 0x1b0c33886ea9dcb) (w 0x3b9e757834a8ce3 0x312c639ccfb18e5 0x3ba667c87d91102 0x10e2735c0a71cd5)) (q (w 0x3132775c1d50612 0x224a776cbdf1782 0x389442a8ed71b02 0x12c426b4ed79ae6) (w 0xae4529828f052e 0x10e41758ae51ddf 0x371c74e8ecb0376 0x224c46480a71dbe)))) (q (q (q (w 0x153455983c50776 0x3b5c7128855154a 0x35cc3618b811356 0x3b5e657835e9d97) (w 0x22a76fc1cf0875 0x13a2778c0310212 0x3bce33c867d096e 0xc1477ac5fb04d1)) (q (w 0x3bde013802b0faa 0x11ac2db86750929 0x9742bc44958b52 0x2c0e3848b028af3) (w 0x2e5a09ec38f0279 0x1af41b14b97805a 0x2a461c78a9086c7 0x358a506c7051419))) (q (q (w 0x246f94d63872a 0x367e3608d9e9be7 0x3aa6e4c5e51b91 0xe245c540eb84ba) (w 0x130e6c684c29717 0x389a2d3c4610b4d 0xe3c5394e278d7a 0x3b961e38ee494e7)) (q (w 0x372a4b8cb1312e1 0x1a746cc45e58bca 0x27be35e89ee9627 0x144a6ccc3831719) (w 0x134427045138d72 0x1ae63778ce089c3 0x2d625dfc3c5177d 0x31745a14b59878a)))))) (q (q (q (q (q (w 0x317635f8dc89687 0x364a56bc38515ad 0x178c5cd4ce18be6 0x144e1bf85128bc7) (w 0x1d625acc2ef16b1 0x1d6621a8433012a 0xd7a5cdc4fb0a6d 0x283e0ce8199141e)) (q (w 0x192e32582350d95 0x64c5ec86a506bd 0x37263368eca8d97 0x372435782791235) (w 0x372e0838e189b93 0xe9270ccd6b0985 0xfc5cb4ef989ae 0x3bee55d8121008a))) (q (q (w 0x2b5635d8ad5151d 0x339a77ec38d06d9 0xe345444ce7871a 0x11842f685ba9dff) (w 0x357c5b14f0188b6 0x62476181b700be 0xb7c14b84d7083e 0x203c0a98cbd076a)) (q (w 0x3c0e0a781889abf 0xf3441a8ed91161 0x3c161ea88cb07b6 0x20d2783c62d0b6d) (w 0x3b0c4224eb39d66 0x7cc7308895014e 0x3c26712885701c2 0x26ca785c54116c5)))) (q (q (q (w 0x2e047828eb31e12 0x232a759c8351356 0x31ee3618eb318f6 0x1b6a759cd150bbd) (w 0x1aec41a88b11426 0x3b3a509cc7b0d32 0x212c26b82b7180a 0x280472887a7014e)) (q (w 0x207440c8d8d140a 0x205455983bb078a 0x1abc4d5825d1b56 0x207263dc6c30b7e) (w 0xf1c1dd83c51dc6 0x3b2c63d88171566 0x173263dca130d5e 0x395a782c02d0056))) (q (q (w 0x15dc2d28f051db6 0x2e045ea85e91356 0x20fa784ce250d5e 0x395c1ea8f0d9c22) (w 0x3c245ea85a51e0a 0x2e042f489ab0aee 0x3c263618e250d5e 0x213a75ac5291d69)) (q (w 0x3ad4708884315fe 0x1abc2d28dcf1e0a 0x22c326808d0a9a 0x102420586eb0dda) (w 0x26ac6c68e51079a 0x1bb66c385bf0d5e 0x97437683bb1e19 0x3c2436185e9078e))))) (q (q (q (q (w 0x213c30783628ddb 0x38d473a85e71c22 0x361c5ea8b9914e6 0x389450986af1356) (w 0x284c63d86ed0d86 0xf541dd8e568c1f 0x2064714881d0ddb 0x1f342bb86af1b02)) (q (w 0x389440a86c3104e 0x2bfe35789ab1702 0x363457f8dcd102d 0x2bfe3578ecb1062) (w 0x37441d8e090f91 0x3adc6c0834b01c2 0x1bb441f4c7b9c4a 0x38443618bd50fa2))) (q (q (w 0x15dc5c08c7b0d5e 0x1abc57f8e251356 0x92c70c8e1a8ddb 0x38406e88390f92) (w 0x272402584c295ff 0x36345cc8e5d0496 0x272621186e115fe 0x108c3708aff0695)) (q (w 0x284e509894295ff 0x2e665878ddb1b6d 0xe9c67f8d87041d 0x31ee1818ede841f) (w 0x30ca6e6c0a70c35 0x33f2619c4ef0c6a 0x13fc28b4cfd8c5a 0x34a66948a8e9c13)))) (q (q (q (w 0x2dba70cc3c510f5 0x3bc6944b6f8d76 0x16458e81849a53 0x212c04584d71c37) (w 0x13b2714c40b0812 0x215a276c7370f56 0x3ad644a8e5d9cd6 0x3ad26afcea51abd)) (q (w 0x31065098c411b02 0xf3448d88771286 0x3b3e7678b4e9e13 0x257c42b8eaf1c51) (w 0x203c6e48e251882 0x284c1c18e61112a 0x21dc784891b1286 0x39847128ee69883))) (q (q (w 0x108c1cf8a130706 0x310445883db0222 0x3b9a509c8771426 0xe343618d811b56) (w 0x92c6b58ef09883 0x284a6b5c38d19ce 0x357c4224a139882 0x108c7128857014e)) (q (w 0x284c6c088950dc2 0x9e40274a139d46 0x284c4aa891b1286 0x9e61c68d40809f) (w 0x1ea2509cbb7023d 0x214a5dbc6310c46 0x3106427883d1a5e 0x2a5a5abc04516ad))))))) (q (q (q (q (q (q (w 0xd741af823b0472 0x357e1c78a669a5f 0x39a2714ceff10bd 0x30ca554c83d1552) (w 0x206440a8b9908c6 0x2d3442f4c33903a 0x30cc1c7860f0dda 0xf3402786af1d96)) (q (w 0x1fca5a6c3db07aa 0x2304445884d071e 0xf3472c8b4d1056 0x1fce1e383c507aa) (w 0x206c39d8aa910f5 0x2acc1e283c70fe6 0x2f8c37447f387b6 0x1bb2554cbd50efa))) (q (q (w 0x1bb6027838f0c1e 0x108c00089ab1055 0x602786af0dc2 0xf142a18b991031) (w 0x20747128ab3102a 0x43f983cd07aa 0x183c4e48eb8969b 0x2acc1c786ed078e)) (q (w 0x1abc5a68ecb07b6 0x3ae24e4c04f0002 0xe3c376860f1c52 0x27241ea83db079a) (w 0x2c3c5d149c9969a 0xf142a0854310f6 0xf347128ab3107a 0x27245f1c73b07b6)))) (q (q (q (w 0x2d323f9c0010fe6 0x229c1ea88c11db6 0x205a1eac3db0fe6 0x21a44ed8ee31cae) (w 0x209c3e6804f0d5e 0x30ca3f9ce250d86 0x20641d08b990a86 0x1c4114827902a)) (q (w 0x61457289729393 0x212c26b808b00b2 0x209c204840b1392 0xf1440c80a7180a) (w 0xf5400085770fe6 0x1b0c02786af1d96 0x1fce7708e25102a 0x183c1c78aff1d71))) (q (q (w 0x183e1a6838f0dda 0x1fca376c2c90eb1 0x208a307ce250c1e 0x301441087cd0e92) (w 0x1e823a4c815014e 0x1d223f9caa900e2 0xf1440e88190d5e 0x21a47128ab30776)) (q (w 0x1d2640d804f0d5e 0x3840538ec30fd9 0x7cc43d83bb1132 0x21a441e8e611566) (w 0x209e712804f0d5e 0x32a421a86cb1c99 0x39c402786ef0d5e 0x3d422e8b948d97))))) (q (q (q (q (w 0x10e207ac04f0d5e 0x32ac3d0875d16e2 0x37242ad855f0e42 0x13c37786af10d2) (w 0x1abc3758dc90fe6 0x28545688c5b009e 0x1bac6e78aa508d6 0x1fce02786af0d86)) (q (w 0x3840538ec30f6d 0x211c45d888503e6 0xeec3f9c7f315ff 0x3d42bb86cb1cc2) (w 0x21a42fa86ef1ce2 0x3894413804f0d5e 0x3b0207ac7490002 0x3d43a4885d0736))) (q (q (w 0x25da365c3d50c1e 0x10d40e781bf13a2 0x1bbc73886af0866 0x1bb42194827809e) (w 0x39c43778aa50dd6 0x21a4361804f0d5e 0x1bb62bb804f0d5e 0x4d45688c5b1cdd)) (q (w 0xe6c73a413588d6 0x373c326813510ce 0x1bac3f9804f0d86 0x13c35785770dde) (w 0x1bb41dd83c50d86 0x4d42f98afe826b 0x1bb402783c50776 0x3d43a480011c4a)))) (q (q (q (w 0x3d636583d50c1e 0x344431681bf1359 0x1b6411f84351952 0xe1473b86c3078e) (w 0x1fe448f83d5009e 0x8f209ac0f511e2 0x361c1078cff0686 0x8f66d68d32841f)) (q (w 0x8b4460808d0985 0x361c67f820f0e4e 0x2444241823d127e 0x21b445387f9123e) (w 0x1abc375863f1276 0x18b43d4876b009e 0x8fc688855f0c32 0x2504107caa51432))) (q (q (w 0x229c539893b1ad2 0x247c357837506f6 0x1b0c436804f11e2 0x1abc338423d878e) (w 0x1abc1074343809e 0x1b0c478891f009e 0x24ec1e383431282 0xe6c41388a714e6)) (q (w 0x222c11e834310da 0x4d41e389db078e 0x3d441583d50002 0x29c76187da826b) (w 0x222c1dd88c101c2 0x15dc3618e611cae 0x7cc3fc891f07aa 0x44158135109a)))))) (q (q (q (q (q (w 0x13c07a83850d5e 0x21346a1882a841f 0x3d4107886d026a 0x4d6053887a81eb) (w 0x2faa107c3c510f9 0x2f7c39e87b5132a 0x2f544d585771816 0x13c35783870d86)) (q (w 0x1b0c5528d87047b 0x23ca1a1c04f0d5e 0x2f1a1eac28f1df2 0x177429387cb0a26) (w 0x16541718ba30216 0xebc15d80590116 0x212c25084ad07aa 0x1bac31f8aa50a9a))) (q (q (w 0x119402786af0d86 0x130e0538153029e 0x169c3d18e310b75 0x1eda289cad1142a) (w 0x144e289860f88d6 0x35406686eb17aa 0x29c6e785f508b2 0x13c35786c302a6)) (q (w 0x19c605381530f22 0x11642fa8dcf0a25 0x17c0dd81d117f6 0x29c338818b030e) (w 0xe1c36186eb17aa 0x334064804f0d5e 0x2a942a68dc701aa 0x1a4222cc04f0d5e)))) (q (q (q (w 0x5dc15d88f309ea 0x1bac31f884b0986 0x55c02786af0d86 0x1f2c31e814f02a6) (w 0x18fc05389ab02a6 0x13c35786c30dd6 0x23cc42582ba8987 0x19c60c481f703ce)) (q (w 0xa3c2ca82550bb9 0xed402c80a708ca 0x1f2c31e825d0ce2 0x17c0e845dd814e) (w 0x177406f86719b46 0x2ec41a184c31b8e 0x1bac2a6863f08b2 0xe1c4d58111154a))) (q (q (w 0xd0e361804f0d5e 0xe1c5318cbd1cbd 0xacc7774459809e 0xece1d9818b030e) (w 0x53c42583d50571 0x2c5c6ed83b302a6 0x3241d981530fda 0xf6c2148ddb08b2)) (q (w 0x1abc4d58343079a 0xec21a1c0a7009e 0x29a43db43b3879a 0x368c7588ec287ab) (w 0x3bba22cc00701be 0xc8406481871b8e 0x153422c87c107aa 0x1abc4d583b3154a))))) (q (q (q (q (w 0x23ca1eac0a7009e 0xae44c782970962 0x54c3e08d450642 0xd0c1ea8157029e) (w 0x29c02786af1d96 0x30fc02287b68687 0xf34213842917c6 0x1abc1c385f51356)) (q (w 0x144c37543d5809e 0x17d45638dcf07aa 0x26ac75280a70f22 0x1b0c5ea896518b6) (w 0x1eda1eac04f0d5e 0x6cc2938bc7198e 0x12c41d888f3036e 0xc8415c898f052e))) (q (q (w 0x150405387c108ca 0x1abc4d58ea50a86 0x1ec41cf44c3809e 0xaf41a58321075a) (w 0x130c0bd8179057e 0x108c088834307aa 0xa9402786af1d96 0xf5630c8b0a8687)) (q (w 0x27cc3e443438686 0x4744ca8dd28987 0xf6c1ef83dd0852 0xf7602783871816) (w 0x16da1efc46b108d 0x2b442d385bb1a4e 0x2ebc108871a8a27 0x994281803f0d5a)))) (q (q (q (w 0x144c21383dd04d6 0x1b0c6e785f5158e 0x84602786af070e 0xf7605983df0a25) (w 0x1f4442188490986 0x17d456386c31b9e 0x6bc1f743df809e 0x27944258e83035a)) (q (w 0xf740d6c7c90012 0x108c2fa8ac707be 0x210c4248ecb0dc2 0xd0c3618dcf0fa2) (w 0x211a1eec04f0d5e 0xe341efc34b1cfa 0x18403d83b1083e 0xf3474a40618dc2))) (q (q (w 0x108c03084ef0762 0x13c35786c31356 0xc8415c828f057e 0x1745b440619072) (w 0x1c0ac815d0116 0xa3c14b8061035a 0x20e419082bf0572 0x3b2c370842307ba)) (q (w 0x1861a1804f0d5e 0x6b6552854d0a7d 0x144a030c3d500c1 0x1f645ea896515d2) (w 0x2b1c3618dcf1102 0x13c35783c50bea 0x1ec2a180628687 0xb7c69b841f030e))))))))) (q (q (q (q (q (q (q (q (w 0xd2c1c683b1076a 0x1432031c85b0dc2 0x130e06483dd95d2 0xd0c4d5842300c6) (w 0xf14030804f0d5e 0x191c00387b880c7 0x150c0fb8b731be2 0x130c0c581850a82)) (q (w 0x13c35789ab00c6 0x185a031c3c500c2 0xf34375863f15ca 0x1b0c3dc829d075e) (w 0x2dcc1a1c04f0d5e 0xb6457c45dd878a 0x1ee41b28299075e 0x177427784c500b6))) (q (q (w 0x13c35789ab02ea 0xb661e2815302ae 0xd0e1e281530685 0x135c14c8d65075d) (w 0x13c35789ab0012 0x2dcc2a1818d0f72 0x55c4d582d90686 0xf1402786af02a6)) (q (w 0x3b2c03183c50986 0x18e030804f0d5e 0x18403183c51075 0x18e518851280c3) (w 0x217c56389b70166 0x22dc6a387e117aa 0x13c35786c31b9e 0x25ba16cc0610776)))) (q (q (q (w 0x31c072835f0d56 0xe3439d8899136e 0xe1c60882d90696 0xeec030804f0d5e) (w 0x16d45f3821a85b3 0x1b5c14a8b270a26 0x22dc3f088b912ca 0x135a1a1cac71b9e)) (q (w 0xe7c1a1818718a6 0x217c00481110696 0x135c4258aea89df 0x3ac0f3817d0bbb) (w 0x44442f84ef0686 0x1cec0d643438012 0x13c357834b071a 0x13be1c68d84835b))) (q (q (w 0x1abc1af86ab0a0d 0xba230bc04f070e 0x6e4045828d0482 0x153431f861701ca) (w 0x226420c8aa50dd6 0x62402c84ef0e76 0x1b0c1dd86e10846 0x3c0d680c90012)) (q (w 0x3b2c6a28321164e 0x106602786af041e 0x5f4277caeb09ad 0x22e400781ad0832) (w 0xd0c1908d45164e 0x26ac21182d90012 0x1b0c5ea820f1d96 0x1841dd8d470d5e))))) (q (q (q (q (w 0x8f20d6c04f070e 0x2a943758c031942 0xafc2da821105d6 0x1b5c31985130b5e) (w 0x26ac45c817b12ca 0x1f845ea820f1d96 0x6b43618dcf116e 0x1841dd8d47158e)) (q (w 0x84602786af070e 0x18d45b581550955 0x20c18a82bf0c66 0x7dc0f381751562) (w 0x26ac088821101d6 0x13c357820f1d96 0x1841dd885f035a 0x79c0ba85dc847b))) (q (q (w 0x8f4004821101d6 0x3b2c4d5811110be 0x184107804f0d5e 0x3082108c1ad0776) (w 0x5340458b6b0c66 0x1644db800702aa 0x2dac0aa89b6829b 0xeec0a682bf0c66)) (q (w 0x8446a28321035a 0x83c02786af1d96 0x90410d414d80c2 0x164045828d02ab) (w 0x22ea11ec009031a 0x5dc15f86191876 0x3c0a8823d0192 0x5466a28321164e)))) (q (q (q (w 0x22e40a8817509dd 0xc840a68009164e 0xeec6a381ad0422 0x13c3578ecb1356) (w 0x20fa0a6c061041e 0x1840a681518776 0x16ea030cab3078e 0x17c5e4414d8b4e)) (q (w 0x216c6ed8b0f031a 0xe341a541ad9072 0x22345578d3c8423 0x8f644b888f1126) (w 0x21544298b1f109d 0x85a120c85910a2 0x1b6c36f86a10b6a 0xa241ac833f157e))) (q (q (w 0x1e243b9872507ea 0x3341d0877d0f52 0x1b7c25c806501aa 0x344411f8abf18b6) (w 0x18421d80910242 0x1f5c2ca8ca685b3 0x3c0218ac83910b6 0x18e467d80030456)) (q (w 0x1cdc3b180d512ee 0x97465340039a22 0x2fec51c834d0006 0x18421181110876) (w 0xe16c80c90742 0x224c446870313ed 0x3b1a16cc897111e 0x1ddc1a5823f071a)))))) (q (q (q (q (q (w 0x3444526825d061a 0x11c455f43438192 0x1a321a1c3430833 0x13be18685b504c2) (w 0x13bc33683051215 0xebc3bc871b04fa 0x1b7c362849d0f46 0x2afc36d8a0918b6)) (q (w 0x48420c83431a22 0x67c06a80cd0876 0xc036806707b2 0x12e43904003879a) (w 0x1b7c55f8c5b0d8a 0x3ad2033cd110db6 0x33ea001c3cd0006 0x344404889770c72))) (q (q (w 0x27f45fd812317d2 0x10ec048812280db 0xa6014811c8687 0xfd43c683430e7a) (w 0xc1d0806100da 0x8fc144868c80db 0xd541318a970ee2 0x2f0c5f4807706b2)) (q (w 0xc0c5fd811d0246 0x1b400183a113fa 0x1b460580291472 0x303c00183a100c2) (w 0xf3475a40038006 0x2e6a001c0030053 0x10644d6406d8d8e 0x10ea1a1cd11047e)))) (q (q (q (w 0x3ad2001c003058e 0xe1e68003070e 0xc6d586a31741 0x2a6c37d40039c3a) (w 0x1a6c10983608833 0x13be31886de8427 0x19e2b180670f69 0x1df22ddc9f71299)) (q (w 0x158c55d87b308ba 0x1841ec888301de 0xe1c1bc88b08bbb 0x8642568cba86f3) (w 0xebc1a5836b0186 0x185e58b83750762 0x152346c6151975 0x6e15882af0036))) (q (q (w 0x2d2c31c87150e62 0x1f1a02ac62b1a22 0x225c42c841b197a 0x72c70e8eb4855f) (w 0x3a7a158c3cd0006 0x16c52e46cb8186 0x12cc2a1808b189a 0x185455789e90012)) (q (w 0x1bb62b4870105c2 0x1bbe47a87fd1359 0xec41d7814f0dd9 0x2dd463c86ef1bb6) (w 0x34445a584ef068e 0xf34030834d07ae 0x7540e181cb0376 0xa94001842b03b2))))) (q (q (q (q (w 0x1cd4317801a868f 0x34445a586ed8f52 0x16c0c680c917d2 0x3c04584b30a86) (w 0xb8430a8aaf0012 0x9f415285690e02 0xec40a78ddb075e 0x2d2c27786ec8ddf)) (q (w 0x1bbc47c87319a22 0x1bbe1e683af04fa 0x22a43b483ef0fa5 0xec40888cbd0dde) (w 0x15442a46ef879a 0x210c42789f70e06 0x72c0dd86ef174a 0xc21681d903aa))) (q (q (w 0xf341d7827d068e 0x154484873080ab 0xf3403083af04fa 0xc21681d50396) (w 0x344444e86ec80ab 0xa7a1a3c4ef1696 0xd1c58b83ef095a 0x143c3b483af054a)) (q (w 0xd1e1d88cbd0222 0xa7c00d8b0d1cc9 0x20f43d483ef0e6a 0x72c1a38ba51086) (w 0x2d2c68882a503aa 0xec43b483af09de 0x1bb200dc1110a1e 0x72c030801b1212)))) (q (q (q (w 0x13bc5a58d1103aa 0x177451c82c10596 0x38d46888b4b09de 0x18402a850f0d66) (w 0x7540e183a1079a 0xac4001842d03b2 0xb6431c8ee88037 0x3a7202acd1100c2)) (q (w 0x1f4c67c89f70e06 0x17c0c680c9189a 0xd1e68889e90a86 0xd1c47c88010685) (w 0x376c1d782970836 0xd1e1d8814f197a 0xd1c25989e916a9 0xa5c1d88ddb029e))) (q (q (w 0x1f441a14347875e 0x70c02a83471086 0x6ec0e581d903aa 0x220c71a87ba80ab) (w 0x1ad468880550a1e 0xf34030834d07ae 0x10ac0ec81d50386 0x15600d82b10006)) (q (w 0x1f4420d8cbd0f21 0xccc51743478fb2 0xe3402dc4f100b6 0x1a3430a836b16e6) (w 0x15a458b87010116 0xb64446887b0cda 0x6b216cc14f111e 0x241c2fd8ac51d36))))))) (q (q (q (q (q (q (w 0x19a438185751dfe 0x420d6c56913ee 0x27dc0d687031a42 0xebc14b87ed0fa6) (w 0x106c4328cbd0836 0xec46ed8cbd05b2 0x11477941ad875e 0x20e43d685fb190a)) (q (w 0x33e431c8eff0efa 0x1c0c42a85751a22 0xa5c2b489f70cd2 0x210c41d883d109e) (w 0x108c08881ad174a 0xd1c1d781d50742 0x6ec0e581d900c2 0x21ec1f787b8895b))) (q (q (w 0x17d45f744f1997a 0x2fbc43845dd958a 0x1b7c55f85dd16a2 0x1641c68349031a) (w 0x1fb458b859513d6 0x32f4278841b052e 0x286c4d845dd875e 0x17ec690468d8cd2)) (q (w 0x284a376c65f10aa 0x215408981170bf6 0x1bec2a687031836 0xb7441c86ed0cd2) (w 0x20f44f58c07071a 0x143c3b485dd174a 0xb0416882cd095a 0x44402a83471472)))) (q (q (q (w 0x10b40ea81c30742 0xebc1d882b10856 0x6ec0e581d90036 0xabc1e680610006) (w 0x18400181cb0036 0xec4424003879a 0x1ce438d8d1d0246 0x824045808d0e46)) (q (w 0x1c041708aaf0012 0x27fc440888d0ad2 0x15a4716401b97f6 0x6c20d88650fa6) (w 0x50c1d783c5017e 0x32f4088834d1346 0x1ee200dc3b1029e 0x2343914055878a))) (q (q (w 0x82414c83650e36 0x47406480d500aa 0xf143ec8881017e 0x32f41d88143075e) (w 0x1b1c35642b181de 0x1c6c65785630426 0x1cf439187390f6a 0x22c52d84b08857)) (q (w 0x32406a842b011a 0x38d428c811d08ba 0x1840148c1b017e 0x376c0a183c5078e) (w 0x13e428783b1029e 0xa3c14b86c101de 0xf5c1ec801b0562 0xc1d784250852))))) (q (q (q (q (w 0xac420d8865079a 0xf5c21484250036 0xf340018cbd07b2 0x2abc00484d68037) (w 0x22342b4870105c2 0x167429042b193fe 0xd43e9856913ee 0x106c147886509ae)) (q (w 0x10b665e83af0562 0x15400482990115 0x32f41d789ff03ee 0x3412256c3b1029e) (w 0xc546a280110bda 0x354215803f0126 0x12c405f811d0242 0x135c60d80250fd6))) (q (q (w 0x109c211802903ee 0xf5c0a183c70852 0x13e465e8ddb07b2 0xebc14782970836) (w 0x10b407786c1095a 0x10941a683c51346 0x6c0b9811100c2 0x219400183cd0762)) (q (w 0x32f400d84ad0836 0x348200dc3cd0006 0x18fc42a88470bf2 0x27dc38088570e06) (w 0x106c3e440298ad2 0xf3418ac3c51076 0x12b600183c70036 0x2b4421580170241)))) (q (q (q (w 0x1ed475a8c1b0ac6 0x564045808d0e7a 0x3bc25680070166 0xa442780af09f2) (w 0x1f4441d8851051e 0xf5c1ec801b1086 0x109c2128061069a 0xec41e283c70852)) (q (w 0x6e1e68003075e 0xb642b482e10cd1 0xec421182b1111a 0xa643d8ddb075e) (w 0xa4287876909e1 0x18fc33440298762 0x135c3e981ad0ad2 0x22428c40af962e))) (q (q (w 0x9942358115043e 0x25942fa8bc3187e 0x2b1462d8a77132a 0x8b416e818d0b7e) (w 0x27ac603838d0692 0x143c27c86b30ed2 0x135c02c8347015e 0x1fb458b8eb50b2a)) (q (w 0xa420d8297051e 0xf1c03084230222 0x32f41d783b1078a 0x223c20d88648113) (w 0x2261e28cbd0112 0x20e42fd8ea1187d 0x1c0c2ba88551dfe 0x6b62b489f70cd2)))))) (q (q (q (q (q (w 0x144a158c63f0dd9 0x2342fd8a3917e2 0x22c42a84b3033e 0x1c0c5b480b31836) (w 0x286c346854d0362 0x2f0c15886690df6 0x301c1c682dd1072 0x6b4427876913d6)) (q (w 0xa5c1478b171d6a 0x1f4441d883d10a2 0x44400d80891086 0x109c21283a100c2) (w 0xec41e283c70852 0xabc1e68003075e 0xf141e383cd00c2 0xa643dc401b8006))) (q (q (w 0x32f41d783c50113 0x2fc74c8716835b 0x23439c82b19a3a 0x1f6400482090116) (w 0xf640d687b91102 0xf14214842507ae 0xec40a78cbd0286 0xeba0d6c3cd0006)) (q (w 0x1ee2044ccbd0112 0x38e427542d9997a 0x15f42c080450346 0x34743d681210a26) (w 0x17d408e80cd01aa 0x12cc44a838d10b6 0xfbc007836b01ca 0xb641048219053a)))) (q (q (q (w 0x2c5c044808b011a 0x1f6444081ad10f6 0x10a421283a100c2 0x376c1d7801b078a) (w 0xf3400183b1029e 0x294c258808a835b 0x1c443408687131e 0x53c6ed87010dfa)) (q (w 0xebc14782970762 0x108c2be83478a9a 0x6b400d85770852 0x4720d6c003079a) (w 0x1fb41a489eb01ca 0xf1c18a44258192 0x118c2634315879a 0x1c0437e87110d02))) (q (q (w 0x15f42c0854d09b6 0x57449a808b00ba 0x108c18a800702b2 0x15dc2a383b10852) (w 0x6b441d828f0036 0xc1d783c7078a 0xf3403082af079a 0xe00183c5078e)) (q (w 0x22c00dc5431c2d 0xa6414e800f09ae 0xabe29e89b0835b 0x19ea18ac6b319c9) (w 0x1e6a215c2ff0c56 0x5ba231ccbd0836 0x50c0e583c701a6 0x312c23183b11092))))) (q (q (q (q (w 0x27dc381892f0856 0x1cc03584d10996 0x126c24c849700ea 0x133426783151246) (w 0x2fb2035c061126e 0x1ac039c92703b2 0xc4998003079a 0x1ae13c88768007)) (q (w 0xd2a03ac1071df9 0x21dc4d4838d1456 0x9e663e88ca82df 0x9e2215c0d31329) (w 0x7544fe44638006 0x344467c8cfb135a 0x12666a38d20892f 0x317c24b849b884e))) (q (q (w 0xf6445b88bd0fc2 0x125a256c00307ae 0x1b5425644978c72 0x125c2138d470cf2) (w 0x22dc44c83d707b2 0xc3f088c9117a 0x18e463989ac884f 0x125e1c38d1119f2)) (q (w 0x228c44e87dd115e 0xeec1e883d3079e 0x1c0c380863f084e 0x118c1e689f70ad2) (w 0x153438186fc895b 0x18fc38044c79106 0x220c2a684c7084e 0xc1e688991186)))) (q (q (q (w 0x109e63e8463095a 0x2afc04c86c51a31 0xe1c60b8d110db6 0x1eca256c1d90b02) (w 0x8e42b28a6d1a3a 0x2dac2e5853106b2 0x231c15f805f0b4a 0x1a1c31f865f0cb6)) (q (w 0x143c37e87010d02 0x22dc3f083cd00c2 0x20fc107854d07b2 0x25ac24388ba898f) (w 0x13c646184f914ee 0x13c426387110df9 0x153425683c71a8e 0x1ad40ec85811a5a))) (q (q (w 0x226446283d707b2 0x108c3f088bd116e 0x118c1c38003079a 0x2b02213cc7d084e) (w 0x1c0c37e86fb0ad6 0x4844b280f8895b 0x1c0431f867d0126 0x330207cc50f0ad2)) (q (w 0x15ac60d808b01ca 0xdca263c6fd0a9a 0x22c072885f048e 0x161c2b58c1b01d6) (w 0x34822b2c54d0b22 0x159438085918c7e 0x351c07c88c3098e 0x1d3425688c90612)))))))) (q (q (q (q (q (q (w 0xfd404681d50f16 0x118c1c381111472 0xf340308b17069a 0xc45e87e1084e) (w 0x3bf408389b681f3 0x2b5c42f838d14b2 0x232431f849b1192 0x27dc2b487030e02)) (q (w 0x67c0d18c1b1186 0x118c00183cd032a 0x333c4634107884e 0x230c2a6865f062a) (w 0x1c0c4fb86fd0df6 0xfd424c88c887eb 0xafc31a8b6a87eb 0x35bc02c83270cb6))) (q (q (w 0x126638184ad0df6 0x3e416882c707e9 0xf342318003020e 0x394049812081f3) (w 0x8b416683731472 0x231c35885a50b96 0x1c04388863f0cbe 0x34b42a681a30dfa)) (q (w 0x23140ec8d470b02 0x108c3f088bd01f2 0xe1c00183cd00c2 0x3e6213834d08c6) (w 0x41e2668ce51245 0x4ce1c68a590265 0x233207ccc7d01f1 0xc07c806118fa)))) (q (q (q (w 0x135c2a189868007 0x1a4c31a889481f3 0x26da1b9c2eb05ee 0x84c35643f58012) (w 0x11f2109cd1d195e 0x109e2e885cb0916 0x118e0cf81a31835 0x41a245c195181d)) (q (w 0x18d45294107899e 0x2fea263c3270937 0x220a267c80103b2 0xb842ba45658a9a) (w 0x3bc60d459d8c2a 0x45c0898a128ba3 0x13bc6888b588bbb 0x18e46888cfa8cf7))) (q (q (w 0x3e432d89e88ddb 0x1bbe26b89870a82 0x2622398c2ff0865 0x91410d473b8006) (w 0x10cc0e186ec8e93 0x18cc44a46ed886a 0xdcc17b869316c6 0x275c465437385d6)) (q (w 0x1dae68e8bca8ed3 0x70c0ea867b12ed 0x19ee00184350866 0xdaa3b9c0ef1885) (w 0xcfc4bd478b881a 0x1dca3c8c3410f1b 0x3a9422c47738d82 0xbd424b445982a6))))) (q (q (q (q (w 0x246c48687ef1232 0xc21a81c30866 0x1bb600186ec892f 0x1244249846709d9) (w 0x13b63608d2888cf 0x10d2360c6191691 0x1ec60e5879b8006 0x246a256c8eb0959)) (q (w 0x2a434a47bb94ea 0x2542054c65f0632 0x355442347f38e76 0x6cc04586ef0ffb) (w 0x143c24285270062 0x27dc33185690e06 0x19ea377c7031a7a 0x16942f084331a96))) (q (q (w 0x23e44938801147e 0x1cec3f9800312aa 0xd6c08b84908cf7 0x22ac2f9846b0f36) (w 0x1bba3f9c00312aa 0x1fca377cb1f0f62 0x175c23c8915045a 0x1bbc33d865f153e)) (q (w 0x19ee336873b04ba 0x7541a182f10865 0x249c400879b0386 0x19ec377887111f2) (w 0x256a33dc73b0006 0x1bb2377cdfb0f76 0x1a9462a8ec518ae 0x1bb651a8625151a)))) (q (q (q (w 0x246c68886391da5 0x24cc4828dfb12be 0x355448c47bb901a 0x1eec64f86ed0fe7) (w 0x3c2c4c3467b8cf6 0x3e640784d701f2 0x6ec4c389d71171 0x1dec77887b10f36)) (q (w 0x103469e86630ad2 0x2c7c535870313ee 0x255233dc67b0ad2 0x2452376c0031312) (w 0x19ec39d87b19aaa 0x16dc3508a348cf7 0x246c23587bb8bde 0x209e33d8dfb12be))) (q (q (w 0x3b142db846b092d 0x1fcc51a86250d42 0x125e33d8827193e 0x19ee04588d71ae9) (w 0x1bf433180f911ad 0x203c381877b0df2 0x1dcc42b88cb0aca 0x125c4a680030856)) (q (w 0x25344df891a8acb 0x6c5b147f3892e 0x19b403084190cb6 0x215c0fb80c90aee) (w 0x6e40784ad01a6 0x21dc18c86c10db9 0x284220cc07b101e 0x10641b984310226)))))) (q (q (w 0x1bdc20688cb0d92 0xc2a685670036 0x12b427a894d0e06 0x33a440785651162) (w 0x3e200dc7f3092e 0x34c42b801b0ef6 0x12b403e87030fe6 0x6e40785651162)) (q (w 0x1bb400d84971b1d 0x3b3a1b9c6ef0037 0x10cc0fb805905d6 0x232c7478e6b11ae) (w 0x22c43988773112a 0x125c4a6880f0006 0x41990ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123153825669144),(1,46733606772761),(2,163421384845592134983488684036),(6,128657491853459),(7,128657491853475),(8,131952268165232),(10,3837174995301750325253),(13,631422262243777141003103174681),(14,18611159545191039147802918647842897933),(20,23295191437441773007252565374668341273645183057964),(33,3837359656632314044433),(35,9740205143287027277828),(36,9740205152083120300036),(38,6789194545579406065808),(39,8523808833),(40,11275534473),(42,774708206148001853),(45,39881403923321748705743668913928077457),(48,69824693149721),(49,253187362677321378651644766906423380590596),(51,311989907624873325080529567774),(53,968378385771200552),(54,51683154108442),(57,123150604443673),(58,968378385771602067),(59,14942214005766452543494),(63,77378373740823015798841478),(67,172883715414954642751294198135149203423238),(68,7010605017358759338028),(69,95668115996806),(83,102815948365981),(84,42540468476323160299678988546476220550),(87,7040539601220149767426971088254541940391451603546931717272197021426876444),(95,382836206641291283),(115,3136198711704023146515),(117,8117405149934025383977),(121,3579060199205120696351),(122,8523358232),(123,10256777031044749778962),(124,5192893616364225664006759050780792),(128,8191327264457341788313),(130,824246153520513171),(131,117655663714383),(133,819742003801809042),(134,963857191877664914),(135,963870386419859607),(148,55617081717386495095152791),(149,842268248611373140),(152,10805747849),(153,8264997129567735644188),(154,6899902028320287932460),(158,972878135094829192),(160,65288783422205408773832849),(164,6815166954715348629109898171588624),(166,2109593451563702786389035813224452),(168,837755296960454684),(170,96218677321891),(180,436900844995321877),(183,7896030705850433994780),(191,1085473625283469366),(192,9408924974309583626430),(200,36874635845224189064003615),(211,797232802361991302),(214,4564081959202345858818721358971014),(218,7969961822626277163157),(224,569517102613229330870981378200),(232,8043699253277296402579),(241,783714856385847430),(259,554663635604186041877978603668),(263,102266124640317),(264,12282306708),(265,35899494473024815193848824379884124893125290278916),(279,1035916984737120284),(286,425903061070271934976555139116),(287,876604),(288,47152756048936352422215708),(292,132506654728361),(298,819750800968704162),(299,1035923583082487970),(300,1035927981531660455),(301,126456052408487),(310,4464503913093844582425),(314,96768364961801),(316,12483231809),(319,77380661164109753815924870),(321,8187764765),(322,405637685338925512727152368892453115469858),(333,129205569806511),(336,869297544165146778),(337,140200686084266),(343,122606016749714),(344,65300049461175314824825346537073876998),(362,1040429),(364,7010605015708820807724),(366,126455314186407),(394,544987237797503046),(396,1085464828318040198),(408,4464404832802799280176),(409,1080969475564863656),(411,72542633555360055442088102),(413,16108069036),(417,210473383167237590999841767430),(418,4501537032622934810643),(419,631417126965847870481953431647),(429,279253966913847318),(433,463922444504834121),(434,56523702268096275570393232),(436,3732416491514145223498608512000073),(440,7010591510957521100953),(441,631418937697773200772872732697),(444,100059920670745),(466,8117346603139205333137),(473,12550619199),(476,8634058100835571867789),(490,1941631),(494,94563704602644),(495,101165539434524),(500,483357),(503,855786745819848854),(505,11031657420266587078702),(506,102264380383290),(521,1148519072331587753),(524,347125402488434371120890670951119179710489),(525,104466155413667),(526,77380144857966260683284512),(530,5172477487472862172012143918186521),(531,807172572984494191654444777481),(533,47834460299289),(534,347119587217466384516008702213894305194028),(556,1013412732106678419),(561,544983389372407839),(562,13355991186),(563,1248983304534814153702813461415362362280574982),(566,83567246254121),(567,262470492037462823641966329862),(570,11953868503918762827780),(571,1144037465621479582),(574,179226167279687),(575,179227241021511),(576,179227241136199),(577,1753287),(578,1884359),(581,283757564930498580),(586,34155991709726709561712648),(587,77076953483226011476099097),(588,5172611204039199465234600146550842),(589,1085480221950714013),(590,14942340130748496445506),(591,3732381840978005686529868502867988),(592,112710814679174),(595,8264997131767027834976),(596,153521491862224305927865180182),(597,120407396073606),(598,9408924968809407840390),(600,128657491853447),(606,1153054011731583152),(609,94567999905836),(611,1085480221749256337),(612,508966138097770532),(615,1008842054417195015),(617,860257356004376670),(618,1013431976647418013),(619,1013405584475791494),(620,869299743993495686),(624,18445188629502782599727253331441336326),(628,12396644407632368042000),(629,12396716465226405969936),(630,3210048754887996923929),(631,5167874093),(632,64684393921028583240163353),(635,123159329734800),(645,869295895367360566),(648,292185285143130405016711774231),(649,17281688143161834967881982279688437764),(662,4501537032622934736915),(675,15034196124),(676,121510666272797),(677,140203907670182),(688,12913153249393756520478),(689,12913288357932669026334),(698,1080995317913796782),(700,15435898921),(703,53332622581777),(705,7099155350883293563325179190558745),(712,131399223672880),(714,6899906537417474179206),(718,131957436235947),(723,29924234800717893378031620),(733,9445881507352079695958),(744,4464535452037144829977),(750,3854110942182333391242529152901143),(751,571989592027619366),(753,56630553681956),(754,59380540481577),(766,4169459609948582707241),(770,6509813783),(771,4501537039771236974642),(774,4686022498755333808183),(775,89070240440389),(779,855786745819922489),(781,89070979162196),(784,58830851776553),(796,7583932476),(798,15973802119),(802,153826074712310752356334116195437035700228),(803,842261651340263558),(805,314472437459408636010303971369),(808,13503584177088541573222),(809,13503521126143666995246),(810,13503584177088541573166),(811,13503584176538450182190),(812,1085496718316232877),(818,1153061708111528111),(819,1153061707843117231),(820,1148548761762881719),(821,1144045712696983726),(824,66498963701488990584733843),(829,77380661380284184190386310),(836,631422266118201452809273213062),(838,631421358132416032390180462738),(847,25692367188705748831109126),(860,172883050800909704340255580229150282219526),(869,57430876333728703511175222),(872,8187764781),(873,1062955626542637201),(881,2576158204948905274243567503949862),(882,981887534513750162),(884,21103969179244888091607775611196112962),(886,67704273499838630557319193),(888,468414498119122961),(905,10219793473103403728900),(906,14352044320389790793794),(907,14499438098204019703812),(908,102266125000762),(909,14647012050793696116740),(910,1582191373794258791636246970105860),(911,14794586003383372529668),(912,14794766178158820032578),(913,14610172612439680614406),(914,15089733908562725355524),(915,15089787958356128956422),(916,468428243020881925),(918,3252489),(919,3350793),(921,3219725),(922,3350797),(923,14351918195407746891782),(924,14462598659850004201478),(925,3579051192006134399001),(926,14794640053176776130566),(927,3219773),(928,3763523139640452431888),(929,11145265870186437083419186146921883588806987268100),(930,3219781),(931,3252501),(932,127005002899619),(934,3252503),(935,9371707181902573609021),(936,3350807),(937,3219739),(939,3350811),(940,130684215062279215876428040008729442320390),(943,3318049),(944,3350817),(946,1013416030708703366),(947,59929088598036),(948,12483231804),(949,973046563577538991297822605318),(950,3219755),(951,3285291),(953,3210012724441710518297),(954,1582191376817385069480104001929222),(957,1153061708514549982),(958,14499618272979467206722),(959,3252551),(963,3350845),(965,1148520721666203814),(966,17614096554156082120623543387833810948),(967,105558821085248),(968,2150158270771006118240178636111876),(969,3318111),(970,3252549),(971,3318085),(973,3136239259495510048793),(975,1085473624947933318),(976,277332120402588647808542720046),(977,14610298737421724516418),(978,139646433140805),(979,6899906537417474154630),(980,15053020595190753755202),(984,123151745458236),(987,10872832072),(988,94568872820780),(989,508966136420270140),(992,92369849565224),(995,139648849559678),(996,89070912028700),(997,126454710026342),(1001,117658617004118),(1005,10872832084),(1009,1153061708313116735),(1012,105563989098560),(1014,100066430959670),(1019,828762947555868816),(1021,631417430340982836227918454809),(1022,85767611711516),(1041,89070643593240),(1044,67077793087533),(1058,10872832120),(1061,1085464828586475654),(1074,123156175143008),(1077,855784545856987280),(1089,423386199433338905),(1092,76773910849008106065346618),(1103,12550676639),(1106,4169256928723025199145),(1116,8634089657920746111004),(1119,77077913200373681049804934),(1128,1148524020670529670),(1131,1148522920890466438),(1140,1053962173263904832),(1141,1148522920622030982),(1142,65893984305373307922112576),(1143,2211045117290069507489452437585924),(1147,128657491853396),(1149,8043699253277296517204),(1151,986391133604241542),(1153,3837287589690481082385),(1157,131952670515240),(1159,8523194397),(1168,105015240040582),(1170,1315850145779053014503085802869068566347513860),(1172,869299743725060230),(1174,869292046472691846),(1176,59379332390937),(1178,8043699254927503499411),(1180,9445818439364641030278),(1202,5704458259),(1203,3468379733113595944982),(1204,4169432591651031146543),(1206,5704925257),(1207,12482920506),(1208,64986884103283866579869856),(1209,71333670855769177309012108),(1210,1582186420220897410657437207363590),(1211,2271823009066154195719340926566406),(1212,7248248891),(1213,2150158270771006118228631549427716),(1214,17614096571487847244258669243318452228),(1215,139646433140796),(1216,828759099802132625),(1217,828759099802067089),(1218,1153027620231053481),(1220,3578961118364319547417),(1221,6789194545579406074001),(1222,71335257415371104779002013),(1223,1062946280693801105),(1224,104466155298973),(1225,193140408490553001469529890820),(1226,5839167508),(1227,105557948604461),(1228,9445881489759692783776),(1229,549711876443326347088902930606),(1230,6789226060330094608456),(1231,4464404832802060869657),(1232,69825498636320),(1233,100065961246871),(1234,3578961118363514118169),(1235,53332622712861),(1237,1008876143438897217),(1238,2150158270771006118235229424582662),(1239,4686022498754260066359),(1241,101715094208552),(1242,101715093749800),(1243,102265454215226),(1244,95668115996756),(1245,797230050293841964),(1246,869289847181066376),(1247,47834460659732),(1248,140200686084250),(1249,869292046204256390),(1250,7121271975400382447766),(1251,869290396399935622),(1252,89070643503128),(1253,869295345141883030),(1254,633883637574137179581516587142),(1255,72543814187518667796119712),(1257,828762948092846230),(1258,106114483298440),(1259,491579),(1260,8187772973),(1261,8523317293),(1262,463042169349179571497212215443),(1263,1148519072331456662),(1264,1085468676877262984),(1265,9445602261084029558918),(1266,1062952328209211555),(1267,64986884076261718455615622),(1268,631420150498008126055739801686),(1269,1148520721666203798),(1270,77378373754333814680952966),(1271,3800452665382795550758),(1272,58337459990928344388214871),(1274,9371810715761507786807),(1275,1153061707440644286),(1276,11409842215),(1277,58337681387912967446831238),(1278,4464404832802530787360),(1279,1008900880973963325),(1280,102816619552941),(1281,140200283398314),(1282,102816619421853),(1283,4787126566934298380170235009540230),(1284,491571),(1285,571989592027619350),(1286,9408924951217289035910),(1287,38387748483619838664892443),(1290,61030076842052),(1291,292768064397778953),(1292,8523710524),(1293,1148548761561579707),(1294,4169450606599229276177),(1295,4169450606599229415441),(1296,66527702081572),(1297,130857387352233),(1298,702628069907439644),(1299,77380661164109754017226886),(1300,725115278295793720),(1301,89070442053660),(1302,8818584108160307765384),(1303,62870636630567371377090700),(1304,102260286201914),(1305,4686022500403527557175),(1306,8188207164),(1307,122604070289470),(1308,2555776747748960717202868393869318),(1309,121506639339669),(1310,106115422937242),(1312,59380607713316),(1313,531455546046693383),(1314,3800308533151081578537),(1315,968375087236694169),(1316,67627213717540),(1317,4464440851152175808532),(1318,925756),(1319,128655344099495),(1320,4353697344563485990953),(1321,1062962223813861533),(1322,6161744002556537618502),(1323,31434137561514137889218565),(1324,855785096552456355),(1327,855784545856987286),(1328,139653412757623),(1329,2693476858882863341588),(1330,29319144602513640148639764),(1331,968378385838825625),(1332,5704851476),(1333,126458737123478),(1335,7583834157),(1336,508966137225617444),(1338,59380540809289),(1339,5839167556),(1340,2398355985748245848089),(1341,139650191573111),(1342,968375087236694163),(1343,571963964671640627446456705049),(1344,62128917127200),(1345,2324541972460802875400),(1346,29319587400940849985724441),(1347,3578961117264539418653),(1348,1040435979876753577),(1349,18777536198219676280431294076728623120),(1351,3210012722792375926809),(1352,104465886814355),(1353,55617339742085306450067529),(1354,7248289851),(1355,1582191373794443236556237485244420),(1356,8255086612),(1357,1157494381520748640),(1358,12953395348),(1360,1080949680664084545),(1361,126458737131735),(1362,69826907979838),(1363,531478088451285062),(1364,1416263397510136817634925828621258615163469854),(1365,102815948390563),(1366,4353683833213707034643),(1367,131403183644834),(1368,837765198806908986),(1369,1040444),(1370,9408924968254215815207),(1371,4169450606599229481008),(1372,15772418269),(1373,531472590490353686),(1374,8255086660),(1375,5704810556),(1377,126455112474729),(1378,8634089657919538003996),(1379,468421093242380293),(1380,128657491853384),(1381,1076430138118160446),(1382,999917878961709203),(1383,468421096061042709),(1384,6107603012),(1385,46733270949913),(1386,38387453448307948598517785),(1388,9445818464105129156753),(1389,6383294111765882896529),(1390,4464548950739721199633),(1391,117659958976631),(1392,572024230804963375),(1393,130307162087642),(1394,1941626),(1395,2555776748051376657561661292544006),(1396,94563704807468),(1398,119686534117683002794442758),(1399,1582186419313723367543556622385158),(1400,92367097765928),(1401,7969885235041178214486),(1402,4685936897923196837929),(1403,9408924974859943420080),(1405,468421095054409749),(1406,8707655931443618734229),(1408,1182071540035885519341440904007363515587600390),(1409,8892402629996791210129),(1410,1153061708246114494),(1411,9445818464106203160752),(1412,76775644991596765333880992),(1413,1040492),(1415,129205368479917),(1416,8523309101),(1417,7932991746893222142014),(1418,8191327264457341984921),(1419,12752183431),(1420,995408229403304106),(1421,968378385838825631),(1422,7047498506056001347724),(1423,1148550411634614487),(1424,1004372544080232510),(1425,968378385838825619),(1426,8818075149170713051174),(1427,1085496714625130659),(1428,105565330546729),(1429,31435871591491361164263432),(1430,1053968771273293926),(1431,633898146381118055254946791468),(1432,96768634470509),(1433,9482495734384215982108),(1434,12348915797),(1435,5704744980),(1436,531485236149411878),(1437,12953264276),(1438,77077913200372033326022816),(1439,9408852893623452565664),(1440,636372513937346227216120504460),(1441,172882053737953329588560583673355924799494),(1442,8892344059559786422432),(1443,7121298991500185829529),(1445,7181140013),(1447,792728653582803089),(1448,1008898683628757088),(1449,436884899929210900),(1450,1053965472738410592),(1451,2693517399526719430681),(1452,1825610005946804693134737693458438),(1453,31434137593039335280893960),(1454,4169450606598088400937),(1455,46734143291397),(1456,19607695129203419520865495694713159684),(1457,128657491853432),(1458,633902372345231438942044569625),(1459,14966071328),(1460,1053962173263609884),(1461,1053962173263855674),(1462,2576059158259343650326785458044932),(1463,69820152105212800424935479),(1466,386269332112014665571836854288),(1467,2150098839976533167854894152990724),(1468,999917878961684551),(1469,382846105198862344),(1470,2292174757820739162940200003551238),(1471,36572699520205264292970521),(1472,572022029566877753),(1473,1507349),(1474,2109524120271635943892842774274073),(1475,31434137529985091871383557),(1476,12961311734124079252163651856108781572),(1477,36574175336292354722398233),(1478,3578920574420452016145),(1479,2576128492272046993798200480104454),(1480,1008928376751325334),(1481,531481385778069542),(1482,56629546901545),(1483,3763460089245669244944),(1486,1080995317913796785),(1487,572019281995743291),(1488,46734747344921),(1489,1053962173263822902),(1490,1008892082800304153),(1491,468421095860019208),(1492,963857191877664917),(1493,486445940937695273),(1494,2271892346101135253292025345753104),(1496,30788003463175),(1497,1080992568060772464),(1498,104465886920727),(1499,15053034105989635784749),(1500,62128916733969),(1501,140754602672239),(1502,35665377961693285969993747),(1503,164712784304793114368036961795618009096198),(1504,6107602964),(1505,3136198716651892580357),(1506,869295894964731967),(1508,1053962173263708200),(1510,257510570782376071020819980296),(1511,302093036734617024374298140693),(1512,572022030372134943),(1513,67078128689202),(1515,1947304459941199242945950717706246),(1516,572024230804463647),(1517,1008928376751325207),(1518,3505133593178214178836),(1520,2398355983548215926801),(1522,2398346977999235440681),(1523,6530899560409315221540),(1525,105784551419031454325391380),(1526,6510207008),(1528,4169274943671021985833),(1529,4464621008333893345312),(1530,46734680629268),(1531,10256772556582583205911),(1532,3837174995301750300680),(1533,30788473266183),(1534,4353900032386247475235),(1535,819722210310119483),(1536,31434764786839241808445465),(1540,713082782031271991763615809552),(1542,56217190686616928200630292),(1544,837758601670074426),(1545,59380607557667),(1546,7951019038277249810684646955024390),(1547,3578961117264539418649),(1548,57430765657737620217323602),(1549,544987237797502998),(1550,2066219999784788459537),(1551,70730425507637967457575008),(1553,2066219997585563877381),(1554,129758144053359),(1555,382851052866838547),(1556,1148524020201087126),(1557,140200686051494),(1558,14462814868371346866222),(1559,69825498669088),(1560,4353697344563485859865),(1562,3837174995301750218757),(1563,89070979162191),(1564,4169256927622238281753),(1565,486445940065509396),(1566,807172572763133262769930436646),(1568,569517102317941753621516615705),(1570,31434137593040984816820259),(1571,65965048824849939653355528919397318662),(1572,131949516423273),(1575,7583793211),(1576,7583834171),(1579,819720007125975047),(1580,59380607918148),(1581,696387),(1582,60480052191273),(1583,8188207181),(1584,999537),(1585,925755),(1586,884795),(1587,59379332751401),(1588,1008895386972848156),(1589,100061262946358),(1590,3578920582117436104712),(1591,12953510036),(1592,17046536276),(1594,292766963879583761),(1595,57181181681705),(1596,628911625031406149845175746576),(1597,2398346976348961218577),(1598,532539),(1599,59380809400388),(1600,9445818439364708245664),(1601,12885590075),(1603,572024230268117079),(1604,9445818439365110898848),(1605,38387896044061079367925786),(1606,1212473),(1607,122105640140007374858846224),(1608,3800322045599298281513),(1609,8188207211),(1610,4686022466316049661978),(1611,572024229194088503),(1612,468421093242339333),(1613,69825297129527),(1614,64986773395797275393064984),(1615,16107118697),(1616,4095645589514247020580),(1617,12953297049),(1618,9777152703221035737092),(1619,864791195288797332),(1622,7951016559677420304303939402465326),(1623,14499438109751106387972),(1624,4169428062209994760233),(1625,100616455266454),(1626,2066220001434324377605),(1627,819743653069250706),(1628,38387305919409498479984711),(1630,104466155282579),(1631,212947450041573385342862540804),(1633,3578961118364319547423),(1634,3578961117264539475999),(1635,5839167561),(1636,534855081420093018641638293559),(1637,29319661111355400597479444),(1638,1260133678297417632908114007417335278865612804),(1640,9445602261633785397393),(1641,9445602261633785372817),(1642,62128916791313),(1643,205521622862499596563317391364),(1644,77380624486822979907141840),(1645,3468379733113595944985),(1646,4058752127208035762198),(1647,66498041305729713254269062),(1648,544994934244581412),(1649,118477608307068424572575750),(1650,531476438915391558),(1651,127005875314838),(1653,292768064398032941),(1654,6346224943643194892324),(1655,884787),(1656,884835),(1657,53332622417945),(1658,71635717793691402094526604),(1659,2576145827663652890332513010057222),(1660,7584178236),(1661,18777171050467883509459415511735713798),(1662,21103705478202829551855443579838267398),(1663,56630687899686),(1664,7248609348),(1665,855785096552390815),(1666,62129386946608),(1667,59380607778876),(1668,2150175607069896720337866078683142),(1669,3578961117264539361297),(1670,1182071540035885519341440904007363515587624966),(1671,7121271971546856669247),(1672,745532),(1673,12953395221),(1674,101166882299943),(1675,1040432681274646680),(1677,7971279148033720133052654503903236),(1678,118780098020886115820675078),(1679,7971197443991127203371772161359878),(1680,62129789796400),(1681,671067132951470088),(1682,3800421139085892444185),(1684,35666521727386448650756121),(1685,1582191373794627758048966672064521),(1686,53332622712857),(1687,160630392579320061457008901576344641601540),(1688,35893516896442798820674327258998390822),(1690,59379332710460),(1692,9445881516151260184751),(1693,1153061708514517151),(1694,1148550412104376535),(1695,508966138500227081),(1696,7932955736791659651192),(1697,11342684313),(1698,1085480221749354653),(1699,12483108922),(1700,132504104542374),(1702,1153061699789250623),(1703,314470926228473247714443919366),(1704,96768365756455),(1705,436893148413927445),(1706,5704851516),(1707,59380607639588),(1708,486445940065468436),(1709,9408924951217289224368),(1710,7248453652),(1711,118210252169369),(1712,828762948092846216),(1713,1148518521636069520),(1715,12819226787),(1717,1040449723704918185),(1718,1040432681274597526),(1720,855785096552292499),(1721,1040497),(1723,140203907358895),(1724,9445602263284059660464),(1725,10404391531424638001170),(1726,127006882062499),(1727,864785694039113777),(1728,8523358253),(1729,9408839381174296338594),(1730,828762948562657443),(1732,53331682893849),(1733,864776894657568827),(1734,12349530247),(1736,1153061708312830135),(1737,486445940065509412),(1738,69826908110942),(1739,941353489002733713),(1740,3578961106817098350609),(1741,101167352037535),(1742,55616823408919120069165201),(1743,463918595274367017),(1744,436884902144049169),(1746,436900845800628241),(1747,43866633409781295969191187450475708425),(1748,999917328065290387),(1749,8187813917),(1751,46734143365145),(1752,4169256927623245127727),(1753,64684652648381858620825752),(1754,842274297670394025),(1755,1053962173263577112),(1756,1153061708313092311),(1757,869297544769233062),(1758,129205167038618),(1759,104466155430061),(1760,69521425955088039680852040),(1761,39216708723984610932953954258514305074),(1762,1148519072331473055),(1763,999920078253678749),(1764,69826572361793),(1765,7932942225441276723347),(1766,842268248611397716),(1767,999501),(1768,630844),(1769,212949262803023434589264822288),(1770,10256777044239291965461),(1771,130307900031163),(1772,1085497816954896428),(1773,120409275457693),(1774,819744203160592438),(1775,549490837693325338),(1776,483373),(1777,828759099936415907),(1778,9445881514501657534679),(1779,13540261456164526620678),(1780,2066220001434055917585),(1781,3578920574420452032529),(1782,8855446054062535483441),(1783,544994934244581396),(1784,129205166956698),(1785,55616971036922052972101768),(1786,122608365330550),(1787,869290396399902854),(1788,139654083772524),(1789,16107110509),(1790,1040434329870999715),(1791,12282175636),(1792,3800308533151081504790),(1793,445890451728687142),(1794,1148548761561784510),(1795,11275149396),(1796,531476439183843350),(1797,1153061706769350815),(1798,31434764786843090300485657),(1799,1148519072331456665),(1800,12349317273),(1801,1040432130579177622),(1802,3578961116714783662109),(1804,819749694543994934),(1805,472949618783115373578147758225),(1806,491565),(1807,8053923881),(1808,64877494984711),(1809,89070710726776),(1811,56631157776406),(1813,57180309495844),(1815,702620922410606620),(1817,66526158331940),(1818,117655663714311),(1819,842259451779940396),(1821,292768064397901853),(1822,436884902144049181),(1823,8523368657783107035256),(1824,864780199165861952),(1825,8486358060652213633174),(1826,237708063293524588113074257929),(1827,963840147165290563),(1828,572022030372397118),(1829,7969822186296669536391),(1831,14462814868921438257198),(1832,8486358060652280864936),(1833,7969822202789545296020),(1834,7969961814929762885780),(1837,6912581673),(1838,855786745148407836),(1841,532525),(1843,8523358267),(1845,855786745148711032),(1846,14646840908510499323908),(1848,34088619008007),(1849,69826908110910),(1852,35667407135069891088236591),(1853,12348727378),(1855,12348727369),(1856,864784047456034880),(1858,12348727364),(1859,8264902537477987246141),(1860,72846488337257945927753862),(1861,2271870061668348333564126965170180),(1862,7010591510957722107990),(1863,842268248611397752),(1864,1144045712696983723),(1865,277327888387249552437027217428),(1867,11695713173775615361090),(1869,6899838970221339934748),(1870,1080952981548081264),(1872,702584083737419785),(1875,59929893904416),(1876,46734143660061),(1877,100066832949305),(1878,999531),(1881,55617081717365047772512311),(1882,855786741591015452),(1883,1035929079633461276),(1885,819738699427684376),(1886,35667370430758768555114516),(1887,100060390498361),(1890,7248609347),(1892,2271904730338006225365580099469339),(1893,1080933737476825153),(1894,1947304454500553416812905975906310),(1896,277332120402588647808542720039),(1898,508967238012248105),(1899,7971279148033941498494484494729220),(1900,104466155495577),(1902,7010605013509797552168),(1903,2398346976349430980625),(1906,837762449691648061),(1909,4169256928722756509713),(1910,144295509881125812312970973252717312638992),(1912,968374536876777616),(1914,36574175259731161057116168),(1915,6198651006448090677255),(1917,160630226608409314683124939502725529542678),(1918,104465886945430),(1919,127006345191593),(1921,8117409653534122811532),(1922,531481937547378695),(1923,57181181943876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c677f88a510ed 0x15962068c4f1195 0x2e841b984190862 0xc4af894d09f2) (w 0x6e376801b092e 0xdce24b8d551225 0x141a033cd1100cd 0x41c0338c1b0226)) (q (w 0x13e4030879b0386 0xdcc24b86b30e76 0x1c0c2dd401b8036 0x9c401b811a80cf) (w 0xd9c42b81cb01a6 0x29ac3bd80f901ca 0x19c4a68569163e 0x12b419687030826))) (q (q (w 0x246a033c8771b1a 0x13e41ba86bd1526 0x256c12580a881f3 0x12b403d806701f2) (w 0xe1c43b8d8d0e06 0x19e1bc83750706 0x255437e854d1a59 0x2a600d838700ce)) (q (w 0x1da207cc52f1545 0xe1c1bc80a9081a 0x1bd407c40a98036 0x4446b580a900d6) (w 0xde41ba88770826 0x6c1c380670706 0x19c569816e80cf 0xe1c1bc83830222)))) (q (q (q (w 0x159474640678036 0xde41ba838310ee 0x6c1c3806712be 0x1ae4bc88ca80cf) (w 0xde427c8ba102dd 0x4441c180670a1e 0x1844bf801b070e 0x19e1c389628037)) (q (w 0x3942eb822d06b5 0x14bc07c85230cbe 0x2b8c260856d0c6e 0xeb40c2818b09ae) (w 0xc7c5a782bf052e 0x103c46b88b100b2 0xc0888eb5081a 0xf1444a8e8f101e))) (q (q (w 0xf1c42b83bb1196 0x103473540a98036 0x4440548ca6820f 0xeec46581071d1e) (w 0xf1c1e28857112a 0x2112054c4230036 0xc7c5a783ad018e 0x3ad420888d7021e)) (q (w 0x3a3c053880f0222 0x2a46538857112a 0x22544658e8f020e 0xf1c1e283bb10ae) (w 0x2a600d84230222 0x41e003800900a9 0x1c0208dc3c51119 0x5be20783af05c2))))) (q (q (q (q (w 0x3a196c9910115 0x37c0bc80551be2 0x62c04f818686cf 0xa7e55c829e86e7) (w 0x48c00b86751d15 0xe0e2c0850d1aba 0x1ddc36b86750619 0xd7c76b82c50d4a)) (q (w 0xf7220cc6b506b6 0x10c6064801b078a 0x15342b488830235 0x360c1d744978036) (w 0xebc6ed81ac895b 0x29ac0d687488acb 0x15041b944d589aa 0x8b410d83ad035a))) (q (q (w 0x135408d80ef06b6 0xd9403d810b0aca 0xc088843100aa 0x386424b816f09ae) (w 0x8f20d6c01b020e 0x1a941e286d70c4a 0x394087835f0a1e 0x32f406383b50822)) (q (w 0x6b400580df02a6 0x1840888e190d6a 0x6c2bb80a90006 0x4342b484ac821f) (w 0x10345028cbd14b2 0x444087838d13d6 0x27a44df87b6821f 0x6b614b80a70942)))) (q (q (q (w 0x8f6017803304ed 0xebc6ed814f035a 0x9de22c80c90762 0x22c0d6831f169d) (w 0x1eb20d6c0a70956 0x11cc274835d195e 0x8f40d643659516 0xd2413b840f0822)) (q (w 0x9b20d6c4590192 0x150c4f486d70d4a 0x1644c7818d0c32 0xc04584d7063e) (w 0x354002423d8152 0x9b408e833f1aae 0x18942f680bf01de 0x63400881bb085a))) (q (q (w 0x12c42a1805f1a8a 0x1fb411e80250fd6 0x53c4d1828f052e 0xec41d78ddb0286) (w 0x15dc05480030222 0x116405382a504ba 0x8f608781ad0036 0x22c26b831f1c35)) (q (w 0x150c2a084b084ef 0x12c42b38dc6885b 0xeb4216818b00be 0x15a4535418b852e) (w 0x35450b8048885b 0x1cac671811d0242 0xd6c19f823b0ed6 0x13e4077826d1a4a)))))) (q (q (q (q (q (w 0xc3e5842d0fa6 0x50c05f85db0152 0xd43ef818b076a 0x943fa87eb0066) (w 0x103c208810b04ee 0x97408881ad047a 0x62e0878459014e 0x143c08e842f015d)) (q (w 0xd2c072810d0192 0x27ac209840d140a 0x11640c5834d071a 0x44408782a5014e) (w 0x2a400d80610846 0x22a087c57702ca 0x53c381800f00b6 0xec425686fd053a))) (q (q (w 0x5bc26b83af1bb6 0x6246e383b880b7 0x150c2a083668317 0xeb414e818a835b) (w 0x37942cd80b08317 0x2c7c2e980510666 0x3bc08d85270a46 0x8b412c817706b6)) (q (w 0x6b40c5821b076a 0xc06f80550216 0x10440b784d71c32 0x444211805b11ae) (w 0x125c1a5801b020e 0x108c0888e19073e 0xa2028c01b021e 0x1441a6840d078a)))) (q (q (q (w 0x15dc00d80610222 0x335c30785088053 0x30dc2fa8ac717c2 0x59400180c91d36) (w 0x4443f68ca70152 0x116405382a50846 0x43428780ae80a3 0xd2421289eb085e)) (q (w 0x59403084230222 0x2814206834d0aee 0x4202dc0a90036 0x306c32f811317e6) (w 0x1f4c0e086fb132a 0x4442a685690b0e 0x116405380a90006 0x10345878165158a))) (q (q (w 0x1c0c76a8010815f 0x2bc33486fd0c7e 0x16c0c68ac50bea 0x2c3c58b84d70f4e) (w 0x11640288a01081a 0x43c01482a5014e 0x6a014c1650152 0xbd4275405180aa)) (q (w 0x1eb40028a971c66 0x160415880d50832 0x6c1e283831102 0x2fc0ec80030872) (w 0x3c04584b3011a 0x144104829d0532 0x376c1d88143029e 0x133c0838cbd075e))))) (q (q (q (q (w 0xa400d89ff00e6 0x81a02ac25d0152 0x54c06383b5053e 0x108c088805101be) (w 0x524355835c80a3 0x1eb417a82c51c66 0x347420c8a97000a 0x22042c0896501aa)) (q (w 0x1ad400d83c50706 0x8240ec80030872 0x103c46b808d00a2 0x133c083825d00aa) (w 0x6c4ff8e1900e6 0xe0a028c0a90052 0x141c355835d04c2 0x1ad41a580c90246))) (q (q (w 0x27fc0ec80030872 0x52202ac0a90036 0xe7c02a405b88d6 0x108c0888e1900a2) (w 0x34b2028c0290036 0x1562538423068e 0x31a40ec83830871 0xd72057c0030192)) (q (w 0x3543528d2f156a 0x13046ae86d70c6e 0x186430983ad06e6 0x23418f898f169e) (w 0x103c47c88030116 0x149c3ff40bf8822 0x12ac5714107806a 0x2d3c1d68373018e)))) (q (q (q (w 0x3bc083808b131e 0xe0c06a841901ca 0x316c2c0854d05d6 0x76469684391b42) (w 0x133c03980af017e 0x2a40b280030d6a 0x103c12e80a7054a 0x1eac0a440af8822)) (q (w 0x1414238846b0e2a 0x19b436b86a30d8a 0x2b8c26085310c6e 0x184c1d68ddd06e6) (w 0xc7c4c78b4f0c32 0x2274451808b011a 0x29c05788ab0fbe 0xa402a8411081e))) (q (q (w 0x2f0c66b405580a2 0x3a6c2838d9903b2 0x329c00180c918d2 0x594211811100e6) (w 0x329a039c0a7054a 0x108c08880731bba 0xa40288055014e 0x2964212834a80a3)) (q (w 0x103465e834d071a 0x1eb423584ea80ab 0x33468e85130b02 0x3c08e84b3158e) (w 0xa745f9808d01ca 0x22c2fa820907de 0x220444382d910b6 0xc1e280890fb2))))))) (q (q (q (q (q (q (w 0x2814501840d0152 0x76402a81d90036 0x152039c01b13fe 0x10340b2813303b2) (w 0x254c2c886fa80ab 0x2d5426387111bda 0x3a22044c42316a2 0x19a437e87110d02)) (q (w 0x34b404440af881a 0x2bc2a68595161e 0x2c5c6ed807300aa 0x14421180a9081a) (w 0x2f845b040298052 0x28b438040518006 0x230c2b4842d0a4e 0x48c07280ef006e))) (q (q (w 0x146ab4055823a 0x125445d4073867e 0x1cc1af8115152e 0xc77582f50c4a) (w 0x351c45e88b70fc2 0x2a435a801b0776 0x22606a80cd04ba 0x15404484991191)) (q (w 0xa94001843905d6 0xfd202ac01b0776 0x6c1dd8055000e 0x1542178d2080ab) (w 0x1c04381863f1192 0xeec3fd8d470dfa 0x198c4cd40558036 0x1dec37c8b6b1172)))) (q (q (q (w 0x2be0b287031a8a 0x48c00b80ed1325 0x2246f78d59023a 0x232477582f50c4a) (w 0x22f41528423015e 0x1543fd825d1a8e 0xeec44c80030872 0xd92044c0a90036)) (q (w 0x1ad46f78d5917ea 0x1cc1af40bf8cfe 0x2fc06680d50226 0xa9405788c90c4a) (w 0x97435a88b70fc2 0x10bc44c87fb0aee 0x108c04481c303aa 0x1540548d470006))) (q (q (w 0x15600d83bb1132 0x13c406a8bdb0831 0x36842c0854d0706 0x23140ec8d2d0872) (w 0xc088825d00aa 0x226445b87e1054a 0x156054801b0776 0x1a941a08dcf00c5)) (q (w 0x15442f8ac700a2 0x22dc45e8d470d6a 0x6c1dd88990fc2 0x6c014820f0152) (w 0x3044121849e80ab 0xc1c6834b0192 0x2ac40fb80ea80c7 0x1dec33184151172))))) (q (q (q (q (w 0x5942b48d3d13ee 0xeec60640898e06 0x13e44b740af8036 0x2fcc46480891186) (w 0xc088806310be 0x6c01483bb00aa 0xdc08f40638152 0x274c6cd80e51be6)) (q (w 0xd2c0648c110486 0x25f4282410b871a 0x46435186c717f2 0x1f846ae86d701aa) (w 0x4364b288bd116e 0x15344ca81131835 0x1c0c044877b1186 0x180408686251192))) (q (q (w 0x6ec21780eb1172 0x217c0b2811100c6 0x83c02a8d470216 0x6c1dd80290152) (w 0x2260ec80ae80c7 0x1df2057c6051ba5 0x1cdc60985530c3e 0x1eb43d584710e36)) (q (w 0x2b3c0a485050f5e 0x2fcc6968263008a 0xbc44b2800303b2 0x29dc3d5805a821b) (w 0x1814057873709f2 0xbc4044810d0242 0x26945f98bc312ca 0x18c5f088c503b2)))) (q (q (q (w 0x22f46a3810b10be 0xc1dd87e1116e 0x1541a6820f0152 0x32ba014c01b0052) (w 0x1aac3cc8509002e 0xb14701835d084e 0x210c12089770592 0xd7202ac8490fa2)) (q (w 0x1ad44218caf1aa2 0x1f444248739006e 0x16c01d884680b7 0x3b4077805505ea) (w 0x184091811d142e 0x9742bb86b5078a 0xf1c001843905d6 0x10b202ac0a90036))) (q (q (w 0x394077884f163e 0x285c3bb830c80b7 0xd6c0908ed7058a 0x1f44421885500b6) (w 0x125442340638872 0x1cc1af8115152e 0xc2417a86250bda 0x15406680d500c6)) (q (w 0x1f4442180030872 0x97405486b51092 0x15600d83c7078a 0x16e42a805b1079) (w 0x16c1ad8275023d 0x20ec41e88550642 0x289431280be80b7 0x2a43e888430006)))))) (q (q (q (q (q (w 0x7540e183c70aee 0xc02d801b085e 0xf1c41e8055078a 0x29fc120405b8036) (w 0x17b4039406390a6 0x338c11d80630c4a 0x44c76b835b06be 0x15402d80cd01aa)) (q (w 0x210c001806104ba 0x1ad41e288490fa2 0x2a400d83c7107a 0x2a5c25440558aee) (w 0x16e5f0843905e2 0x70c217871d1709 0x1441a0833f00b6 0x20e45f085f5158e))) (q (q (w 0x2124421801b0006 0x213a031c83d0d6a 0x106407280ef1722 0x36842c0854d01aa) (w 0x214421c8d2d0706 0x18c12e8055174a 0x210c0018111107a 0x6c1e383c50fa2)) (q (w 0x2c9434640558152 0x8b435885e10b4a 0x27ac1b58853018a 0x18e206838d1dfe) (w 0x27dc37d865f0381 0x1ce206841b0e06 0xc142ee8a4b108d 0xc42a8bf30bf6)))) (q (q (q (w 0xf1c20680631072 0x19e2044c0a90036 0x34743128739059e 0x22408c826917f2) (w 0x2fcc2fd83050386 0x210c088807310aa 0x20e45f088490fa2 0x20ec20683b100c6)) (q (w 0x2a400d83c7078a 0x3143e440738006 0x1534334865f1c86 0x21445f98d2d10aa) (w 0x18c41c8073174a 0x15420683b10836 0xc1e383c51076 0x15601480a90036))) (q (q (w 0x154031c3c702a1 0x9b2014c01b0052 0x1640454055867a 0x397430b4073857e) (w 0xeec4654089881a 0xe1c1bc83c70112 0x258c014c01b0052 0x11643e3408980c2)) (q (w 0x2e444a740a9814e 0x35420c80e501de 0x10e448488110706 0xc6d081d90b02) (w 0x2a44ab8d2d0a9a 0x44400d83c5112e 0x22403080291166 0x16c19f8050817f))))) (q (q (q (q (w 0x255c0ec80bf1786 0xc4598a7b0152 0xf1444b8909126e 0x14601480610036) (w 0x52202dc0df0f8d 0x319c3518d1d0f5a 0x20446ae86d71826 0x17d403080291212)) (q (w 0x2fe00181d917e6 0x342408680af0241 0x2fc30f862d1dda 0x2f844b28d2d05e2) (w 0x21e42fa8ac7134a 0x255c0ec805b0422 0x29c028834d0152 0x6c00183c5112e))) (q (q (w 0xa448489371022 0x2162001c08900c2 0x6c0308003078e 0xeec46640038052) (w 0xa400d80610006 0xe030802900ce 0x14cc2b1401b9286 0x1e8a014c5190a36)) (q (w 0xa3c2ba40519a22 0xc731888a80b7 0x19e36489d880c3 0x33aa044c9d71181) (w 0x1952054c3d705de 0x2a0a057c4d11bce 0xe2c1b540bf832a 0x11ec2f385cc818b)))) (q (q (q (w 0xa9c4bb410b8d66 0xe9c0c884330586 0x205a086c6c90db2 0x207a087c387070a) (w 0x43e08788610712 0x1b6c36f86c90e31 0x46e0188e4a8233 0x31ec6888cfd0db1)) (q (w 0x160a099c6c3078e 0x1cf451c845d0f6a 0x1b140d18099135a 0x16045f684b70d46) (w 0x344436f86db19e6 0x305c1638bfb07d2 0x7641c383c71566 0x2de05b86ac8293))) (q (q (w 0x18ea0a8c5f718ed 0x19a0c5c4a3095e 0x34c6654067877a 0x271c14782a08323) (w 0x10d40df8cfa835b 0x24d20e0cd110866 0xfe46df41c39bb6 0x15ac0c0833483ab)) (q (w 0x186c426418180f6 0xebc2ce86fa840f 0x8f63ca87ae841f 0x1b7a120c6c51d59) (w 0x9de31582758792 0xa7e18382f31359 0xec2150c5551105 0x353428d42a78186)))))))) (q (q (q (q (q (q (q (w 0xac607784ed19ba 0x31741b082d11a55 0xec2161c2371c02 0x235c33d86fd0362) (w 0xbbe2f58e0c85b3 0x2492184c0d516bd 0x1e62186c33d1862 0x2e5c23f803f1a3e)) (q (w 0x8c411b82350346 0x14644418361151e 0x172a199c0ef09f2 0xd1e11682dd184a) (w 0x18321b2c6c90d59 0xc1c13443678d9e 0x4940608cb68707 0x26b467d8ede8773))) (q (q (w 0xef667c8d110c72 0x18e41de83d90381 0x67c07b41c19b62 0x115a1dec36106ba) (w 0x7ec26c43ef83f6 0x124a1fac457089e 0x1ce426e8717007a 0x357a01ec043135a)) (q (w 0x17cc47140438806 0x106667885b8882b 0xd8416880f10079 0x1aa42d685ab1c06) (w 0x42c55385cf0aae 0x1acc11b847b13de 0x8dc6e9403d8bfe 0x11ac28944258e82)))) (q (q (q (w 0x26413544279b9e 0x10be0eb803f0b02 0x10c60b281110d3d 0x2b1c36a8965084d) (w 0x17fc218881f1aaa 0x1f9446a88cf11a6 0xab45bf445991b2 0x3a5c1e544938556)) (q (w 0x141463b86df08e2 0x33c435186c50d8e 0xe8436b84958bea 0x11640b288d5119e) (w 0x319445a449791b2 0xac222cc459092e 0xe0435885e708f6 0x18942f785b68563))) (q (q (w 0x26b40cd8170892f 0x10d439482c700ae 0x1ea439a8c7b0876 0x36ac36f86a10c5a) (w 0x24ac47e8805127e 0x8fc15283850bea 0x22b224cc3c71a22 0x10cc1e683d71db2)) (q (w 0xfa41a188c705e2 0xe1449588fd100a 0x6fc418893f078e 0x126624c81cb039e) (w 0x127e31782251481 0x17d41e384991122 0x6541668e448933 0x656219826504d6))))) (q (q (q (q (w 0x34743cc848116f5 0x2d6c28788fd100a 0x1142bc895b0712 0xa1a254c873122e) (w 0x194a1f9c23107e6 0x30d403b87bd060e 0xa1c5bb87710eda 0xeac37580e90c16)) (q (w 0x177c1188a0b1862 0x1aec19e86c30bea 0x33d4369428787ca 0x12c6496808b00b2) (w 0x131e49f80031061 0xe54121898b1ac5 0x13462718916899f 0x9ea26ac5f5093d))) (q (q (w 0x52471e44d7871e 0x256a278c3870293 0xbac21b44998932 0x1f2c52c84cf079a) (w 0x74c1e3849910e6 0x135a21bc8df071e 0x3ec0638137034e 0x104c403843701ba)) (q (w 0x21cc6b1804b071e 0xe3c75b88df0932 0x69e4ae88df098e 0x69c35789ab127d) (w 0x69e46f895b0aee 0x24fc21bc00301e9 0x341a24cc95d11be 0x245a263c3c50c5e)))) (q (q (q (w 0x24fc4a484f912da 0x135c081842c89af 0x126449f80031062 0x69e46f81a712a2) (w 0x40c2428a370a4d 0x25741c58a67079a 0x256c0d3804314c2 0x10b652c87ca8087)) (q (w 0x8244b2824112f5 0xd2c064822f1782 0x17d456383e91b9e 0xe2c49588fd100a) (w 0x1b240218831127e 0x256c0d383f7118e 0xe2c6c2822e8933 0x100424c88731386))) (q (q (w 0x231a24cc807034e 0x12640d383f707d2 0x12660d3838b0696 0x2c8c51e82af01f1) (w 0x2c6c4e1844d0402 0x10b207cc36d1de2 0x69c1c584991646 0x256438286fa885b)) (q (w 0xf045598a3512ba 0x8bc1a544d78d92 0x231a117c1a70716 0xb9411784d7075e) (w 0x126406282dd04ae 0xd2a117c42d034e 0xe2c591816501c6 0x10e24c81a70086)))))) (q (q (q (q (q (w 0x25c444883bf09a9 0x231c021885303ea 0x8bc12683af1de2 0x256c216887305ba) (w 0xe2c24c836d018a 0x3244ca4043834e 0xe2c1a5893f045f 0x10e0218949034e)) (q (w 0x115c22884011385 0x9366308958834f 0x1c144ae8241171d 0x286212bc8fd100a) (w 0x11ac48b42dd8792 0x10b6064850c85cb 0x1b0c46383fd12b9 0xb9428644998d92))) (q (q (w 0x9043128ed085cb 0xb9226bcb0b0dd6 0x27da172c93f1706 0x14ce4ae851b8e0e) (w 0x146a2b1c6c30932 0x6f408e456587fa 0x158c630457581da 0x1e6411a8d1a8b07)) (q (w 0x37a223fc47f172e 0x10ac49f41c98392 0x20c42c189490b0f 0x355a2c8c2e50732) (w 0x9b41ad812104be 0x18944418463032e 0xe5c43985fb127e 0x20c4076837512b6)))) (q (q (q (w 0x10c45682e50732 0x122c0cb896684bf 0x1e320cbc0ed023a 0x39c5e1855d0c86) (w 0x2f6455286eb06be 0x24fc62f895d07da 0x97c4a485630aca 0x201461880ed118e)) (q (w 0xe64418892b11fa 0x256c35a839710e6 0xb941ba8043115a 0xc1c04b8d0481cf) (w 0x34ac090825f97ae 0x20141af835b046a 0x15dc211892b11fa 0x48404a8bd688c7))) (q (q (w 0x25741f58d2b04d2 0xd4c19e88c70aca 0x108c49588fd100a 0x1b9c61643538aee) (w 0x19fc33e8d1d0c3a 0xc1c01f8097023e 0x33438e455d97ae 0x4740908bc3007e)) (q (w 0xd4c1b082cd04be 0x20144a4893f08c6 0x20c4211892b11fa 0x21cc2fd85770732) (w 0x22b44ad86b5072e 0x164417283750086 0x8c42ae435381ce 0x32bc3ad4463859a))))) (q (q (q (q (w 0x1a417981e1002a 0x118c1b0833f0aba 0x23f4402893f1106 0xe6441884231256) (w 0xe5c43985fb0aee 0x10c456895b0d6a 0x39c2c882e506ea 0x2aec49f406986a6)) (q (w 0x11401f801308fe 0x23f4402811d0242 0x21cc1cc883106ea 0xb944ad86b5072e) (w 0x97a231c043115a 0x118c034835b046a 0x108c495880506a6 0xe5c43985fb0aee))) (q (q (w 0xdd402188ad12b6 0x1a6073859105ca 0x1a407785831291 0x22b417283991062) (w 0x1e4c5f540698086 0x194c3de87c31a3a 0x8c449f8b0b0c06 0x29442ef8aa50dd6)) (q (w 0xdd447e88051862 0xe5c43983991062 0x15dc02188ad0d6a 0x143c03482e512b6) (w 0x119a073c8c70ac6 0x146c468808d084a 0x29441af835d01d2 0x2b0c022893f1862)))) (q (q (q (w 0x2014073895d122e 0x20c41ba892b100e 0x1ad41cb88730732 0x1a4172895b0aee) (w 0x22b4463833d0a1e 0xf9429940e78086 0x22b446380e7079a 0x6ec59740e78086)) (q (w 0x22b452581210952 0x1144ad83750086 0x20c41cb8873122e 0x214a12fc2e50732) (w 0x6ec0fc812301a6 0xd6413482eb08a6 0x245c561804504be 0xe5c43983991062))) (q (q (w 0x256c03489590e12 0xb941ba8043115a 0x2d14448425f879a 0x1b6c09183c90376) (w 0x97c49f435381a6 0x245c1128b7e84bf 0x2d14229889105d6 0x1c2443983991062)) (q (w 0x256c034895906ea 0x24fa1acc2e5072e 0x158c48b804506a6 0x20c41ac81f910a6) (w 0x25641cb88730732 0xd4e172837500d2 0xd4c26c83d51605 0x257412f86eb0c7e))))))) (q (q (q (q (q (q (w 0x201c2b180e70aca 0x256c02188ad0d6a 0x782073c06912b2 0x292c3ae812101a2) (w 0x2e5c39e871d1a56 0x13644ae808d0abe 0xcf411a88c707fa 0x9b41ad89670682)) (q (w 0x23f4403880509da 0xf3407784231256 0x7862bb887306ea 0x15042a181811659) (w 0x114c344831b0f3e 0x784384880703f2 0x1a44ac80e71292 0xe5c1cc883112b6))) (q (q (w 0x60602188ad05ca 0x1cf45cb87b50051 0x6ec64481808053 0xfc0e4812110a6) (w 0x3bc384887306ea 0x2564073894903c2 0xe64418895b00d2 0x10c45682e5072e)) (q (w 0x32c068830c8303 0x114090811f17ae 0xf841f181810052 0x24ac47e88050ee6) (w 0xe5c43983750846 0x3bc4ad85770d6a 0xe6441880e71292 0x257402188ad05ca)))) (q (q (q (w 0x114c19782d88053 0x78438488070eca 0x1a44ac80e71292 0xe5c1cc883112b6) (w 0x257402188ad05ca 0x25646bb8029118e 0x1e7a014c95d00d2 0x201c0fc84531322)) (q (w 0x1a44ac81e10e12 0x256c50588c7072e 0x20c4073894901de 0xa402188ad0732) (w 0x214a014c2e506ea 0x39c4a480290b0e 0xa617283991062 0xf24448841b0f95))) (q (q (w 0x376c1d8885302ba 0x1b7c3648499118e 0x231a034c6190dae 0x39e36484991bb6) (w 0x2cb20aec1571381 0x2c144ae406980d2 0x186436b8b0b0932 0x125449f406980d2)) (q (w 0xe5c439842302ca 0x256c36b88fd0d92 0x606495861905ca 0x224437f863500b5) (w 0x214c67983c90a9a 0x126446382a30302 0x257436b86df0d92 0x186403484a507aa))))) (q (q (q (q (w 0xe64418802912a2 0xff437e405b85ca 0x21410140698a9a 0x114c349866b00fa) (w 0x139c043407d864a 0xfe433540858d86 0xc9403e80878d26 0x1564448808512b2)) (q (w 0x2574585890f185e 0x160446384db00d2 0x214c0e683e919e6 0xa44a888fd100a) (w 0x22b417283991062 0x12cc252805b0086 0x21e21e80868303 0x72625284db19b1))) (q (q (w 0x60402d832514a5 0x99411a89ac83c3 0x22441558623055a 0x2acc2c081d703c2) (w 0x24ac47e88051616 0xa44a8839710e6 0xb941ba83991062 0x2b0c2598043115a)) (q (w 0xe5c2ac85510392 0xb944ad802912a2 0x1e7a0e4c95d00b6 0x12ec25f84471e06) (w 0x231c2528cd90d1e 0x2a946ca83e50c7e 0x256c35a88070392 0x16c02188ad05ca)))) (q (q (q (w 0x26a0e4c95d0302 0x75c5c6803f0032 0x33dc4bd84e1053e 0x3a411885510c86) (w 0x282c2ef8aa50dd6 0x1b0c6188a5107ca 0x1b0c0e4824c8137 0xff410741c992ba)) (q (w 0x1534441893e8407 0x6ec2298b9d0dfe 0x12944a480ef08c6 0x19b410188c71862) (w 0x1ad41cc88310392 0xdd402188ad12b6 0xefc414420f85ca 0x15cc4968a5284bf))) (q (q (w 0x6040e4805b100e 0x2e7415d420f841e 0x83c37f426d8b3a 0x19b402f826d0392) (w 0x83e02d84a50302 0x17c107843d057d 0x83e0c0805b05ca 0x83c364825f1121)) (q (w 0x7243368203118e 0x7940fa867a841f 0x784448426d917e 0x256413688c71bc2) (w 0x201c0c081c9041e 0x72621e868e8303 0x1cc0f0c6d11121 0x201c21e8407080a)))))) (q (q (q (q (q (w 0x271a039c8c70d92 0x782107c4531a72 0x201c039820f064a 0xb9446386c900b6) (w 0x50c1df83a883c3 0xc943cf81b91122 0x1b24403868f088e 0x3942a6863f0392)) (q (w 0xf945058aa50dd6 0x1ad41ba81e112ba 0xcf402d82e512b6 0x231c3648043115a) (w 0x26c3148b0a8373 0x16c039409b8d6a 0x6e44ac809b12ba 0x21cc0148951118e))) (q (q (w 0xe64418895b072e 0x10c45682e506ea 0x1ce40288fd1256 0x199437e856d1659) (w 0x252407784628393 0x201c0dd89c70392 0x257435a8c310302 0x231c0dc89590136)) (q (w 0xe5c439802912a2 0xdd41cc883112b6 0x24ac02188ad05ca 0x726039880511fa) (w 0x2cb45ce85710dfd 0x2e5c5538b7c83c3 0x1f1432b85fd0cfa 0x9b60778deb0e4e)))) (q (q (q (w 0x18041368e0b1291 0x114c175892d03c2 0x26c4ae80730392 0x25642fd825f1122) (w 0x1b246188a510372 0x23f44038805118e 0x25441cb88731256 0xdd41cc88310052)) (q (w 0x22b4172895b0d6a 0x2572039c1810086 0x2564101862b1616 0x53c14b879f1122) (w 0x376c1d883af165a 0x1cc1728807087a 0x1a3c4ac409b8302 0x15442ac863f1a9e))) (q (q (w 0x25740468aa50dd6 0xf3424c83fd09b2 0x201414d89c708a6 0xa44a888fd100e) (w 0x10c456895b0d6a 0x6e604d807300b6 0xed4748868f0499 0x2cb4073815702ba)) (q (w 0x16c039809b0372 0x21c03e40738302 0x224425b808512b2 0x1b844878b0b0ab2) (w 0x231c67988fd100a 0x7342c084db07d2 0x1f64a888531062 0x14c403e806912b9))))) (q (q (q (q (w 0xfa44638cf3165a 0x1a64a8883110a6 0xa8c1fe86150dfd 0x10f4565869280fb) (w 0x2141d78959079a 0x156444884b7052e 0x1b0c48785511616 0x136c034807d12ba)) (q (w 0x33cc2c088c70a9a 0x1cc42981cd07d2 0x23f4402805b0302 0x254402188ad0d6a) (w 0xe64418895b0052 0x32f43e5405b85ca 0xa74448890f10a6 0x16c22083af052e))) (q (q (w 0x75c393406985ca 0x15442ac84e10b02 0x2a94039c6530f8a 0x231c52883e50dd6) (w 0x1b0c385866d00d2 0xdd449588fd100a 0x22b435a839710e6 0x256c01489510086)) (q (w 0x16c17283991062 0x26ba034c6e10c02 0xfac325407d8d9e 0x21e3158b5c810b) (w 0x1f1439381c50b01 0x19dc33f8657060e 0xa7c61888c68137 0x195c15c867d052e)))) (q (q (q (w 0x1864314877d0f7a 0x24ac47e88050136 0x21c44886010892 0xe64418802912a2) (w 0x10c45686b506ea 0x1c144ac895b0bf6 0x21cc02d806912ba 0xae2073c2e5072e)) (q (w 0x153430c87010c2a 0x1104363857b0dae 0x254404388910892 0x25644ad85fb0052) (w 0x16c034895d0e0a 0x606172839710e6 0x39c5288b0f118d 0x110404388910302))) (q (q (w 0x21cc38289590bf6 0x16c034895d072e 0xb944ad86b506ea 0x14da073c043115a) (w 0x66c05c86c70aa6 0x311c3be87270916 0x1efc3de87c51dae 0x19e452b8657152e)) (q (w 0x2e631582fb188a 0x1c144ac84d101cd 0x254402d806912ba 0x23fc59640698052) (w 0xa3c04580b100ba 0x231c1d789c10836 0x63c6368c31006e 0x22b435a8375100e))))))))) (q (q (q (q (q (q (q (q (w 0x256c01489510086 0x112422083991062 0x1a4172805b0896 0x39e3628c928163) (w 0x18a43be829f1959 0x26a0c0cb7d0136 0x60405884db0c4a 0x17ec49588fd100a)) (q (w 0x20c44a8839710e6 0x1c2c370895b0732 0x19b402d802905ca 0x1e441ae409b81ce) (w 0x19fc33c84df05a2 0x8d417980150c4a 0x24ac47e88050136 0x17ec02188ad0d6a))) (q (q (w 0x25441ba839710e6 0x39c172895b0052 0x26c3638c608137 0x2c636386d68137) (w 0x1b145b082d10171 0x295c31586790d4a 0x21c26f84e705f6 0x26c448862b0dae)) (q (w 0x23f4402870b0dc2 0x10c45686b51256 0xe5c43985fb0cda 0x20c4014895106ea) (w 0x16c172895b0732 0x2645e686ea8137 0x187c12b84e1007e 0x15f425b85510ab2)))) (q (q (q (w 0x21cc47e88050b02 0x1c144ae86c3072e 0x254402d809b12b2 0x1ad41cc88310052) (w 0x10c45682e512b6 0x188c2498b428173 0x1cfc59683cb0966 0x71442987391bb6)) (q (w 0x201405c81cd03ae 0x21cc211892b11fa 0xe840348441072e 0x2564382895d1566) (w 0xa44a8805b0136 0x256c1ba83991062 0x45c753406985ca 0xcfc00a826912f6))) (q (q (w 0x154430182c901d2 0x2b84375835b06ba 0x201403483eb046a 0xe5c439892b11fa) (w 0x2564382895d0d86 0xa44a8805b0136 0x1ad41ba83991062 0x10c45682e512b6)) (q (w 0xb944ad83971586 0x1c144ae86c30dae 0x1a602d809b12b2 0x1bac03986030dad) (w 0x231c52883e500fa 0x1c144ae86c300d2 0x254402d809b12b2 0x256c43986b50052))))) (q (q (q (q (w 0xdd41cc83971062 0x24ac47e880505ca 0x245a014c043115a 0x10c448b40439aaa) (w 0xc418839b10e6 0x214c17288fd100a 0x24fc01488df078e 0x702014c93f0086)) (q (w 0x1cbc3e24043878e 0x1c14192820e80b7 0xa3c0ba82ba80d3 0x136204dc9c7035a) (w 0x2e62288457065e 0x5d626c81d50659 0x115c228832309b1 0x66e3128d5c8303))) (q (q (w 0x19fa0dcc61d12f5 0xeba0e0c4e7060e 0x1b2412f41c987ee 0x80e15783b083c3) (w 0x2abc1d7420f8016 0x83e37d86fd041e 0x1f6a0cac1950875 0x9360048007086e)) (q (w 0x95e3ef838b1b19 0x1f6c0018cb30f9d 0x1fa43ef80330062 0xce12b8009000e) (w 0x1fac01284310fe1 0x38408d839b0fae 0x1f6c0408079040a 0x1ffa12bc009000e)))) (q (q (q (w 0x269c2a689950a42 0x4e406480e10f92 0xbc01887e904ae 0x1c3ed8865006a) (w 0x2bcc2be41398012 0x32401a8031132a 0xe6409f811b0376 0x219401780310272)) (q (w 0x46e00480070fb6 0xe0407681c50239 0xd401885248273 0x1b24109873884af) (w 0x1fac3fa802507c2 0x12109c0d50066 0x18942f685b917e2 0xd8415286a9067e))) (q (q (w 0x2ac457382cd095a 0x1fd401283cd0426 0x20c04080790fd6 0x35401986b50702) (w 0x1f1c382880b019a 0xc3f38009000e 0x1b5c62f81b88427 0x84c54786a5067e)) (q (w 0x94382880b1772 0x13e407787eb0fea 0x153453b80cd01aa 0x15543e3854f0aae) (w 0x265400480071106 0xc3f380330702 0x84e3c083ca8373 0x1b5c38d8725176e)))))) (q (q (q (q (q (w 0x1a9419f833d1412 0xcc3f587f5004a 0x33406a81b916ca 0x6444ca80030a9e) (w 0xe0444185550f8e 0x219400480070066 0x2408d89c9000e 0x20c04080791372)) (q (w 0x46c12b87fe8237 0x6460228b2a8237 0x99a0dcc52f0235 0x1fc212fc2650122) (w 0xd2c1cd87d70d3e 0x38408887eb004a 0x243e487db0372 0xc4293426d800e))) (q (q (w 0x269c2a6852b006a 0x2194136811b0fd2 0x6e208dc009000e 0x1fc208dc11b1676) (w 0x1f6c08d80c914d2 0x84a08dc009000e 0x11ac3f841b98e36 0x1e0c1e5421394ee)) (q (w 0x7fc1cc813e84db 0xbe01780310a52 0xd40188b130a0d 0xa6c1e682028537) (w 0x159440980d3020e 0x1c0b283e91562 0x20c04080790062 0x84c3ff802f1392)))) (q (q (q (w 0x1ee2101c0090236 0x18bc229880b064a 0x1f46f788890c4a 0x162c2b488130fe2) (w 0xc408382570a9a 0x84c3ff86b500f2 0x1f2408d81f90066 0xa6e00380090406)) (q (w 0xcac3eb823705dd 0xcc384845305d6 0xa6e14d87e6853b 0x1c3e38569020d) (w 0xaae3ff80090062 0xa45cf829d1015 0xd9c31f87f10c7a 0x1c4db842107ca))) (q (q (w 0xd3404180810012 0x1f5a14ec6e10066 0x11442f98397084e 0x162c36188890fe2) (w 0xe8408382570a9a 0x35415586e1053a 0x1f240fc829b019a 0xbc4e483810406)) (q (w 0x2401880070fce 0x1e43f587f5004a 0x1ffc08d80330d6a 0x93440940078426) (w 0x1f3c29485210ad2 0x84c3ff80070006 0x26e408d80350062 0x1e041808100f2))))) (q (q (q (q (w 0x203a004c3fd0df5 0x16fc2424007800e 0xbe32f8028804b 0xa2018c5d50051) (w 0x175c01440338bb6 0x1e62ec8028806b 0x96a040c5bf04b1 0x92c01440838b7e)) (q (w 0x46e3308028820f 0xa2101c2510051 0x174c0144213848a 0x92e1298028848b) (w 0x2b0a126c24f0051 0x924014424f8b7e 0x94657b80288493 0xa2129cd3b0051))) (q (q (w 0x37f401442578cce 0x96e32c802884b3 0xa214dce130051 0x345c014429d9afa) (w 0xaee71f80288557 0x3942166cd6d0051 0x16fc2bc42e58b7e 0xc362df8dc085e7)) (q (w 0xa218dca890051 0x339c014432d9dfe 0xd66511802886a7 0x31021f0cb6f0051) (w 0x152c01444258b7e 0xd1e2df83468053 0x3e2218c5bf0b39 0x1abc02740f98b7e)))) (q (q (q (w 0x25b435186d68883 0x2a6436e44478c4a 0x198c20286fe8893 0x118e00187da8897) (w 0x2f642be44679046 0x5fc457447f8ab2 0x20f20bfc89b107a 0x250209ac899026a)) (q (w 0x11f45fe44858c4a 0x12561128ce08927 0x12660038765167d 0x106c1478e9d19bd) (w 0x2ecc262833b000e 0x375c151815d15c6 0x2cec419415d87fa 0x1a8c6ae8ba10192))) (q (q (w 0x18640ae88550dae 0xa3c24c415d9282 0xa8c0ae833b056a 0x1c045415d91c2) (w 0xad600384d88117 0x1e7a19dc0070c8d 0x1c4254499800e 0x12a600388be894b)) (q (w 0x235a256c00711a1 0x1c47544bb800e 0x13160038920897f 0x1282268c0071251) (w 0x1c25544a1800e 0x1366003892c8957 0x24e2270c00711fd 0x1c18c451b800e))))))) (q (q (q (q (q (q (w 0x9fe003827e8633 0x2732290c007138d 0x1c4f14525800e 0x14de00389e68a67) (w 0x27ea2a5c00713d9 0x1c503454f800e 0x155e0038a0c8aa7 0x270a2aec007144d)) (q (w 0x1c03f4563800e 0x15960038df680ff 0x78a1fac00707e9 0x1c0d641e3800e) (w 0xb6600382d8835b 0x3e2258c0070961 0x1c03440f9800e 0x26e003809a80d3))) (q (q (w 0x5d205cc0070171 0x1c0c04175800e 0x1e00381a68303 0x11320aec15d1191) (w 0x69e15a808b113e 0x2c14980a70dc9 0x99c15482688adb 0x55614c81548ae3)) (q (w 0x6041fa81e909b1 0x6a4055808a8533 0x22a2bcc45105ae 0xa3c045458381fe) (w 0xec40a785628b0f 0xdc42b1458b889a 0x19e21b8c39d0886 0xd72156c2ad0552)))) (q (q (q (w 0x9be116826f178a 0x13422c8c22d00f1 0xe4c2288457065e 0x113c1ff85648b2b) (w 0xad41d8459b8b2a 0x16ae08382728b3b 0x18fc11685c700f1 0x34a456a835b08f2)) (q (w 0x3bc35a838707b6 0xbd41eb843888f3 0x16e601786f885eb 0x166c2ddc1e90931) (w 0xdde1bb88a48b37 0x16fe23585f70b79 0x1bea2e9c9dd10c9 0x12f45aa45d5805e))) (q (q (w 0x12a22ebc6650cc6 0x387444745d98a42 0x177623589148bb7 0x23722f3cca310a1) (w 0xf244ff88511946 0x23122edc5db111e 0xf341fe8a45067a 0x113c0fd84ac8bfb)) (q (w 0x7ec0a0460d8aae 0x32453489148283 0x8945c5460f927a 0x25542ed882f05f6) (w 0x32461d4615911e 0x24f400188dd153a 0x24542fc861510e2 0x223c31585db105e))))) (q (q (q (q (w 0x24522fcc95512a6 0x2a7430ac871092a 0x11d411e84e88c2f 0x84c014423d896a) (w 0x84e1098d488053 0x1c146bb85d9041d 0x9a401f872289d3 0x185c4aa45d9988e)) (q (w 0x185e447862f127a 0x223c31786151279 0xf24224461592aa 0x178461d89148c3b) (w 0x24f44aa888f0c5e 0x1872314c6170192 0x223c1098c690c5e 0x185c064893d0bf2))) (q (q (w 0x24f22fcc6150c52 0x17e446e86158006 0x27aa2edc5db105e 0x1ec449e45f981f6) (w 0x18544178e870c2f 0xdcc19d81868c2b 0x18d43198c1e86e7 0x6b62ed809b035a)) (q (w 0x185446e860f1539 0x185618e89848c1f 0x159412381291395 0xc7c188808a8253) (w 0x18760708c6e8623 0x2acc6dd83c11189 0x356c4ab861d10a2 0xa0c462461d91ba)))) (q (q (q (w 0x214443282190392 0x18741a580e101ba 0x23746ad89570d86 0x30a4092834a8393) (w 0x7ec268844f0e16 0x49646e81c9139e 0x3fc20089df1611 0x49426c832503d2)) (q (w 0xdfc41788dd1156 0x176c4aa8389070a 0x4961ba860f10e2 0xe640e4c7050c19) (w 0x35c21341e9864a 0x2194059891514d2 0x21c449388f91002 0x2d4436b861913ca))) (q (q (w 0x24f44aa86c30c1e 0x237419283c1118a 0x7ee2ed8617078e 0x86611987991879) (w 0x3af2119c0dd0695 0x22ac11b80090c7e 0x34c35885e90716 0x1c1441785d5089e)) (q (w 0x7ec4ab81e907fa 0xf1c46288dd064a 0x176c4aa86170782 0x7ee49e860f10e2) (w 0x220c4a38e050bad 0x148431f844b0a9a 0x17f411b8c890b96 0x176c19281fb10a2)))))) (q (q (q (q (q (w 0x183c43885e90d62 0xc46e8705024a 0x2372213c93d105e 0x109a225c0030716) (w 0x157422588ab0b4a 0x237419288510e0a 0x20bc2ed81fb0006 0x126c2ed4427927a)) (q (w 0x219415a81c28897 0x70e2ed80a700b2 0x6140c681570a89 0x6b4634844b0386) (w 0x23741928851014e 0x154a0d6c5db03f6 0x214458586190716 0x176c0fd88dd064a))) (q (q (w 0x70e49e882f0006 0x176c15b8a4f06d5 0x112c0be834a8897 0xe2c428852107fe) (w 0x19741a382e882fb 0x16940be86330522 0x17a435885db064a 0x21440e1852107fe)) (q (w 0x2bd445588dd03f6 0x20bc00181ad118a 0x4942138957127a 0x5f64aa860f10e2) (w 0x24f441780030359 0x135c29a8286835b 0x2a942ef8a510c5a 0x70c45583e51616)))) (q (q (q (w 0x249c47c88010d5e 0x183c43885db054a 0x1b240be882f024a 0x2d820e1c1ad118a) (w 0x1ad419e8b51158e 0x100c25688ab011a 0x255c3828453079a 0x21c449388f90386)) (q (w 0xc46e83250c1e 0x6b446285db105e 0x1c1412b41c3927a 0x1baa12bc00311ba) (w 0x16bc32986ad0746 0x140c5598b0b0482 0x2f3c68e85130f7a 0x1b246e785f5019a))) (q (q (w 0xe2c4e242878d5e 0x3945b688ab0496 0x23e4091811d007e 0x4943078871124e) (w 0x95c4ab8bc3050e 0x70c0dd85210582 0x21c449388f91002 0x214433681250c1e)) (q (w 0x24f4417800311ba 0x6b4462817d03f6 0x129c2ed412592aa 0x10d41788ecc82fb) (w 0x7ec2f341ad8866 0x78c2e941c3824a 0x29c0be8411081e 0x44ab80e10bb6))))) (q (q (q (q (w 0x21440e188dd0222 0x1ec2000c12503f6 0x237400088c50776 0x16da000c93d0386) (w 0x24f436b86a10bba 0x17ec00089530c4a 0x4307887112a6 0xeec198400192aa)) (q (w 0x5f626d8696824b 0x25020e1c3e507c1 0x11ac24741fb9afe 0x12a46bb852084af) (w 0x7e60fc8000850f 0x2148c7070001 0x7dc00042e98e12 0x7ce0f9800083ef))) (q (q (w 0x2198c7030001 0x15a400043478a86 0xf862b380008747 0x21ffc56b0001) (w 0x162400044278b0a 0x126e2c780008897 0x2253c4f50001 0x166400044a98b26)) (q (w 0x13d62cb800089af 0x2294c5290001 0x7fc00045438b1a 0x15062a0800083ff) (w 0x20f6c1ed0001 0x79c00041eb83d6 0x806100800083cf 0x20fec1fd0001)))) (q (q (q (w 0x1684000455d8b3e 0x62d180008acf 0x11da2a3c5770a8d 0x15dc27b44778aee) (w 0x15a62bb871089ef 0x8122a2c5770a89 0x15dc29742058aee 0x14ae2bb852a8a5f)) (q (w 0x1c2a2b5c5770e1d 0x11045c045778aee 0x16262208eca8b0b 0x1f2003c391000d) (w 0x1aec1b3407d8d76 0x5061ce814086cf 0x166a2c6c1ab1a05 0xff4274458f8726))) (q (q (w 0x4a61ce812889d3 0x2122c9c6bb141d 0x17ac0c840858d76 0xda635b83688323) (w 0x34ba2cbc6bb1991 0xdf419945998d7e 0xb0e35f82c28667 0x1dea086c3bb0219)) (q (w 0xe24531459b8746 0x24342f982568b3f 0x24cc48f84cd0996 0x37144c0808a84af) (w 0xe5c209832b167a 0x132e5c1819a8827 0x1d400844cd872e 0x31412184cd1296)))))))) (q (q (q (q (q (q (w 0x344c59b40758826 0x21ec3658a9c8827 0x22644e084130792 0xe5c285883d07d2) (w 0xe5c73d407580ea 0x226203ac07509f2 0xff4285883d0782 0x104c1cb80750806)) (q (w 0xe8c294851e80eb 0x2064001887e8827 0x29c63e881c899b 0xc07080df1046) (w 0x122d0c0e1099a 0x28846ac83450046 0xa42f085a50d62 0x97410488cf0fca))) (q (q (w 0x29c45a86c911c6 0x168c58588e48b47 0x30ec46945a391c2 0x168e47185a30bda) (w 0x1ab428c85c506c1 0x171635a84f901de 0x37c3f480c90b45 0x168e07085a1099a)) (q (w 0x13e428485af06c9 0xe3444d833d0d66 0x238c05388b50192 0x168426680df0fd2) (w 0xae21b2c5a301c2 0xd9431289bb1bc6 0x133406f87e911b6 0x168c30c85a101c2)))) (q (q (q (w 0x14fc2b7808a86cb 0x5dc02c8183051a 0x2c9c4c682bf0572 0x1fa431289bb11c2) (w 0x168c1b2861901be 0x5de2d080e1099a 0x6221b2c4a5057d 0x1164471453f82c6)) (q (w 0x5de2d0817710c2 0x114422b840109b1 0x14fa292c5250adf 0xa5431b84a30982) (w 0x10042688059056e 0xa560538553089a 0xd5e35483570b99 0x2bd2200c58f0b29))) (q (q (w 0x8b4062453f86fe 0x163e10084d08aa7 0x2a5a2cac2571325 0x95c47745a184ae) (w 0x174e12b8b888b47 0x1e8a2ebc2570e45 0x95c39b45db84ae 0x1de12b80768bbb)) (q (w 0x1c9a2f3c2570e71 0x95c3d445eb84ae 0x183612b877c8bfb 0x1c52307c2570e41) (w 0x95c24e461784ae 0x187612b89ac893b 0x2f5a314c25716c1 0x95c576463d84ae))))) (q (q (q (q (w 0x192e12b8ccc8c8f 0x1dd2329c25715cd 0x95c686465584ae 0x197612b8c148cb3) (w 0x25d2237c25708dd 0x95c695465f84ae 0x199612b8aee8cc3 0x2efa2d3c2570b4d)) (q (w 0x95c580466784ae 0x19d612b89768cd7 0x1d6233dc25716b1 0x95c2cc467d84ae) (w 0x53612b814c8b33 0x25ea1a1c2570685 0x95c5db468984ae 0x144e12b85128d1b))) (q (q (w 0x432099c2570265 0x95c5d6410d84ae 0xb0e12b82c28d3f 0xf214fc257053d) (w 0x95c0ca403d84ae 0x10e12b8042832b 0x1762039c25700e5 0x95c0d645d984ae)) (q (w 0x14612b8050835b 0x95e05381d10fb5 0x95c35bcc7d1181 0x381c112819484af) (w 0xf1417b838504ba 0x95c44546c182ca 0x250c1a385410d82 0x29c0e8846284af)))) (q (q (q (w 0x10cc1ff87e283a3 0x118e19882eb094a 0x176a360cca50091 0x114a365c4750f2a) (w 0x146a372c201065e 0x14f423b46ed83f2 0xd1c2a081d08ddf 0xdce0ab837283a3)) (q (w 0xe141e3823f0265 0xe960fa83a48267 0x61c37ac1530fb5 0x19c43ed4703814e) (w 0xdce053861b06e6 0x60422782010569 0x1c1e18c86948ce3 0x1b9415c81ed0b0d))) (q (q (w 0x1b961d186fc8b0f 0x43216fc2df0115 0x4360928435012a 0x49631a863311ed) (w 0x1a4a384c3c112f1 0x7e4229470b894e 0x1c461f4884c8e1f 0x88c17682f90b41)) (q (w 0x1140c882ef16b6 0x1a44264715846e 0x129c000471987d2 0x1ab405e83608e3b) (w 0x1b0c326846f0682 0x16dc2988db9128a 0x1a3c30c81251826 0x31dc31f888b064a)))))) (q (q (w 0x17a435887f918ba 0x250c488837f046e 0x18bc51040bd8b4a 0x12ec02c83648c9b) (w 0x1c8e1e2888a8e43 0x1c8430c8cef06bd 0x1ad41bd83cd0e46 0xdec4c485408e43)) (q (w 0x1a9424286d68e4b 0x31c072835f0e42 0x230435a837b079a 0x1ec20f87db0776) (w 0xed414780a7114e 0x23041e2888b0846 0x41f8776 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,5704785945),(2,163421384845592134983488684036),(3,1153027619761234080),(4,1153061708312879291),(6,128657491853459),(7,128657491853475),(8,131952268165232),(10,3837174995301750325253),(13,8053596185),(14,18611159545191039147802918647842897933),(18,1630311),(20,1148550407473356902),(23,140203907735654),(24,15973531750),(25,13288915046),(26,15973269606),(30,20106662764622693151186042995620519942),(33,34154589667095769642147846),(35,9740205143287027277828),(36,9740205152083120300036),(38,6789194545579406065808),(39,8523808833),(40,1783483731655802940),(42,4464503913094113058841),(45,3006729),(48,11543257113),(49,102265050898493),(51,3959791645),(52,77077913394031765575016605),(53,102262635331644),(54,51683154108442),(57,172882053839387668386466367952200862474246),(58,1148524019193651254),(59,1823983139865886726),(60,130855172620390),(62,69825297080375),(63,9445602263284059545757),(64,819750800968704103),(65,100067035111527),(66,4685981932270135926825),(67,508963937866588201),(68,12482936892),(69,11678236816),(77,71333744642745472147267741),(83,102815948365981),(84,292764765796032557),(87,311994743918519630106273644550),(88,884827),(91,4501537032622733172755),(92,9445818439364909662368),(94,633898145827715685209803776041),(95,283757564930498568),(98,106115624263846),(115,925803),(117,8117405149934025383977),(121,3579060199205120696351),(122,8523358232),(123,10256777031044749778962),(124,292674907031526259559786073832614039584871),(128,8191327264457341788313),(130,824246153520513171),(131,100616656707686),(133,4464575990481239482406),(134,164715276100185352076788190258432970129414),(135,864783497633407033),(140,12483657788),(141,132507191599206),(146,1085497816955330644),(148,7121267467952061685913),(149,842268248611373140),(152,10805747849),(153,314473342419792918699720286214),(154,6715348961458999623708),(156,4464548945240216772628),(158,972878135094829192),(160,7969862727489610219665),(164,4464548950739452665881),(166,257518731806511790106379075588),(168,53880969076777),(170,102816082632867),(174,9408920471802084851770),(180,436900844995321877),(183,140202632241327),(186,869297544030822544),(187,864777450117832748),(190,1153054011597127761),(191,819716709127995420),(192,9445602263284059578528),(197,15906594988),(200,31132533331943281297489945),(202,17281911217476197968755377474262761496),(203,3209985700643245072404),(205,7583997972),(211,7121285486749087547536),(214,130679230132764087568995238336719124299782),(218,7969961822626277163157),(220,10967429190486405499030962800263479300),(224,4169450606599229218833),(225,4686022489955818209335),(228,9408924951217289167001),(232,66800051395200882915680281),(234,106115422871725),(240,7583785005),(241,95668317429913),(243,88521357631584),(244,1148550409084051609),(245,88521357598816),(246,106113677910112),(249,88521223381088),(251,88521223315552),(252,106113677893728),(253,1080969475228598321),(254,88520954880096),(255,106113677860960),(256,106113677795424),(257,100616522457190),(258,7084274890716363227233),(259,89070441758748),(263,9445881488110425309340),(264,12282306708),(265,1085473624411103334),(268,7950996749916597936591788721905699),(279,9999933525),(281,12349284499),(286,29017319088586640263872516),(287,876604),(288,107),(290,131404995551334),(292,132502896582758),(293,100617059360870),(294,96218475946086),(295,92367097765991),(296,9408924974857393143910),(297,1153061708513927270),(298,819750800968704162),(299,66798944243739154780069912),(300,842268249416818790),(301,1085496715363328102),(303,3837174991453258285073),(310,14757683522882790326300),(311,32071195520875549962801565340388483122),(314,7248125981),(315,7583670301),(316,12483231809),(319,9445881489759491432608),(321,8187764765),(322,405637685338925512727152368892453115469858),(323,1148550409084166301),(328,141304358510688),(330,39880754834218230266806470377762693266),(332,9445602263284059578521),(333,824251650810232934),(334,108863933407334),(335,2292174755704602402217194485432326),(336,4685909891720541560857),(337,140200686084266),(339,104466155217043),(341,828762948092756070),(342,4169459613796068073509),(343,122606016749714),(344,633902373599691117791224979481),(346,106115691405456),(349,7969961814377993535590),(353,2089251614188298524979849137930249),(358,828762947690086502),(362,1040429),(364,1153061708514156688),(366,69826236489757),(367,105014837362832),(370,7010605022307299950695),(372,141303418986592),(375,31132533331939433006809113),(377,7047274537),(378,4169256925424154697760),(388,46734143332357),(390,67103352806294613083734088),(392,97318390276254),(394,544987237797503046),(396,132503030800542),(397,855785096552456294),(406,104465886945382),(408,141304358903904),(409,19607877717934596599143690807701348358),(411,72542633555360055442088102),(413,102815142985872),(417,25692108907269868046385158),(418,4501537032622934810643),(419,121509793472608),(425,100616656568422),(427,35667149065308140458106903),(428,130854166012006),(429,279253966913847318),(433,463922444504834121),(434,1085497264179495052),(435,69826370822199),(436,455617247499285297355916238921),(440,77680605177708426292412569),(441,990894733969825876),(443,4169256928723025190953),(444,100059920670745),(449,34155991579104727443578888),(465,140202699579488),(466,8117436682278578323601),(473,12550619199),(476,100066363891861),(478,5638802049658407132378464623198226),(490,1941631),(494,94563704602644),(495,101165539434524),(496,140202699612256),(500,483357),(503,9445602261634255102097),(505,18611443550928945522320186194438463527),(506,9445602263284059603097),(511,140202699120736),(512,1153054008711504025),(521,1148536115768270944),(522,105560163295296),(524,7248609316),(525,104466155413667),(526,77380144857966260683284512),(527,31739010186672452510149455795565633597),(530,529893348694783285178199670809),(531,122610379268192),(533,47834460299289),(534,9999917124),(535,31435650230554779732615185),(536,131957435752551),(539,8523522113),(544,8523800641),(547,7583998025),(548,59379332644884),(549,122610378874976),(556,864777448238612521),(561,5172611207967728705047095987896376),(562,13355991186),(563,89070643593281),(566,83567246254121),(567,32039854962521649080057862),(570,11953868503918762827780),(571,1144036915529629793),(572,4686017978110256275481),(574,179226167279687),(575,572024230804987935),(576,179227241136199),(577,1753287),(578,16107020372),(581,283757564930498580),(585,807172572763133256171920867363),(586,4464598501331611000873),(587,62128984236100),(588,132504104607902),(589,122609573568608),(590,1824016129241743426),(591,57178631544873),(592,13758644370),(594,132503030833310),(595,132505178087520),(596,121510599204960),(597,14698168466),(598,140200686117008),(600,58337533768922731423973533),(605,140200551866512),(606,1153054011731583152),(607,140200551833744),(609,94567999905836),(610,12819243169),(611,57179168579629),(612,508966138097770532),(613,12348956757),(614,864785696656367660),(615,9408663733092046102681),(616,106115691372688),(617,860257356004376670),(618,66524480380969),(619,121510061940832),(620,106114751766686),(624,120409073926299),(628,1148550409084166316),(629,12396716465226405969936),(630,3210048754887996923929),(631,5167874093),(632,544988885588090905),(634,141302076940384),(635,114912656490593),(645,869295895367360566),(648,292185285143130405016711774231),(649,2109581071558551865869342406131716),(653,1153054008711504032),(656,106114550341789),(658,9445602261634725027997),(660,119311441272928),(661,14564376673),(662,4501537032622934736915),(663,14563868769),(665,1153027619761234077),(667,7932969247590541803664),(671,4686017986905946644521),(672,121510732996704),(673,122610110439520),(674,121510666272865),(675,14832336993),(676,121510666272797),(677,9445602264933326987421),(679,7121298997547969659037),(681,106115624263719),(683,1148550409084141728),(686,9445732885817342558304),(688,12913153249393756520478),(689,106114751733918),(690,106114550341785),(691,9445732885816805687392),(692,141303351869537),(693,141304291393633),(694,119859318202531),(695,9445602261634725028000),(696,31434322064983672003805192),(698,2066283051279351750676),(699,141304291786849),(700,77378373754333815217905815),(703,53332622581777),(705,824254399589310608),(706,69824693149753),(707,42540184510197824209594910735179456608),(708,131949918855233),(709,58337681401428164039934109),(710,101167351996575),(711,869299743725199456),(712,130855172096039),(713,4685752248689139900443),(714,21762362033678585266511876),(715,65289926931132912037724215),(716,2089251616001724210951330218508292),(717,9445881516151193395296),(718,106115422699664),(719,4464440851152645595156),(720,163424709612943488351884935172),(721,269902968419143877137170219012),(723,3652860692343604428804),(725,828762948562657382),(732,1153061708514443366),(733,1085473624947957913),(735,486435493899477028),(738,2474753584268060825130375299088409),(744,4464535452037144829977),(745,1338775221149491351533018375421956),(746,1153061708514181222),(747,1783450743219552262),(748,9500496643474810085318424264603672928610137817094),(749,1783483732595408962),(750,1751925545827958790),(751,571989592027619366),(753,56630553681956),(754,59380540481577),(755,1765436344710070278),(757,1841997538375368710),(764,9408681751889541537939),(766,1837526928123854914),(770,6509813783),(771,4501537039771236974642),(774,1769972933713297474),(775,1806001730732261442),(778,1153027620231028905),(779,1751958535203815490),(781,89070979162196),(782,262470491963644309505084358662),(784,58830851776553),(788,2393487760056462351299445629517828),(796,7583932476),(798,237703832053155936910962720774),(802,153826074712310752356334116195437035700228),(803,14610105065593773359110),(805,153824911901540234764920378877012189773828),(806,66527366062116),(808,13503584177088541573222),(809,311980235037580650697946431494),(810,163427732554776412218401619974),(811,13503584176538450182190),(812,144295842289531851777725878786444187009030),(814,970583378695953333385852747782),(815,158471136067117589551607054342),(816,163424709797464981081071755273),(818,158470228893074475671022075910),(819,20106541052830585886905314051373768710),(820,1148548761762881719),(821,144295842289531851777725878786444186984454),(824,77378373740823016268734560),(826,277313379838514095941922979846),(829,222852179097204106082656698374),(830,15952662939282283054700937916256026630),(836,262470491963644302907209203716),(838,1837528577391214637),(847,277330608654923735874344075280),(859,12482936897),(860,172883050800909704340255580229150282219526),(864,207996898847158481117142654980),(869,262470492258837264976979705860),(872,8187764781),(873,1062955626542637201),(881,2576158204948905274243567503949862),(882,1153061706769350752),(884,21103969179244888091607775611196112962),(886,9445818439364641005664),(887,1144036911503073377),(888,468414498119122961),(890,842262201297494100),(897,66497819940298878983766100),(899,9445818464105330450590),(900,7248240669),(901,77380144857966260683677792),(903,9445602264932790018144),(904,10469670971),(905,10219793473103403728900),(906,17282053214152277547775378843920179223),(907,14499438098204019703812),(908,631422266523908223590535430203),(909,14647012050793696116740),(910,77380144785897670455730272),(911,14794586003383372529668),(913,94563637665853),(914,4482954787599028984960845835853849),(916,468428243020881925),(918,3252489),(919,3350793),(921,3219725),(922,3350797),(927,3219773),(929,11145265870186437083419186146921883588806987268100),(930,3219781),(931,3252501),(934,3252503),(935,9371707181902573609021),(936,3350807),(937,3219739),(939,3350811),(943,3318049),(944,3350817),(947,59929088598036),(951,3285291),(959,3252551),(963,3350845),(965,1148520721666203814),(967,105558821085248),(971,3318085),(976,277332120402588647808542720046),(978,139646433140805),(987,10872832072),(989,508966136420270140),(992,92369849565224),(996,89070912028700),(1001,117658617004118),(1005,10872832084),(1012,105563989098560),(1019,828762947555868816),(1022,85767611711516),(1041,89070643593240),(1058,10872832120),(1077,855784545856987280),(1089,423386199433338905),(1103,12550676639),(1140,1053962173263904832),(1142,65893984305373307922112576),(1147,128657491853396),(1149,8043699253277296517204),(1153,3837287589690481082385),(1157,131952670515240),(1159,8523194397),(1176,59379332390937),(1178,8043699254927503499411),(1202,5704458259),(1204,4169432591651031146543),(1206,5704925257),(1209,71333670855769177309012108),(1212,7248248891),(1217,828759099802067089),(1220,3578961118364319547417),(1226,5839167508),(1227,105557948604461),(1228,9445881489759692783776),(1230,6789226060330094608456),(1231,4464404832802060869657),(1232,69825498636320),(1235,53332622712861),(1241,101715094208552),(1242,101715093749800),(1245,797230050293841964),(1246,869289847181066376),(1248,140200686084250),(1257,828762948092846230),(1258,106114483298440),(1259,491579),(1261,8523317293),(1262,463042169349179571497212215443),(1264,1085468676877262984),(1266,1062952328209211555),(1269,1148520721666203798),(1272,58337459990928344388214871),(1274,9371810715761507786807),(1276,11409842215),(1278,4464404832802530787360),(1284,491571),(1285,571989592027619350),(1290,61030076842052),(1291,292768064397778953),(1292,8523710524),(1293,1148548761561579707),(1294,4169450606599229276177),(1295,4169450606599229415441),(1296,66527702081572),(1298,702628069907439644),(1300,725115278295793720),(1301,89070442053660),(1303,62870636630567371377090700),(1304,102260286201914),(1305,4686022500403527557175),(1306,8188207164),(1309,121506639339669),(1310,106115422937242),(1312,59380607713316),(1313,531455546046693383),(1314,3800308533151081578537),(1315,968375087236694169),(1316,67627213717540),(1318,925756),(1319,128655344099495),(1320,4353697344563485990953),(1322,6161744002556537618502),(1327,855784545856987286),(1330,29319144602513640148639764),(1332,5704851476),(1335,7583834157),(1336,508966137225617444),(1338,59380540809289),(1339,5839167556),(1340,2398355985748245848089),(1342,968375087236694163),(1344,62128917127200),(1346,29319587400940849985724441),(1347,3578961117264539418653),(1351,3210012722792375926809),(1352,104465886814355),(1354,7248289851),(1356,8255086612),(1357,1157494381520748640),(1358,12953395348),(1360,1080949680664084545),(1362,69826907979838),(1363,531478088451285062),(1364,1416263397510136817634925828621258615163469854),(1365,102815948390563),(1366,4353683833213707034643),(1369,1040444),(1371,4169450606599229481008),(1373,531472590490353686),(1374,8255086660),(1375,5704810556),(1379,468421093242380293),(1380,128657491853384),(1382,999917878961709203),(1383,468421096061042709),(1384,6107603012),(1386,38387453448307948598517785),(1388,9445818464105129156753),(1389,6383294111765882896529),(1390,4464548950739721199633),(1391,117659958976631),(1392,572024230804963375),(1394,1941626),(1396,94563704807468),(1400,92367097765928),(1402,4685936897923196837929),(1405,468421095054409749),(1406,8707655931443618734229),(1411,9445818464106203160752),(1413,1040492),(1415,129205368479917),(1416,8523309101),(1418,8191327264457341984921),(1420,995408229403304106),(1422,7047498506056001347724),(1424,1004372544080232510),(1428,105565330546729),(1432,96768634470509),(1433,9482495734384215982108),(1434,12348915797),(1435,5704744980),(1436,531485236149411878),(1437,12953264276),(1440,636372513937346227216120504460),(1441,172882053737953329588560583673355924799494),(1443,7121298991500185829529),(1445,7181140013),(1447,792728653582803089),(1449,436884899929210900),(1451,2693517399526719430681),(1453,31434137593039335280893960),(1457,128657491853432),(1459,14966071328),(1460,1053962173263609884),(1466,386269332112014665571836854288),(1468,999917878961684551),(1469,382846105198862344),(1470,2292174757820739162940200003551238),(1471,36572699520205264292970521),(1473,1507349),(1475,31434137529985091871383557),(1478,3578920574420452016145),(1479,2576128492272046993798200480104454),(1481,531481385778069542),(1482,56629546901545),(1483,3763460089245669244944),(1489,1053962173263822902),(1491,468421095860019208),(1492,963857191877664917),(1493,486445940937695273),(1496,30788003463175),(1498,104465886920727),(1500,62128916733969),(1501,140754602672239),(1502,35665377961693285969993747),(1504,6107602964),(1505,3136198716651892580357),(1506,869295894964731967),(1508,1053962173263708200),(1510,257510570782376071020819980296),(1512,572022030372134943),(1513,67078128689202),(1518,3505133593178214178836),(1522,2398346977999235440681),(1523,6530899560409315221540),(1529,4464621008333893345312),(1531,10256772556582583205911),(1533,30788473266183),(1535,819722210310119483),(1536,31434764786839241808445465),(1540,713082782031271991763615809552),(1545,59380607557667),(1547,3578961117264539418649),(1548,57430765657737620217323602),(1549,544987237797502998),(1550,2066219999784788459537),(1553,2066219997585563877381),(1555,382851052866838547),(1556,1148524020201087126),(1557,140200686051494),(1559,69825498669088),(1560,4353697344563485859865),(1562,3837174995301750218757),(1564,4169256927622238281753),(1570,31434137593040984816820259),(1572,131949516423273),(1576,7583834171),(1579,819720007125975047),(1580,59380607918148),(1581,696387),(1582,60480052191273),(1583,8188207181),(1584,999537),(1585,925755),(1586,884795),(1589,100061262946358),(1590,3578920582117436104712),(1592,17046536276),(1594,292766963879583761),(1595,57181181681705),(1596,628911625031406149845175746576),(1597,2398346976348961218577),(1598,532539),(1599,59380809400388),(1600,9445818439364708245664),(1601,12885590075),(1603,572024230268117079),(1604,9445818439365110898848),(1605,38387896044061079367925786),(1606,1212473),(1607,122105640140007374858846224),(1608,3800322045599298281513),(1610,4686022466316049661978),(1611,572024229194088503),(1612,468421093242339333),(1613,69825297129527),(1614,64986773395797275393064984),(1615,16107118697),(1616,4095645589514247020580),(1617,12953297049),(1623,14499438109751106387972),(1624,4169428062209994760233),(1625,100616455266454),(1626,2066220001434324377605),(1628,38387305919409498479984711),(1630,104466155282579),(1631,212947450041573385342862540804),(1633,3578961118364319547423),(1634,3578961117264539475999),(1635,5839167561),(1640,9445602261633785397393),(1641,9445602261633785372817),(1642,62128916791313),(1645,3468379733113595944985),(1646,4058752127208035762198),(1650,531476438915391558),(1653,292768064398032941),(1654,6346224943643194892324),(1656,884835),(1657,53332622417945),(1659,2576145827663652890332513010057222),(1663,56630687899686),(1664,7248609348),(1667,59380607778876),(1669,3578961117264539361297),(1671,7121271971546856669247),(1672,745532),(1673,12953395221),(1674,101166882299943),(1677,7971279148033720133052654503903236),(1678,118780098020886115820675078),(1681,671067132951470088),(1688,35893516896442798820674327258998390822),(1690,59379332710460),(1695,508966138500227081),(1696,7932955736791659651192),(1697,11342684313),(1704,96768365756455),(1705,436893148413927445),(1706,5704851516),(1707,59380607639588),(1708,486445940065468436),(1709,9408924951217289224368),(1710,7248453652),(1711,118210252169369),(1712,828762948092846216),(1713,1148518521636069520),(1715,12819226787),(1720,855785096552292499),(1721,1040497),(1724,9445602263284059660464),(1725,10404391531424638001170),(1728,8523358253),(1730,828762948562657443),(1732,53331682893849),(1733,864776894657568827),(1736,1153061708312830135),(1737,486445940065509412),(1738,69826908110942),(1739,941353489002733713),(1741,101167352037535),(1742,55616823408919120069165201),(1743,463918595274367017),(1744,436884902144049169),(1746,436900845800628241),(1747,43866633409781295969191187450475708425),(1748,999917328065290387),(1749,8187813917),(1751,46734143365145),(1753,64684652648381858620825752),(1754,842274297670394025),(1755,1053962173263577112),(1756,1153061708313092311),(1757,869297544769233062),(1758,129205167038618),(1759,104466155430061),(1761,39216708723984610932953954258514305074),(1764,69826572361793),(1765,7932942225441276723347),(1766,842268248611397716),(1767,999501),(1768,630844),(1770,10256777044239291965461),(1772,1085497816954896428),(1773,120409275457693),(1775,549490837693325338),(1776,483373),(1781,3578920574420452032529),(1783,544994934244581396),(1786,122608365330550),(1788,139654083772524),(1789,16107110509),(1791,12282175636),(1792,3800308533151081504790),(1793,445890451728687142),(1794,1148548761561784510),(1796,531476439183843350),(1799,1148519072331456665),(1800,12349317273),(1802,3578961116714783662109),(1807,8053923881),(1808,64877494984711),(1809,89070710726776),(1811,56631157776406),(1813,57180309495844),(1815,702620922410606620),(1817,66526158331940),(1818,117655663714311),(1819,842259451779940396),(1821,292768064397901853),(1822,436884902144049181),(1824,864780199165861952),(1827,963840147165290563),(1828,572022030372397118),(1831,14462814868921438257198),(1833,7969822202789545296020),(1834,7969961814929762885780),(1837,6912581673),(1841,532525),(1843,8523358267),(1846,14646840908510499323908),(1848,34088619008007),(1849,69826908110910),(1852,35667407135069891088236591),(1855,12348727369),(1856,864784047456034880),(1858,12348727364),(1865,277327888387249552437027217428),(1870,1080952981548081264),(1872,702584083737419785),(1876,46734143660061),(1877,100066832949305),(1881,55617081717365047772512311),(1885,819738699427684376),(1887,100060390498361),(1890,7248609347),(1892,2271904730338006225365580099469339),(1899,7971279148033941498494484494729220),(1900,104466155495577),(1902,7010605013509797552168),(1906,837762449691648061),(1914,36574175259731161057116168),(1915,6198651006448090677255),(1917,160630226608409314683124939502725529542678),(1918,104465886945430),(1922,531481937547378695),(1923,57181181943876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c0d980c70fb5 0x29c1da828f083e 0xeec46083c51116 0x222c46080a70dea) (w 0x230220fc3c50776 0x372c3ed47218776 0x6ec0fb89a11276 0x22c02c861b030a)) (q (w 0x102c2068409128a 0x107a204c721014e 0x102439080a70c36 0x1c8a205c7230813) (w 0x102c20f817906e6 0x102e095888a82f3 0x107e0a984091979 0x103445381790e49))) (q (q (w 0xe1c4c44721879a 0x1c9665e87da8e47 0x38f423181250e15 0x23c41e380431282) (w 0x1c2e4a1837b0ff2 0xff446c86f5109a 0x229c29e856d079a 0x80237ac6fb1b22)) (q (w 0x22c415884d19e6 0x266414785650a42 0xd92393c4d90546 0xc144cf4365824a) (w 0x84476c886d1056 0xdd41e38043114e 0x30c0a9834b109a 0x1c9c46c87f911e2)))) (q (q (q (w 0xd944a089430a9a 0x23dc147808b00ba 0x14f40d883af052e 0x1c9e20d87db0762) (w 0x1a8426446f38de6 0x1bca264c6250dae 0xdcc0af46f38dee 0x114a398ca3b0186)) (q (w 0xdca39bc4d90402 0x2a94099884d03a2 0x3d43fc88f110da 0x229a0e8c9430d5e) (w 0x250c0e882111466 0x1cdc46c89450d86 0x1cc42a68dbf0116 0x7460d8853d08ee))) (q (q (w 0x744361844109a5 0x1c9a269c54d128a 0x1bd637986f50976 0x23641fb8c97114d) (w 0x74426986c3079a 0x7462a686f5128a 0xfdc45386bb1be9 0x134e0e889c1128a)) (q (w 0x1bd60f682010115 0x134e0e884d30761 0x2132393c1b70761 0x14e41b980f509e2) (w 0x23644a28477009e 0x1c8c204884c89e3 0x1f6a398c3cd0292 0xdec398882b0466))))) (q (q (q (q (w 0xed414988d91286 0x1bcc6c888a70762 0x134c0e8872709e2 0x186e30d8ada8e6f) (w 0x213239cc4a50d25 0x1cdc1ba861b1c7a 0xec414983cd0976 0x1c9c46c84f1076a)) (q (w 0x213239bc1d109a6 0x1cc441581e31c76 0xf34453894306f6 0xed41d88d91051e) (w 0x13c439b86f30376 0x134c46c81d10e4e 0x11062208aa489e3 0x7f441583870869))) (q (q (w 0xec419d8943079a 0x21341e381bb03a2 0x2364278844b06e6 0x11044a2433b89a6) (w 0x74426983b311b2 0x1c2c46c44418a9a 0x364445384d30766 0x12ec30d884d0de6)) (q (w 0x13c41f0856d0762 0x7460e8833b0882 0x103446c8043114d 0xdec3fc88f107fa) (w 0x229c1fe88d91286 0x25040e886fd081a 0xbac58e861a8677 0x5e421a84330376)))) (q (q (q (w 0xcec42680a700b2 0x103446c88a706f6 0x1bf41e684bb07fa 0x20aa19dc94303a2) (w 0x10446a183650e42 0x1641b983fd11b2 0x78c30d43658976 0xd2c5a7839f075a)) (q (w 0x103c1b28dcd014e 0x1044252840d0976 0x282452241e387fa 0xed21b2c3c706f6) (w 0xd2c1388a3b0106 0x129c1cd804b0ace 0x6ec0e581d31056 0xf1c1b2886d086a))) (q (q (w 0x229c1bd81e3109a 0xff420684a511b2 0x16e41e684110976 0x1bf419d894303a2) (w 0xf1c50c41d183a2 0xf1c53c41e38c32 0x2acc20f812a84e3 0x5aa19dc04f0257)) (q (w 0x229c0a182110192 0xf341ed80530762 0x72c0f18271057e 0xc8419d884d078e) (w 0x9c2029c04f070e 0x4ce02783870266 0x21b4099812b1099 0x1fe447880f500a6)))))) (q (q (q (q (q (w 0x14e0e88945009e 0x14c095c4851615 0x1362029c1d1128a 0xe2c0c0844f0b1a) (w 0x78e0e88c7082d7 0xa620b5c3f702d5 0x12140f142998732 0xfe44ee87da83c7)) (q (w 0x186404d845307f6 0x1b0c0538dcd0dae 0x78c0e88945064a 0x1ce204dc05311b2) (w 0xad437584a70c7e 0x107219dc3cd07f6 0xcec37581cd0c7e 0xd963618325079a))) (q (q (w 0x114c0dd817d0b01 0x26c426861906ca 0x229c35d82991056 0xc940e8894502d6) (w 0x161c02988d903c6 0x1aec30c836508a6 0x7444a2816b114e 0x78c19282991056)) (q (w 0x26c426805311b2 0x14e0e889451616 0x26e0298c651181 0x18da0b5c38b0a49) (w 0xb7a0e8c4a3095e 0x27c15c81ab8356 0x129c34b41e3857e 0xc740f1845685bf)))) (q (q (q (w 0x113a1d9c86d0c2a 0x7b410084d9095a 0x18fc375894487f3 0x2504192868f04a2) (w 0x31f446c86c90c32 0x23044a186b50136 0xfee04d862500a6 0x18641ba837f0765)) (q (w 0x12121d9c9430136 0xf944a2809b0baa 0x14c46083fb079a 0xe5c522886c87f7) (w 0x26c30c81e31902 0xfec02988c1067a 0x251220ec3250766 0x1854436871915ea))) (q (q (w 0x26c30c80531182 0x10721d9c3b307f6 0x230464183b3079a 0x229c04d848500a6) (w 0xece02986b68137 0x9ca1fdc3d31985 0x10761c681070642 0xc220fc6c91b55)) (q (w 0xecc46c44418906 0xecc0b587108767 0x14e02988c10136 0x250402981e11115) (w 0x5c246823c8137 0x9ac2de867f1a7e 0x5ae313822505f6 0x113c22881ed0ac5))))) (q (q (q (q (w 0x17b40b5423d872e 0xece1df897882d7 0x12b42b1820108ad 0x36044a2444b880e) (w 0x7ec33c863f1b22 0x14c445862711b2 0x26c46089410bda 0xcd416b836a891b)) (q (w 0x11442c680ab0ac6 0x12341fb838b1af2 0x2ae04d88c100a6 0x1a8423a87450cb9) (w 0x138c26f84e7002e 0x19fc1358bab0b7a 0x17b4313816b010a 0xb5e1bf82fb044a))) (q (q (w 0x195c23a87970f85 0x16f427184df002e 0x19e41358ca10c42 0x17b4313816b0cfe) (w 0xdfc65882fb044a 0x14c44587f905ae 0xf0c0bc884c82d7 0x229c1bd83cd0866)) (q (w 0x10a0bcc6791776 0xbfc0bc404386f6 0x5e64a080531116 0x1bf422781b10ac5) (w 0x23644e083fd072e 0x14c445862702f2 0x229c0b5886d0bda 0x227c2b141799282)))) (q (q (q (w 0xb5e1cb844f08a2 0xe5c03f82dd1099 0x33aa16ec0531116 0x23640fd83db06f6) (w 0x21b40bc894505ba 0x230405588a702d6 0x222c4a086270136 0x42a04dc94300a6)) (q (w 0x722055c9430b4a 0x5ae1cd809b0656 0x1b1c23780f10a31 0x16dc36c823f0d46) (w 0x169435883c50c5e 0x5ac46c847b0bc2 0x2ac11c82b11056 0x21b4029888b0ff2))) (q (q (w 0x2ae4a188a71b3e 0x389a0b5c47901e9 0x3bc2768cdd0dce 0x5e623d85e10702) (w 0xfd44ed83bf1181 0xe5c19581791056 0x2ac4a2816b11b2 0x222c4538d9f10da)) (q (w 0x2ae4a1809b00a6 0x21320b5c55506d1 0xe2c0b586ed121e 0x2ac04d80531116) (w 0x360446c416b9286 0x5ae029888b02d6 0x5e64368b571055 0x7ee1ba838d071e))))))) (q (q (q (q (q (q (w 0xe9c0ce8281015d 0xb3c35586a30752 0xedc7138519011a 0x3941e684bf0b92) (w 0x1e2c1b7836b1182 0x1ac43fc8cff045a 0x251423d85e10b4a 0x42e116810a833b)) (q (w 0x14c44581fb0339 0x5ac4a1809b0cda 0x42c062419d8156 0x25140ce88d90806) (w 0x250c2d280ab02d6 0x42424c8d5a8157 0x14cc42641099852 0x396c36c886d0792))) (q (q (w 0x14c44586c30c5e 0x24ec04d8109128a 0x269c1d141098156 0x398c46c410b8a9a) (w 0x426029888b0212 0xe341c7817911b1 0x222c08483750716 0x199c209410980a6)) (q (w 0x1b642db86c708d2 0x25141e2862f0152 0x1fe4478811101ea 0x24ec029888b0b4a) (w 0x229c1bd80250156 0x5ae4a185e10212 0x5ac030c0611055 0x2342cc416b80a6)))) (q (q (q (w 0xee42a1852682f3 0x9422b834b036a 0x2f443683970656 0x236404d80ab1276) (w 0x67608488a702d6 0x67429781b50695 0x2f44368397004a 0x2ac49d8109114e)) (q (w 0x6760b588d90136 0x1b2402986d11115 0xe5c19583f51182 0x236405e886d033a) (w 0x24ec08488a702d6 0x462055c09b0156 0x244205ec8c1077e 0x13a405e40ab8156))) (q (q (w 0x2f604d80531116 0x222c05e82d51289 0xf1426a40bd80a6 0xc644c1808a8213) (w 0x175412988c1081e 0x21b41cd86d90d92 0x25141e2862f0212 0x14c445809b1b02)) (q (w 0x2ac4a180bd11b2 0x14c05e88d900c2 0x1861f085b880a7 0x22a04dc1f70115) (w 0x3ec06d8d9d020a 0x2f63068e4e8157 0x2514082c42d1539 0x2afa08cc94508d6))))) (q (q (q (q (w 0x11ac08c88e50e9e 0x11ac62c4119928a 0x24720cec5f302d7 0x19bc05741198232) (w 0x123c0d082cf142a 0x33fc2e48a750de2 0x169423583631576 0xba464041a188f6)) (q (w 0xc08288e483f7 0x1432082c119106e 0x18946ac411981a6 0x1e9408242398bda) (w 0xc4419b4105928a 0x16ac6cd82db0632 0xe0a129c10706b2 0x89c5c34281807e))) (q (q (w 0x9be137827a8563 0x16dc39484710d11 0x90460986d70d42 0xcfc118821685ab) (w 0x85e38d85a7043e 0xd7216dc0d71931 0x85411882890596 0x176c3448771042e)) (q (w 0x90416a862d093a 0x16740ac808a842b 0x3a41188716842f 0xa266578ed706ba) (w 0x175c2d0877f0925 0x36ea165c0ef01da 0x20f216ec391020e 0xfac37542ff8a16)))) (q (q (q (w 0x47c047863d19ee 0x210c0778197023a 0x15c418741978fa2 0x25c2bd431984d2) (w 0x1ad42aa8aa4812f 0x1a842e18c86866b 0xd6628886e2866f 0x155435383370a29)) (q (w 0xd661ac8360866f 0xd5635583550a2d 0xc3c1118b5b0e2d 0x2df42bd436384c6) (w 0x25c2be43698c86 0x207c1cb8816812f 0xc5c2b2436b936a 0x13746ef861c86df))) (q (q (w 0x2c2c2bd81670c06 0x15542be8ab31b4a 0x382430e41678d86 0x180c33284dd01de) (w 0x2c2c2be80970af6 0xfb41ed85550d6a 0x36521c1c33507d6 0xe0a1d3c5550d6a)) (q (w 0x1554710850f1c8e 0x36521c1c3a70d6a 0xfb42aa86b502ce 0x23c43fc833507d6) (w 0x121c2bd41678706 0x15540b3831514ee 0x13ac25b86d682cf 0x177427f87ab06d2)))))) (q (q (q (q (q (w 0x2f4c71085171b2a 0x1b0c2aa80970af6 0x59c1f583ed0d6a 0xc5619a8351069e) (w 0xcdc2e085c706b1 0xd541f583ed172e 0x12dc58543378aaa 0xcdc553836909d6)) (q (w 0x15ec2878e4702ce 0xfac04b85dd0f56 0x155435a83151c42 0x15546ca833507da) (w 0x116442041678d6a 0x14040788516862b 0x210405c883e81e3 0xcd41df883a866b))) (q (q (w 0xcd621182e91902 0x8be426822f1675 0x210219bc11101e9 0x8be088822f01ea) (w 0x20e40dd8ea10241 0xcec192823d08a6 0x1864312885505d2 0x282c42086c3107e)) (q (w 0xbe431e433b81de 0xfac5bf8efb069f 0x1ad454785c50666 0x3bc3e8884302ce) (w 0x20541c088830abe 0x328456a4333845e 0xd3c135435187d6 0xccc1a886610242)))) (q (q (q (w 0x3bc3e8884302ce 0xe04441855f0d86 0x2cca199c22f102a 0xc740648671032e) (w 0x3bc505883f153a 0x21521a7c841072e 0x4740cb81bb066a 0x344c42086c301de)) (q (w 0xe5c1a7883b13b6 0x1b0c6e781670d6a 0x220c2ad80031082 0x8bc40a8381109a) (w 0xc1128332832f 0x17d41178815109a 0x2c2a0cbc1971072 0xc0cb883b0676))) (q (q (w 0xe040b386b5109a 0x27720cbc22f102a 0x12ec207841103de 0x22a06dc0db197a) (w 0x9ea0f5c1fd03d6 0x3fc096822f8ac6 0x260a096c39514be 0xe5409684d10886)) (q (w 0x9ee174895e825b 0xcce1ca837104e5 0xe540a085830275 0x1344435413b8aca) (w 0xe54096813f0096 0x50619982470aca 0x50407f8127045d 0xccc123813b072a))))) (q (q (q (q (w 0x19b42bb40ff825a 0x1c1b78128825b 0x35843db400781fe 0x3d448e40ff872a) (w 0x3fc094c04b1ac6 0x3fe00388d30222 0x36a209dc4310e01 0x6ec0fe852b16ce)) (q (w 0xe5409e80dd026e 0x24746b180fb004a 0x1c469811101ea 0x234c088812901fe) (w 0xcdc4a740ff800e 0x3582094c00711b6 0x5066b1804b072a 0x14ac0fe422f8252))) (q (q (w 0x3ec09e80dd026e 0x358c02583950fa6 0x4ea094c22f0252 0x10341d783b1055e) (w 0x1bbc4f581608277 0x31c6d481af0a7a 0x395429481030156 0x943f480ab872a)) (q (w 0x32cc77e8e41048e 0x40c4e9800706a6 0x4a20b0c129072a 0x7f409f41af9abe) (w 0x9458a413f8096 0x41c09f808b036e 0xe542948a47048e 0x4fe0d781290206)))) (q (q (q (w 0x40c293810b0209 0x5860b08129086e 0x1f2425f80e11b39 0x1f6c255816108ee) (w 0x6dc09f839513a6 0x6bc09481030a4e 0x91c06e80aa827f 0x6bc1ca813f14fa)) (q (w 0x9414d40ab8252 0x2ae09481030156 0x38aa094c38f1ca5 0x14a472a413f8bea) (w 0x189c53a4161871e 0x388c1a541af9236 0x258a14dc395045f 0x1c471804f0282))) (q (q (w 0x16aa003c8770536 0xe4415541418722 0x94a14dc877000e 0x94e43b829b071a) (w 0x6e41a801b11c5 0x6bc4a1429b800e 0xcac4af831d112a 0x6be12988770536)) (q (w 0xa6c43b839104e6 0xba437a84548557 0x1c5d48a9c855f 0xa6c43b83911852) (w 0x21dc20183911a82 0x113203dc07b0536 0x91c614808b0352 0x100c0d783910556)))))))) (q (q (q (q (q (q (q (w 0x1ee03d829b10ee 0x6a61e08a2b1539 0x1c1fb854f01f1 0xaac12381af04a6) (w 0x3e643b829b0722 0xaac12181a91565 0x3e446588770536 0x36ca07cc07b12c6)) (q (w 0x2acc0d488cb07ee 0xa6c1c8800701f2 0x258c43b82ab0486 0x11fc332400780f6) (w 0x1b346178ae1012e 0xcc42ea407b8aa2 0x6a6261834a81f3 0x6be44584cd071e))) (q (q (w 0x91e1168b39020d 0x113a0f6c1ed0931 0x35c41a542538af2 0x6a60d4888a8537) (w 0xba422881ed089d 0x17fc1c48c0083db 0x6bc1c581a88557 0x6be651883a8353)) (q (w 0xcce0ff83990aad 0xf7219ac3410a59 0xcfc0dc433b9a26 0x21ec44087d9067a) (w 0xe6c5c141b98352 0xcee1ee833b099a 0x17542f58d0b0661 0xf341eb83d9046e)))) (q (q (q (w 0x85405a835f06c2 0x1b2401088930bfa 0x282455f86250972 0x1f6468886df0db6) (w 0x9042fa83dd1102 0x6a443d837f0d6a 0xc07a8897112a 0x36419f8712869f)) (q (w 0x16bc36a83350d5a 0x8521a8c5030042 0x141435384fd0e52 0xd3c1dd8ae915a2) (w 0x21fc44087d90bea 0xcec42d837f0d6a 0xd3e44a81a910f6 0x99a1a9c3411779))) (q (q (w 0x144a009c013003e 0x33b442d43559e0e 0xd521acc8950676 0x14141b4c6a709fa) (w 0x17d444087d906df 0x7c44a833b10b6 0x20621b8c3dd06b2 0x33606680cf035e)) (q (w 0x6be36286c70bb5 0x6bc35681b90db9 0xd2c1cc881901a6 0x16cc2da80cd0e36) (w 0x87c1b8850308e2 0x22043ec8359003e 0x216c1ee80c90d6a 0x22540d4887b0676))))) (q (q (q (q (w 0x195a066c34f0846 0x6a62db8c7f0b4a 0x90436b862d0bf9 0x11bc01d84908373) (w 0xd74240833f0e36 0xb3c327877f155a 0xfac2a886eb0bb6 0x17cc35a8167171e)) (q (w 0xb2432f403b8702 0x334445433b8cee 0x164c2ac81a4819b 0x369c77a41a581da) (w 0xd660ed8cd4869f 0xdc630283d906bd 0x25a411d83d71c05 0xe9e1eb8e788707))) (q (q (w 0x166a1d4c6090c0d 0x26434f43b78662 0x18942f68d068773 0xfae65a85d287bb) (w 0x87c1b0825f0595 0xa2438b8caf05a2 0x2e54556847d0f32 0xe0435a823718ba)) (q (w 0xfb40d242898bea 0x1c45841a5838a 0xc061808a1c87db 0x26a1dec74b0779) (w 0x13ec344409b83ce 0x179a209c50509fa 0xb520e3c1c703b6 0xb564b281db8162)))) (q (q (q (w 0x10b604b8ae11685 0x10c602b87350bf9 0x3320d4c1a90cf1 0x189455b4325864a) (w 0x1142fb8ba68887 0x11ac563836e88b3 0x25c2f3436f8bee 0x12ec380446f95c2)) (q (w 0x29dc01080d888eb 0x344433540d9932a 0xf1436f86310c46 0x344434686de88ef) (w 0x33ac17e83c50bd6 0x7fc148845485fb 0x1284255854488ab 0x9be137827288f3))) (q (q (w 0x24ea243c6bf1a61 0x1192246c82d0006 0x1592249c00f001a 0x12861cc844d03aa) (w 0x19da251caab1089 0x127a255c67f0592 0x55404544bf8792 0x2af46e744c382b6)) (q (w 0x1ad41a844cd88e2 0x32f420889dc86a3 0xcc41d186fe89a7 0x137656c80cc89ab) (w 0xf3c1bd83bb0219 0x1344227410d867a 0x8f6225823c89cf 0x8f2225c0f5103d)))))) (q (q (q (q (q (w 0xb1c2d0423d8522 0x4540898013179a 0xbbc00a8cbe8227 0x57e270815e89db) (w 0x1c5c2f580131719 0x323a009c7990f3a 0x1cb42eb44f180ee 0x11ee23d85ce89ff)) (q (w 0x332280c2e91911 0x7fc1cc81fb83f6 0x142e1cc827e8a07 0x2162288c3cf13e9) (w 0x177c28885159946 0xcf41bf8a45046e 0x170c356451987d2 0x236c2a684f919ca))) (q (q (w 0x18fc19884d50dfe 0x2fdc3a885fc8a4b 0x1694356452b89f6 0x23843208c5f0a56) (w 0x44411b83610a4a 0xf8c3648bff0a32 0x32441a68a45079a 0x1ad41bf8c5d067a)) (q (w 0x12640f088548a5b 0x142c22a83ff019a 0xa441cc8ca30dfe 0x18fc28c852d03fe) (w 0xdfc52283cd18ba 0x2f222ac3e9067a 0xefc2778b4b1a22 0x2054077884e817b)))) (q (q (q (w 0xffc26c870f0a17 0x146614886ff0746 0x1ad428c852511c1 0x7e428045258c7e) (w 0x1494288885912c2 0xf3419e80bd019a 0x44a05ec3e90d92 0x13ec5e086ad0b5a)) (q (w 0x1ad441b828118f2 0x190411b85e906fe 0x5dc1a5411398ba 0x14641cf84fb9082) (w 0x317c0f080cd0226 0x9741f48455017a 0x29446488c5d0c7e 0xf3411b83610bbe))) (q (q (w 0xcf41bf8a4507c6 0x1ad41a686c917fe 0x44e2ef8944817b 0x44c46c829100a5) (w 0xdfc11b8c91017a 0x44e00a82ca817b 0xd8a22ac6730af5 0x99c3bc84551202)) (q (w 0x45c03b85e704d2 0x8dc2f4837f03ae 0x15fc5e6445598ba 0x11842e64501807e) (w 0x11542be445d88ba 0x294464883150e0a 0xf8c1a68c5706c2 0x2ab41f4833d148a))))) (q (q (q (q (w 0x2f41bf86b5046e 0x11842a6870088c3 0x29141e68c5d0c7e 0x1152230c37f067a) (w 0x99c3bc83630cda 0x45c03b85e704d2 0x1bfc2a6857d03ae 0x317431f8aad08c2)) (q (w 0x315c1b08a511922 0x29141f183cd069a 0x117405e833d06fe 0x115635a85e9046e) (w 0x1994047809504d1 0x1bfc2a6857e811f 0xc1e18388330e0a 0xea405786730b01))) (q (q (w 0x191c3a6882b17ee 0x317431f8269060e 0x2f41e683610bbe 0xfa422a808f103e) (w 0xd3462b8a4507c6 0x324435a8a51067a 0xc1e1bf85e9046e 0x180c3378093015d)) (q (w 0x294436486d70b02 0xdfc1a68c570bbe 0x23c183833d0d6a 0x29446488c5d08aa) (w 0x29141f1834d18ae 0x8dc05e833d06fe 0xc1e1f486b50bd2 0x117433984e30225)))) (q (q (q (w 0x114a089c2370502 0x1de41758363025a 0x1dc2f3826904ce 0xdfc0dd81d7022e) (w 0x2f3203bc2370bd2 0x180c057803f0132 0x1dc2c081130dae 0x20dc2888aad0d92)) (q (w 0x29446488c5d060e 0xd3462b83610bbe 0xdfc52283e3079a 0x8dc22e80bd067a) (w 0x145201fc6b50bd2 0xfc11b85df07d2 0xcf41bf8a450a22 0x2be1cc8b8280ef))) (q (q (w 0xfa41bf8c910629 0x3340f488548227 0x1b5c1df85810cde 0x44c65186c90db6) (w 0x44403b83e9011e 0x315c1f180bd007e 0xd346488a51148a 0x8dc2f4837f0d6a)) (q (w 0x218203bc33d18ba 0x332047c89b0156 0x12b42b44113856e 0x2a7208bc7010df2) (w 0xa3c066412d81ba 0xa3e00189408503 0xbae6a182b79066 0x12b4229430791c2))))))) (q (q (q (q (q (q (w 0xc1e1cb830686c7 0x186415cc2b90199 0x1b244eb86d7077e 0x5bc08b88c905c2) (w 0x7d418b857d0a9a 0xbac470852103f2 0xff42c541178376 0x11346f089ba82df)) (q (w 0xc470816f1192 0x45c6a188331282 0x1b4c06642e1860e 0x1b5c30c862f05d7) (w 0x232436482e1095a 0x238408b830702de 0x350c41989410006 0x45c5888960822f))) (q (q (w 0xe0419e826e82df 0x3a7406f8295115e 0x5bc06689bb153a 0xc1c6a188331192) (w 0x45c21189610d5e 0x29c74e426f92be 0x37bc48c4295953a 0x18bc4af89410192)) (q (w 0x7e41378295019a 0x1b5a14ac3070696 0x6ac0b780cd1662 0x334c464826f098a) (w 0xa542bb807f0a96 0x45c4b083070d86 0x45e14788e080ff 0x1fe6a1883300fe)))) (q (q (q (w 0x232403f83e910a9 0x6ae239868882df 0x5e61e681790569 0x38a137c9e50199) (w 0xa3e1fb834b0536 0xe1c1c088e1115e 0x4440b7807f06ea 0xa9c071429592be)) (q (w 0x1434355847302f2 0x32445789410a0e 0x24041cb834b051e 0x5bc14a811100fe) (w 0x27940084117822e 0x18bc06689bb025a 0x5e60b786190846 0x27941da831f0985))) (q (q (w 0x37400882930ada 0xa3e0b7839b0696 0x1864147862f0199 0xf2436f81171066) (w 0x4214ac07f10aa 0xd2c0e880dd0ada 0xe6c14a80cd051e 0x45e08b883302de)) (q (w 0x57414782750199 0x108c1d0807f10aa 0xad20aec16f02f2 0xe6c1fa82d70652) (w 0xa3c0ae8576851f 0x8f46fc415d82de 0x5761cd817902ba 0x21540ae8ea911c1))))) (q (q (q (q (w 0x57648c894100fe 0xc6a0bcc37b08ed 0xe04749428f881a 0x34c47082dd115e) (w 0x5bc12e89410006 0x57441981cd022e 0xa5603f885512be 0x2aa2153c15d056d)) (q (w 0x2a6411e89610482 0x15d44ca87671782 0x25040698d5d072e 0xb7445786b50702) (w 0x20cc14a82a711c2 0x21540b7811702ba 0x1fe480895f00fe 0x2464480880906dd))) (q (q (w 0x45e03f88751282 0x12520aec46b0a25 0x2fc2eb416f8c5e 0x380417c82ed0e36) (w 0x1c541778b5b0446 0x2fe11b80450322 0x220c37381a307e1 0x1aa419e85cd08fa)) (q (w 0xb443c487990006 0x168417c85d88323 0xb440c8836101da 0x8dc55682230e2e) (w 0x3bc23e40ed843a 0x3b4701835b0b9a 0x88c10e87170f32 0x642076c237155a)))) (q (q (q (w 0xb2c7008361195e 0x99c12f8ca10072 0x2ab462e80bf01da 0xe2435a82370bd2) (w 0x34746118716817f 0x2ab41b0833f0322 0xda428440ed846e 0x87623589188323)) (q (w 0x3240708a991541 0x11c178826a8447 0x18343968581038e 0x14434f85b508e6) (w 0x1b7c55f8d0b1a22 0x14612084cd1aaa 0x4605380db0021 0xf1c1dd88551192))) (q (q (w 0x312408480cd00a2 0x20242c4838512c2 0x20cc03f88751202 0xa5657d850c84d7) (w 0x20cc1cc821d1d09 0x642135c26b11c2 0x21d448088091706 0x89c57d419180fe)) (q (w 0xe6410e81911932 0x20cc03f88750bea 0xa9e3178b348323 0x5844a5821d14ed) (w 0x344410a421d8446 0xf1c16d8b37019e 0x88c00888548447 0x22bc35a8c7d1192)))))) (q (q (q (q (q (w 0x17d408480cd043a 0x21d41c289011012 0x23842c4896100fe 0x4613588330322) (w 0x38040728b7906ad 0x45c00840e5948a 0x45e4af80119282 0x3320c8c3230199)) (q (w 0xc7c066421d8642 0xb7631a80cc856f 0x332170c6330199 0xafc06642ed92e6) (w 0x17602e80cc857f 0x33202fc05f0199 0xc7406642bd857a 0xa4e14980cc85f3))) (q (q (w 0x332183c2a50c75 0xc4c0664297852e 0xc5e19380cc8627 0x332159c2b30199) (w 0x164066428d851a 0xc6e4de80cc80b3 0x33218ec9e10199 0x1294066431f93aa)) (q (w 0xc8e58c80cc8643 0x332193cb410199 0x2d1c066435789b2 0xf8e49a80cc8743) (w 0x3321f8c8ed0199 0x3204066445591f6 0x9fe13f80cc88c3 0x33220dc41b0199)))) (q (q (q (w 0x2bf406644779b86 0x29e05380cc894b 0x62a261cdbd0199 0x754066418b854a) (w 0x1a603480cc83ab 0x83a258c4b10199 0x604066420f854a 0x96e12d80cc8303)) (q (w 0x3320bac1750199 0x2c3c066425984b2 0x144630a80cc89b3 0x3320f4c1e90199) (w 0xc4406645158ade 0x14662b680cc8623 0x3321b2c3650199 0xa9427441e383c6))) (q (q (w 0x118e23180cc854b 0x33220ec41d0199 0x102406642998532 0xe961d280cc8813) (w 0x332274c7030199 0x36c06645259b9a 0x49609280cc81b7 0x332296c7390199)) (q (w 0xfe4066437386e6 0x128625080cc87f3 0x332251c4a30199 0x134c06645339912) (w 0x134e1dd8d8a819b 0xaf20bbc1771081 0x119a29ec26f0142 0x1864609400d801a))))) (q (q (q (q (w 0x229c001881a8a87 0x33c283454b9136 0x17d40ae40cf89fa 0x53c19082ec82bb) (w 0x5ee26184d902f6 0x17842f6841d0021 0x36007800c8643 0xafa26cc07f10e9)) (q (w 0x1641b1454f8c32 0xc48843638a42 0x16ec1fa4521904a 0xb745e4455988a2) (w 0xfd419782b48ab7 0x80405c43f58ab2 0x10433a40b9856a 0xb1c2cf81230916))) (q (q (w 0xa2411b82b08083 0x2472144c5f50712 0x2424408894506de 0x1dda158c10510f2) (w 0xe418782cb1a36 0x99c12f8265004e 0x1ad422e837d1942 0xb0a01cc5e9046e)) (q (w 0x3bc28b8e010346 0x2ab422e826309da 0x173419f86ab06fa 0x37aa131c2370d52) (w 0x4c278847d01de 0x98c63682690592 0x1174354833f0b9a 0x4e1be8237155a)))) (q (q (q (w 0x194c0dd854d0a01 0x67c16884530dfe 0x4c5228361079a 0x18fc11b842306fa) (w 0xb60168b948027 0xac4382866d0025 0x1dc2f48c5d064a 0x13da009c6b5005a)) (q (w 0x13c434a84bd011a 0x1141778c6d0592 0x18fc11b837d0cda 0x1140098038808b) (w 0x108c3368c5d005a 0x4e19282b10e0a 0xb638283cd0ba9 0x16e201cc7050ba9))) (q (q (w 0xb8400780eb0a72 0x240fa82eb0962 0x3e017870509ba 0x20fc421833d0c51) (w 0x33cc2a685b8808b 0x1dc113804480ef 0x12b4202808d001e 0x4440168039080e)) (q (w 0xbc38280090d6a 0x30c452884f0805b 0x211c41f87d116fe 0x1ad4336808d00ee) (w 0x15fc278404586fa 0x1f445bf8c3114a2 0x15346798847107e 0x19b402284ad0dfe))))))))) (q (q (q (q (q (q (q (q (w 0x24211837d0d6a 0x3a022c02f0e0a 0xe420384ad080a 0x444009802d008a) (w 0x1ec344400f8562 0x2dfc16284f08027 0x127a016c4e50556 0xb9c0f54039878a)) (q (w 0x266414086f4808b 0x2fc41f83250546 0x20e441e8815007e 0x1f441cb838b0732) (w 0x1de14888571086 0x1b440fd419f83da 0x12b441f82010d92 0x1de03b819f07fa))) (q (q (w 0xecc41f83fd08a1 0xa440ff827f0c56 0x60203bc07710aa 0x2f405f883f07f2) (w 0x205414888430fa2 0x20e203bc85700ee 0x30a203bc077047a 0x20f42018c2b04a6)) (q (w 0x380203bc29100ee 0x18fc00440ed81da 0x20f405e8c5d107e 0x1dc1cb838b1072) (w 0x3b203bc8570522 0x210c3e884250a16 0x31742f488150d62 0x187205ec857107a)))) (q (q (q (w 0x12cc2be806d038a 0x38143808b690a9a 0x2ee43208649017a 0xa8c42a8143052e) (w 0x18fc00783fd1382 0xfc62e80bf107e 0xe6441c883d102a 0x1f441ba83970716)) (q (w 0x215c42c80771086 0x2f631282d4807f 0x2fc00780ed90aa 0x1dc42187d10bd2) (w 0x9ca05fc85710b2 0x357430c82b90106 0xfc17c8a9d0192 0xa9c05f8839069a))) (q (q (w 0x1c1407640bf807e 0x30a441c85e904a6 0x20f403a84031856 0x216442187d1017e) (w 0x9aa03ac03f10ae 0x216403b81e90996 0x1d440a803f10ae 0x2fe01f8b3480ef)) (q (w 0x21542ab85bb0391 0x205403b80bf0c56 0xfe42c803f00ea 0x3a141a284730025) (w 0x20fc146856503f6 0x1f24104826f0572 0x18b4192834b01ba 0x4442d2862f0c3e))))) (q (q (q (q (w 0x108c35888430fa2 0x186401f86c310ae 0x51c35583aa8027 0x11fc28383cd0796) (w 0x108c0fd844d166e 0x1d65e083250d86 0x20fc19e81471915 0x7b41d8883d08fe)) (q (w 0x1d40f1809f0fee 0x38c05980c10186 0x1b0c15c82bf04fa 0x1d540648bc1064a) (w 0x2f0424e860f0f0a 0x1ac401f88430192 0x187c316834b10ae 0x4e00986190c5e))) (q (q (w 0x38bc009862510a9 0xf2c3c385fc8027 0x65c1b7828880eb 0xe6441c883d102a) (w 0xfc00983970716 0x4e42b88430fa2 0x21543e4821d04dd 0xe6c1a5862501ba)) (q (w 0x106c707815e807f 0x10341c783b11522 0xfa05fc83d00ef 0xd445e0403f8c32) (w 0x1ca419a821506aa 0x17a436a86b10b4a 0x3b405f885881db 0x215c42187d1086e)))) (q (q (q (w 0x18c01f883909a6 0xc40a87fd078a 0x20e41c280131082 0x1ff41e28063007e) (w 0x2104001881510ae 0x1c0442c40138026 0x216201fc3cd07b6 0x2fe2a683a31936)) (q (w 0x2162009c0131c5d 0x3da076c33700ee 0x64c0ef8047007a 0x38040018439142e) (w 0x1d6c3a5872b0682 0x9a41c28a45195e 0x8dc1c285e9002a 0x97c2688552802b))) (q (q (w 0xc028403d811a 0x28a42ae40478bea 0x135429483a3079a 0x2c1c5b440518662) (w 0x213c6dc83b700a2 0xc0c33e81ad1836 0x3e41e6843305e2 0x1f44023833108c6)) (q (w 0xbc00188151086 0xe4009843710b2 0x14642b88550bea 0xb641f084dd16d1) (w 0x96c01783310b72 0x187411a835281ef 0xc079899501b2 0x3662ed87470d6a)))))) (q (q (q (q (q (w 0xb4c132820d0515 0x2dea079c2f1046a 0x181434f835b04c2 0x71c5ba84390b02) (w 0x194406c848101e6 0x1dfc3b887c31b42 0x176c24e860d079a 0x210c3e885311436)) (q (w 0x3b441e84d3005e 0x9042668003102a 0xe4028806301ee 0x4c21b88590bea) (w 0x36642a884110ae 0xb7418b84f30d21 0x6c4140808a81db 0x12ec23a83b1075e))) (q (q (w 0x96c06c8b6901da 0xbc01c805100c6 0x210421b85f510b2 0x14642b88550026) (w 0xdbc74283991029 0x211c42187d108d6 0x33c2028c05100c7 0x210206ccc770c5e)) (q (w 0x215c028838500c6 0xcac009814080a3 0x18e028883910aa 0xe0400986c30385) (w 0xad40f640ed90ae 0x3ce1748695094e 0x46c37583cd055d 0x3de35786c30c7e)))) (q (q (q (w 0x3dc07980ed107d 0x14441c832b0026 0x2154031883d10ae 0x3b60288839072e) (w 0x92415f809d034d 0xcac009862f063a 0x20e41cb861910aa 0x180c03940f380a2)) (q (w 0x177c1b3807d059e 0x3b436b80f3107e 0x4c42187d10702 0x18c41e88570d86) (w 0x205409687c880c7 0x14441c821300c6 0x20fa031c8550026 0x944004861918ca))) (q (q (w 0x18c42c802f0e0a 0x215402888390656 0x8cc3e440098026 0xe6c00988550052) (w 0x244208003102a 0x10dc42c80511072 0x2cd2004c0091082 0x21041cc80090c56)) (q (w 0x146004881514de 0x1a22031c5ed1491 0xbec0438c4509be 0xe2c41c883d0bf6) (w 0x32406a834b072e 0x2c46ae89650d8a 0x18ac42187d10dae 0x2402880031082))))) (q (q (q (q (w 0xa44107407390ae 0x2c2c42c408787fa 0x210441f862b010e 0x240f080510006) (w 0x289442b405180e6 0x1f4405e40738012 0x20e440a80091086 0x132c03983970732)) (q (w 0x318c00440738012 0x210c3e881da810f 0x2442b85fb0c4a 0xd7c0c985ea817b) (w 0x11d401f808d0872 0xfe42b86b50fa2 0x153405f80f1109d 0xea432b87c5007e))) (q (q (w 0x2f41a084fd074e 0x4c31286790c7e 0x20fc03b883d0d6a 0x215c2fd8051010e) (w 0xf7c1cd8839060a 0x21040048003102a 0x19e201fc85900e6 0x20e414f85eb074e)) (q (w 0x1a941cd85fd06e2 0x1b5c0738b35099a 0x17b401f80b1143e 0x1dc41e86b50c4a) (w 0xc40a8087107e 0x1f4442c80731082 0x14442b80091086 0x113201fc0091ae6)))) (q (q (q (w 0xa3c41e40518322 0xe141bd88591072 0x20fc03988411b92 0x2401f8375010e) (w 0x1872004c8570026 0x7b2009cd111a16 0x86a01fc2e90172 0x2442640738526)) (q (w 0x1de21189b48013 0x22043c62503b5 0x7e400440b99946 0x21e0678086817b) (w 0xa54282822706d1 0x2474073c46b017f 0x41443c89630bea 0x3b64a288111212))) (q (q (w 0x22078c595023d 0x18407640f383e6 0x10d40df82fc81ef 0x1f0207cc3c70152) (w 0x41606e8127059a 0x3ec241829d0f81 0xdd408281291caa 0x3ee7558423021e)) (q (w 0x40c10184830065 0x3ec09e87c1059a 0x3aac211810f06ea 0x1f540d0886c8067) (w 0x1ac41c380f510ce 0x3aac1ba8a4710de 0xcc2f08423021e 0x219c1168cfe81f7))))))) (q (q (q (q (q (q (w 0x3ee437803301f6 0x1614004810b01d9 0x395458a886d01c2 0x43c1ba80fb004a) (w 0xce0198eab0846 0x19a407dc3e910bd 0x942c2824501da 0xdd4523851d10da)) (q (w 0xcc7558423021e 0x331c43340338906 0x149a082c86d10de 0x161407681030216) (w 0x43c019810510da 0x219a019ceab0846 0x38464641059cfe 0x43c019810b8012))) (q (q (w 0x13bc33d40338846 0x3e41ec843b1a22 0x46e001886c81f3 0xa9442f411f902e) (w 0x49e13b83e909b2 0xa1c110806309b1 0x133442f80d50d12 0x2c46ae89650482)) (q (w 0x21b43178de10dae 0x1f5443181270012 0xff476e406390ee 0x7206ac2a30526) (w 0x34c0b6850d0336 0x2400ec86d039a 0x205c4e0814301aa 0x12b423b83a481ab)))) (q (q (q (w 0x242c0348325079a 0x1292093c6c90c32 0x1864093890b064a 0x2419e86c90dae) (w 0xdd406a885f07d2 0x47c430838b10ba 0x259412081aa824f 0x373c5e0850d0412)) (q (w 0x32406f886d0f82 0x2436487d510c6 0xd8c0c2412987d2 0x1c14192843f080a) (w 0x1b5c30c890b00d2 0xfa400486c90252 0x49c40b811f10c2 0xdd403180d510be))) (q (q (w 0x18e40b811f10c2 0x344049803b0091 0x1f54431811d0242 0x139401d4069839a) (w 0x34608d88608077 0x1d5c0dc40d58716 0xf946458e49028e 0x217a08dc6c3067a)) (q (w 0xae413e811b02ea 0x18bc48582eb064a 0x21b436b89650c32 0x1b0c35788630012) (w 0x7208dc877034a 0x1d5c03480e90296 0x9040dc862d0e5e 0x36241f48c2f1616))))) (q (q (q (q (w 0x218c08d81cd19e6 0xe7c43b81a50d86 0x18c07680d510ba 0x322a00ec81706ea) (w 0x1d4c30681470c16 0x18e19e85610f66 0x2182034c04f11c5 0x111c43340d5862a)) (q (w 0x238a08dc4d910da 0x17d457840d581aa 0x48620a88d2823f 0x2a6a02ac3e500a9) (w 0x49e33682e900d2 0x165a094c39908a1 0x293c089413d87ca 0x246a0a0c31b05f2))) (q (q (w 0x2f0c10a41478bea 0xd945e085330376 0xe6441280d312ca 0x1b5c01f83c90c32) (w 0x1b0c1f488bb0db6 0x246c35a88e70fde 0xfe48c814705d2 0x244c21583331049)) (q (w 0x51e17483fd0dca 0x3b40a383e91175 0x7b201fc919007e 0xe2c174851b0b1e) (w 0x27604e8136828f 0x2209bc39907e9 0x1a4076414b831a 0x57e76c840d07ee)))) (q (q (q (w 0x37fc07083e90011 0x232a0afc15f1196 0x13745b14175883e 0xbc09382d900c2) (w 0x3844004406184b6 0x63606d80088303 0x86c0408e3d00c1 0xa4c1d783cd1ace)) (q (w 0x57c12e8b2902ea 0x8bc70880090846 0x29d2030c04f01da 0x246c0ba826f0c32) (w 0x18443b821d0052 0x244a1804f01da 0x86a014c22f1c22 0x18614981d50102))) (q (q (w 0x9ba040c6c30505 0x1b0c04088cb15ca 0x238c0f4832501da 0x8bc70880090052) (w 0x74429e808a8053 0x93428c83b502b6 0x2e00582930946 0xf043648dfb0db9)) (q (w 0x24014800b1196 0x331c48d400b9c22 0x2c1174081929a 0x3b41e3818c8017) (w 0x9ba0adc06911c6 0x18428c82f903a2 0xf1c1e088e31196 0x38440048dfb0dbe)))))) (q (q (q (q (q (w 0x57c0058029108a 0x9e4471400b8466 0x12ea014c00b0732 0x9bc15e80618142) (w 0xae2050c2930836 0x1861d782bd00c2 0xddc54d83e10001 0x56c09780ed1c7a)) (q (w 0x21140048b63018e 0xeb402c80a300ba 0xdd41e684bb03c6 0x184159829711c6) (w 0xf8a097c06901da 0x17602e884509c2 0x17404581591089 0x26cc458812f0762))) (q (q (w 0x18414080a11c46 0x2c1cc806901da 0x1a1c380405d82be 0xce404582d90362) (w 0x1b7c0ad8844825f 0xec20acc00b0732 0x562097c4bb025e 0xafc09783171bf6)) (q (w 0x284030828100ba 0x1a4076839b0052 0xb7a014c00b0732 0x238a02ec95f1536) (w 0x186005839918fa 0x22050c6190dbd 0x2840ad83c71c6e 0x184465802911c6)))) (q (q (q (w 0x246a005c00b0732 0x2d5c4714029888e 0x28617c811280c3 0x2302089c3a301d9) (w 0xcc4076412f89d2 0xd1c0bd800c82b3 0x21b20adc3730a82 0x10406482110266)) (q (w 0x10ec1ed88a71222 0x3b447887f904e2 0xf1c1c380530662 0x4440ad80090396) (w 0xcc407680f50022 0x1b0c572801100a6 0x44029833101da 0x10473388c08083))) (q (q (w 0x14c386866d0ad6 0x3604211804f0dc2 0x48c06482108083 0x187463a809110da) (w 0x305c11f8d111ba2 0xf4c1e783d1114e 0xcc40ec88f10ff2 0xe1c029804101da)) (q (w 0xcc41dd87230776 0x13e029804101da 0xbb2048c0a70e49 0x164204853b024a) (w 0xf3425d8723062e 0x13c46083730122 0x3b419881490012 0x13e02983870082))))) (q (q (q (q (w 0x29c0fb80cd0fb5 0x229c02180090a4a 0x1fe425d840d081e 0x24602080ed11e2) (w 0x4ea053c34706e5 0xec4108832d0186 0x33461c886c819b 0x241e38043114e)) (q (w 0x10407688f10ff2 0x29c22a40cd8022 0x2441d780cd1bb6 0x14c21185690022) (w 0x24462888c08123 0x13e4a1804f0022 0x2463ed82590d6d 0x1fe46a180430011))) (q (q (w 0x8cc04840a791e2 0x246027882b0736 0xc42066c39b0465 0xe5412184cf1b36) (w 0x29c45380f58fb6 0x250c066804101da 0x11d2053c04f1056 0xcc2091c08b0ae6)) (q (w 0x3b446080531c2a 0x12c09141258082 0x12e02080ed063a 0x12c31f8d150b95) (w 0x27e467f404b843a 0x24ec0aa804a8247 0x2409282930246 0x1ac43ed89111a86)))) (q (q (q (w 0x3d4453837b0b4a 0x178402080ed019a 0x244053839b0022 0x12e4a1804f1056) (w 0x4a048c0db0815 0x18b430f8be507f6 0x2444608a950776 0x23c43fc80530662)) (q (w 0x13c415804101da 0x250c025886d070a 0x8fc6e884308027 0x2d4c0b880191a22) (w 0x38f41e683b10286 0x74c1c288f118f6 0xcc41e38089078e 0x3b4009800900a6))) (q (q (w 0x250c025886d0082 0x17e420d87da8027 0xe3c54a88c1081a 0x1fe42428043114e) (w 0x20ac02080ed11e2 0x250c0098011009e 0x95c54a812e8033 0x14c070856903e6)) (q (w 0x4c00c8009090a 0x13c415804b10da 0x11a009ce630846 0x21da00ccc5b060a) (w 0x94c1b64041953a 0x1baa025c38b018a 0x1b3c3578ca107ce 0x2261f080ec809f)))))))) (q (q (q (q (q (q (w 0x217a048c09b0011 0xe04471409b98fa 0x4c46c40a79136 0x4e21b8012819b) (w 0x29a019c3850065 0xcc77b40a786f2 0x3d626281e281b7 0xa6a00bc0170d81)) (q (w 0x117c29541238716 0x4be2f78442824b 0x3b5a099c45b0d95 0x1af40d0413b9ce2) (w 0x52662d84128287 0x3920aac5fb069d 0x11fc23740e58d7e 0x57e38280ec82b7))) (q (q (w 0x3b20b8c40d01d9 0xbc07641758dee 0x5ee32d80ec805f 0x3b20c6c66301d9) (w 0xff407641938806 0x67e2b980ec832f 0x3b20d0c40501d9 0x104407641a7880e)) (q (w 0x6b620780ec8357 0x3b20d8c29101d9 0x1bfc07641c387fe 0x72e37d80ec8393) (w 0x3b20ecc6fd01d9 0x1b8421040ed8df2 0x77e370857683b7 0x220a9c1530011)))) (q (q (q (w 0x55c004414f829e 0x17e02f800882af 0x22070c0e10011 0x7c400440df81be) (w 0x7a60f7800883c7 0x220f7c1f50011 0x60c004417382e6 0x16602c80088307)) (q (w 0x220f2c1e50011 0xd1c00441f18a82 0x7d60fb800883e7 0x220f3c1e70011) (w 0x6240044187830e 0x260c280088313 0x38a0c2c1650a8d 0x59410240e382ca))) (q (q (w 0x7de0c681ca82cb 0x12420fcc2e10a59 0x37c3f44115822a 0x8260a984c2840b) (w 0xed2106c1530fd1 0x83e149851902ae 0x52a10ac1710395 0x1640c4421b80b2)) (q (w 0x8be01780788313 0x17cc2db86a712d9 0x8ce23588e30c4a 0x1e8211ac4690c39) (w 0x120a11ec2cf142a 0x69c0e48031033e 0x67e017815f0932 0x14e4121c545084d))))) (q (q (q (q (w 0x67c583869501da 0x20d20cfc15f005e 0x91648d887708b2 0x22c22981b30a45) (w 0x135c25384a90906 0x93401882430a8a 0x135c22942438d2a 0x90c12a82e30a8a)) (q (w 0xd2422b42438d2a 0x13dc05180ad0012 0x90c29d8695030a 0x6cc29184408147) (w 0x114c15a82e303b6 0x28c26b84a70952 0x1a540cf82430a72 0x2b62fa80d88147))) (q (q (w 0x23a206cc18b0a91 0x5640764185801a 0x109c0db87068317 0x207a0cfc0ed0396) (w 0x22a053c0a71d76 0x115a0d9c1a70342 0x2c2c01741b7817a 0x21bc0a1886683b7)) (q (w 0x317453a88a08487 0xbc1278e350486 0x14a40298adf1616 0xc47142438c7e) (w 0x35542904249906a 0x186459a8052849b 0x15240db424f8d02 0x18641e386de84a3)))) (q (q (q (w 0x94c498881e84a7 0x18640c281f100a6 0x61630886810982 0x90c1d880450001) (w 0x18641e083c7116a 0x76a022c6830d02 0x11436f41db8c32 0x18642a485390a76)) (q (w 0x93c1cd838f0982 0x31745e44045830a 0x76c02281f11746 0xe3c308863f0982) (w 0x11612781850736 0xbcc294847b1299 0x7ac11b80011236 0x14e40c6802f0d7e))) (q (q (w 0x26cc5b180691162 0x1a0431f84c1008a 0x6141c786830c22 0x317440d4045849e) (w 0xf04224406986d6 0x3174229819710be 0x14320c2cb0b01a6 0x63437a818518d6)) (q (w 0x76c03480d31616 0x1a14340863f0c32 0xe641cb838b0846 0x14c0f8824f008a) (w 0x31740ed41858d02 0x13040c28ba31792 0xe5c1c586110c7e 0x1182022c24f008a)))))) (q (q (q (q (q (w 0x152426b84af060e 0xe5c19581b70d2a 0x61617480450982 0x135c0db80d908c1) (w 0x36617484c10d16 0xcbc0f68b0b0365 0x11430c80d90d2a 0xf540e540d985d2)) (q (w 0x3641748045087a 0x1304051803483b7 0x76c06c838b030a 0x1e2051c04505d2) (w 0x11407640d98926 0x6161ea8539024e 0x21dc1cb832b04a1 0x5440c281270982))) (q (q (w 0x3764051891b0b4a 0x11ac69a4151830a 0x246c47183c51286 0x18640c28dd902a2) (w 0x61608980ec82a3 0x76e30c8c5900a5 0x5640ed846b00a5 0x2b2429c80ec83b7)) (q (w 0x76c0ac84c1008a 0x6641df814483d7 0x1b1c03687550dba 0x145c05a86890e3e) (w 0x239c110818b0a9a 0x61448984f90fde 0x86238802102b2 0x288452080a3132d)))) (q (q (q (w 0x29dc4ca86190042 0x61448986b31222 0x5440ed8159008a 0x12bc2a482e10c02) (w 0x219a010c4c103d6 0x17cc2fa802f033e 0x5640a880210bc2 0x7240e184988043)) (q (w 0x861ea8020808b 0x8434784f50d21 0x28e010869680db 0xeba0a2c4b50265) (w 0x57c0e541518502 0xbc0e5418b805e 0x67e00180cc8333 0x40629481c30201))) (q (q (w 0x10b20c5c1b30315 0x53c1d841db88fe 0x5460d6815083d7 0x19620d6c1ab03d5) (w 0x2afc36284b90032 0x34441bd86db0dbe 0x7ae0b8832c8033 0x73c0df84ef0c39)) (q (w 0x3e405486c70d8a 0x2a61bd83c30db6 0x1bd207cc20119a1 0x73e22784510626) (w 0x7940f7835709cd 0x64c02542438a2a 0x1a54253818a8097 0x3bc1b0424f805e))))) (q (q (w 0x22a128c3810d6a 0x1132129c59d029e 0x153c585425783de 0x8c6118868884b3) (w 0xd5c04581ef08a5 0xba12fc151035a 0x1a4a130c63f18ba 0x76a131c4530936)) (q (w 0x1a4a132c6c30aa2 0x129c134c5670042 0x69c24c426b84c2 0xe640f1845108ae) (w 0x27182be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9445732883617782431840),(1,5704785945),(2,163421384845592134983488684036),(3,12281905192),(4,720660612707876892),(5,10268639276),(6,1053962173263577153),(7,4888538597420844595763458714443801),(8,16107118704),(9,1040449),(10,164713781124348191151046815471914577002502),(11,25390246441303525526994953),(12,2454411748101582414866512278265862),(13,12886147192),(14,833258300241616936),(16,132507057758304),(18,1630311),(20,8053989461),(22,11053855106089089313367112962828099748412992462854),(23,132507191197798),(24,15973531750),(25,92367097438265),(26,15973269606),(28,57178967089193),(29,11602029756485432109560713135317747928714579222534),(30,58337422773141985699332113),(31,3914782381090928258536990906327069),(32,106112805175336),(33,36574175304776504119107590),(34,633898146676265960435440664672),(35,20106845306308521295051132773824012294),(36,9740205152083120300036),(37,140750441865342),(38,6789194545579406065808),(39,314473343821718442855994040356),(40,7121298997546895679532),(41,2097236),(42,4686017978109853622297),(44,79724055724060),(45,3006729),(46,71333117264268290325086304),(47,112709404557340),(48,58032866888873452822143001),(49,95043827653611322221783010143458772674279773407772690),(51,3959791645),(52,55919534456627053019529240),(53,102262635331644),(54,1085498366912495712),(57,102815478603820),(58,2150158270166174264547489607942172),(59,106115288473640),(60,130855172620390),(61,314472436869243434437026447366),(62,69825297080375),(63,16107511920),(64,14362280021),(65,100067035111527),(66,4685981932270135926825),(67,34155991709722860734095366),(68,122610244370528),(69,11678236816),(71,7084238822330750910504),(72,95668316930076),(75,6510329873),(77,102265856204840),(78,55616491349509745386070157),(80,869288197913411628),(81,9445818454759481671776),(83,105565331324985),(84,36572441306324477564657670),(85,100616656592982),(86,8120541225),(87,12953264149),(88,884827),(91,4501537032622733172755),(92,12953264156),(94,106113677393948),(95,3837305610687738093574),(98,106115624263846),(102,1572948),(103,5704491027),(104,105564390883353),(106,105564391079964),(108,8781704141259010261094),(109,756671265435557895),(111,10000424988),(112,10268876828),(113,83572884127773),(114,4503229787091242309353546172522537),(115,3837305613436517163014),(117,8117405149934025383977),(118,140753462083710),(120,11964187890904621329046382680289181700),(121,88520954478620),(122,129755191189548),(123,9445818453654466510944),(124,9445602261633785274464),(125,102265856000029),(127,824251650809847880),(128,7932991751842769649760),(130,101166344740904),(131,100616656707686),(132,66524815925289),(133,10268123164),(134,36574138406781458537840646),(135,864783497633407033),(137,122609975935072),(138,31434764849904479126085653),(139,1966192),(140,46733807820825),(141,16107503656),(143,11275280489),(144,12885762112),(145,106115624263827),(146,32039670540120756280557591),(147,141303418388576),(148,1153027620230922393),(149,16107167828),(150,106114214731923),(151,62128917127216),(152,10805747849),(153,32039855012065095822385156),(154,6715348961458999623708),(155,1153054008711536793),(156,4464548945240216772628),(157,973056536625236999327940001796),(158,7969961783585359200311),(159,544982289055293476),(160,70729281728430707427049516),(161,38085000704546746669801478),(162,32039855012067844601454596),(163,132504104656992),(164,32039670508591161110740996),(165,990879888884989980),(166,257518731806511790106379075588),(167,102815008776220),(168,102816082280492),(169,102814740275228),(170,43866978312260477267447467639126032400),(171,120409073868828),(172,141303418437728),(173,118479416344732413582884870),(174,2454382034820814730517182773510148),(175,141303418986622),(176,968374535467466848),(178,7084274890715557535773),(179,572023679639806007),(180,436900844995321877),(181,59380607918153),(183,544982289055326249),(184,105015911309438),(185,88521089130524),(186,131406606360702),(187,7084220807382485532700),(188,36573585008966145413586950),(189,132507192090750),(190,1153054011597127761),(191,819716709127995420),(192,12349284380),(193,121506035245084),(194,1153052360919990368),(195,990879889287708700),(196,8117288053044708474908),(197,1085473622733078630),(198,132507191599230),(200,106114751537196),(201,106115691372670),(202,17281911217476197968755377474262761496),(203,106115691405438),(204,1153054008509710438),(205,7583997972),(206,66527701934153),(207,12885434393),(208,106115691307134),(210,4685909874676097867801),(211,106115691176062),(212,906210194089666828642445295662),(213,105015911112830),(214,102815008538652),(215,217711557312578),(216,141300197212256),(217,106115691053182),(218,7969961822626277163157),(219,9445602261634254635036),(220,224308560085058),(224,4169450606599229218833),(225,122606217838688),(227,14462684238689358585862),(228,1153052361390276734),(229,140753461821566),(231,9445602264933326389292),(232,16108069083),(234,106115422871596),(236,140752388079742),(237,172883715516374123246266430358484612038662),(239,141303351337057),(240,7583785005),(241,106113677860892),(242,106113677910044),(243,88521357131804),(244,88520954880028),(245,842273746974654566),(246,1085473625820561504),(247,106113677795356),(248,121510732496924),(249,121509792972828),(250,88520417607708),(251,1153054008510111870),(252,77380144857965713075453996),(253,8892199939421894344748),(254,88520954880096),(255,106113677860960),(256,106113677795424),(257,100616522457190),(258,864780198896730140),(259,89070441758748),(260,1058448726634627100),(262,7084391986505630351388),(263,102815276302364),(264,12282306708),(265,1085473624411103334),(266,1153052359041409150),(267,869297544097849488),(268,7950996749916597936591788721905699),(269,8117288049746173591580),(270,132503030800428),(273,1315885538302332130949716899540781765394407430),(279,1085476372988543078),(280,17614096549201299243041559101837459460),(281,864753256566956096),(282,2150158269259590589299911022477318),(284,544997683023609876),(286,2271904729733543293040267509645351),(287,876604),(288,107),(289,9445602261634723971100),(290,756688308335714384),(291,6752269531131862171752),(292,105563317796949),(293,100617059360870),(294,83568588496956),(295,77380144655271288747376736),(296,4464503909245218242585),(297,869297544097824796),(298,819750800968704162),(299,7121298997547969421340),(300,96766419525676),(301,1085496715362746412),(303,77378373754335461061787676),(304,1085498910291976233),(305,5192893617573557316505057038303328),(306,21103888034749379292681151760153722886),(308,633898146676396574720172228704),(309,42540184475530364067877077764129873961),(310,14757683522882790326300),(311,1062952328209129516),(312,1085473623337058332),(314,7248125981),(315,7583670301),(317,1157531215160279136),(320,102816082649132),(322,405637685338925512727152368892453115469858),(324,2454426603684506659763202784698374),(329,102815814148140),(332,1153027620029538348),(336,4685909891720541560857),(341,4464440851153048338457),(342,4169459613796068073509),(346,106115691405456),(347,97318121644076),(348,129754184630316),(349,7969961814377993535590),(351,129754184384556),(363,1153027620231143593),(365,468421093242413061),(366,132507057627180),(368,132507057872940),(370,7010605022307299950695),(372,141303418986592),(375,31132533331939433006809113),(378,4169256925424154697760),(380,106114751733804),(383,869295895366516764),(384,4169450606599229251601),(388,46734143332357),(390,67103352806294613083734088),(395,132503030603820),(396,413801969477331233936671420349051073331208),(399,106114214592556),(400,824251648662380588),(401,995408229403279404),(402,132504104607788),(403,636372513937346227214912421932),(406,104465886945382),(413,153825576535775970380410001822637191462918),(417,25692108907269868046385158),(418,4501537032622934810643),(426,2109613260719656379889405426450436),(427,106114751643692),(428,62128917061649),(435,69826370822199),(437,101709120864280),(439,3136275291590057205766),(440,35666890639746626102902815),(449,34155991790787105277796399),(464,7121298989300558536748),(473,7248240685),(476,277330608654923735874344075313),(478,7950996744474697560708451269804050),(494,66528037339196),(500,483357),(501,10967266916350668926103701793443880980),(502,8053506088),(503,9445602261634255102097),(504,65893984305373307787018284),(505,18611443550928945522320186194438463527),(512,1153054008711504025),(524,7248609316),(525,104466155331628),(526,1085468126852464684),(533,47834460299289),(535,31435650230554779732615185),(547,7583998025),(549,105563317854232),(556,382849953690886169),(562,13355991186),(563,89070643593281),(566,83567246254121),(572,121506907701345),(575,572024230804987935),(576,179227241136199),(577,1753287),(579,4381532820041525305733909110472742),(582,117657945423937),(586,4464598501331611000873),(587,62128984236100),(588,132504104607902),(589,122609573568608),(591,57178631544873),(592,7121298999197236928556),(595,132505178087520),(596,121510599204960),(597,508966138500743215),(607,57177624879133),(611,57179168579629),(612,7583637540),(613,12348956757),(614,696397),(616,106115691372688),(620,16107044904),(622,9445818464105128927276),(629,12396716465226405969936),(632,277317913421027124641863434246),(637,7084378433369443500060),(639,1193479192034017286),(641,1085473623336812588),(648,1153027620230996012),(649,2109581071558551865869342406131716),(656,10201137217),(660,119311441272928),(662,77380144857966262831267884),(663,14563868769),(665,9445818439365110792236),(667,7932969247590541803664),(671,4686017986905946644521),(673,130299107549219),(674,121510666272865),(677,105565331324982),(685,72846525442434516950286376),(689,106114751733918),(690,106114550341785),(691,9445732885816805687392),(692,141303351869537),(703,53332622581777),(712,130855172096039),(720,163424709612943488351884935172),(721,269902968419143877137170219012),(723,3652860692343604428804),(733,1085473624947957913),(735,486435493899477028),(744,4464535452037144829977),(749,1783483732595408962),(751,571989592027619366),(753,56630553681956),(754,59380540481577),(755,1765436344710070278),(770,6509813783),(774,1769972933713297474),(775,1806001730732261442),(779,1751958535203815490),(782,262470491963644309505084358662),(788,2393487760056462351299445629517828),(796,7583932476),(802,153826074712310752356334116195437035700228),(805,153824911901540234764920378877012189773828),(806,66527366062116),(809,311980235037580650697946431494),(810,163427732554776412218401619974),(836,262470491963644302907209203716),(847,277330608654923735874344075280),(860,172883050800909704340255580229150282219526),(884,21103969179244888091607775611196112962),(890,106114550341728),(900,7248240669),(910,77380144785897670455730272),(916,468428243020881925),(918,3252489),(921,3219725),(927,3219773),(929,11145265870186437083419186146921883588806987268100),(936,3350807),(937,3219739),(943,3318049),(944,3350817),(951,3285291),(963,3350845),(967,105558821085248),(976,277332120402588647808542720046),(987,10872832072),(989,508966136420270140),(1005,10872832084),(1012,105563989098560),(1041,89070643593240),(1103,12550676639),(1140,1053962173263904832),(1153,3837287589690481082385),(1157,131952670515240),(1202,5704458259),(1204,4169432591651031146543),(1226,5839167508),(1230,6789226060330094608456),(1242,101715093749800),(1245,797230050293841964),(1272,58337459990928344388214871),(1278,4464404832802530787360),(1284,491571),(1285,571989592027619350),(1296,66527702081572),(1301,89070442053660),(1303,62870636630567371377090700),(1304,102260286201914),(1306,8188207164),(1310,106115422937242),(1313,531455546046693383),(1315,968375087236694169),(1318,925756),(1320,4353697344563485990953),(1322,6161744002556537618502),(1330,29319144602513640148639764),(1332,5704851476),(1336,508966137225617444),(1338,59380540809289),(1339,5839167556),(1344,62128917127200),(1346,29319587400940849985724441),(1347,3578961117264539418653),(1352,104465886814355),(1354,7248289851),(1357,1157494381520748640),(1358,12953395348),(1362,69826907979838),(1364,1416263397510136817634925828621258615163469854),(1366,4353683833213707034643),(1369,1040444),(1375,5704810556),(1379,468421093242380293),(1382,999917878961709203),(1383,468421096061042709),(1384,6107603012),(1390,4464548950739721199633),(1391,117659958976631),(1413,1040492),(1418,8191327264457341984921),(1424,1004372544080232510),(1428,105565330546729),(1434,12348915797),(1435,5704744980),(1441,172882053737953329588560583673355924799494),(1459,14966071328),(1473,1507349),(1478,3578920574420452016145),(1479,2576128492272046993798200480104454),(1481,531481385778069542),(1489,1053962173263822902),(1496,30788003463175),(1498,104465886920727),(1504,6107602964),(1506,869295894964731967),(1508,1053962173263708200),(1512,572022030372134943),(1518,3505133593178214178836),(1523,6530899560409315221540),(1529,4464621008333893345312),(1533,30788473266183),(1535,819722210310119483),(1540,713082782031271991763615809552),(1545,59380607557667),(1548,57430765657737620217323602),(1549,544987237797502998),(1550,2066219999784788459537),(1555,382851052866838547),(1559,69825498669088),(1560,4353697344563485859865),(1562,3837174995301750218757),(1579,819720007125975047),(1580,59380607918148),(1581,696387),(1582,60480052191273),(1583,8188207181),(1584,999537),(1585,925755),(1590,3578920582117436104712),(1595,57181181681705),(1598,532539),(1599,59380809400388),(1610,4686022466316049661978),(1614,64986773395797275393064984),(1615,16107118697),(1626,2066220001434324377605),(1628,38387305919409498479984711),(1634,3578961117264539475999),(1645,3468379733113595944985),(1657,53332622417945),(1664,7248609348),(1671,7121271971546856669247),(1672,745532),(1673,12953395221),(1678,118780098020886115820675078),(1681,671067132951470088),(1704,96768365756455),(1705,436893148413927445),(1706,5704851516),(1707,59380607639588),(1721,1040497),(1725,10404391531424638001170),(1730,828762948562657443),(1732,53331682893849),(1737,486445940065509412),(1739,941353489002733713),(1751,46734143365145),(1754,842274297670394025),(1755,1053962173263577112),(1767,999501),(1770,10256777044239291965461),(1772,1085497816954896428),(1776,483373),(1781,3578920574420452032529),(1783,544994934244581396),(1789,16107110509),(1791,12282175636),(1793,445890451728687142),(1807,8053923881),(1817,66526158331940),(1818,117655663714311),(1822,436884902144049181),(1824,864780199165861952),(1828,572022030372397118),(1834,7969961814929762885780),(1837,6912581673),(1841,532525),(1846,14646840908510499323908),(1848,34088619008007),(1849,69826908110910),(1855,12348727369),(1856,864784047456034880),(1858,12348727364),(1865,277327888387249552437027217428),(1877,100066832949305),(1881,55617081717365047772512311),(1887,100060390498361),(1890,7248609347),(1892,2271904730338006225365580099469339),(1900,104466155495577),(1906,837762449691648061),(1922,531481937547378695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142139cb670391 0x77c2b28217032e 0x1461cc829903aa 0x72a10bc49907dd) (w 0x70c1ab4279832e 0x11440d3835684ff 0x11e2143c4570507 0x54c2a283230526)) (q (w 0x1640a5800902ae 0x93e0d8824e82af 0x160436284b70d3d 0x1b7c56e8d110db6) (w 0x6ac045428b83a6 0x17c424f41ab85ce 0x246a146c3c512be 0xa3e112862f0b7e))) (q (q (w 0x14c005829190ee 0x238c43b828d024e 0x1b2403a41278016 0x1b5c12084710d8e) (w 0x8cc46940759a02 0x13f439483548467 0x17d405f428d8d4e 0x1f9405f429388d6)) (q (w 0x11ac43085f5119e 0xa5609380cd11a6 0x22a14bc23311c1 0x4d214cc151035a) (w 0xd4232822d06c2 0x2cc05a863f0062 0x57433c86a90d36 0x125c7628a75152a)))) (q (q (q (w 0x11ac11c84cd01b6 0xc631283050bea 0x540aa83d909fd 0x23401a82370706) (w 0x19e412a808b0c7e 0x22ec0a881ad041e 0x1fbc47388a1152a 0x89c1a5838f0062)) (q (w 0x17d408880e10992 0xa540088625060a 0x137406c4015824e 0x96c14c825501ee) (w 0x5640a8820f042a 0x17d46c94031805e 0xd454a88ba806b 0x22ea01aca210062))) (q (q (w 0xc5c34b40b398fa 0x2d60ac8299094e 0x186405a813f0165 0xc5c34a4035806a) (w 0x2ce0ac8299094e 0x2cc45d87e10525 0x17d41308ec5152a 0x2a5401888988167)) (q (w 0xc605988a114ea 0x18b430f8e350291 0x56413081850d6a 0x3661dd8abe8167) (w 0x16d405a80b31132 0xd2c1c780310c32 0x38401a8227043e 0x5614a8127002a))))) (q (q (q (q (w 0x16a430b87630455 0x8e4018cc7f003e 0x444858a71092e 0x11ac56885f310c6) (w 0x16f401885b6806b 0xc623585f31bde 0x186405a80d910bd 0x133456880350062)) (q (w 0x49c14a886708d6 0x56066801510c6 0xf1411282f70329 0xd623584c68063) (w 0x5408f803110ce 0x3340888295024e 0xc60018834802b 0x1b7a00dc0150035))) (q (q (w 0x1e3c53b40b380ea 0x1f941b740b591b6 0x334469881f119e 0x209207bc01501b3) (w 0xc31285f502d6 0x52c0618466823f 0x11ac29040c38312 0x6142468a77024f)) (q (w 0x7c40f9800d02f6 0xc08f883302b2 0xa6402c80c2801b 0xd0a061c0eb041e) (w 0x10d421d83d30606 0xb040a8881d0776 0x6ec0f381f50116 0x20843e6800d0186)))) (q (q (q (w 0x6c07b80cd0006 0x18448d400d802a 0x6e0068015106a 0xaaa030c2250991) (w 0x42407b40c38b22 0x205a006c00d0036 0x3600a800d01a2 0x56471800b08d9)) (q (w 0x43c59480e11bfd 0xe200dc00d002a 0xa3c06640398be2 0x5bc00d40f78036) (w 0x3dc01988d301ee 0x21da00dc0cd001a 0x3400d88610066 0xa5c1308184801b))) (q (q (w 0x94101401b819a 0x291c72a8b151c82 0x14a400d889b071e 0x6e06680b50226) (w 0x33400d8159052d 0x1f941b788d28037 0x6c06c40f7919e 0x3661e38a4c8037)) (q (w 0x47e70f84bf0015 0x5c410a82e5005d 0x22ec11188a1071e 0x1acc08486db0d92) (w 0x17d46aa87ef11ce 0x9840764135878e 0x40c186899c81db 0x2b3407688a1071e)))))) (q (q (q (q (q (w 0x4d448981130a52 0x36400883c71aaa 0x33400d800d023e 0x56406c811681db) (w 0x3b600d800d01da 0x14a458a80250575 0x2ca41c280810226 0x3b6066801b01da)) (q (w 0x34081c3c70499 0x6e00d80cd01da 0x3341e38d5510cd 0x3600d8861001a) (w 0x6e07089b50695 0xf34105835d0a95 0x14355869d0422 0x14140bb81d9029a))) (q (q (w 0x44c56889650612 0x6743168a7711b6 0x6c40f88cf0fca 0x11ac47185f304ba) (w 0x1600688d3019a 0x14076c37509f5 0x8cc03f4005819a 0x334006800502b2)) (q (w 0x183410583bc800b 0x1aac06b8acf0b46 0x2b44067861f0c5a 0x1ad40ce85050a1a) (w 0x233c3f28111011e 0x238c2f9846b14ee 0x23c08c881e811f 0x234c06bc25d08d6)))) (q (q (q (w 0x334002800d0233 0x41e083822e800b 0xdd408fce7f11a5 0x160668005026b) (w 0x234c317819d11c5 0x762002c0cd000a 0x4fe08981850356 0x11ac2f9862f18b1)) (q (w 0x8843638688829b 0x106412086d708e6 0x1334317896518b2 0x5be1cd818082d7) (w 0xf1c1cd8b83166d 0x974003417b82de 0x5ee0bd80cc832b 0x6ae312819d0a41))) (q (q (w 0xafc29086190339 0x87440e829900b2 0x9740d5807f021a 0x6b600187cd1036) (w 0x40e06680310206 0x15341238bb51835 0x5c410a81d90c7e 0x17b43128a95103a)) (q (w 0x14820f3c6b30006 0x1fc190841d0286 0x1234081819503ce 0x334001817b0f9a) (w 0x36606c816e8207 0x208440d80430359 0x20d20a1c0030f9a 0x56403f80d90356))))) (q (q (q (q (w 0x40e06680030206 0x22ea0bdc1fd0e39 0x355445087ef021a 0x1fc0bd813f1dca) (w 0x44c066825d01b2 0x65628780ab0a52 0x6540ac80d900fd 0x4020cac1030016)) (q (w 0x6540024101804a 0xc40664195801a 0x10d40df83428357 0x172c11d81ad078e) (w 0xbc1e685e10b4a 0x6140ec808d0c7e 0x4340ac881d027e 0x29c35a814300fe))) (q (q (w 0x2084089825d1036 0x33400181ab0f9a 0xe3473f85208007 0x3408181950006) (w 0xd2001c005019a 0x2a40c040358be6 0xd445087ef11ce 0x7ac45d40a78736)) (q (w 0x2a651a86c901fe 0x1fc24180ff020d 0xf1405380350152 0x29e0408005001a) (w 0x11ac1e2862f0f75 0xbc08084168153 0x6140ec813f031a 0x2a403f8a9b02f6)))) (q (q (q (w 0x143c05585290226 0x29c00680051236 0x602054c0cd0006 0x22843f788e70086) (w 0x29c1cd850f0156 0x10e0028035001a 0x5ec09f8de11175 0xd4021807f02b2)) (q (w 0x29c2948113000a 0xc06680a9001a 0xc401a8520801b 0x140668003001a) (w 0x1600588348007 0x97a006c3930485 0x136c22c4031832e 0x12a451740018002))) (q (q (w 0x74415f40358222 0x52c0c480df02c6 0x6cc1ab8059006a 0x6c401880bd034e) (w 0x40ec866d0006 0x20408980bd1236 0x1400181b100a6 0x842b3400190ee)) (q (w 0x114c0d984a700ba 0x44c000895f064a 0x2f40d880530102 0xa4402940018006) (w 0x600080030362 0x1ac010c1970251 0x20d431783c903fe 0xc600181b1000a))))))) (q (q (q (q (q (q (w 0x1bd4229827f03b1 0xd60d8819702a2 0xc940d8817d0489 0x1c2430c8dfb0006) (w 0x44400180351196 0xa3c00089430062 0x28d2000c8771286 0xc62fa862500ea)) (q (w 0x7e413480891b6d 0x984021c4a709ba 0x207436480310022 0xd5c0db83991042) (w 0x2f421181a70366 0x17601a81b100a6 0x207400886c90061 0x114c1cc83251042))) (q (q (w 0x2f4211805d039e 0xc601a81b100a6 0xc41b58283036d 0xc0d88423017a) (w 0xe6414340318002 0x6ca02ec1b103fe 0x6c422981a70086 0xb746db4043864a)) (q (w 0x724131808905c2 0xc9402186f50342 0x6c451a883304c2 0x20741e086c9102e) (w 0xc018803500ba 0xd605c80028063 0x65c01a83b31039 0x112021c0030c5e)))) (q (q (q (w 0x114c030883304c2 0x10c01a80bd0362 0xfa021c0310006 0x6c402984950992) (w 0xc1bf82250c5e 0xfe02180310002 0x69c24c8a3509b1 0x217c22884570d92)) (q (w 0x2e401083990792 0x6c401f881703fe 0xa010c0310006 0x2f4229403180ba) (w 0xc4025881a807f 0xc601080030362 0x401a85f5097d 0xe4c22840318062))) (q (q (w 0x7fc018885d0326 0xc601080030362 0xc440d81b10095 0x14a010c0210006) (w 0xc0d884230166 0xc631285f51d8a 0x15340898cdb1185 0x10e069819a806b)) (q (w 0xc0d8803100a6 0x18a2018c0010042 0x29442788c3517fe 0xd419e86c91862) (w 0xf341c485f51ce2 0x240431440358d6a 0x30c452884f1186a 0x39c413588c9067a))))) (q (q (q (q (w 0x6c421186b5006a 0x65c1e683890bea 0x80404681a706ae 0x7e45d140358366) (w 0x129c044817509ba 0x1760518566808b 0xd445784a7008a 0x69c0d983570402)) (q (w 0xfaa01ac0030362 0x9841318c5b0a86 0x6c4029801101a6 0x6ec01f83890bea) (w 0xd5c22986f50582 0x2e8a022c1b10386 0x63429681f905ba 0x1bd424d8045115e))) (q (q (w 0x70c044835708a6 0x6c401a81d90362 0x6c4018804b0006 0xc601080010006) (w 0x6c4029819d10cd 0x2f2201ac0030c4a 0x5d425384dd03f2 0x2240e181b10366)) (q (w 0x14b40fc855a808b 0x6c437a849b031a 0x11422980890386 0xd426c83250362) (w 0x129c02e40458006 0xc0d881b30402 0x63437a845280bb 0xc94022805d0392)))) (q (q (q (w 0x6c4018803509b2 0x2282018c0010006 0x1e411682ab1c06 0x18bc2f28c770906) (w 0xf341c482250bea 0xd60c9811302ea 0x129c017849904d1 0x80401a85e50022)) (q (w 0x18bc0d881a70366 0x1a9c63b403580c2 0x22bc4a580ef0a2e 0x244a022cadf0bea) (w 0x1e411682ab04a2 0x9842f28d570906 0x17611285f50c5e 0xbc24180c31141))) (q (q (w 0x44c022805d0bca 0x184112862f0a9a 0xc0d8803503b2 0x1762f2802e808b) (w 0x31dc353838b1831 0x1ae2fa894b0d66 0x1ac24c85e5049d 0x18bc2a681c30226)) (q (w 0x114001803500c2 0x11600080210062 0x72402e80610021 0xc0d88035008a) (w 0xc431780210002 0x21bc2e8886c806b 0x762022c54d0226 0x18bc1d9885f032e)))))) (q (q (q (q (q (w 0x11600181b1008a 0xd4022804b10b9 0x400181b10062 0xe5c07c40018042) (w 0x400181b30362 0xc1cb80008043 0x2f41cb84508063 0x9dc28840358362)) (q (w 0x400181b1006a 0xc40f640358042 0x4001803500fe 0x57446940018042) (w 0x133406782db0007 0x35447188610bea 0x8606687e5119e 0x71c2be81a317e5))) (q (q (w 0x1cb40aa82cf0c3a 0xd6433c81af0c1a 0x316c12086d70162 0x189400284cd01b6) (w 0xc142f88039088e 0x46c01080cd0063 0x1201ac0010cda 0x38441140399cc6)) (q (w 0x83c18b815701be 0x28c405f40458532 0x31f462d8e7100bb 0x38f402288990bea) (w 0x33463e8109022e 0x984214827280d7 0x31f444c87e10032 0x2b7434f4019879a)))) (q (q (q (w 0xf1c2c08d551a22 0x1ac00c804503a6 0x4242668c5b0482 0x6608b80cd0072) (w 0x33141eb80990c39 0x9042c08d110876 0x13340e983c71c7a 0x5e4086885f008a)) (q (w 0x218c3ea885d10ee 0xd408b801900d7 0x3aac0008021019a 0x282462b40198042) (w 0xd662d83c70446 0x11402ec7e100b9 0x1ad463e8c5b006a 0xd673180050bea))) (q (q (w 0xf1c1dd80451131 0x22744588109008e 0x433680350fba 0x15a4336806b019a) (w 0x6401080cd0002 0x1fa200cc0211d56 0x2b40b8841b1522 0x218440f83e9116a)) (q (w 0xe401ac0d511c6 0xf1c14540398032 0x11ac45d8117008a 0x31f4084838f1d0a) (w 0x112035c03118b6 0x1f3440e8047078e 0x31f462d811700d6 0x3b62023c0310212))))) (q (q (q (q (w 0x11c01c406b82e2 0x6401a80cd0002 0x11e035809a8073 0x6401a8039102e) (w 0x1ae6f088ca8073 0x560198e630029 0x1c01c8019006a 0x6401a80390066)) (q (w 0x34446aa869e8033 0x90404681e9078e 0xa6444f81648067 0x398c019805d0073) (w 0x160463e8c5b099a 0x2fa019c1bb0bea 0x316c01987cd024e 0x398c00285f50062))) (q (q (w 0x8400c80cd0002 0xa62018cb290043 0x54010403383d2 0x27f200ac031006a) (w 0x2341e38e3d0caa 0x31f442f80390066 0x2174755887702f2 0x43ea88630376)) (q (w 0x218440b804710c2 0x1a7a00ac019002a 0x10c2668bc1183a 0x160412080d3150a) (w 0x43c0668019839a 0x446780d511c6 0x3402010c0150222 0x2c42c08241028a)))) (q (q (q (w 0x540cf80208063 0xbd200ac01501a2 0xe6c59a40218376 0x207c74080cc8067) (w 0x121c2408114806b 0x236c105879906c2 0x29dc0a485b10c1a 0x29a4184852f15a2)) (q (w 0x233c3f2846b1c66 0x33412084cd0222 0xcf446988e30d6a 0x226c02c8299116a) (w 0x5dc30c8211057e 0x3344dd88cf0166 0xe609080cd01da 0x73406981351d25))) (q (q (w 0x97406682330072 0x8d201cc001002a 0x340412081d7038a 0x189405885ed0b02) (w 0xcec33f404789c6 0xc426f81d7038a 0x106412080230266 0x189405885ed1a02)) (q (w 0x164041804c8047 0xd2026c2bf0572 0x33201ac0150072 0x842f340338066) (w 0xa641b882b702ae 0x1a9434c860d1036 0xe341ac881d078e 0x1b7c36b80b10482)))))))) (q (q (q (q (q (q (q (w 0x3242668b3518fa 0x208431280cd0336 0x332010c0d90f9a 0x18940108375166a) (w 0x8601a8001002a 0x2340dd869f0b01 0x20741e38299008a 0x31f405886df0482)) (q (w 0xcc41084cd033a 0xce00280cd00fe 0x7c27e8e6d0bb5 0x29a42828ad1078e) (w 0x316c2358d551c66 0x160468883b8803f 0x316c0e983c7150e 0xafc02c82988073))) (q (q (w 0x7c01c816f103a 0x7e03f821d18fa 0x107201cc3751cfd 0xe44128ebf01fe) (w 0x186430f862d003e 0x1403f80cd0066 0xd400a80010042 0x238a00ac035033e)) (q (w 0x234a00fc0151cc6 0x7c00a80cd029a 0x12200ac0151cc6 0x3c200fc1a900b6) (w 0x12463640218272 0x8468e872b0bce 0x9d2010c9690c96 0x85c0d940338c5e)))) (q (q (q (w 0x16ec2284035834e 0x250a01ac035089e 0x6a01cc91b088e 0x11600a801b8846) (w 0x16e72d80498066 0x17842d284470041 0x194c09d85e68043 0x12246a88b9280bb)) (q (w 0x31b42b18031006e 0x8402e818f038a 0x5421189690c96 0x16942db80010d62) (w 0x95a01bc4d90bc2 0x28f40a782530ac6 0x1d60cb83911b6a 0x113c22b81ef0365))) (q (q (w 0xe5c195806700f3 0x19e00a887702be 0x19c465819705ad 0x19e00a815f10ee) (w 0x794228407f9cb6 0x1e419485630366 0x5cc2264081872e 0xec40a785630082)) (q (w 0xe5c0f088cb032e 0x396c26c827710ee 0x21b2020c01500fe 0x218c3ea881702d6) (w 0x57c01985e10102 0x20e59a882a80ff 0x21b2044c42306d6 0x3c141c08021006e))))) (q (q (q (q (w 0x1ac40448ec50b4a 0x178400084d9002a 0xbfc03a88c08043 0x21b201bc397166a) (w 0xdc03ac01d166a 0x88411483010042 0x189c2f0864d1bc2 0x5402d807f09b2)) (q (w 0x396c01980010082 0xf7411f81328043 0x137c20c8229055a 0xce31780b10cee) (w 0x4ca01bc62f0831 0x1061ee823f0c72 0x1746368017003d 0x5e33f84df0b42))) (q (q (w 0x1c41678aad0c89 0xaa433f84df002e 0xdc11082290082 0xc0405881e10066) (w 0x62a00bc16b0c5e 0xbc19586951b2e 0x7e1cb802102be 0xce033803909b1)) (q (w 0x11a01bc1930659 0x1fe400b84e30956 0x2cd404483811d8a 0x189c02282ff0d6a) (w 0x2040af84d9193e 0xe5c01984230002 0x5e00a8021006e 0x136200fc01f0029)))) (q (q (q (w 0x5e00b801f04ee 0x1d200fc035102d 0x400b862f0092 0xbc13c806a802f) (w 0x257c00a802102be 0x108c025817e8043 0x840568016805f 0x246a00bc01700c2)) (q (w 0x184c0a04021950a 0x3d404f80a50142 0x144422b81970366 0x55a019c2f9072e) (w 0xe8201bc19103de 0x10643688c1032e 0x1e2022c5f5010d 0x8a023c15f064a))) (q (q (w 0x12631285ed0166 0x73454080430045 0x16e00d882a8047 0x16a02ecec50165) (w 0x11c26c8625166a 0x5c00a842306d6 0x2094073805280b7 0x57c13888210f9a)) (q (w 0x16c2fa8015022e 0x20aa030c017000a 0x189400285f50166 0x16c03080b91042) (w 0x16e00b80150846 0xdac0af8033003d 0x5442b2401f8846 0x2932020c0411182)))))) (q (q (q (q (q (w 0x132c02080618782 0x7c26c86250106 0x5c00a842306d6 0x57c01a401f80b6) (w 0x106c02887da806b 0x2cd403088c1032e 0xe6401a81170c4a 0x113c31f8068806b)) (q (w 0xc940cc804b0396 0x1060cb842302be 0x10441980451055 0x20843e683e9103a) (w 0x1402d801f006a 0x1600a80170002 0x250c0af802912bd 0x5400b88770066))) (q (q (w 0x11c040801c803f 0xe5c00e403582be 0x2543bb830a803b 0x2a04234860d0956) (w 0x340412084e3025e 0x3b1405887f90092 0x327c26c8625166a 0x7c00b8423006a)) (q (w 0x540028111003a 0x65c07d40358002 0x57c1928033089e 0x8a019c111003a) (w 0x136426584230ff2 0xd4088801d0066 0x5400b8001003e 0x16415f401f800a)))) (q (q (q (w 0x86a019c1b30047 0x11a01ac1b3087e 0x14ec6ec40418692 0x10401980350012) (w 0xc940d9843f00b2 0x7dc0454009808e 0x2422981e503de 0x257c00a815f064a)) (q (w 0x840004009802e 0x57c02588b106fa 0x7c002801512be 0xa62004c9430012) (w 0xe40044021806e 0x3e00780108013 0x2400f8015002e 0x42019c0050002))) (q (q (w 0x54019802f02be 0x318c460402f8012 0x37c0cd87db041e 0x8446040338192) (w 0x17d4312805d18c6 0x5c01780330846 0x4004801f002a 0x14c44e80188043)) (q (w 0x3c08b815f0096 0x2ec6bd400f8712 0x1ccc3a9805702da 0xc431684eb0f5a) (w 0x29945c6811d0c0a 0x7342be83e9196a 0xbe2fa83891b12 0x18940218a810061))))) (q (q (q (q (w 0x840e68cb5001e 0x7c00483890bea 0x400a8017000a 0x18bc002cb0b0003) (w 0xd9c72487a08013 0x234a007c3e514a2 0x20aa00ac0010026 0x73474940178172)) (q (w 0x147c489401f81a6 0xe5c19581b68043 0x35cc000403185d2 0xd6004800a8067) (w 0x9429781b51539 0x2534003801311c6 0xd441a83ed0542 0x2c82003c0011286))) (q (q (w 0x14bc0988523178a 0xc7c51580e30182 0x1c54e83970426 0x2417c86c309b2) (w 0x253435d801311c6 0xd441a83ed0542 0x250c01480011286 0x1e1c1e5400790ee)) (q (w 0x2b4446d81b9027a 0xe3406b8a771136 0x355473f852f06ea 0x233c740801508d6) (w 0x1b0c009800910c2 0x9bc45d40158002 0x1b5c36d86190782 0x1b0c096801b0f6e)))) (q (q (q (w 0x39fc00483250002 0x6e00a84d9073a 0x13406f82130f6d 0xe04585801f0c32) (w 0xd344128a9d072e 0x136400483250002 0x15342aa8020803f 0x1b5c30f862d03b6)) (q (w 0x2284297841d004a 0x2400f87ef11ce 0x6c36184d90d5e 0x1e0008007002a) (w 0x540038d1314d1 0x5403b8104800f 0x74082401b800e 0x1e00a80070036))) (q (q (w 0x206a00ac20d030d 0x14ca00dc38906fe 0x4c07b401f856a 0x332010c0cd0002) (w 0x112c01088610232 0x4c09a80010026 0x862010c0cd0002 0x26545e086890c1a)) (q (w 0x233c0678002804b 0x17d416d862d0fca 0x2c2c06680010026 0x23c46940038002) (w 0x400980cd0006 0x4c11940038042 0x4009811e8043 0xe0018375019a))))))) (q (q (q (q (q (q (w 0x140c1cc84cb0021 0x115a014c0030012 0xbe41cb851101ea 0x205c6d78866806f) (w 0x189426c82e9006e 0x40048b0b0c32 0x2f7201cc0290006 0x9455486e9037a)) (q (w 0x316c5e08a690b4e 0x34c5d8842b12ca 0x18b430f86c30d5e 0x51c00d82db1616) (w 0xa400180330022 0x10601c85f50002 0x1f3441280cf02b9 0x18b416d80411042))) (q (q (w 0xa401c85f51616 0xba409540298002 0xa4001803980a6 0x3a403140038002) (w 0x30c4505807d06ce 0x171c11e402980aa 0x217c568848f0bbe 0x219c00f85f308d6)) (q (w 0x153413484db094e 0x13347398aa50c7e 0x5fc4318375079a 0x51c01881fb08a6) (w 0xcc26c832505d2 0x43578013017a 0x84018c0030012 0x1abc01440218002)))) (q (q (q (w 0xa0404880148053 0x10613782b9040a 0x1f401485351929 0x1040f883f08053) (w 0x9f402f8029116a 0x1b5c30c82b9057e 0x1b0c4dd88cf0a96 0x5bc2258021099a)) (q (w 0xc004801310c2 0x13ec1c680010062 0xc4001800910c2 0xc407680010026) (w 0xc00080130012 0x1dbc142860e8043 0x2413680090002 0x39cc31f806c8053))) (q (q (w 0xc94174803f079a 0x2435780eb0022 0x40108003017a 0x7ec00840318066) (w 0x2f401980310732 0x9a2018c0090006 0x39cc552863f0a9a 0x114c00f83cd094e)) (q (w 0x1abc004832505d2 0x440008003017a 0x144a00fc0310066 0x17d4563828d184e) (w 0x5610280148063 0xfe1378be700e5 0x112c266878f0061 0x7c3f288cf0042))))) (q (q (q (q (w 0xd52018c0010026 0x89c2d885b5068a 0xd9c1f98c948083 0x3b2400480010bbe) (w 0x10e000836700fa 0x10c44d81610169 0x384312861f1b9e 0x10402780310006)) (q (w 0x7c46787e50d86 0x17d400086af0026 0x1d0c01240438042 0x16942f18729068a) (w 0x17d400180410086 0xc408887e5119e 0x1b0c35780211b9e 0x400988b50c3e))) (q (q (w 0x2dc2844025803e 0x16c42da828d0a26 0x1fa2020c5f5044e 0x7cc0f888e90412) (w 0x17d4020803f002a 0x373c07987e5119e 0x186436186af0042 0x9401880030012)) (q (w 0x2c2c00f80010026 0xc018810b0002 0x61c0a987da8007 0x33401c8000802b) (w 0x81c00a40038006 0x9ec01b4015841e 0x238c00486190c4a 0x1b5c00080130006)))) (q (q (q (w 0x4361800310ee 0x18640be8458803f 0x37ec192862504f6 0x4c00188e30012) (w 0x14001891b0002 0x1600f8003106a 0x1200fc1d504a5 0x250c00180090016)) (q (w 0x25c0ee40038006 0x183c3af8551185e 0x400987830f0a 0x14fc00740058006) (w 0x5fc1bf80050796 0x187c63080130012 0x316c36d8b0b0c5a 0x435786c308fe))) (q (q (w 0x240c34f400b8006 0x40b48d530aa2 0x8c41b040218006 0x141c35581251486) (w 0x2bc012cc5b1782 0x2c2c316861f0222 0x17d416d86c308fe 0xc00086af019e)) (q (w 0x1f7407388a08063 0x17d40058c5b0062 0x39fc45040318222 0xc6018837506fe) (w 0x78c226802309a1 0x128201bc3930012 0xf0473f88bb07ee 0xc940188393006e)))))) (q (q (q (q (q (w 0x2c2c30c800903be 0xd400186c30db6 0x3400540318002 0x92006c1110012) (w 0x16d41bf80258042 0x4dc73f8e851132 0x33c00884010732 0xc400683c105b6)) (q (w 0x187c3168c5b08fe 0x31842fa8b0b0db6 0x436180350d5e 0x1a006c1110006) (w 0x4361800318c2 0x17d407388d2800f 0x3446787e511c6 0x3600380010026))) (q (q (w 0x39a018c55102b5 0x2414003891b0bee 0x31840084035901a 0x1a008c0010d86) (w 0xf45a1400b8016 0x4c00483cb009e 0x16d423f80050db6 0x187c073800b017e)) (q (w 0x31842fa8b0b0c5a 0x1c62d87cd0d86 0x1600080030d5e 0x92a01bc4eb1811) (w 0x134429b80c514aa 0x141ba8037011a 0x155465c882d0016 0x76c2d787610f5a)))) (q (q (q (w 0x39c05f81b90c1a 0x318400987cd00f6 0x17d4585862d0c3e 0x1c361847f18b6) (w 0x1600180010d5e 0x2e3c3c3804f0795 0x9940ed842f0372 0x4c00480e70082)) (q (w 0x187c36186db18c2 0x316c2fa8b0b0c5a 0xe2400180010d5e 0x2b44306400b800e) (w 0x99c18c85b50eee 0x9c015806500de 0x4c00283890016 0x187c36186db18c2))) (q (q (w 0x316c2fa8b0b0c5a 0x206a002c001000e 0x1b6c630801b004a 0x1b0c23f862d0c3e) (w 0x16d407380cf05b6 0x2c2c62d87cd017e 0x400385f50d5e 0xfdc64e400b8006)) (q (w 0x1554416800b0716 0x2074073826f03b6 0x187c30c8c610f9a 0xc9462d8b0b0c5a) (w 0x141e080090022 0x1abc00385f50db6 0x2e00180010d86 0x1400583890031))))) (q (q (q (q (w 0x1c001803518b6 0x43c00c4005801a 0x92406a88cf0896 0x4c001800d000a) (w 0x16003825d0002 0xa45e883e50d71 0x317c60980b10382 0x1abc3128a35010a)) (q (w 0x41bf86c30bea 0xc430740078006 0xf2c31687830e7e 0x2436d8b0b0482) (w 0x436180030d5e 0x2c316800e8017 0xdfc3578b0b0482 0x2e00380030002))) (q (q (w 0x250a006c005002d 0x7bc00f400f800a 0x460028009002a 0x108c00287f90015) (w 0x153437380e48017 0x193c278857f0a5e 0x8dc1448c5d05de 0x242fa80070016)) (q (w 0x59c49d87f90846 0xc1c08001034a 0x1e002800d0222 0x24000818304b1) (w 0x4475988c08017 0xbe400e8a9d0016 0x229c1c0800710da 0x40888009000a)))) (q (q (q (w 0x1e0068003001e 0x2a7406f8d850fb5 0x241c882f9000a 0x8c29b400b800e) (w 0x2e32008c0090582 0x18743a88deb1baa 0x11fc12083890372 0xc36186d70c5a)) (q (w 0x392200ac0010d5e 0x4400a85511a1e 0x1b5c4f886191276 0x14c1c581df064a) (w 0x1b0c003834d0012 0x14005886d0ff2 0x4357800d0006 0x33400288f1001e))) (q (q (w 0xb40104007800a 0x11fc0658689043e 0x32d42c08bfb185e 0x1400481cd005e) (w 0x2acc2fa80330d86 0xc00080070d5e 0x24c6918a9c8017 0x2c01d869f10da)) (q (w 0x187c3168cf3185e 0x229c0e68b0b0b02 0x1401987f91056 0x1c00180010d86) (w 0x20ac1c088a68017 0x234a005c0050016 0x12dc30f8cf30076 0x226c0e685811616))))))))) (q (q (q (w 0x1b0c00587e50896 0x2e0018001000e 0xfdc13781230fb5 0xfa458588c10c32) (w 0x1406680090002 0x40ef8325000e 0x2402980030016 0xc9a005c005019a)) (q (w 0x31c22282b5013a 0x1f6c06e84a101fa 0x2c2c460861904de 0x1c0ef832507d2) (w 0x400181671276 0x334004839900a6 0x1a001c00b000a 0xfdc76c400787d2))) (q (w 0x1406680071182 0x140058003114e 0x600980008007 0x1400088f10005) (w 0x1e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h46 h50 h58 h62 h64 h66 h82 h90 h94 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1585,Z2700⟩,⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,Z1791,Z2887⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1198,(R u57 Z2080 57),(R (R Z3263 u123 123) u125 125)⟩,⟨Z693,Z1404,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3946,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z871 50),Z1605,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z363 71),(R Z4038 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1073 u69 69),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z571 u44 44) u140 140),(R Z4115 u106 106),(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1221,(R Z2218 u105 105),Z3324⟩,⟨(R u7 Z723 7),Z1447,Z2485,Z3663⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z944,Z1639,Z2807⟩,⟨⟨(R u65 Z415 65),(R Z4056 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨⟨Z598,(R Z4136 u106 106),Z598,Z598⟩,(R u57 Z1251 57),Z2359,Z3390⟩,⟨Z762,(R u62 Z1510 62),Z2600,Z3823⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3984,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z976,(R u37 (R u1 Z1678 1) 37),Z2839⟩,⟨⟨(R u90 Z478 90),Z4075,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u71 Z1171 71),Z2026,Z3211⟩,⟨⟨(R Z649 u69 69),Z4164,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1365 u155 155),Z2404,Z3475⟩,⟨Z782,Z1564,(R u50 Z2649 50),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,Z1590,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z332 71),Z4007,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1047 u5 5),Z1822,Z2895⟩,⟨⟨Z538,Z4101,Z538,Z538⟩,Z1202,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3310⟩,⟨(R Z702 u94 94),Z1414,Z2465,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z883 50),Z1609,(R u62 Z2767 62)⟩,⟨⟨(R u71 Z367 71),Z4042,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1087,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z577,Z4119,Z577,Z577⟩,Z1225,Z2256,Z3351⟩,⟨(R u71 Z736 71),(R Z1470 u157 157),(R u57 (R u50 Z2497 50) 57),Z3670⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z950,Z1650,Z2813⟩,⟨⟨Z440,Z4061,Z440,Z440⟩,(R u7 Z1139 7),Z1958,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z623 u5 5),Z4142,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u122 (R u90 Z1330 90) 122),(R (R Z2380 u106 106) u126 126),Z3417⟩,⟨Z769,(R u62 Z1520 62),(R Z2615 u179 179),Z3866⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3988,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z995 u148 148),(R u50 Z1724 50),Z2855⟩,⟨⟨Z496,(R Z4080 u100 100),Z496,Z496⟩,Z1177,Z2033,(R (R Z3232 u64 64) u191 191)⟩,⟨Z664,(R Z1388 u89 89),Z2414,Z3501⟩,⟨Z790,Z1569,Z2656,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3937,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u1 Z825 1),Z1595,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R (R Z1842 u44 44) u164 164),(R Z2908 u116 116)⟩,⟨⟨Z546,(R (R Z4105 u100 100) u106 106),Z546,Z546⟩,Z1209,Z2185,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u7 Z707 7),Z1425,Z2471,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R Z1627 u160 160),(R u62 Z2773 62)⟩,⟨⟨Z386,(R Z4047 u124 124),Z386,Z386⟩,(R Z1100 u150 150),(R u101 (R Z1904 u69 69) 101),(R u57 Z3001 57)⟩,⟨⟨Z583,Z4125,Z583,Z583⟩,Z1229,Z2276,Z3372⟩,⟨(R u71 Z746 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u50 Z2548 50),Z3696⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3973,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z958,(R Z1655 u94 94),Z2827⟩,⟨⟨Z451,Z4066,Z451,Z451⟩,(R u7 Z1149 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z629,Z4148,Z629,Z629⟩,Z1347,Z2385,Z3430⟩,⟨Z773,Z1555,(R Z2620 u179 179),Z3897⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3992,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1017 u82 82),(R u50 Z1729 50),Z2863⟩,⟨⟨Z509,(R Z4085 u106 106),Z509,Z509⟩,Z1187,Z2052,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z676 u46 46) u142 142),(R Z1392 u123 123),Z2424,Z3524⟩,⟨Z796,Z1577,(R u50 Z2660 50),(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3941,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z849 65),Z1601,Z2753⟩,⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u37 Z1879 37),(R u57 Z2919 57)⟩,⟨⟨Z557,(R Z4110 u100 100),Z557,Z557⟩,Z1215,(R (R Z2194 u44 44) u171 171),Z3320⟩,⟨(R u7 Z716 7),(R u90 Z1432 90),Z2476,Z3644⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z932,(R (R Z1631 u64 64) u160 160),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u1 Z396 1),Z4052,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1124 u82 82) u94 94),(R u37 Z1911 37),(R u57 Z3011 57)⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,Z1233,(R u101 Z2304 101),Z3384⟩,⟨Z754,Z1503,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,Z968,Z1659,Z2833⟩,⟨⟨(R Z461 u26 26),(R Z4070 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z637,Z4158,Z637,Z637⟩,Z1358,Z2392,Z3469⟩,⟨Z777,Z1559,(R (R Z2643 u113 113) u116 116),Z3901⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3998,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u116 116),Z1765,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,Z1194,(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125)⟩,⟨Z685,Z1400,Z2444,Z3550⟩,⟨Z800,Z1581,Z2664,(R Z3921 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3926,(R u1 Z17 1),(R u1 Z17 1)⟩,Z806,Z1586,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1034,(R Z1813 u100 100),Z2888⟩,⟨⟨Z529,Z4096,Z529,Z529⟩,Z1199,Z2126,Z3298⟩,⟨Z696,Z1411,Z2462,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,Z876,Z1606,(R u62 Z2762 62)⟩,⟨⟨(R u71 Z364 71),Z4039,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1075 u69 69),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4116,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,Z1222,(R (R Z2219 u105 105) u123 123),Z3325⟩,⟨(R u7 Z725 7),Z1448,Z2486,Z3665⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,Z945,Z1641,Z2808⟩,⟨⟨(R u65 Z418 65),Z4057,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),(R u101 Z1940 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z599,(R (R Z4137 u106 106) u124 124),Z599,Z599⟩,(R u57 Z1253 57),Z2370,Z3412⟩,⟨Z764,Z1514,Z2606,Z3824⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3985,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z982,(R u101 (R u65 Z1692 65) 101),Z2841⟩,⟨⟨(R (R Z488 u66 66) u106 106),(R Z4076 u124 124),(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,(R u71 Z1172 71),Z2028,Z3226⟩,⟨⟨(R Z651 u69 69),(R Z4166 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1366 u155 155),Z2406,Z3488⟩,⟨Z785,Z1565,(R u50 Z2650 50),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),Z1591,(R u37 Z2716 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4008 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1048 u5 5),Z1828,Z2901⟩,⟨⟨Z540,Z4102,Z540,Z540⟩,Z1203,(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z703 u94 94),(R u90 Z1421 90),Z2467,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3951 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z885 u26 26),Z1612,(R u62 Z2768 62)⟩,⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1091,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z579,Z4122,Z579,Z579⟩,Z1226,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3352⟩,⟨(R u71 Z739 71),(R Z1473 u157 157),(R u57 Z2499 57),Z3689⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,Z952,Z1651,Z2815⟩,⟨⟨Z441,(R Z4062 u124 124),Z441,Z441⟩,(R u7 Z1143 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57)⟩,⟨⟨(R Z625 u5 5),Z4143,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u90 (R (R Z1335 u82 82) u89 89) 90) u94 94),(R (R Z2381 u106 106) u126 126),Z3424⟩,⟨Z770,(R Z1521 u26 26),(R Z2616 u179 179),Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3989,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z996 u148 148),(R u50 Z1726 50),Z2858⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,Z1182,Z2034,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z673 u142 142),(R (R Z1389 u89 89) u123 123),Z2418,Z3506⟩,⟨Z791,Z1571,Z2657,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3938,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z827 1),Z1597,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z341 7),Z4013,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R (R Z1843 u44 44) u164 164),Z2909⟩,⟨⟨Z547,(R Z4106 u100 100),Z547,Z547⟩,Z1210,Z2188,Z3317⟩,⟨(R u7 Z710 7),Z1426,Z2472,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R (R Z1628 u64 64) u160 160),Z2783⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,Z1105,Z1905,(R u57 Z3002 57)⟩,⟨⟨Z588,(R Z4126 u124 124),Z588,Z588⟩,Z1230,(R u37 Z2287 37),Z3373⟩,⟨(R u71 Z748 71),(R (R Z1497 u94 94) u125 125),(R u50 Z2551 50),Z3752⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,Z961,(R Z1656 u94 94),Z2829⟩,⟨⟨Z453,(R Z4067 u100 100),Z453,Z453⟩,(R Z1151 u151 151),(R u101 (R u71 Z1988 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,Z1352,Z2386,Z3443⟩,⟨Z774,Z1556,Z2639,Z3898⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3994,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1018 u82 82) u116 116),(R u50 Z1732 50),Z2869⟩,⟨⟨Z512,(R Z4086 u106 106),Z512,Z512⟩,Z1189,Z2053,Z3245⟩,⟨Z679,(R (R Z1393 u89 89) u123 123),Z2427,Z3525⟩,⟨Z797,Z1578,(R u50 Z2661 50),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3943,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z859 u82 82) u89 89) u113 113),Z1602,(R u50 Z2754 50)⟩,⟨⟨(R Z360 u136 136),Z4035,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1064,(R u37 Z1880 37),(R u57 Z2920 57)⟩,⟨⟨(R (R Z568 u44 44) u140 140),(R (R Z4111 u100 100) u124 124),(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,Z1217,(R (R Z2195 u44 44) u171 171),Z3321⟩,⟨(R u7 Z719 7),(R u90 Z1434 90),Z2478,Z3645⟩⟩,⟨⟨⟨Z156,Z3961,Z156,Z156⟩,Z935,(R (R Z1632 u64 64) u160 160),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z398 1),(R Z4053 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1126 u94 94),(R u101 Z1933 101),(R u57 Z3012 57)⟩,⟨⟨Z595,(R Z4132 u106 106),Z595,Z595⟩,Z1234,(R u101 Z2311 101),Z3385⟩,⟨Z758,(R u62 Z1504 62),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z288,Z3980,Z288,Z288⟩,Z969,(R u37 (R u1 Z1666 1) 37),Z2834⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,(R u71 Z1165 71),Z2011,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z641,(R Z4159 u124 124),Z641,Z641⟩,(R Z1362 u155 155),Z2394,Z3470⟩,⟨Z778,Z1560,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3902⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4000,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1022 u82 82) u116 116),Z1773,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,Z1195,(R u57 Z2070 57),(R (R Z3259 u123 123) u125 125)⟩,⟨Z687,Z1401,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3551⟩,⟨Z801,Z1582,Z2665,(R Z3922 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z808,Z1588,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z330 71),(R Z4005 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),(R Z1814 u100 100),Z2889⟩,⟨⟨Z531,(R Z4097 u124 124),Z531,Z531⟩,Z1200,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3299⟩,⟨(R Z699 u94 94),Z1412,Z2463,Z3603⟩⟩,⟨⟨⟨Z88,(R Z3948 u100 100),Z88,Z88⟩,(R u50 Z877 50),Z1607,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z573,Z4117,Z573,Z573⟩,Z1223,(R (R Z2220 u105 105) u123 123),Z3327⟩,⟨(R Z728 u143 143),Z1450,(R u57 (R u50 Z2490 50) 57),Z3666⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,Z947,Z1642,Z2810⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R u101 Z1941 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R Z620 u5 5),(R Z4139 u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1254 57),(R (R Z2376 u106 106) u126 126),Z3413⟩,⟨Z765,(R u62 Z1515 62),Z2610,Z3825⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3986,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z992 u148 148),(R u101 (R u65 Z1698 65) 101),Z2847⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,(R u71 Z1174 71),Z2029,Z3227⟩,⟨Z652,Z1372,Z2408,Z3495⟩,⟨Z787,Z1566,(R u50 Z2651 50),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3933 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z817 1),Z1592,(R u37 Z2719 37)⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1050,Z1831,(R Z2906 u116 116)⟩,⟨⟨Z541,(R Z4103 u100 100),Z541,Z541⟩,Z1205,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3312 u124 124) u126 126)⟩,⟨(R Z704 u94 94),(R u90 Z1422 90),Z2468,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,Z1614,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u71 Z369 71),Z4045,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1094,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z581,Z4123,Z581,Z581⟩,Z1227,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3353⟩,⟨(R u71 Z742 71),Z1487,(R u57 Z2503 57),Z3690⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z3971 u106 106),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z954,(R Z1653 u94 94),Z2817⟩,⟨⟨Z444,Z4064,Z444,Z444⟩,(R u7 Z1146 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z626,(R Z4144 u124 124),Z626,Z626⟩,Z1341,Z2382,Z3425⟩,⟨Z771,Z1553,(R Z2618 u179 179),Z3895⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3990 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1001,Z1727,Z2859⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1183,Z2035,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z674 u46 46) u142 142),(R (R Z1390 u89 89) u123 123),Z2420,Z3519⟩,⟨Z794,Z1572,(R u50 Z2658 50),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z828 1),Z1598,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z342 7),(R Z4014 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,(R (R Z1844 u44 44) u164 164),(R Z2910 u116 116)⟩,⟨⟨Z548,(R Z4107 u100 100),Z548,Z548⟩,Z1212,(R (R Z2191 u44 44) u171 171),Z3318⟩,⟨(R u7 Z713 7),Z1428,Z2473,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3957 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R (R Z1629 u64 64) u160 160),Z2795⟩,⟨⟨(R u1 Z389 1),Z4050,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1106,(R u37 Z1906 37),(R u57 Z3003 57)⟩,⟨⟨Z589,(R Z4127 u124 124),Z589,Z589⟩,Z1231,(R u37 Z2291 37),Z3380⟩,⟨(R u71 Z749 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2560 50),Z3754⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3976,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,Z1657,Z2830⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),(R u62 Z3167 62)⟩,⟨⟨Z632,(R Z4150 u124 124),Z632,Z632⟩,Z1353,Z2388,Z3446⟩,⟨Z775,Z1557,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3899⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3995,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1019 u82 82) u116 116),Z1734,Z2875⟩,⟨⟨Z514,Z4087,Z514,Z514⟩,Z1191,Z2057,Z3247⟩,⟨Z680,Z1394,Z2432,Z3545⟩,⟨Z798,Z1579,(R u50 Z2662 50),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3944,(R u1 Z42 1),(R u1 Z42 1)⟩,Z865,Z1603,(R u62 Z2755 62)⟩,⟨⟨(R u71 Z361 71),Z4036,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨(R (R Z569 u44 44) u140 140),(R Z4113 u100 100),(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,Z1219,Z2201,Z3322⟩,⟨(R u7 Z720 7),Z1437,Z2480,Z3651⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,Z938,Z1637,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z402 1),Z4054,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1127 u82 82) u94 94),(R u101 Z1934 101),(R u57 Z3013 57)⟩,⟨⟨Z596,(R Z4133 u106 106),Z596,Z596⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3386⟩,⟨Z759,Z1508,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z289,Z3982,Z289,Z289⟩,Z970,(R u37 (R u1 Z1672 1) 37),Z2836⟩,⟨⟨(R u90 Z469 90),Z4072,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u71 Z1167 71),Z2022,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨⟨Z644,Z4161,Z644,Z644⟩,(R Z1363 u155 155),Z2398,Z3472⟩,⟨Z779,Z1562,(R (R Z2646 u113 113) u123 123),Z3905⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4001,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,Z1787,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,Z1196,(R u57 Z2074 57),(R (R Z3260 u123 123) u125 125)⟩,⟨Z689,Z1402,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3560⟩,⟨Z802,Z1583,Z2666,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1589,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z4006,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),Z1819,Z2894⟩,⟨⟨Z535,(R Z4098 u124 124),Z535,Z535⟩,Z1201,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3300⟩,⟨(R Z701 u94 94),Z1413,Z2464,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z880 50),Z1608,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z366 71),(R Z4041 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1080,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,Z1224,(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R u71 Z733 71),(R Z1469 u157 157),(R u57 (R u50 Z2493 50) 57),Z3668⟩⟩,⟨⟨⟨Z163,(R Z3968 u100 100),Z163,Z163⟩,Z948,Z1649,Z2811⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4060,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1137 7),Z1957,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z621 u5 5),Z4140,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1256 u26 26),(R (R Z2378 u106 106) u126 126),Z3415⟩,⟨Z768,(R u62 Z1516 62),Z2613,Z3854⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3987 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z994 u148 148),Z1723,Z2850⟩,⟨⟨Z494,(R Z4079 u100 100),Z494,Z494⟩,(R u71 Z1175 71),Z2031,Z3231⟩,⟨Z655,Z1384,Z2411,Z3500⟩,⟨Z788,Z1568,Z2655,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3934 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),Z1594,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R (R Z1839 u44 44) u164 164),(R Z2907 u116 116)⟩,⟨⟨Z544,(R Z4104 u100 100),Z544,Z544⟩,Z1206,Z2170,(R (R Z3313 u124 124) u126 126)⟩,⟨Z705,(R u90 Z1423 90),Z2470,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z918,Z1620,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u71 Z370 71),Z4046,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1098 u150 150),(R u101 Z1901 101),(R u57 Z3000 57)⟩,⟨⟨Z582,Z4124,Z582,Z582⟩,Z1228,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3359⟩,⟨(R u71 Z745 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u50 Z2547 50),Z3691⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3972,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z956,(R Z1654 u94 94),Z2824⟩,⟨⟨Z447,Z4065,Z447,Z447⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57)⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1342,Z2383,Z3427⟩,⟨Z772,Z1554,(R Z2619 u179 179),Z3896⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3991,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1004,(R u50 Z1728 50),Z2862⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,Z1184,Z2051,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z675 u46 46) u142 142),(R (R Z1391 u89 89) u123 123),Z2421,Z3522⟩,⟨Z795,Z1574,(R u50 Z2659 50),(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z833 u145 145),Z1600,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u37 Z1873 37),(R Z2911 u116 116)⟩,⟨⟨Z551,(R Z4109 u100 100),Z551,Z551⟩,Z1213,(R (R Z2193 u44 44) u171 171),Z3319⟩,⟨(R u7 Z714 7),(R u90 Z1431 90),Z2475,Z3639⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z926,(R (R Z1630 u64 64) u160 160),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z395 1),Z4051,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1123 u82 82) u94 94),(R u37 Z1908 37),(R u57 Z3010 57)⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,Z1232,(R (R Z2299 u46 46) u173 173),Z3382⟩,⟨(R u71 Z751 71),Z1502,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3977 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z966,(R Z1658 u94 94),Z2832⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z635,Z4152,Z635,Z635⟩,Z1355,Z2389,Z3449⟩,⟨Z776,Z1558,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3900⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3996 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1020 u82 82) u116 116),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,Z1193,(R Z2059 u100 100),Z3257⟩,⟨Z683,Z1399,Z2435,Z3546⟩,⟨Z799,Z1580,(R u50 Z2663 50),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3945,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z868 50),Z1604,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨(R (R Z570 u44 44) u140 140),(R Z4114 u106 106),(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1220,(R (R Z2217 u105 105) u123 123),Z3323⟩,⟨(R u7 Z722 7),(R Z1445 u124 124),Z2484,Z3661⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,Z943,Z1638,Z2806⟩,⟨⟨(R Z410 u137 137),Z4055,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1128 u82 82) u94 94),(R u101 Z1935 101),(R u57 Z3014 57)⟩,⟨⟨Z597,(R Z4135 u106 106),Z597,Z597⟩,(R u57 Z1250 57),(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z761,(R u62 Z1509 62),Z2594,Z3821⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,Z973,(R u37 (R u1 Z1677 1) 37),Z2837⟩,⟨⟨(R u90 Z472 90),Z4074,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u71 Z1169 71),Z2025,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨(R Z647 u69 69),(R Z4162 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1364 u155 155),Z2401,Z3473⟩,⟨Z780,Z1563,(R u50 Z2648 50),Z3906⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4002,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1028,Z1788,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,Z1197,(R u57 Z2076 57),(R Z3262 u123 123)⟩,⟨Z691,Z1403,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3599⟩,⟨Z803,Z1584,Z2667,Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
