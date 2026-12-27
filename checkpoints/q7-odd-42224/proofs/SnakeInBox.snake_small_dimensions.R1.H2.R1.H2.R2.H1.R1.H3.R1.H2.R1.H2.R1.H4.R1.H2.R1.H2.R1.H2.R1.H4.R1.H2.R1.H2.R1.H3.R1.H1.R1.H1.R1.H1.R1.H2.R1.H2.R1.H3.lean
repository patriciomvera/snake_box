import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719401) (lf 139103322218701) (lf 3359035)) (node (lf 14027071633) (lf 9224227824150620029082) (lf 15638003880) (lf 3457393)) (node (lf 4362346513) (lf 9445602264933595545776) (lf 811059) (lf 4362346513)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 141304291655872) (lf 10920940892388331913224))) (node (node (lf 13221568645) (lf 97318390276241) (lf 17114603743) (lf 3178821)) (node (lf 117108525670533) (lf 139101174472885) (lf 8389501035) (lf 3383707)) (node (lf 11476967587) (lf 112163609419908) (lf 8523833451) (lf 11476967587)) (node (lf 129204361732267) (lf 117112082825364) (lf 3178765) (lf 129204361732267))) (node (node (lf 110512261177481) (lf 1466531) (lf 6913024035) (lf 3293521)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 138554371817644) (lf 105565196386356)) (node (lf 2751766533) (lf 181426532859980) (lf 208915598884956) (lf 2751766533)) (node (lf 130303739125901) (lf 14967087323) (lf 3244315) (lf 130303739125901))) (node (node (lf 253969) (lf 1564857) (lf 1071984270166999238) (lf 3391845)) (node (lf 8117288054694580748428) (lf 1144019871287689390) (lf 7449944113) (lf 116561655005256)) (node (lf 56628003266595) (lf 15906513101) (lf 14093884496544902529086) (lf 56628003266595)) (node (lf 7449468967) (lf 68725987057741) (lf 3162411) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 121510330736797) (lf 3244351)) (node (lf 1220629) (lf 106115557187765) (lf 109412288176133265261609002) (lf 3252619)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 2056403) (lf 123705863938193)) (node (lf 8560081976655523119240) (lf 1522266157712302098) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 864788446912544912) (lf 12986944728738600452128) (lf 3211591)) (node (lf 116558702747780) (lf 103915996946589) (lf 893005) (lf 116558702215196)) (node (lf 8338730055520019054755) (lf 15503794375) (lf 16980599019) (lf 8338730055520019054755)) (node (lf 1053937981860438178) (lf 1728711) (lf 3162383) (lf 1053937981860438178))) (node (node (lf 24740957921293) (lf 169328347856916) (lf 128658297348258) (lf 3490133)) (node (lf 14631010459) (lf 11732696719620923834398) (lf 7449960551) (lf 126455917625396)) (node (lf 95119098552483) (lf 15705260236) (lf 139105067180221) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 14967070875) (lf 3490077) (lf 8707709976289488486564))) (node (node (lf 1425552) (lf 12953526453) (lf 1071983720075411622) (lf 3539301)) (node (lf 8117414157133615890572) (lf 175926223028272) (lf 13577299093589848621104) (lf 123159530176596)) (node (lf 11342766243) (lf 15906611405) (lf 141304358887615) (lf 11342766243)) (node (lf 11879702695) (lf 68725718556701) (lf 3326251) (lf 11879702695)))) (node (node (node (lf 1409392645) (lf 35737416572945) (lf 1826911) (lf 3350935)) (node (lf 46732801122323) (lf 103916399665325) (lf 16040943843) (lf 3375485)) (node (lf 123156108116112) (lf 4899512325) (lf 1728691) (lf 123156108116112)) (node (lf 1400875) (lf 1744981) (lf 3326211) (lf 1400875))) (node (node (lf 2751537157) (lf 3557187619) (lf 1153045214564941984) (lf 3195211)) (node (lf 270345) (lf 7084401006900703232156) (lf 7315497005) (lf 109962437656616)) (node (lf 2751766563) (lf 5436416009) (lf 17114816731) (lf 2751766563)) (node (lf 11068532859376786292772) (lf 696393) (lf 3293455) (lf 11068532859376786292772))) (node (node (lf 9887797121270329483268) (lf 101716973625493) (lf 1603340847549022244) (lf 3277149)) (node (lf 10477894764999764770828) (lf 140200686117051) (lf 8523735087) (lf 1523770)) (node (lf 95119098552453) (lf 7315529805) (lf 1153060609606910172) (lf 95119098552453)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3227943) (lf 8707709976289488437388))) (node (node (lf 5435957261) (lf 1531963) (lf 7047274537) (lf 3539303)) (node (lf 6375596059) (lf 175926222913568) (lf 1007735) (lf 2064508)) (node (lf 15503515811) (lf 1712209) (lf 1153061709118423230) (lf 15503515811)) (node (lf 12819226795) (lf 139103322218715) (lf 3522861) (lf 12819226795)))) (node (node (node (lf 4630814725) (lf 97318524526761) (lf 1576329145255452702) (lf 3473729)) (node (lf 5704687637) (lf 139100906021037) (lf 9224444023324234498218) (lf 3473789)) (node (lf 3422855203) (lf 117111747322053) (lf 8523849851) (lf 3422855203)) (node (lf 10994736874783114616866) (lf 12544200348022960848916) (lf 3514795) (lf 10994736874783114616866))) (node (node (lf 9740205152083120300036) (lf 1482931) (lf 1859683) (lf 3342667)) (node (lf 32437539397651) (lf 35738356244527) (lf 68726792233005) (lf 138549740404776)) (node (lf 24741763391493) (lf 114912455614601) (lf 9372081034554964132026) (lf 24741763391493)) (node (lf 11068532859376786243596) (lf 6241869907) (lf 3424537) (lf 11068532859376786243596))) (node (node (lf 95118293049477) (lf 828761849185206420) (lf 108203214782563847118798886) (lf 3408225)) (node (lf 86322065875085) (lf 12819325103) (lf 140203773452463) (lf 126456722931776)) (node (lf 810742502000967812) (lf 7315628109) (lf 1153060608667254972) (lf 810742502000967812)) (node (lf 4228259887) (lf 68725718605909) (lf 3408169) (lf 4228259887))) (node (node (lf 10805715081) (lf 105015911211163) (lf 7047028777) (lf 3342703)) (node (lf 4362346527) (lf 141300197744801) (lf 1007715) (lf 4362346527)) (node (lf 26940786663461) (lf 5436416017) (lf 141304359002305) (lf 26940786663461)) (node (lf 8781505959783715651750) (lf 139103053766813) (lf 3424565) (lf 8781505959783715651750))))) (node (node (node (node (lf 141839281831940) (lf 4362477615) (lf 123709890863261) (lf 3391803)) (node (lf 7674638256168252833928) (lf 9224227824150619963546) (lf 1925227) (lf 3482023)) (node (lf 6510092321) (lf 9445602264933595545760) (lf 679987) (lf 6510092321)) (node (lf 128105521225897) (lf 123709085524113) (lf 141304157438144) (lf 128105521225897))) (node (node (lf 10000375941) (lf 106114751766673) (lf 17114587355) (lf 3227973)) (node (lf 117110136348821) (lf 106115557073053) (lf 7315742765) (lf 3408255)) (node (lf 12013838499) (lf 116561924366468) (lf 8523833435) (lf 12013838499)) (node (lf 102815948431523) (lf 990909030104334484) (lf 3195149) (lf 102815948431523))) (node (node (lf 92368641532036) (lf 12550824099) (lf 15772475619) (lf 3227987)) (node (lf 10404369013426501148690) (lf 69823216705583) (lf 130307833036972) (lf 109963242962996)) (node (lf 29140078338053) (lf 1794253) (lf 1711436586065690716) (lf 29140078338053)) (node (lf 130304007577765) (lf 16846135515) (lf 3326235) (lf 130304007577765))) (node (node (lf 385041) (lf 1515687) (lf 1071984270166999206) (lf 3424613)) (node (lf 8117414157133615939732) (lf 1581121) (lf 7315529777) (lf 123158724870216)) (node (lf 1324083581899038754) (lf 14832738501) (lf 14093884496544902398014) (lf 1324083581899038754)) (node (lf 7449600047) (lf 68725987057693) (lf 3195179) (lf 7449600047)))) (node (node (node (lf 872488965) (lf 35737416605713) (lf 139103053717661) (lf 3277119)) (node (lf 1946329107) (lf 106115557187757) (lf 16040960235) (lf 3449251)) (node (lf 123708011454621) (lf 1613893) (lf 2056371) (lf 123708011454621)) (node (lf 8560118005452542083208) (lf 1745107) (lf 3227907) (lf 8560118005452542083208))) (node (node (lf 13221666949) (lf 864788446912512144) (lf 141302345375905) (lf 3227975)) (node (lf 116560313360516) (lf 139100905971885) (lf 892973) (lf 1277980)) (node (lf 1351717) (lf 15436677319) (lf 16980599003) (lf 1351717)) (node (lf 1053944579064430763) (lf 1827015) (lf 3211535) (lf 1053944579064430763))) (node (node (lf 24740957888517) (lf 1387137825643986964) (lf 1603340847951921220) (lf 3227993)) (node (lf 14631256219) (lf 11732696719070832476190) (lf 8523735147) (lf 1474612)) (node (lf 99517145063587) (lf 1679437) (lf 141304224653533) (lf 99517145063587)) (node (lf 8707655931444491223180) (lf 14698569883) (lf 3522845) (lf 8707655931444491223180))) (node (node (lf 1187857) (lf 12416622761) (lf 1908841) (lf 3359079)) (node (lf 2214846491) (lf 175926223028256) (lf 1657385143260282928) (lf 1736788)) (node (lf 127004935774371) (lf 14832738445) (lf 141304358756543) (lf 127004935774371)) (node (lf 12819243183) (lf 68725718491165) (lf 3391789) (lf 12819243183)))) (node (node (node (lf 2483134469) (lf 4362477609) (lf 69825498701915) (lf 3375425)) (node (lf 3557007381) (lf 103916399665309) (lf 16846282987) (lf 3391869)) (node (lf 123158188531856) (lf 5704884293) (lf 137454121795762) (lf 123158188531856)) (node (lf 32438747504683) (lf 6241820755) (lf 3350935) (lf 32438747504683))) (node (node (lf 2751602697) (lf 3557187603) (lf 9445746397716005126304) (lf 3244363)) (node (lf 153933775536136) (lf 9298023808194401632412) (lf 8389501005) (lf 116559507521576)) (node (lf 29140078338083) (lf 114912455614661) (lf 17114816699) (lf 29140078338083)) (node (lf 90673421184014633310388236) (lf 794697) (lf 3326223) (lf 90673421184014633310388236))) (node (node (lf 95117487743109) (lf 103915996881045) (lf 1603340847951675428) (lf 3293535)) (node (lf 10478164982626875818004) (lf 12953575599) (lf 13503584176538450182190) (lf 109964048269376)) (node (lf 99517145063557) (lf 5436448781) (lf 1153060609606910140) (lf 99517145063557)) (node (lf 1433647) (lf 53332555817045) (lf 3309863) (lf 1433647))) (node (node (lf 9731940489) (lf 11585104751532957909034) (lf 7047274537) (lf 3539307)) (node (lf 6375858207) (lf 141300197744829) (lf 974947) (lf 2080894)) (node (lf 15503581351) (lf 5436448841) (lf 1153061708313116862) (lf 15503581351)) (node (lf 16040452267) (lf 123709890977949) (lf 3457327) (lf 16040452267)))) (node (node (node (lf 9463472261) (lf 106114751783085) (lf 1576329145188302878) (lf 3506497)) (node (lf 29139004465157) (lf 139100906021021) (lf 1941613) (lf 3506557)) (node (lf 2886000675) (lf 112713432342661) (lf 8389615723) (lf 2886000675)) (node (lf 10994736881380318601250) (lf 121510330785941) (lf 3547567) (lf 10994736881380318601250))) (node (node (lf 92918464454789) (lf 12550840499) (lf 843875) (lf 3178833)) (node (lf 50031738724379) (lf 35738356244511) (lf 139104127639725) (lf 139649252048936)) (node (lf 3020234789) (lf 1044949476249747652) (lf 2072701) (lf 3020234789)) (node (lf 130304007577771) (lf 6241869851) (lf 3490073) (lf 130304007577771))) (node (node (lf 112711552966797) (lf 846776247694688404) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 121506572230805) (lf 17114325179) (lf 139654017663206) (lf 1572928)) (node (lf 810742502202318980) (lf 6241755149) (lf 2089087) (lf 810742502202318980)) (node (lf 7449485359) (lf 51133398294557) (lf 3424553) (lf 7449485359))) (node (node (lf 11879456905) (lf 138001528610971) (lf 7047028777) (lf 3375473)) (node (lf 4362346525) (lf 141300197728433) (lf 1007699) (lf 4362346525)) (node (lf 10920940892388331929636) (lf 6510223377) (lf 141304358772929) (lf 10920940892388331929636)) (node (lf 1450033) (lf 123709890928845) (lf 3473717) (lf 1450033))))) (node (node (node (node (lf 1335429) (lf 35737416605737) (lf 139103322218653) (lf 3440955)) (node (lf 1812111379) (lf 9224218816401005428890) (lf 7315742763) (lf 3539313)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 13651140118577370775602) (lf 53330676293649)) (node (lf 6789194545579406164104) (lf 123159329734800) (lf 3162371) (lf 6789194545579406164104))) (node (node (lf 11074117765) (lf 106114751733905) (lf 139653010940122) (lf 3342661)) (node (lf 117110136283269) (lf 139101174472877) (lf 68726792478765) (lf 3441023)) (node (lf 15235063971) (lf 1630279) (lf 8523833403) (lf 15235063971)) (node (lf 129204227498147) (lf 120960574849172) (lf 3244301) (lf 129204227498147))) (node (node (lf 109960827576452) (lf 1482805) (lf 15504007331) (lf 3342675)) (node (lf 120409073885339) (lf 69823216705567) (lf 138554371571884) (lf 116560312827956)) (node (lf 3557138469) (lf 1925325) (lf 208915598770268) (lf 3557138469)) (node (lf 130303739076749) (lf 14832853147) (lf 3391773) (lf 130303739076749))) (node (node (lf 148437157003280) (lf 1564839) (lf 1044962122311188646) (lf 3457381)) (node (lf 8117414157133615939724) (lf 35738356162593) (lf 1657385143260479568) (lf 1638472)) (node (lf 1324114368627269666) (lf 15906480325) (lf 14093884496544365527102) (lf 1324114368627269666)) (node (lf 91277957943850287122169894) (lf 68725718556749) (lf 3244331) (lf 91277957943850287122169894)))) (node (node (node (lf 2483101701) (lf 4362477613) (lf 139103053652125) (lf 3309887)) (node (lf 3556941843) (lf 106115557187741) (lf 15906726115) (lf 3187075)) (node (lf 123708011454609) (lf 5167980613) (lf 1859795) (lf 123708011454609)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 3252619) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 1466419) (lf 1153045214564942032) (lf 3342663)) (node (lf 2214764553) (lf 139100905971869) (lf 8389501005) (lf 98967321215016)) (node (lf 24741763391523) (lf 1646665) (lf 16980598971) (lf 24741763391523)) (node (lf 1053944579064422562) (lf 14899888326) (lf 3244303) (lf 1053944579064422562))) (node (node (lf 42334217805837) (lf 1387137825643986964) (lf 1603340847951921188) (lf 3359067)) (node (lf 1286173) (lf 12953575611) (lf 8523735143) (lf 138550545711156)) (node (lf 99517413499043) (lf 5436448837) (lf 141304224522429) (lf 99517413499043)) (node (lf 8707709976289488486540) (lf 16846119067) (lf 3359011) (lf 8707709976289488486540))) (node (node (lf 1140957193) (lf 12953526441) (lf 860263) (lf 3424615)) (node (lf 6375612447) (lf 1441187619047604256) (lf 1657385142991847472) (lf 1835104)) (node (lf 11745435815) (lf 15906480269) (lf 1153061709118554334) (lf 11745435815)) (node (lf 16040468655) (lf 105180088500219139439820828) (lf 3440941) (lf 16040468655)))) (node (node (node (lf 4630618117) (lf 3288670225) (lf 53332690034719) (lf 3408193)) (node (lf 5704491029) (lf 139100906021045) (lf 16040943787) (lf 3416479)) (node (lf 2617548835) (lf 5704818693) (lf 8523800679) (lf 2617548835)) (node (lf 32438613270563) (lf 6241820741) (lf 3449251) (lf 32438613270563))) (node (node (lf 4899086345) (lf 3959840803) (lf 1153045214564843680) (lf 3260747)) (node (lf 1269787) (lf 9298023808193998979228) (lf 8389500973) (lf 126455112319016)) (node (lf 3557072931) (lf 128106595147973) (lf 16846250171) (lf 3557072931)) (node (lf 11068532859376786292748) (lf 189122443116616) (lf 3490067) (lf 11068532859376786292748))) (node (node (lf 95118293082253) (lf 846777897163571364) (lf 1892455) (lf 3318163)) (node (lf 10478164982626875768844) (lf 17114341567) (lf 140203773485287) (lf 116561118134336)) (node (lf 99517413499013) (lf 7315497029) (lf 1153060609606779068) (lf 99517413499013)) (node (lf 3288719403) (lf 68725987057755) (lf 3326247) (lf 3288719403))) (node (node (lf 10805715085) (lf 11585104751532957909018) (lf 860233) (lf 3211631)) (node (lf 1318945) (lf 141300197744825) (lf 974931) (lf 1318945)) (node (lf 1035923583082487970) (lf 6510223437) (lf 1148555359906676926) (lf 1035923583082487970)) (node (lf 16040452263) (lf 139103053766869) (lf 3375413) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 106114751783081) (lf 15101321435) (lf 3522881)) (node (lf 46732801187861) (lf 106115557138605) (lf 893035) (lf 3539325)) (node (lf 87650737709102135901454371) (lf 117111478853765) (lf 8389615707) (lf 87650737709102135901454371)) (node (lf 96218878664867) (lf 120960574963908) (lf 3383707) (lf 96218878664867))) (node (node (lf 110510650499205) (lf 12148170915) (lf 876643) (lf 3211601)) (node (lf 50029859659795) (lf 69823350956091) (lf 139104127393965) (lf 102266124582956)) (node (lf 29139809902597) (lf 936859236700815496) (lf 1711436586065690716) (lf 29139809902597)) (node (lf 130303739125925) (lf 6376087579) (lf 3522841) (lf 130303739125925))) (node (node (lf 918820095555379332) (lf 846777897163456660) (lf 108203214782563297027211302) (lf 3514795)) (node (lf 121508719730843) (lf 140200551866543) (lf 131407344877742) (lf 138551351017536)) (node (lf 1368103) (lf 14027432133) (lf 69826438225983) (lf 1368103)) (node (lf 4228243499) (lf 68725718605853) (lf 3457321) (lf 4228243499))) (node (node (lf 14026940553) (lf 7010609527555859234970) (lf 128108608430249) (lf 3408241)) (node (lf 6509830173) (lf 141300197728417) (lf 1007667) (lf 6509830173)) (node (lf 10920940888539839889416) (lf 12396644407632368042000) (lf 141304224555201) (lf 10920940888539839889416)) (node (lf 35737416622125) (lf 139103322218709) (lf 3506485) (lf 35737416622125))))) (node (node (node (node (lf 1327236) (lf 26941055115281) (lf 139103053717709) (lf 3522875)) (node (lf 10109185075051814354963) (lf 9224227823600260169882) (lf 7449960491) (lf 3359091)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 2056419) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 3187075) (lf 8560118009301034123428))) (node (node (lf 13221601413) (lf 797232803100295312) (lf 1843297) (lf 3162439)) (node (lf 98966516703364) (lf 139101174472861) (lf 1024109) (lf 3539327)) (node (lf 11476983971) (lf 21878079559) (lf 17114833147) (lf 11476983971)) (node (lf 129205167038635) (lf 14967005383) (lf 3326221) (lf 129205167038635))) (node (node (lf 1155085) (lf 169328347856932) (lf 15772442787) (lf 3424597)) (node (lf 12483526811) (lf 11732417495893935505438) (lf 1957999) (lf 123157382692916)) (node (lf 3557072901) (lf 1925339) (lf 141304224768237) (lf 3557072901)) (node (lf 6936768500368374268044) (lf 16846151899) (lf 3440925) (lf 6936768500368374268044))) (node (node (lf 1433745) (lf 104465954128038) (lf 1071984270166769830) (lf 3506533)) (node (lf 8117414155484147122316) (lf 1441187619047604256) (lf 1657385143260479536) (lf 138551887888456)) (node (lf 96218610196643) (lf 13758931085) (lf 14093884494345342271550) (lf 96218610196643)) (node (lf 11879702699) (lf 51132995575837) (lf 3309867) (lf 11879702699)))) (node (node (node (lf 4630585349) (lf 3288702993) (lf 8265136760400524181660) (lf 3326271)) (node (lf 29139004465171) (lf 139101174472891) (lf 15906726059) (lf 3219847)) (node (lf 105563922071696) (lf 5704851525) (lf 1859763) (lf 105563922071696)) (node (lf 8560118009301034107016) (lf 1794259) (lf 3285391) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 3959857203) (lf 1013431976714698912) (lf 3162443)) (node (lf 270357) (lf 139100905906333) (lf 8389500973) (lf 105564391079976)) (node (lf 29139809902627) (lf 44535120437257) (lf 17114816747) (lf 29139809902627)) (node (lf 1417261) (lf 794709) (lf 3260687) (lf 1417261))) (node (node (lf 9887797112474236461060) (lf 169328347742228) (lf 1603338648525766692) (lf 3490139)) (node (lf 15944730714125) (lf 106115691405487) (lf 7449927727) (lf 139650057355316)) (node (lf 99517413531813) (lf 6241787981) (lf 139104127525053) (lf 99517413531813)) (node (lf 8707709974640019669132) (lf 9224371956933029675162) (lf 3211559) (lf 8707709974640019669132))) (node (node (lf 3288473613) (lf 105565532881064) (lf 7047274569) (lf 3457383)) (node (lf 4228112411) (lf 1441187619047604256) (lf 1657384043480219696) (lf 1884262)) (node (lf 15503532199) (lf 8707854109071898083468) (lf 1153061709118554302) (lf 15503532199)) (node (lf 11745452199) (lf 123709890978005) (lf 3457325) (lf 11745452199)))) (node (node (node (lf 4630683653) (lf 4362477585) (lf 69825498701855) (lf 3440961)) (node (lf 3556941829) (lf 103916399599773) (lf 16846250155) (lf 3441021)) (node (lf 2885984291) (lf 11953868503918762827780) (lf 2056315) (lf 2885984291)) (node (lf 58827831877675) (lf 6241820693) (lf 3482023) (lf 58827831877675))) (node (node (lf 4899282953) (lf 3959840787) (lf 1153045214430625952) (lf 3293515)) (node (lf 32437673631771) (lf 1564735) (lf 7315497005) (lf 1376296)) (node (lf 29140078370853) (lf 128107132035271) (lf 16846119099) (lf 29140078370853)) (node (lf 11068532857727317475340) (lf 1794139) (lf 3408153) (lf 11068532857727317475340))) (node (node (lf 112710479126669) (lf 846777897163571348) (lf 108203214782563847118798918) (lf 3342687)) (node (lf 103914654638235) (lf 140200686117039) (lf 140203773485231) (lf 123158187999296)) (node (lf 810742502202319010) (lf 5167947789) (lf 1139548160517701820) (lf 810742502202319010)) (node (lf 3288719399) (lf 53332555816989) (lf 3375401) (lf 3288719399))) (node (node (lf 11879456909) (lf 11585104749883086422042) (lf 860201) (lf 3285391)) (node (lf 2214846493) (lf 141300197744817) (lf 974899) (lf 2214846493)) (node (lf 1384489) (lf 6510223433) (lf 141304359002337) (lf 1384489)) (node (lf 16040583343) (lf 121510733455517) (lf 3391797) (lf 16040583343)))) (node (node (node (lf 11074084997) (lf 106114751766697) (lf 140202833862875) (lf 3547567)) (node (lf 99516339626117) (lf 106115557138589) (lf 8389501035) (lf 3359103)) (node (lf 11208532131) (lf 117111747289221) (lf 8389615675) (lf 11208532131)) (node (lf 102816082665643) (lf 120960574963860) (lf 3227913) (lf 102816082665643))) (node (node (lf 110512261111941) (lf 1532083) (lf 811043) (lf 3244369)) (node (lf 50031738740763) (lf 69823350956079) (lf 138554371817676) (lf 1409068)) (node (lf 3557105701) (lf 1044945627757707400) (lf 208915598884972) (lf 3557105701)) (node (lf 130304812884139) (lf 104576584825608357357961242) (lf 3195163) (lf 130304812884139))) (node (node (lf 918828891648401540) (lf 12819308711) (lf 131407277777123) (lf 3375461)) (node (lf 103914654638229) (lf 17114325167) (lf 139654017663150) (lf 139650862661696)) (node (lf 56627600613411) (lf 14832771277) (lf 14093884496544902529118) (lf 56627600613411)) (node (lf 7449468971) (lf 68725987057749) (lf 3522857) (lf 7449468971))) (node (node (lf 11879587985) (lf 9224227824150620029098) (lf 15638249672) (lf 3441009)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 811091) (lf 53330676293661)) (node (lf 10920940892388331929608) (lf 123709085556937) (lf 141304291885280) (lf 10920940892388331929608)) (node (lf 35737416622121) (lf 123709890928797) (lf 3522869) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19742d840878cba021a0f2c68303c9173634186808b6b1a0c33743bf8d420efa08ec6a1023912263398488877f19341df45b18c9e0efa1c4c643071116b63228388868318dc1a041e58be6079208ec5cd0239021e2da808680cb16c403245a98b5201922c8c5ad00c9000e2c8800290d315a424584de8f5b08fc3d6435d87f60d723dec2cd0f7920361c6880c8b9308fc2e4478b847a1e2a42fc2db10bd1e1e11e8786905307cc4144867870601a2432c4cd08761162431c42108612186011808290bf14cc2ba42c7846608c409e858a8507158427382010abe139c079821505060b1a42ec0990e3d216e1e480ca8b131624001485980760612303c61f0c0d180635086008edf01fc3b7485784de099a42ac5010899214e280824a8a0b1a842824851834609fa427c53504fd06960d281288bc70e0c21745bf88220eb2000c68f0b7e178c060800103310f0e1e183c10ae10dae1b4836b039921362a0884b8e42093a249c4930ae205b4424c50b04cd211e2108574908b05440c24841847e0a5c4204843847e210629a81a704fd086610c822100d120fe0648280907b13542b745af8a321502141c5af00c909f6141850b04f920ee1e183c5050120e612585dd02f520de0b682668bf314642fc435f86c60d7c19d483585a601a2419c8090b2a091a418c2250439124e2b985710a16124c133816f09b920be16f8068905b0224124482b89e611323dec23f051a0a022fcc5f90f7a1502414c4950351209e0a481a3038d20960d18128904701040c64821845e093240fc5190ac5161634685850005188e34486228b3f1a242cf481d888a144a40dc0930bed206603c801d0085205e10f8300902b147c409c3e30a8118e631c83408bef09242fb80b2902308ec148825a901f04fc23b81808cc31a54330480d87ea0f3a405c3ff0749202627e85010a861db6332844c8bbb1db42ee48078a7e201639e84ee90070bfc400c223043601a23ffc66508951dde29e86658eee1992345c4a70a7d16e634585b88b7b037c053459b8b3616f22d5c5ab00c91ff61b2839c8ff710ec22b47f98e1609323fbc0cb01c90d76284843706ba0e723fac05b039d165e2cb85dc8fe709ac3f8c16f04cd1f9e155814f0fcd1fbe13482548fdb00a405447eb86c20d7c2ac47138e2606022edc68b0bb51c4e38985da8c6718cc1a047e981f60baa3f3c26b04a91f9622987e38ece17623f0c5270de51f7e187847508a51f6e0ae87da8fbb084c17847db856e099a02bc05701c919460b48266827304e40c046358ca2163e1a0858f0c691f6628487c88faf07bc09381ac8b7719742dd47d583d601ec03445958bf217ec2ca85970d2e19942a184f908991a4e29f871705d1198633086930fa7113427c853e8fa3040c39f853e8f9b0fd43e6415b8132093a0abc157000a056a33bc065059616be2d786770c151f3e03f80688f9b0e341d147cb883a0e3c1d6469f8d3e1a842fa47c986320e72317c07f03da01a22c3c5870c5e0d023e3c43b08991f161bd84ee8f87146429f47c1845e09343dfc7210a7d1ef634586968acf122c26f81f703e609fa2b2c56709e215923ddc52504e51ee627b84fd0ac51ede27c84fd089e1ed638582468f6704fc36546478d16191a3d8c21f0f411ebe27e85408f5b01a42e4c19f0b911eae1c383d90731139626684e48e8715e43a146318c620d023d4c2910501172616c827e8b3316642e447a78aee1e9621085708f47052409447a1829206122cec59d0c0209d23cfc1a305091e76205879b87160e7a3ccc2cf00d11e5e14d85548f2b14341cf479386fe10da3c8c5290a560d223c7c40b054e15523c6c75905e11e2e1558789829a096a3c3c14d0efd171634a85c48f0b0bc43c1c759049d1e061b283630aa11dfe15582548efb149c2a842878a660a1a3bdc519096a14fa3bcc51f0a811dae0dc876b0a7d1dde341869882cf052410c816703111dd616a856e8ee7092c3b8c70b089d1dbe0f580688edb165c2fd45cb8b36172a3b5c6990bdf1a0c2f7421d843a01a23b4c67d0ecf1a543304765829609523b1c3e301a91d8619484648ebf18542f5c6950bd51d6e3ad85f88ebb0a8412b475b8d1617b238cc7190cc11d6637c86148eaf1a3c2f147558e321712331c68b0cc51d4e39782ec8ea308e412a474f8472096a3a6c4470a25133e26784c90e9701941a085ab0d1e18c23a4c61d05e11d1e1ff839e8e8b102c2aa47438a4e154a3a0c3fd073d1cfe38b82f08cb7197432d473d8e2a19f239dc7390cf51cbe397869e8cdb1a2c33647398d421a7a39bc52d0a251cd626684e68e6703ec17847318816155a397c6a10c2517fe2cd85fe8e5b0e2c1d645f78bee1a542db468787d21502282c6870a0916ce051825a8b2701942c985b28e5705141234729820e01a2393c10d00d11c9611785430e470924390c6fd0d2d19262cc86488e3f08bc124471d83a2073409081ac8e371c5c17547198d2a185238bc6150e2b1a54349466b8d4219aa389c68b0c2d1c4606a80d3009602e405b870f800601942c4868f0b55163606a80d300a202e42d2858b800616342c5470d889a1c2e2fd87098d061992383c22f048d18762cd861c8e0b0fd4381c40706911c0600183410b161a2431946ff87fa154237ec5950bf11bee28f853e8df31a542fb46f7821201a237ac20d05d1) (ReplayFast.packedGroup 6 0x5c423148d58426139c468853f0a8a0bc4174851b0a3a0f9407c81e30e95234e13b827301de0302468c2110c6b040417843ed8c6a0fb2467c3e5095a14f2098c43f0261233616a87a489c31ce430e856109c20ba209cc0310271232e07c82ea919304042c848c7806205040c048c5830204540bf48c3890e066245fc033117305940bf48b782060baa454c2bd1123084c174488f8fc2155243ac6810c6504c6098844c8fdf08e43f747f78b16226a3f6c0cd01511e2e11c826904ad16ee2dd861b05d51cd615080cd047209a412b87ed04a91c4607c82bb05d50f4e1c383d308260efa0e2c525082e0712308c525058613442b0405780ae1ada2f9c0991149159615e888a80af015c378454982aa05340034087800a02aa03bc5d102c9015e368805700ee1bac3658099010e1b6c109871f0f1a1be408186150dda0ba415b82bd11221bca043c0770dd60dbc2a486cb045e02642b282a5054e092435f86ab0bf604dc2cb847b010d174e26685150abd021e12485fb0b9a1c242f7813708ee12ac229844d09de081c04345658aca1b2a043c313087610fc04345658ab2126c11780990aaa21bc294852b0d7e21f41a481370bf60d2c2cb85ef0b9a203c23d81b108ee00cc0ca873509de021e043837d0c6e174a2a4c2090d7e0a944374439865211a21b7c3af0dd501de36586eb013201dc36d857d1175094605580e8846f127421e844c838b0b142b14087849617ec2e684e7107207840b2407784261c7c3c686f90206185437682e90aee0af4379405780ee1b4437581c50a5214ac3f0834900ae0a8415582ad0a921b6c35f86ab04260af43f486150c3217ac3b385cd08ee12ac09d84ef0372021c22940578dd61b4403b81c50a5214ac1a487e10a2e08e42ac886f09361afc11b86db04d2095c12a802900ad08de09d847704120af43c588730c2a185c2f587670bb606e40d88453089a05ec0ca8193002a14040b288750be6173c45486aa838b15542a882a105560ab424d86db0d7e1aac10980fb012a0bc430a86170c3217142f587670bb6173423b813b09ce081c0dc81b1089a05ec0f0804d032a065c21d81650e22173c1ed861e835b108c2b6407784721b4403b86db054209a42bc825704aa1bcc0148525035a14a4295834900af02a4134823910fe047c13388350196015a0d6c23904aa095c2ab80290152126c095823910fe049408f851304ce11dc15b8611075211a437788870876223c3514087808e0c2c1b8836e80ef1b44375821308ee01dc35f88b7095604ec30a86170c32186c2f587670bb617340dc81b1089a114c0bd84ef06a601c40ca81930a0213fc21d831502ca173c2d18589009e022c043407788ee084c17182390da21bac15581c50d5603ec17886130c2e1ce42ed83b10dca08dc28385090a521f842a382bd117201dc1948469098e16fc2b2407782ba05cc0b8817b035a04ac0e481cf00ee08aa11bc21301f60bc430c85cd0c2a1d9c3098601035e11dc2ab849b097612f42738349076e0ebc37685770de60af429284cb09a20e3c2898439089a112c0988141062618e42f48003033208dc13941c584a21b440e287f684a30aac12847f78dde0aac23b86eb0426155c24d88bf0f170af4266888b0e771cec27341c585560714128c5290a560d2402d87f6838b071415582390aae12ec25e878b0692094443f844502e204a428981c107960392460c3b10dc922fe37988bd8aee22ee1d786ec91731cbc37748b790e60bc415e8103116b1bcc459c5770dd922c63ac8246915f0af43f448ad812603ec3c648ab827e1c1a454c0b90b11229e0dc81b1009e065c2c385a081c3032c07047358ab2155424d87350fc1021e05c8086914b1c7c15e889e8f1b1e3438f48a3857a228638f8103113f1d6417545b58b6a17ea44ec1370f09226e15f82c10b21226621d84710899225e08182f0912b04ec226489389161372448c7e10f49223e3b3844c8ed31da4273488d884a0eb2445c525110d222613184648e5f149415e82e90e5e221e28a84cd0ac1221620984170e9511ee01b847b03011e2e3c5888381d20164003411d832a110408e4881806205f2103c207009206e20e2c787055621fc12b825d01d2142c0e2855690ff027c003487d8132092243dc23d029a095243cc3750e951186194846110ef14341d64875840a17cc17480b50c2a03942f58047037117ce10282e904ea17cc30a4873840a0ba2438c329067921be2aa85590a5214ac436c4bd069121ae0c9870e90d30824277480d841a13ba3e0c4d508c11ef61f180ff01a51eb614b8055038d1a86284839e8d2b080c24f874a8d1f068c42783488d1b14dc1e74287847e0b6c14346898486001a341c0c50a6e1ef2340c2310466162a339c36906ca0e8a337c23f05b61976299827e810700ec04146558a8a14fc1ee83eb0a3618ca329c2430509193e28483a08c9b14441d1464b8b1612cc3194645852e1eb2321c51f0f811906295880c8c2307dc43440038c22000a307c6110c1d17a630885e88bab18442ea45c38c22170a2d3c6110b4d0d0632a834080cb195403246378caa1902318c6550ca50e2634483888c571a2432545d18d121742313c6890c55187e34786308b131a3c2c445a38d1e168a2d4c68d0b51178634685e08c071a3431345df8c3e177a2f8c61f0be117ce34a86028b63)) (q (ReplayFast.packedGroup 6 0x1a2414b899504f60e7420480db0ca60d2213dc1a3052e090c002832106ca0d8c1b387f5039a04943b780e504f6144a358c1a3000a1a2414b88510d1e14b4327840900b60224051839d06160d943fa81cd025605240fd88010da61ac435c86e70d9a11dc48585d90df21d9c42946b18d861ab435884750dba1c2c12746c388ee1f942ec890b13661b0a3f2c7670dbb129c22946d38da61b743578479094e1f9423d49cf863210241ce49cd805a001a4afc95f0491272e04980fb0f0927262a983690aa91ebe37c87150f5e09224e3c23b04ad1e7e04d86808d130a5c06285370d121e7a4e2c2150402221232ec2d10cb9270e2668768911f101444749c182861a024dfc22f133926f625a813b0ed526ee19b872c8b3b02d42ce49438bbe0602329c5350ca524f629b80c50501213e247884e8fab0c243ea8302927317fc49f47e38df21c541278247127a250a09ec267025207c4170412f827a04bc2c547df8fc61f7a412c243088a0524412468d818a1a323d8c26d0f611d0623b8938898b0e2c3a044c189820d142624935842e24d23b0c26d0ec126e6286890e843b09b410e47c788e61f1a4c6c17700ad1a3e121868e823b08d408e4523844226321e9c52307a51f0622187c092d714d44b54883852e220a0bac12702e926de25d8552936b1c842a249b3894e1eda4d8c38b0dd526be21d846f089925de1d5833c844b08944bb4859844a21624d6c0a1000d21161668844931b054442c4845847e099a3b0c8310ec11ec610f87b1000e00fc42247b18ca226343d849ab831a061c4c7c149000d1d860b7847d0ec2143c0b7847d131d26a633686a51115269e11f816d05b2099a487c39d121e0e7a4d2c145095625fa40bc2a5102d250e24f8942934700840c247f9895605143fc897e93430eec13a499f85b61e924cec1450499266e278853e9333265c2888258932f052c0a9800692570e841cf830b07a224ac225499587420e7c1b183208453061c0c58228932705b416f826691db129c4768980831b061c00f818c831f088401d8151031d1946120865093230154072498f84ce06344c6c041106924be0b78463125e099a4c5c515099a129c236895309ce0adc33d82670cd6057422c438586c20e124a9c519094e254a3b2c23d0ec9262625388f091fb172c47e49878a5a08ec14a828086470d941914951894e25444c04985851a260e39482fe867f0ca419f4981894e25fe21d846d089925ee253851912f525f628a886492f714f44bcc515099a1a443358459887611b422c49778082063a4bac29505421b4415e86da92e7107c2988570913f227c12746e38dc60ec4374418b830e01ec0c5497181920a12409c51910251ea611d87a892df1be438a824709fa150a4b6c38b07fa23ea233c47d08cd25ae29b834892d30aa42d94967827e08cc046824a92cb133422c49638eda1dea4a2c3dd128925860a284b5048e257e27e853e90a70e741cf830b0112214c227495d8b0a188418b477187fa0e7c1ce808906161dc412741db8ba216420ebc1db03ae11624adc135028e1a042c4808f049125661238501089d18ee09f84528c07180c31d44678652119a317c2d5060618bc180495789f6150a4aac5ff1275129628d84a50a7d254e236894892a319943e1404580ce01124a7c5ff026a091a34ac217095a1a524a0c249128215024a6c0a30e8d1cee39d8560929702240594949910e133439d49478e2a17624a2c51d0a81250e2a0853f06b20f54319494181120f441cf493f849e091c49ec0970d0124ee2d585910b121a0404682489273129c09f880f0bb21be43b3885590aa091a3e3c4a7027e1f1a402c8050a89235623b88d48f6f04fc22987b711d924de23b813f02f524ce18583a2893f127c499493584061a543a589338a3614fa498c4d109961d2a497c56903ee0b8229cc343068a111429c8512900f129c23a8806858f0924163824e8ff711b428a84cd0ff5219623688648fbb040c3ee492d8a321a2a495c6650a8924a614e87ee924f10ec4774457910e13e422b49258b5216840274923857e080c177492187160e7248fc4430a2524761fa839e8abf148c2af487986f621e244cc13f1131246e3ac8248923312ac27346bd90de1af248bc093049d087648b8835043a0c0248bc107044a0c222eec5dd08f524560a2824e8e93114c3a48668922714142fa49118c2e16e4059490f8056001a486c61705cd242e109847a8e271c4c178490984d60962483c511073d2416294851285db083425782ed0e2e14fa480c1ef1201240e0a3824a90a3090c4284901824e06a247fc14f04760a4412a48fd81a6035407780510b4616aa47dc39d073e00ac190486790ce10da47cc3ef083e10c2327c64f06c61a8247bc0930491237e25188de91eb090400348f388421cb239fc73f0a8923c63e1873d09cd2356253813f02b617ec37c86fd0b9a185434b88d491df170c25a88ed8e121a6429f48eb894e04fc29f8721048d23a642e87210ef1170e25a8894818309cc13a84850182170c31c48e7895e0824403473384261cca07bc0b701ee034a267c4ef09ce0dec1ba84ce91cb0f7c28f810304261cfc2a046e386521b8a471c2050fa123861a6863291bf10f444a48dd80aa03a2075c2bb01d60baa46dc51f0d0d03ae075827483ff07fc15f82e891b31d5c2d548d7888a) (ReplayFast.packedGroup 6 0x1b2419488888ed31b943a9c3b30dd91d461d986e48e1b00a4003470b89e613dc09f8477094e1c3412541578dd6055c45d46dd88ee11320abc6dd0de2055c36d857d0e161afc15286e28e17026427b8137049617ec38486e789e612ac23b88948dc721bc20083f106921b7e29489b68dbb13dc43e86d98dfa1a5c496433b93661f0a0f8c31b06fe0cea0abc6cf02ae1bc206fc4c512da00ac1b2878106ba029c06f855882af1b7436c82e302ee14542ad82450dda1bbc36f86eb136213141ce802b04de001c0538241088a05c428982670a5214ac29682e1069204f40f881eb06ca0d9c0ab82af03991b86262802b06520c6400387cb0692090422289048dbf13dc43e86fd0c2e17ec2cb817705c6091413788a90dbe08fc36846df842624dc3ed88908dbb1b7437884050d5613dc049891b0e651b7637686d98206084c09f86d48daf040c10986d487831bbc4d886eb0dca0ca4364872d111a0f1c1e08513073a0e7c01588f48dab13dc45882f08d9f13c427b88ea8d9b1bac355840b0de11b26222850d06521cb444683c113711b1e2e8889a820b0414362c21705e11b0e046809700051a561dd8694895b12b42a246c18f3e093a0edc1db02c91aee40c833c8d7314b42ab46b5857a1d4c44546b1895a0eec380468f826e093a344c29504ad198618583a48cbb21dc23444db82a2008c0e8445984ca11a21efc2bd05d50946135875084571ed422641f98eb606c20e1c7170f8504963858706815b0834043c4ab134a11b43b4407f934e01a2021c2e90e2e1dea002c1c3052e068c35882430cde209c13d865d056e2144283808703f600140a681cf0252126c0ae807f008619ec33586ef0de6145422c407f89ce010e37784cd0de500160928297034619bc3588043068a136c344808703f6197415b88510a2e209c13d80db0d1e00141ef83d103f219842a0869d0bfe177c12780ad030100160d18297000a1ac433788270086021c06d834509b61a2432e82b710a2141c121812b039e08ac1b4807f04a11a3e35d89d10d690f7e0fd853b0d72001405581f901ea03a20fcc3df03f1198636486cf094e10e64e1897e87bf0bc41b5c6150e2a1a2a0fcc6d90dbe10e43604087852e068c35880430cba0adc1a2866f09b61a2441381250a76036c0e3836b0256047c0a686b903f2021c07480f50dee0f7c36a83af0dad0f7e0d181c7029a04ac0e6849b04261cfc33083df139e1b12330c1a3038e053409581cd0936273c363465d852e1ac40d188270cde010c1a2812504f6136c344865d029a071c0e781fb09361bcc28c89490ddd197632e84a70cc1197614b812b038e07ec32e86c30dc1198629d86b90cc21a3a344c2cd0d111a3e42986d88d13068c14b86b11002071c0a6811f00860dac06d800503f21ca4128465d83f61b3221cc4a713ad010e14b86b10346001434488270d1e0adc092824308721b7435788010cba010c0e386bb0d6a04ac37346dd8d62068c14b86dd029a071c4008243034600143448349088e1b740a68129052e1a3c35881c703f610e409282430cde05c412f86df13161b6236ec6b1034610e436e86e1852e04ac0e38801027e1b0236ec439052e0014344868f056e04940d186e103861b7436c46e1800a1a2414b82cd0d1d10e60028689052e1ac4413868f024a10e40e1853b03461b84095866f0d711b8615b81a3038e07ec33786cc8d871b8436189530d9d1b8609f86c88dbb19bc4294439838600143448349052e1a3c092853b0872084c0d18297088e090c0a681290cde097c379898b0ddd10e63d987f4870b11dc0a083150db908ae0e3812903d208aa191c5fb0dfa1c2434b87d2838705ac35b8125052e068c121844502e204a419181c3070a07ec095866f008620944e98438870b0c8c121844502e205ac24088d708ca07b44ea83a90a250c8e12181a3088a05c4094814d052e19bc021816b0d6207341c284810646235a1c2c2970346090c2228171025205340b586b1039a19bc021832908d20c8e2b389d503ee215a167c48b0871010e06d86b10346001434482971002071c0a68043059a1a3c055836b01d1010e14b80050d12068c400816b0d62036c0e68323048619740858729020e10941c28043059e214428486e10dc60eb2370c3af076621c437049cf88ee068c33082b710a2145c29f88eb0d2e140433189ce90571a5c2808663089920963378477094e14d44218499056e131c41284e70a3219f439d8767105504960028689024a194c37849d788ee270c44c45bf8cd61ce43fd85d3064a16fa092c1250de1275629a853309bd274e0f684de824b0a5c0d186b1039a14b40e7824304fe1dbc06d8005029a04941284569866a11a2092c29703461ac40e688010a5a073c121827f024a00143448405081a0d2424c85530ad2160203bc0771135209636f866188ee2244330861482d705ac41249d183f613344c448278432209a4e7c1cd038e126c095844c9367129c37847f5856e0b6c3fa48538dce1b7c36186ce8feb1bcc37786e70de11f9629687448dcf146444386a30ece260235cc6b90d76254435a46d387fe10ba366c6bb12a61ad2361c8910c2a1d9c3e340db8716036a358c0050d12016c02a83490a6a1912329c4bd06c712ec1a440db800a1a2412180db139e0d2422385350a2509ee23b846d0d69036e35881a3000a))) (q (q (ReplayFast.packedGroup 6 0x4f212bc76504ae1c3412a47a38a52247a3d0c0a30f391e3e05280068ee704d42c4476d89b20b7c2ba474d888a11a2393c52f107912c6258804d03711c2e3b6853e8daf14c421185748b7b23d4003817104cd06b629881ac8ae70a642a944f58a4608843d0800687f71d341a4433f87f60d22195c773061e1ffa0eac2bd0da1037e0ea833f0656037c379857b0dae108416a826d0ae215cc285852f13261372122c381069107560ea86f109ee0914375870b10f9091639381d58db60cfc06f86f30842091427a84f109ee149c2bb85bd0f4a1bac15b82db05be20bc04c887d0da201ac2fa85fd0dfa18042cc86490c2e09d413983b10dca0e0c21a842d01ea1bdc1e8840107e20b9c35583990692075407b80bb0626120c3a547478a4e15dc2b646d78dae1c9c375832b0ee20cfa393c6f107220cfc27b874704921c2e37e86970ee51c0e26a83488daf0cfc3d1832b048a16f40f886cf91821baa317c4d5088611a2232c44513710fe62bb888e86bf15e4293862e867f0cfc413421d854e08721aec3f9081a0d2219fc33f06ba1e8c37686ef06be1d4416a832b0de209b427884f7136623b44cd81450d3a1afc2ff87b1049205b404986ab0e520a8c401435f86561bbc13682d509ee15e429386cf102e1aac35f80930ff10cfe3d186ed06561d440b7838b065211f41d684650f82108c2228007067e0d221aec35f0dde0d7436b8089071614ec27989b308da24aa36bc53b09e213dc12486d58dfa1a5c364c9b30a7d0f1e4a7869c86bf1e8c376835d06561d441c584f7065211f41d687c108461dcc1a4869d06320d7c2ff882d07490d761e386db0f461bc437785270dda0e444d886f10206037c12284f309ee1e7c236835d04921afc2fe85fb0dfa166432d87090c2e0bc408282eb04061b241ce839f0fb60c2c225849b0aae0abc05346c98de20e441e886cd080e0fd4069834901de120c33b85930176195c20dc41b10f210a21e3c6f10f460cac3b4838b065211f41d687c108461c0c1e3435d828a083436a432b8d6e1b5c364878f0f460cac16a857b12e61e94297834907f60d72195c6d70f460b5436487a30dae15ec4b9878f08421e942b9852f06920cac1aec6eb01321c2a195c509084215ec1ae832b09b21c9a195c3ad085a0dfc195479387f61e4a3c7c6c90dae037c37986f10af6149c46646cf8af21e3a364c6ed075e1bac36b86c90d9e1bc2364c0df0de6091427b879f0f66092c2fd870909e611dc373844d0d921afa438c007063f102418f48578aaa27241fa83488b7b15dc2de483b8646091a2dec52708420e2c1fe84c50fb615542de84308daf1b5c37886cf0d6d1d1e37589b10e8d1b5e36d86b70dae1e8c12285270aee1ecc41d86eb01321e9415b885690cf10041f8834890af13dc12586fd0c2e17ec2cb8213101e02c4173485390de1afa41dc4f309ee1bfc123849b0bf61c2436e482786de1bb23fac533047e144a36bc6b7048a1b6c37687b30dad1e8e06f86f28ee713c434547458dee219a317c62f0ee91ba63f087448d531ba420286a88e871bf434b868a8dc3083444b46c989360a943a146b187fe218a19fc03f06360cfa18fc0a1063e0e92330c83b0691055e330845081bf145437781570d6e1ac40f886e50762145437781570d6e05bc06f86f10ee61ac412284f309ee1bac4d887470d921b6c370869d0d2e17fc331824d133a04ac35f821f1356061423589b31256112c00e830b014e0ffc1ce46c98d621bac4d8874702ae1adc06f86f1084e13c427b82490bea1bf436486010c2e1a5c36888af0b5e1f0c24f82bd06b226841f6477382ae1adc28a86ef0d6207c437283b101be1bc40ab86b704da1b6c35884f109ee1bac4d88747049217d437e86c90c02185c34b86d107be1c442d787c3057a04041ac827304ea0ba424283bb03aa1d2a3a3c08901261d1c35546c98de2145437786fd0d2e16bc1e887db0ef61afc0b580068d63037c37886ed0d921b4435886db02ae1adc2ad86e10d3a17fc38f80930d561dcc35f84f70e551dce151857f04391b8619d86f08d6313c427b810311460af41ef8097011a184c30a86010df21c541398275048e16bc3e18117090a1ac2364c5150dde055c35b816f0d92037c37886ed09e213dc11f884504ce1b6c15b83af116e1bac4d886150df21c544a046c98dda145437781570d6e156c1d786eb0dda0ecc372847d0d91037e06f81570d6e145437786e10ee323040f8c16f08fa0ca43e58465088611141a481f1000d1b8645d80df8a76145437781570d6e05bc2ad824509e61bac4d886e1065a1fd41fe839d0fb61dcc0038241088a144c29680df0afa24bc09e846b02561dc23b9c1570d6e09b436d86eb13621fd41fe87db0f3e156c28a853b0dc21bbc0b784f109ee1dcc36882bd0e3e17d437e86010c2e09cc37a81910d7e001c12084450f451dce1fe839d065a14b44b6836508ea1dcc2ab8145104b0a6435f4819804220c40c247e585361f923fac6ed0dd6156c28a853b07661b823edc39d00560e7a3cfc08901261e7435546b985321ae21e3c39f073a00ac18c88f5000e0d2422283c70a25055e27884f711d6156c28a81570dc21bc423b82450f660e444d887730f030ff43a946e18de20e444d886ef0dca0f041fe86e1073917e62fc82468ee713cc27b879b073a022418587728d93) (ReplayFast.packedGroup 6 0xf42ad80770a2a1bbc0c5801f0da213dc11c81770a760e4435587e90762184c30a86e50c021d9c19487bb03221b9c35f82ab0dc6152412d80a90056008c03f81cf0a96015a03fc42b0d75007e11c801e807b062c45d821300ee14ec1c8807f007a1b4429281a90d5610144c680f50dee0bbc0b986130e72158c2b08411098e2304194865c8353062c03f803d0da2149411c821300ee1fa41d886130c2e1b9439c85db0652158c2b08411098e11841d6846b0a1a11a40ae826302f604ac09d877f0d7d00f603f88bb047201dc2ad801f8a5a0a5400f82d900d206a435584050dee155c0f5849b0ace07dc01e86e502761f7a01ec383065210bc3e58469059e11140038349063600f44bb41f784be05c443f868883530b6429680cd07621b9419487cb12e206a42ab84010692110c24a8458835314b42b3848f069212f4480874d035101fe10986ef00fe1cbc368407f8dde062c45d807f05b201a40358077052a109c10989c10d7e07dc3558949080a1bdc46e41f788e6133410980fb07620bbc309861908ae1734193860304a101fe03f807683d71aac35f894911b9062e15e86d103160adc45d80770ab6007e14a82390a5a09fc4c381eb0d56101449e85570936213c2b3834906a20d841b286bf120204ec3ef86e5065211a419e8445000e21fc00f874e83d703341d886e506521f2c064418b857a1b4403b82b700ff084c14a852d130e08e437789c10d7e214442185490892001c12d888d013e0e3a03bc0b101be1b2c058851509e6156c17182390de21bbc03b86b702de09ac133899700fe04f4170800703ee07ac233818d13661b94235832a80ff09ac0b7807f031611f4460407781621bc410980770da20af417486150e2a26cc4cd4077816213c437889dd00ee05fc3e0c6bf129216c62a4881080ef02c4378851500ed0e1e1c385b0859f110c167471b84122702360c297112910e623684388ba3037c3e044e1852a24ba22bc51508ad1036036894086cf0014441435d855e0d721a8c2af0819009e1b3802686771bd430a86f91229024604882330491094627384ed06a20df2076c5ff0b961b0412480d100261a02058c6f1067602c449685190d221a7439c861d103e158417580ed09a2094219dc2c1057e02c419d82518d3a18742ff85d08163138438d817f01621b2c35f86ab029e0aa41284895800a24f413f819f034e001c37b88950691138627080b0912b01644ed44e1857a0adc0bb86cb0da208ec13587f1022a1bba13dc69109c21a720bfc20d008502c637886b704f6084c28c89b308ee01dc0bf80b084f71bc422a827b10cb13344c4821302291a361f9868c8d8f1234224469f8d3e2172362c0f9136917460ad887d028e04d4340893b11221b1208ac4cd094e14643e1895113861a4410b82030cd61ce44328561022a1b1a0b1c5d102c521de11d89708f2f10143cb45d7827e11dc04c82130bae17642ed87390df21d9c4b3824b09fa1404118856110ee162c268890d112303e4464475987060dfc4b586448e7722443ac815a8bab231445c40b18e760bbc26880f9020202c444a83d90a7905fe10984770c32173427786150ece04c430b85db0a321cec26880b10a7a0f6446784cb1176109c1d886390c3e175431e88bf06f902c623b82130d3a1a5c30e85df0cc60bbc09880f9020202c40ed817e8fbf1f7c4854077894e084c28c853f0d3a187417888d10d2e198c2ef82bf08ee04c4058807702fd2446109891f05d1213608088d1006624423d5c09907b21eac42649df86fa13aa3d5c09907b2150434e86970bfe191c43e87ab00321a0243ac715093e21d238dc0fb0e35270623989c093bb1ccc38bc7170d0d276e20180e88d8f1b1c0b1482d8472099c4cb8257105a0ab417080a903d6276600e818493ab26e412e49d18ca2001a4e7c20d1231272e1ec8540938713342368988907f24041a38535107d270609d84ab087126e64cb86b6936b04042d549a78d6e1b7c35f482d847620b24d0c87f0d55252635f89490d5526560f9871c92b7007405449538472253e4cb82589293001443f494180162492497c239125d1d56178875501a51f9e11d827e8d7b155429686bc8dbf08e43f3435d90de1b7c1ae492f84d6095a3cbc52d0f2d24ae44d806b00d10e2634083890a09247e30a871512591c6e1f4871a923b184c30a87390df21ee412548758df21ebc12483d910e9246e0a289ca9227217415e86fd0c2e1bd2482c87d1382056a407c0b1101d103620688d9897a155a466c72b096a26d222bc4cd0cd61ce422b48b7871a2472406c5ab0b22256c3604133826616221bbc47509560ddc40648b182a20622454c4cd010d036e06d82970a2214241c6800704fe0c7c0d383488e6f11141218736914703fc1f1871a871f0e3c064445b864a116a43bc14110ed1c6e38d85ae804f009c190489d840a010a344c23b0d11225628c88cf1261223611d8736911300140034877862a113a41ec995005a0e82056c4cd015915ce35f82990ae612ec42b47c1845e1f02115c4fd09f208aa3c1c1370f0621ca2e1c43b08e2170a416c29504a90d561aa895c8fff1ec41ef4219829208640c247c192261c1a2b9c52d0ae505d60f781748dd30abc374419991b20662360c6c1048d1ec63ac87068e1b081444e415384b2054c4ca413d84d605bc11c84450296)) (q (ReplayFast.packedGroup 6 0x8bc29282bd004e0b1c12488a50d5617d407a859d01c9049e01a86cf01da1b943a9852d07160ff42ab839d06ca25b2076c0570d96049c07686d0824f1da401a829b0d9e0e2c02b83fd0316131202bc6e500ae1d4a08ac525016e105c3dc827480af045401a80010dd626c44a686ab07fa0e74487855b12da009c1a283650aae141c29686d1057a1fa4309873911161bbc02b86bf0f0e05340e781d1024e274c23181830901015e01a8115000226c4375894d0d560ff41ce896d06ca155c29686d1057a1fa43728475041a015c49786b6822b00d436783fd0716243c1ce830b006a0ab435582950da225d43f486130e720aac35f855b05c6222c03b86ef027a1ada060c2bd018103b615e8035058e1aac15786bf018305143d886f4816326b41b340a9841a246a022c3b10dd5010e13580a312a500d637287530dca1bc401a86d1008602a436588c10dd6156c171804481530af400f83df0e220ba408084a704a2080c3e18147026a255434e404584d608e412b838b12a6253405282b313a2001c0b482e1008a0862021c0350da2109c37886e50d6e010c23c82bd0a321b2c3d9801f045e0ec408a82c70e0e05d438881ff05d220ec2fa85d10942180421f80c104e5010e01a86d1057a1bc444e86bf0dca00dc11c88c10dd60c8417586150c2e1c542dc85af07a20e2c4a5839e806b02a437886e50ab604bc365803503d61aac05886ef07621bac02181a90d7d010e3bd814500861a740fe82cf0c3a232a058c1eb0d5610ec23780ed0d7e00141d886eb1362075201ac0a9025e1b2c06f86f10dca0adc0a986bf03f21bbc0b58007006a1aac0fb80b1063e1baa01ac00901f6024c128813504c616dc05980350db20c320fcc6f1015204bc36581f90dc909be3558211800a21c40fb41f981be11bc43241f7852e08fc420893d069107ae13c81f681db05140764153857e0b043bd81450d3a0b3c30e85ff05e224fc448412f8de21464135812f00021bac4d8894d11fe1aac35f80fb05d904be135823f0dca0adc4e883b10dd626c4052815281531adc37886e5025e227435f80a90d961ecc1d881f70dd626c40f586aa825f08fc37286b7006e11e417182b7057e02a413786cb0f66099c0fc815d042205f444d85d90df204ba054c23f0dca1adc37883b101521baa0f7c13b03dd02a60cc80a90d5604ac14985b2864303ec18dc6ab0a9225a200fc01f058f03ec04988a4803f08bc15e80df0a32184c30a86010e721be438a8275103e1c7c3e1877901e20ef4046801e825f24fc097808d058d036e15b82bd01b61b42186c2c1057e24ea167c77b04161a7449c859084c704d40a3826284f304d40a380fb01260bac30a82638df21c5412487c3093e2514119864a84bf085c1bc880684a3129c23a87c3105620ea0fcc713030222442ec86f9127d036e06d81ea83ef03ec049889e83df081438941eb800a07561ff890e8387028c4cc894c83530e2c1ff89210fb6001c19088f5000a14e20ccc4a703861cca0c5c7db014d05d6281883b0bf212841dc83ec822b11e418684b30f6d042625a88e281db12d44b140a9894e02a448540c387de0cfa060c20504220662054c9470f8501fe155854904b501de23b813b095621cc38c845280af12ac09d86150c2e18643b385db0b9a114c0c0832f09dd00f628a8114803f0d64060400388e2249a000c01f01be00f400186d110ba17cc2928913045e17d407d80f90c021ce43dd82750c2215842b183bd0d8a132c000403d83aa000e00180df003f007c3654003807a000c00f8077072222ec36586ab013201fc02b833b0d7d015e202829b0a5a191402b810900aa088407280e904f202ac01487ac80ff01dc45d80030d56101400f86cb013200f429686b704261e0c35f87b307621b9403f82ef123a10443228759021210ba03fc01f0d9600f435b82130bae203a01ec2b7000601dc296801f11761b2c3558099053608fc13f8191007a01fc02b86bf028a12ac0fc824e80af0a6c11f893d0a5a191400286c11086088402b407f853608fc49e852d03f6083435f80050d82210c02bc00710da136a01ec6cb056e0b8c35b826f04261ecc23b826702ba05d40f788390b7a01a41188233001201ac3fb4003807a025400f83910d96209c02b86130c2a1ce437c824909fa000c44387710ddd000e00f86cb012a015c30a86f9049208c428084fd045a02440ad85c50c3a03ec03b852d04e20adc03f86bf053209fc1408191016a0344069801307ce0f6c001863909961274244407f8582024404a80fb120a170444d804901a203541ed80c280af03ec17580fb05e2085c44d8095003e1b2c07d80770a5a08fc15b820d0d7e0a6414080b501da19c431388bb007a0ec4372832703e21fec377403d807a007c36586b70f661cea01ec07f0c2a1be402b801f012a03ec03b852d0d961adc01e82c70b9224aa03fc7330d6d015e00f809501f601dc14c803d8d961adc38686be80571adc3b2887f13a9007e03b8239003e1adc135802b0d5603ec01186df0d7e08342ad839105c60bbc3098739007a05bc4168952807b09ac11c86ef11161b4414a825680570ab412b4023857a1384368401f9176062c01e85150dde156c10980770a760e4400f8023080a263407a82ef0c2a1d9c01586e70d7d00ae37b8173055a08e42a4825b10fe11140ce81288047) (ReplayFast.packedGroup 6 0x4201842f01ea049c10b82f10f1a185436882cb0df2191430489050d7d049e04c80010b2219dc28f885d0f1a1eac37e81098d2e24d204fc0130d9501861a4834b0e95004e00086f300261b4404f80610dda239435b4061813e004c36882bb05720184297853108420d2435b851713ba1aac201821306960ec4372837f085e03d417886150e2a009c2a0849f072e21343a5409f856e0184285826b132619440bb80130da20ae429785310a760b8c03489d1069201ac4dc825700120d2c12c8089013e268415980fb11b60fa40d788fd0d3903b624f80350e9624d431a406180c2030e00086f280c3004c15b86d10a3e018435580fb012a236c1f4869d0c3a172c06a8047117608e421380c301b61ccc35b814f0fe609ac4c9806909ba088424584950395018645d86d10a3e03b415484270a76018410989b30a7e1cf406040ed8a3e030e35f842701b6131c257820d0a7e1a642e684e7018611dc35b40c384721fcc23686ee8183036c26384e708ee018635b89b904d6097404f89d080730f240644013807203ec3e0803905ca040c08080f901f6000425782710cee07740608027094a00d430f85870c7a168400985eb0cfa0182009c1b50362004c02740c183ba078c257869d0d3217c42e681b5036213ac0098353009e168c31e806187620182037c5330de5018e414856e80c3018c0f189de807301841f4803900de12bc39f4061807201bc17886150e2a009c25280c1095e14fc28b800105e218542f5823b056e030c13f8191036a06c400982710c72169c3078061009d036e42386ec81870a4c35540c187ca12e439f406180c60184165406f841a00e615b87c100de185401c81d905e101be04a80ac807309c43e083e9012a0adc00080ad0c2a0bc401c869d0b96034c06a80ef00de19da01cc001056e1f0404a80ad0c2a0bc42db83b10d0e145c27d851b04260fa4013809504e20adc35f87a9006a02d406985c70c8e0e642c786330c16167c16580610166003c01c40ad87d2171438a80d30d0e02d428b87a90d7d015e28e83d9070d00d61f284ac804f14744e54023846a06543dd401f847a1e22000c01f0ab60b8c01186ab004e000435f858106b9000601386ed0206007c00080230d56156c17180350d9605143ff86d10b021f9201ac0230d56007c3d08000804f007c29d80010722008c36686ab004e00d402b86cb01be030c2ab80ad0d7e036c0b5835109761b441a48525045e22dc044871f0bea180439c82750ac602d42088640815b007c00080230d56015c36580ad01821bbc368838b0e6e0752061c01f05360abc36880c10d7d015e013801f000200d429d839100461b343558239055a028c49785b30aae202c3ca86b70256126c1858319063a01fc003847708a6130c35f811f0cc6122c33f81470dde15a446b402381f6008c02b86cb01262294368801f0a5a00042ad82e30b0202a42b940779242243c18c879107f5015e00f80010ab60b8c2c080570d7e0aac43784070e0a1e444db40578dda156c0008391004e0cb402b892f0dc21adc30c84770b9a051c1e040578ab6007c01e80fb00020e44013832d052a1b4435a83c08047007c00083fd01f6033401186cb012602a445286bf0da21ae425d84bd06920e340c588b68047007c011803d842608344d34023804608e4013801f000200d41fe80fb05de18642e6803d0d7e0aac36f85570d6e126c25d84bd08ee0d24273838d099a243c40e86ee807b03ec01182ef0c2a17ac30987390472009c00f8001006a0ff41c8803d0da2159437784651362144a01ec4ab019a0a5449786b7027601dc0d8830b03220e741c68876806b0ff428487c90f21008e11c8001003e0adc15e80c312ea008c36886bf0d6e14b410684ab02761ccc13f8615032217ac0d8401f806a1bb408180010de2146401e86cb01da1afc02b82eb1146185400f86ab0fc61b4400287b304220b64003826500d21adc130852280af1bc401e86cb01da1afc00080350dda0adc15e813d04de1b4201ec03d0d7e08e437880350dda000402b88a30635015e01e86bf00021bc415b82bd0da2084414881750d5500f637880350dda040c28c82ed0de200d4376851902121adc11c82b7007900d637880350d9603b435f800100ae07ac355816b0da2007c17482eb01da080c3628757024d05ae1ff8211000a0b644d686f706cd015e37880350d9603b435f8001056e0af4368821100ae1aaa01ac16b0d7e1bc40bf86d103061adc49782a90d5600d445741838de200040b586bf018624420bfc16b0d7e1bc414887c102eb24bc0cc86b68187009c15b82bd0da20a4442180c302ea21442848537029905d63c785b082d71bc43bd869d0c3a00040b5889d05d61adc07d826b03861aaa0b5c2390de21dec34e861d0002146415b82bd0da205ac35b803d8fe600f4377416b840a26f4178804701ea03ec35580a307fe0a4c074400180021baa09ec2bf0582040c09e4153912e1d7c0d8414d873a0c641a44147899a273a09ec813012604bc34e8147026a18742ff85cb1276225c0378762825f204c049884a824f08bc28c80df094e1a2c348827b0c021ce441d87bb0ac204d446140ed82a605fa02bc5190d161a742ff861d01f607ac17889230582085c40640358a4a0daa013c6e50ea600d436780ed098a02241c583fd073a015c36581270da2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7a054c0130dd60adc04386cb05c615bc2b887a508461bb410886d10a3e0ae415d80a90112025c04680b10e4e125424584d70dde01a402a8221039604ac47640b18da208bc28f83490812016c058806b018716ac2c483c70d1502c608980e081531c7c03a878d0dfa0f841ea8108810b08bc28f82eb0c26185430086f90e2a09cc13a871f0e0e1de429f8117090a02141dd80970c95021e00986eb125e08e4135814f055209643558089014a03ec00381690ca20adc10c802f0b7602ca03bc9b710ad00f61ff8005016100d601a86ab0d7e1adc043803d00ee15dc37680130dd60b8c497854d047209ac4c9892f071624841cf87db121e094c4e88169076615ac11486e5066a1cb201ec0350d561afc01e807781521b2a01ec6bf006a1adc00986eb010e00f4376823904d6264c49782950da21aac03b8089129d01de37086190b9a18542e2820d00261bac1c580fb07661b94255807707a21c143aa80f70f4602ec09686ee80ef0e2c29385130efa119403b8893035900f611c86b704d6264c29384210dfe00f44498746810f004c375838b0d5603ec35f82e30de2083425782f10c2a1be438a854507a2021c365809312bd021e497826b121e0acc16d865080eb1de4390871e8087051409289a4806b1adc35f8043095601d436580350dda051404386d10e0e1bf430b86e0810f0a6c3378191041a054a01ac14500261bac2058527019a156c2bb86ff006a126c36887070bf61bf42f787090b9a185c106897f037206c437781970326021c07a80f90202164c33c84d301861b943c988f90e8a0d2416f8726818711d422984e9069a0c44492408785ce0adc2b789730e4e13641a486f706c210da03ac2ad125d010e35f86b70ab61bc402186cb096a051406180750a2e14cc04386d08187051425a80130dd60f441ff840907ee25bc37683490c2a196408180c30906225c17588cd0a8a082c0fe867701de03cc27e85010a061a4434e8697077e10a42ff8663127e238422840758d6e1afc37880430d96051425a80130dd601d408180eb0bf61bf438486970a7e12942a284fd09f214741f084510c660c2c31183b3074a0c5c044800f0bed03ae0a284b500261bac3958961049e140434b80890cc6055a03ac6bf0de2010c3658145096a01d406ec6d10a3e021e3df870680eb1bc402186cb00260b6c37686bf096a1bac066838b0842036c03a8167098e030404380f50dde10bc3b684d5048a01a2061c22f0a3e14fc3e886910d3a082c0fe86010c3a17fc075871f0e0e16ac04b808d0265030639f82f10c2a186438a85cd0a7e127c275851d069e0fb2021c01300861baa056c145135d02460a288ec80eb107c346404d89f21b72009c013018500ae253873e804f037417540138056009c45d8095002603ec17586150e2a15dc37883e911b615143d786d1095e1b2c16d80ac807b1adc11c816f007a219c3be86df0fe620bc21084c3070210b201ec4d50f4618bc1d3856c805722ec000802700561f8401e83b101da1b944178329070610843e5842d0ada1004381403d8002009c01587e1012a03ec06680130dde0ec407686e505be0b6c417838308421b44035856d086a10b426384dd091612543b7807507a2120c2a9803d05ce185430c85c50df203dc0b180d510ba02e405d86cb05561afc026804b0e961c040c9816103c900f6171803d04260ac435b81cb02a2263a015c0fb00261bc401585170a3e267c368402b8e2e0baa013c027117a00ac45d403585360b6c093402b8d5600ac000802707f21e5c15786d110ba1bf430b80130d7e083417380f5080a218a015c6cb117600040138577021e1aaa013c6f100561b2c3558099004e185437c871502b6217401a86d110ea00240a188890d7d009e00982eb05d21bd407c82030d7e009c44886fd127e024443e885d0232162c3688009111100ae01586f100261aac14986d10a3e0aa435f820d095e1a4a015c6f111761aac0158013084e084c17486150c321c542e680c10da2147c36440c18d5614cc16d89b3018100ae35b826b0055059e10686be82c703ec04a80d28027004c0614147880204f625e877c81db0ebc076412d88da133a093c56f0aaa0f0c4e4855309160d2208ec49503e61372087c2ad111d004e00982b700020ebc37887e101db1e9c37640d788ee04ec0bd409f825a057c08e405780a6072a009c0c31176027c00985330da20ae415d80ec8027027c00988d50d6d004e15b842701b6131c210817707621b940f886ef00260d1c26b8495021e015c15d86d1047e09fc14380d70191043e04f8099056e076415c86d1047e09fc14380d70d5603ec1f482f101bb1ebc30a40d781ae03742f1806880af027c02b80ed90ba1bf4013c697004e03b202bc09f084e0004368867705960a1c08082170c12183405a82f10c4e18c430d83270832015c09e401388420ec437281f1024e1bbc0bb84c7013e004c29d82b705c60d2426e83b70f96074c03381f503e607b4192813d05761b4411f827f050e03141e2810f056a10bc19b833902ce22c4003413d81be000407686fd0cda21f442e850104620b2c22e81630c1103b630b869701d9049e15b8343068a0dfc26e81d300ce07cc09382bb0da208fc13f82870192037406b842e824f0d2c1a1809f013204f435580c901f60a1c09386d1042e1e3209ec34b0132) (ReplayFast.packedGroup 6 0x190c403876b00220dcc1bc8924801f04fc11588ab045e17d42fd86010b2e17bc3848027036206e431d80d9001e064c206806d0576229c05f8274844308842aa412182422732129c09304a509be11c851284d70c5c311863284cb17fc410426381321baa11ac1d30469097e086883484af057401a40a7819a029a129c209026e1774347425190020c22126c3cb079a144a122c1f1021a08320a5c26b029605a43288835106201040c2423d871623ea11ac1e90ab105360a6822983b21552054c5250151030629280c0801b0b6c00640f184da03c2110c1d90d510866213857e8223109c0884217884e103a108c4270849083621a86ec841710bc376420388661bb20ffc4310dd907f621686ec83f310dc376410d821a1bb20fbc41d0dd907d61f986ec83e70fc437641f187061bb20f6c4210dd907ae20186ec83d3100437641e586fe1bb20f1c3ff0dd9077620286ec83b30ff437641d58af61bb2085c10b0dd9074e2be86ec829b1424294852b0299073e3f286d08397043c1a8836283870a743c5404d8ece01320dec4a708ee04fc06b41b58a3e06d20adc15b094e11dc2ca41b5845e23aa0ccc809033103b6187839909fe03b20d6c239121106a611c826904b1030e1a6831701860df20cec83f022d06662ca824c83170c3c23c84530cce198c324869712ae0e620c4c9cd07410536382814c830727344d14023804602da0c0c2ff0a9a0c1a084c147021105fe18181e90f9d00160d1800512e105ee296811682eb0a5403b411d88aa04720b9c455112505c622a86c682df1fcc377416b8fe21bba0b3c7a30ddd058e39386ee82c31d84377415782e61bba0a9c1710ddd053e19486ee828f1114377414382de1bba09ec47d0ddd04e622a84dc826711a4377412d88c61bba093c4430ddd049622a847e8247025c4814119826e245a08bc2cd047e09fa08ac37b042a13ba089c2a5136d043e157873082130904289410581be0e22080c51d07aa14f207cc4af10d103ce104813881e320c418440ef858a0452028c7150ece04ec02840ed894e11d422540eb826e0824126875b0371031e1f180c681c303842e140b78a4a09d43dd80b7017221aa070c4b50eed036e18b819b0bd2189206cc4b703720d5c22940d7907608ac280870a81a319942e140c7895e1512061c6230c7d0306162827501e2158a059c2a10fdd02c6117872a815f03fc17840a9858609cc0ef8560810f093433185010db902161a18347098501de296855480c7082406b4057896a1bea028c4b50fa500f608f812304cd00d611c826904cd009e09f8180801b14cc0318286801700d435b8027001600f436580130dd61e7c36580130dd6014436885770dda228436580130dd6014436885770dda040c2ad82b90576003402b83d10e0a120c3c6871f042e17f42c985990cb6195c06980bb0835015e2bb805680eb0334063405780261bac1c5839f00261bb408186cb0dd60144368800d019a004c375838b0315003615b86eb0716149c29d86ab0d9a0abc2ab84bb0ca6003436b878d03f60e7c4d680d90482052440e81c7033a1372028c38b0a4e0a6416d85c90cde1fd442188510e0a1ae42248653037a06ec0b786d7000e01a422f803b031100f600586b70dbe00d2006c4230c81002e01382e30b06002c37880350d6e021c36580130dd6003407a80fb01f21aac01e86d1015e02a2006c00b0de200d435b80870d96021417586d10c2a14cc11f82db0df21c54006808901261b04355400d8de2092427e86c880171bc401a86b7010e1b2c00986eb001603d407d810305ca1aac376803d0da2147c006808907fe23cc21083a50da60dc419988070dc90036378851f0daa1c7a005c6f1006a1adc04386cb001614cc298852f0da20d2428b80130dd602c4044864e8017009c1718583006a1adc37880870d96015c049800d0da2109c15b855b01b6131c005400d8e3e0aec03a878d0dfa0fac1ee81088017109c04386cb035e09c4378800d0d3a251424f86850126004c4d9868b0a8a195427e83eb0c5617dc12486390bfa169c2cc83b500160cc4275400b8406085c33b80ef01a2002c028400d812618742ff859b0b960bc412782490166080c10b82310466003433b858501de168406980d107d6014202bc6f1010e1b2c00986eb0d56015c04b808d0d56109c15b86f10dd6036c0b589b3098e1b44060851f045e0ae415d82170185015e0b586d10a3e02c2013c0130dd61adc01a855b004e149c36f86e900ee1b2c355829901261b4407086ed114200d435b802700261bac15b85270ae215bc1c5842301d612ec24a84d7092201a4289822111ea054402b40eb8e0a04f41a440e18a4e01dc14c855b0dd2051c37f84bb0692107c0638640804f004c37580e1004d02a6117851f0e3e01d42fa86fd0c02185c34b827505d21a5429f4027806a1adc05486f1010e1b2c04286d10a660b6c2b882db00261bac10884210d561bb404983e3004d02a600986eb0152038607a80fb02061aac35886ec81531bc404386cb01521aac04980e10a2e14cc05886d081c30adc2ad85710f4a104437683e30f5e01d430a8659020a0bc4214820309c619dc2a280ef0d3a172c3de40a980261bac37880870d9602a428b85330a6214bc3688349045e0ae415d84090fb21b940588097011a26cc12f84750b561dcc41d40b18e86)) (q (ReplayFast.packedGroup 6 0xf8c04986d10ef21a4434e866b0bfe20841d9812b0dca089418e846b067a10ec22d400d80d609b416a89d100121b2c00681af054a0a8c145818f00a61bc435586d10126019c2498307082207b407a83e3102a1a7434d85ff0b96196c410842906ea04d2033c1d505fa205407e83e301061a6c1b8865b076610a437284111375003613682d50d9605a40b686bf001a15e40ea86f100ce2614368851f0121019e35f86f10d961aac06386970cc62692006c6bf04da0b543658493060e108c39480c90d560034033406180da0c1a00cc6f30d6e0044022801b004200f4375815d04da01043788079054a018440b82ff0716274436586b7004205b400d87290d56024c008816902ba0064116897d0b6a092200cc151054a09b400c82230a8e05c4289407982ba05b401e80410de21bac136806100f20a9c4c1407980f208fc296828f033901e635f86cb0d56019e368809305310106379803f92f224b201ec6cb02da057404c803f0de2019c37983af00da00f404686d100f20a8c020407980f21bc2046c26d059a261403cc6ab07d225ea01ec26d007a0bfa033c16d00ce0ebc0ea406785aa09b418383af00d900fe0b6826d007e1b441668078807f0e440b6826d00ce0b542bc85270eea00fc10e817302720d141a382170ef9019e0b68067056e09b403cc3af007f023403440218d6e006c008807900421bac01f8097056e0b5416686d100cf1b2c379869f111500fe03c80210d96098c37586b7003609b40228011118223d411f86d1007e06140a8804185321afa010c0790d6e006c13680450022008437880610082025c12088f50306019c0c0840b0222076204bc26d04cd01061368061012e01040c282670a22090447a89cd00520e8204bc26d04ce144447a8859005220f2046c10d03a60c1a030c6cb059a1b4416a86f30a4a20d415b86f100c21a9c35185ff0c0e1d9c4d286bf045e09d405a808d11ee1aaa046c2a50816041c4c8402180f21adc00d80450022008401ec2d50de6146416686d10a76018435187150d91008601e86bf04da099c28888f502a2061400e80210741018615b82d511161bca01ec6cb0722037c136843b096a2114368822f0a3e00f432f86690cc6180428285ff0d2e26fc2a18093012e02341dc81050b5a1704361819511a500f63658145087606bc13680ad089a1b942358187031a018401e815880f326e403c407d8de20a840784079803608e435b826d008a061403c8259005e21fc4ad407980361adc022801104da061c0a5812480e70da43fe40458d6e20c400d402f8f1e06b2008c01100370a6c36d40118d6e006c35f81610dca00bc26080450716004438287fd09850046418829504da050c294848d02ce09bc11688f50022019c01689a280231b2c0a2826d0a9e00441af86f280cf23d4326802913b1018613688351062208a017c6b700360a540a1804500e600bc11c816f035a0b4c05280070716051c0948109092e06aa017c01b0d7e0a54368826d02861b2c0a2806102d6144447a802f0de2019c40c83a3011209ea017c14304da1b2c0a2806102d6142c14a86d1045e01e42ab8551054e0bec0e981850d5603f4017881a80f31b2c0a282950da208bc008870500f21bca039c6b7008a006c35f82950da209b40a1812b00e600d40b586510d9608b428888f5139a00a41d180110de6019c378870500f315e40b1406787a211d425585950e0d004625587810de2004434887c280231ce4300855b0da21b2c06f847509561bc40338323133a02a4060820f01260042039c12b0d6e011400d86bf1372018614a86d105aa1bcc41a806b056e11d425586cb01be08bc033807300c217d2039c0b10d95018629286010e7209cc13a80a9018215842b18191032e02d42638411077a19040308529024e1262033c6cb0da208bc06f86f30de20ac43e1827b087e1a4404b808d0c021ce42c580a90182164200dc2950da209b40a1821f00ce20d401a816b0d9608b447a8151030a006c03981d1054a0a8c37889b300f901ce1368067106a05ac47a821f028605440c2801b003a0abc01a86cb0a2208b409e86e5052a1b4424d80730de208ac0658079054601f635580930e461bea03cc49b038e123c37d83490d2e0da433986470cc6039c375826301da0fa43554073855e04f437282a5076603c2033c2af027a1b9410f826d0286019c29188f504ce0b5400384f50292051c0d2807900e601f409484df02660ea41d582b3037e1f5410c86530a8e152c12683ce843312fc10c836904150ace0e882f307660832158c6f11366113433286fa855f087c136814313550a6e000800b0de504d609a858c807314cc16d823f04fe0a0401c811d0aea217c29787d6853308bc3fc427b8d961b4437889b30c850886296822081e309b40e980f104f5035e25a80d6852b09b40a188448447088c02981d08283050444040d7828a035a00cc835106e01a200bc019002e093a149c1d90aa1030e2e6870908a6030c277428786e207e205bc24500d1005639c86010a3212ac09d820908ee239c47789bd0dce237c09880d908a623c428084ff00e2184400a80c11262249405b80b907ba15741df40f1906a043407840b9817202ec380427b90620c0213cc995039908ae1a18347097d02fe166829104d22004180406d821a01a2013c51f0e49004628f84ab028a) (ReplayFast.packedGroup 6 0x3c402e806881f71adc08d86db024a03ec0d381e30722055437887e1116a063a0aac4ab08ee081409d81ef05e200cc01b803101861862092c11b0db6069c0f18477094e1ccc30a87670e2a014434587d30df6145c09586d102aa06bc0928210834f1b6c00986ea82d706bc0b5411b843e1abc005811b034e1ab210fc6db043e1bc436d81bd0d96004c0d386ea835b028c0d6421f8fc222d40ee81e3039b07342aa416d80de033209bc26d026e03040c2826d00da05b44248182843b03dc0e7827e843707441c5879b003202842958109000d033612180cc83db031402a80e50f32052e0a5827c832f03dc0cb41e983ba07a20c1c1a503d904a60c1825f0251085e15080a90041080e1508020838f071c02d80e8828f028c4e341379062085a010c0c1004104a61808303028e01b2093c0a30f1502c6101885b01c901760378137016100960948127004a017210cc23903c5085e0608185060d02c6058827e8267155c2948132841f0744107421182d61e3a107c0a30f3507f609881da83ef1bf4331885483eb0514419410f821e01a20f6c0c1038107ae060819683d3072c2ac41e380161b2a0d3c0a3034d015602a80e4827304fc3da863a819b03c409c8005018a0a12039c38b00e608f202ec0cd00b9039607286aa81cf039c35540e381c61aaa076c0ed0d5507760ee86aa83c307ac35541d583ea1aaa02ac0550d55016602c86aa814302843554107820e1aaa0e8c40b0d55073e14686aa839b0ab435541cb854e1aaa0e4c29f0d55016e02d86aa838f102435540c5818a1aaa0e1c55b09bd07062b886f2832f15bc379418583aa1bca09bc2dd0de5043e16b86f281ef0b4437940c185aa1bca054c5790de5029629786f2802b241c00a408188ee029203cc477015101de28a807880c3019c030401787220882007c26901810016121800480170004379807700261bac29380f7032e126c459800b002e081423b80810d56003c0e7408180021bcc00580f700ee004c375801704a6020437240f7820600043798077002e002c10281370f0a022400986eb0f3a0004379800b00ee005c355809301ed01de37880010de606f4005401780261bac293818507ea0004379800b002e043c0b786ab03861b4200bc0010de6002c0c283f503821b444128077002e22ca0e0c49b00021bcc0058391115604fc2fd86fd0c2e23442cb82130fba11dc48588c7018506160e081850da21aac00086f30016070e10988ac838320940c68349000206ee0dd86f2831b101c0c640d581a6035402580b8804309a40108034837f108c37940f181e21aaa0ddc2db02b106be16d86f2803f144400f41ad920e007a0a7c14f067900fe49686970cc6262c01f897e81d303a435541ab80d609fa029c0530d95037636587b3025e1aac34180dc81070e34295826e80530a8428780830eba00a412a412d82ae04b20d3c10b0f3506960f686f28347099c0ab8068834309841824199887a128c226411b8d5e004c35940a381461aaa088c1110d5502460f980908217078c35540ff87d202740cc40f781fe1c32057c209026e12c2045c10b0d55018e10480af0c32173430b85db0c2a1d9c2f585c5002604ec23b84ab06ee231c06c845300c602a40d88207062e078408d84870c42257413585e10b52022c1eb80f70335067e45586d0833b057c1824165840205920cbc8b30525005e09f84770206004c10987dd0e26185401b86f9002d0136253813b0099063e0568228809b084c3ee87d1009a1852090c64d003f007c090825a8057084c01541218242001a089c529022500fe0bc803e810b06bc042403b835e00ea030c0610d7d063646c86be831309e435f40bf817e1afa0c3c1c30d7d001600286be830b072c35f410f821e1afa0c1c2510d7d060643d86be8227044c35f401f803e1afa0bfc6530d7d01fe03f86be82e7152435f416f8d721afa0b5c8510d7d05a649486be82c706bc480416190061afa0afc8010d7d056642186be82ab204435f41518b921afa02ac0550d7d05360d086be8297070435f414983761afa0a3c21b0d7d050e0d386be827b06bc261405980b21afa09cc1a30d7d017e0d7805e826b06bc11341338e3a1afa094c1cd0d7d016e02d86be824f072435f412585221afa090c1550d7d044615186be81e30a5c35f40ed85521afa064c29d0d7d0306166884505120082059c9a912f902c60cf86be815b0aac35f40a98412246200cc55b003102962558868812f053c099409183ee07fa046c1f303d20d22041c147000d02060ec892103da22cc396833303f901f6147803880f311040af896480d70a2c35f4067854a1afa030c55502261c12029c09312290116209855e8083083c3e2403d828a114a01dc507024e154c4e484c28073074c0a6402f83a61562010c17f0601006e1c58188802f1d9c123895910aa08c4119801706a900660a782110e59005635083a5024209fa008c92d0d221a7434b85f10cc60052006c6b70022006c006802f0de60064010812b12a201f2010c01b004200bc006815d002202cc02086f08033003435b8019004100be00d800d0d6e0b54022826d004205b401c801982d226e4017836e801b1adc010801b008a004401e86eb001a006201cc1d500c100360b6806904da0b544e886cb01be05b40ae803b001a0d7c17f86f10e5201b404086ab0072))) (q (q (ReplayFast.packedGroup 6 0x81c1c2813100f206c406c819909a2066c2f285e70b1618dc0328341017a0f4c1be400b8006000436d86f100160a8400a8039003e09a4014808300310056001800f00021b6c378873500170034378800f065a000c00086db0d96002c1c8801500fa1b44049822f08ee082409d84ab104203ac2fd804b0092030a00ac32d001e0034365800b072211dc104813b0de2000c00086db09560084368828f0a5a045c0c881b10bda17ac33180150cfa04c431d809b011e02041ba895c8043082436580031152003c06f8477027612ac117809300a620e40fb80eb0bf6181435280490e1203bc30881fc8017003c365800d041204ec378800300021b6c25586eb013a00542f681b10322002c010800f013a12ac09d8209002a17b40dc804b0362081c3028003045e20840c98195004617ec162859703b624da005c209027612ac36586eb013a00542f681b10322000c00086db00160086368828f02f5005637e8086801f000c00086db0042022c007802b0216003400881bd0da21b2c0e7823b0146051c12d80e9002a0bd4016402b8006000436d80210116003c375802b039200340bb871b00221b4401a8845059a054c0ab82ff134204d403d825d03e227340a740358dd600ac001800104d21b6a015c003001e146425586cb028a1a2c34e86970d3217c433185cd001a082423b83850262237c07c807900221dac0d880d909a201c4027819b0bc21682010c003001e000436d836f001a004436881cf037a049c365400f8006000436d8021001e1bc40e58038801f000c00086db0042022c37881cb03a607740f4800d001e07340ba879103ca009e1b68054801f000c00086db03a607a404281dd0396022c25586cb004e098c00786d1045e03ac02380cb01c9003e0e581d3007607a4001852d059a08fc08b800f109e079c0b181c3012d009e23b8209000612ac26688990cc619fc14384e880430dbc00186f1001a1c6c10d401f80061c6c00640138c5218b430f85930a42105c2e9400b828a226400582650cd1002e047809b045e000c29281451132197c3348601013e17c4009858b040e064c01182c50b21000e005801f000605cc0b440038d9600ac01080030016007c04980fd07c6129c2a2869d0bfe172c06980b5004e0924368822d00de03dc035828080630284003402b801a008400f800b00060ebc0da86d102da01bc08886eb047e06ec026805d0692041c00380a1038d008601086f1003e002c05487e100c1008637583af0005007e006820908ee12ac09d801f00160b8c001802b00420f8c063805110122014348869d0d2e19f41ba86010be2198c03c81b10dba08dc09881df09f213fc26986750cf21d5c30f860f033602ec13a83bf082a0b22010c0210016072400f80c1006a054c4d0878a8057002c01586f10042080c005402b81521bc2010c02b001a1b2c01086f100060f8c25a847703e90086365802b001a051400184ab08ee03f41d9809300a607dc2fd85c70bda165c38480af01e604c401e88df00420ebc368826b07ae0352010c00b0fc202a41478021032d00ae00686cb000600ac37883af0061010629d80408057002c3f080a9039600aa020c6cd0aa9007e021801f0016000c006813b08e21bc44d985c300c6082433486630be2177c34b867f00ae040403c804109de1b44264837501ee038431c81910b4e06cc079804e80c703440634043803e085c005401f8d96003400f847101ae1bc200fc00d0d96007c4d286690bfe046200fc00b003e1b2a015c02103d5007e3f080a900861b440f5823f023a0872009c1b7019e09da005c0690d6e1b6c001802b003e018c36d80130dd6002c10786ca803f1b6c109847700261bac015800b0d961f8400180ad016226c4137801f00fe155c0bf8171037e05ac03a83ce80ff002c36582190e0a111c3c7807e803f1b6c00586cb00261bac10c80ad02061f8400f8557093605fc1c681090f1e04843a7830b02561d2200fc0ad0e0a059c1cd801e816302b40e881ac809b06bc058402b8d6e1bc436d804d00060f8c081802a809b1b6c001804d00261bac00586cb014603b40b9874e81630314140405f9266113a02ac1dd0161000e00187e101e206140c140378d6e1b2c12986e48043154c4e4848b0279000e07881370005006e42d8054801f022c0e78304800703c40c280b70d6e1bc40108037001e1b4428f800301e2030401a81530f1e006c0d4403780be02dc3788021096a1adc1c886cb006e014a070c28900de1f9a010c6f1016e0e4402f89b30d6e03c40c280210f661b2c049824f006f17ec38488990d6e11dc36587b3012620cc12783dd07d617ec2cb87090c7604c411b861f0b9e00dc135814102ca231a01bc03708f605940be40b780be03c40c286b70de21bac1f480fb012a03fc09d84b503161b94060800f006a1b4428f80e102ae069405b40ff80be1bc437580fb01e20614010c0c9004103ee35b80a58d9604fc23b84a701fd017e0788185021e0292016c1f9120e0e940f881e504b600b402f40a5814a0e4407d86cb0d6e1bc4018c4b5028a11dc10481f503ee1d042f68033006e00c40dc835b009e16943118681062e04e2087c1c90041029607886eb0762029437240fb81e2022c0c2811101820672052c1a501160614122820d03fe043c0f281d5038202941a440f181f601a60bb800c80bb) (ReplayFast.packedGroup 5 0x1b6c00e800b001a006c00280070d961ecc0ad4007800e02fa002c0030026000436d801b04e2003401285190a760074045800b02220f441ec83e5000a02244a486cb0f660e541c989b308ee18ec33485ff0496140401180090155008e23b8003089a198c33f865f01be1ce4282823104661c0426582828037009400e86d10036008c47486ca8047000c00086db001604440b987ee80371b4400680250006007400d86cb01321b6438f401b87a21b4429d800300021b6c045800b022209a44d980230cbe19ec00d8477000613344c084e703f605e417f82b70165008e005800300021b6c1e886d10046006e00d88c080471ce43358003111625f415b8256803709a411c808b0222006c01140078116044411d8949000a07840ea83490a6a050c0d5817305ea0972002c0e901c6016c02c80c5069200140034025803a002c00180010db6022c37881d303d202440bf401d804a007400680a50006000436d82cd047e0fa4005806b04d221140ae897b0045009600180010db6002c00e806b0de2074c2968027059a045c036830502b20524046802e803b003401280a5004a0034001801300021b6c00580c900520ec4372823904d204a401f802302e60be417b883504ba07c43f6801d10c100a6012853b13650096368800d0006000436d800b005204fc0cf822f0bfa17ec2cc8709004a1bc403381d308ee04e42268131087a00ac18a8313012a03d41ca80b901a50096005800300021b6c24d86f100ce074c017823503e60094015c00300021b6c005812902be0682012c00300021b6c005806d021a057c012814d069100a636580c90de2074c089808d10a5009e2968150803720d40f8801b0415008e0b0810d0345004e00180170016004c36580218192061c13481810f1d007e266865f0cc61ce433f8282802700340de800b0de2019c0e98012800b14d4002401780021b6a009c1d910a5004621d8003099a25fc21c865f0cc619ac39c867f0ff6075c02284e5064e0dd41bd8012801f0e2c00c83f5116e1f6c053400b8006000436d800f0016003400886d1002e1b2c14482690f161fbc422811f0f1d005e0058015837a0032005c00f0016000c00086db0de2005c0e981d9002a0a840398558802b000c00086db001e1bc400b8015001a05dc0058036802f002c3a8401583a60e440e5808b03d2010400b87910fd6009a007c6cf0017003c19684ab0006002c28c868b0d3a1a5c34c85f10cc6173400a8391001a04ec1048477002204c403c89bd0362237c22980d909a2012c06d40158016000c28c800f0d161a642e686970cc61a742f88691065a12ac375800d0276082423b801111ce)) (q (ReplayFast.packedGroup 4 0x1b440cf85250b7e17d2004c00b0006005c01080150d95001e0058003002e0084365800d027e001c000812f0de20ecc00486e4801f002c001801700ce08fc166852d02de05640c686608013002c00180170042001c0078000800f000c00b800b0222000400180130012074401080190d9608bc06f800d08ee1ecc003801b12fe275c32f86690402085433587390bfe01dc0e2812312ce1c3a00dc43b08ee037c11780030002126c2ab8509003a071400d401d8d4e1a8c2ff8767003a092a00dc49d0952000c26684770a4a000430885d3008a2714442887909da00cc4a18684800f002c00980090042003423b81d10222214c36580df003208bc00185250002001400d849b02fe151c1db838d021200c43e6830b0c76197c33486630e7217fc2ef867f038a18440918967000e04542c48591087e041200dc00b0026044400481d10aae1e4402d800d02ee006413880010006086c00d401d8112017a00dc48102be155c2948507031204b4099401983a2044436886bd0a5a05bc066817f006207b406282f90296039a009c6f10012003400984710006145428c82e30016008436584a70f8e06d400f4013801a0004005800900420ecc253800100061b9406e80188013001437540078b9e16ac01982150ba900161d7800180261bac01280030002) (ReplayFast.packedGroup 1 0x286eb00020ecc372800700121bc4196800300020034238800b002e0084365813f01be0e2c008849b001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h56 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z1189 56),Z2369,Z3589⟩,⟨(R u71 Z369 71),Z1496,(R (R (R Z2699 u114 114) u120 120) u124 124),Z3829⟩,⟨(R u12 Z775 12),Z1654,(R u57 Z2927 57),(R u12 Z775 12)⟩,⟨(R Z996 u28 28),Z2052,(R (R Z3315 u120 120) u124 124),(R Z996 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),Z1220,(R u107 Z2414 107),Z3632⟩,⟨Z484,Z1539,(R u50 Z2758 50),Z3881⟩,⟨(R u65 Z843 65),(R (R Z1761 u97 97) u114 114),(R u57 Z3116 57),(R u65 Z843 65)⟩,⟨Z1053,(R (R Z2167 u108 108) u122 122),Z3372,Z1053⟩⟩,⟨⟨Z186,(R u121 (R u91 Z1276 91) 121),(R u57 Z2503 57),Z3694⟩,⟨(R Z621 u5 5),Z1563,(R (R Z2801 u114 114) u120 120),Z4019⟩,⟨(R u50 Z880 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u50 Z880 50)⟩,⟨Z1112,(R u101 Z2304 101),Z3445,Z1112⟩⟩,⟨⟨(R u7 Z304 7),(R u91 (R u75 Z1373 75) 91),(R Z2641 u123 123),Z3776⟩,⟨Z700,(R Z1603 u79 79),(R u56 Z2866 56),Z4105⟩,⟨Z930,(R u101 Z1934 101),(R Z3233 u64 64),Z930⟩,⟨(R u7 Z1148 7),Z2343,Z3517,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1195 56),Z2373,Z3609⟩,⟨Z440,Z1527,Z2722,Z3854⟩,⟨Z799,Z1658,(R u121 Z2940 121),Z799⟩,⟨Z1019,(R (R Z2086 u33 33) u43 43),Z3319,Z1019⟩⟩,⟨⟨(R u65 Z69 65),(R Z1232 u120 120),(R Z2459 u64 64),Z3644⟩,⟨(R (R Z488 u73 73) u76 76),Z1543,(R u56 (R u50 Z2765 50) 56),Z3971⟩,⟨Z859,(R u107 Z1799 107),(R u121 Z3136 121),Z859⟩,⟨(R Z1072 u69 69),(R u107 (R u75 Z2211 75) 107),Z3382,(R Z1072 u69 69)⟩⟩,⟨⟨Z261,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2537 u97 97) u114 114),Z3713⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1578 u27 27),(R u56 Z2807 56),Z4029⟩,⟨Z891,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3193,Z891⟩,⟨Z1124,(R u101 Z2317 101),Z3456,Z1124⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u91 Z1421 91),(R Z2646 u123 123),Z3783⟩,⟨Z704,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2882 56),Z4133⟩,⟨(R u91 Z945 91),(R u101 Z1939 101),Z3246,(R u91 Z945 91)⟩,⟨(R u71 Z1161 71),Z2348,Z3525,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1199,Z2382,Z3613⟩,⟨Z450,Z1531,(R u101 Z2738 101),Z3873⟩,⟨(R (R Z806 u76 76) u79 79),(R u50 Z1728 50),(R u121 Z2944 121),(R (R Z806 u76 76) u79 79)⟩,⟨Z1023,Z2117,Z3327,Z1023⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1244 57),(R Z2484 u108 108),Z3663⟩,⟨(R u44 (R u12 Z564 12) 44),Z1547,(R u56 Z2769 56),Z3987⟩,⟨(R u50 Z868 50),(R u44 Z1836 44),(R u121 Z3143 121),(R u50 Z868 50)⟩,⟨(R Z1098 u30 30),(R u44 (R u12 Z2238 12) 44),Z3388,(R Z1098 u30 30)⟩⟩,⟨⟨(R Z270 u5 5),Z1328,(R (R u50 Z2566 50) u58 58),Z3746⟩,⟨(R Z673 u30 30),Z1583,(R u56 Z2815 56),(R (R Z4062 u60 60) u124 124)⟩,⟨Z902,(R u37 Z1908 37),(R Z3205 u122 122),Z902⟩,⟨Z1128,Z2329,Z3501,Z1128⟩⟩,⟨⟨(R u7 Z338 7),Z1447,(R u50 Z2651 50),Z3792⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2919 57),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u91 Z958 91),Z2011,(R Z3260 u123 123),(R u91 Z958 91)⟩,⟨(R u71 Z1169 71),Z2358,Z3534,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1209,(R (R Z2407 u39 39) u43 43),Z3617⟩,⟨(R u12 Z456 12),Z1535,Z2748,Z3877⟩,⟨(R u1 Z819 1),Z1749,(R u57 Z3106 57),(R u1 Z819 1)⟩,⟨(R Z1046 u5 5),(R Z2142 u58 58),Z3337,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z164 u3 3),(R u121 (R u91 Z1265 91) 121),Z2488,Z3670⟩,⟨Z605,Z1555,Z2773,Z3997⟩,⟨Z876,Z1851,Z3155,Z876⟩,⟨(R Z1102 u30 30),(R u37 Z2281 37),Z3434,(R Z1102 u30 30)⟩⟩,⟨⟨Z290,(R Z1338 u122 122),Z2616,Z3759⟩,⟨Z683,(R u91 Z1590 91),Z2850,Z4074⟩,⟨(R Z915 u114 114),(R u37 Z1913 37),(R Z3210 u122 122),(R Z915 u114 114)⟩,⟨(R u7 Z1137 7),Z2335,Z3509,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1487,(R u50 Z2663 50),Z3825⟩,⟨(R u12 Z764 12),Z1642,(R u57 Z2923 57),(R u12 Z764 12)⟩,⟨Z971,(R u56 Z2030 56),Z3294,Z971⟩,⟨Z1177,Z2365,Z3566,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u56 Z1191 56),Z2370,Z3591⟩,⟨Z386,Z1497,Z2700,Z3830⟩,⟨(R u12 Z777 12),Z1655,(R u57 Z2928 57),(R u12 Z777 12)⟩,⟨Z1014,Z2055,(R (R Z3316 u120 120) u124 124),Z1014⟩⟩,⟨⟨(R u65 Z66 65),Z1222,(R u107 Z2420 107),Z3635⟩,⟨Z485,Z1540,(R u50 Z2760 50),Z3882⟩,⟨(R u65 Z845 65),(R (R Z1763 u97 97) u114 114),(R u57 Z3117 57),(R u65 Z845 65)⟩,⟨Z1054,(R Z2168 u122 122),Z3373,Z1054⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u121 Z1279 121),(R u121 Z2525 121),Z3701⟩,⟨(R Z625 u5 5),Z1568,(R (R Z2802 u114 114) u120 120),Z4022⟩,⟨Z881,(R u101 Z1891 101),(R (R Z3183 u30 30) u58 58),Z881⟩,⟨Z1115,(R u101 Z2310 101),Z3449,Z1115⟩⟩,⟨⟨(R u7 Z305 7),(R u91 (R u75 Z1375 75) 91),(R Z2642 u123 123),Z3778⟩,⟨Z701,Z1606,(R u56 Z2875 56),Z4107⟩,⟨(R (R Z938 u3 3) u27 27),(R u101 Z1936 101),(R Z3234 u64 64),(R (R Z938 u3 3) u27 27)⟩,⟨(R u7 Z1149 7),Z2345,Z3519,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1196,Z2374,Z3610⟩,⟨(R u12 Z441 12),Z1528,(R u101 Z2729 101),Z3861⟩,⟨Z800,Z1712,(R u121 Z2941 121),Z800⟩,⟨Z1020,(R u121 (R u107 Z2093 107) 121),Z3321,Z1020⟩⟩,⟨⟨(R u65 Z70 65),(R Z1233 u120 120),Z2481,Z3645⟩,⟨(R (R Z490 u73 73) u76 76),Z1544,(R u56 (R u50 Z2766 50) 56),(R (R Z3977 u60 60) u124 124)⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3137 121),Z864⟩,⟨(R Z1073 u69 69),(R u107 (R u75 Z2214 75) 107),Z3384,(R Z1073 u69 69)⟩⟩,⟨⟨Z264,(R (R Z1312 u28 28) u58 58),(R (R u50 Z2562 50) u58 58),Z3727⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1579 u27 27),(R u56 Z2808 56),(R (R Z4031 u60 60) u124 124)⟩,⟨Z892,Z1905,Z3198,Z892⟩,⟨Z1125,(R u101 Z2320 101),Z3458,Z1125⟩⟩,⟨⟨Z334,(R u91 Z1422 91),Z2647,Z3784⟩,⟨(R u7 Z707 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u56 Z2883 56) u64 64),(R (R Z4137 u60 60) u124 124)⟩,⟨Z947,(R u101 Z1940 101),Z3247,Z947⟩,⟨(R u71 Z1163 71),Z2349,Z3528,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z1200 56),Z2385,Z3614⟩,⟨(R u12 Z452 12),Z1532,(R u101 Z2740 101),Z3874⟩,⟨(R (R Z809 u76 76) u79 79),(R u50 Z1729 50),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z809 u76 76) u79 79)⟩,⟨Z1025,(R u44 Z2118 44),Z3328,Z1025⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1245 57),Z2485,Z3665⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z1550,(R u50 Z2770 50),Z3990⟩,⟨Z869,Z1845,(R u121 Z3144 121),Z869⟩,⟨Z1099,(R u44 (R u12 Z2241 12) 44),Z3390,Z1099⟩⟩,⟨⟨Z285,Z1331,(R (R u50 Z2567 50) u58 58),Z3755⟩,⟨(R Z675 u30 30),(R u91 Z1584 91),(R Z2832 u39 39),Z4067⟩,⟨Z904,(R u37 Z1909 37),(R Z3206 u122 122),Z904⟩,⟨Z1129,Z2330,Z3505,Z1129⟩⟩,⟨⟨(R u71 Z361 71),(R Z1469 u30 30),(R u56 Z2654 56),Z3809⟩,⟨(R u7 Z725 7),Z1636,(R u57 Z2920 57),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u91 Z961 91),(R u56 Z2023 56),(R Z3262 u123 123),(R u91 Z961 91)⟩,⟨(R u71 Z1171 71),Z2359,Z3540,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1210,(R (R Z2408 u39 39) u43 43),Z3618⟩,⟨Z457,Z1536,Z2753,Z3878⟩,⟨(R u1 Z823 1),Z1751,(R u57 Z3110 57),(R u1 Z823 1)⟩,⟨(R Z1049 u5 5),Z2150,Z3339,(R Z1049 u5 5)⟩⟩,⟨⟨Z179,(R u121 Z1268 121),(R u57 (R u50 Z2490 50) 57),Z3689⟩,⟨Z609,Z1556,Z2788,Z3998⟩,⟨(R u50 Z877 50),(R Z1865 u108 108),Z3158,(R u50 Z877 50)⟩,⟨Z1106,(R u37 Z2285 37),Z3437,Z1106⟩⟩,⟨⟨Z293,(R Z1339 u122 122),Z2618,Z3762⟩,⟨Z685,(R u91 Z1592 91),(R (R Z2853 u103 103) u120 120),(R (R Z4076 u60 60) u124 124)⟩,⟨(R Z916 u114 114),(R u37 Z1914 37),Z3211,(R Z916 u114 114)⟩,⟨(R u7 Z1139 7),Z2336,Z3510,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1489,(R u56 Z2666 56),Z3826⟩,⟨(R u12 Z770 12),Z1647,(R u57 Z2924 57),(R u12 Z770 12)⟩,⟨(R Z992 u28 28),(R u56 Z2031 56),Z3300,(R Z992 u28 28)⟩,⟨Z1182,Z2366,Z3568,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1193,Z2371,Z3593⟩,⟨(R u1 Z392 1),Z1498,(R u37 Z2710 37),Z3832⟩,⟨Z778,Z1656,(R (R u57 Z2929 57) u58 58),Z778⟩,⟨Z1017,(R (R Z2061 u103 103) u120 120),Z3317,Z1017⟩⟩,⟨⟨(R u65 Z67 65),Z1225,(R (R Z2432 u79 79) u103 103),Z3641⟩,⟨Z486,Z1541,Z2762,Z3883⟩,⟨(R u65 Z847 65),Z1765,(R u57 Z3118 57),(R u65 Z847 65)⟩,⟨Z1056,(R (R Z2169 u108 108) u122 122),Z3375,Z1056⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1288,(R u121 Z2529 121),Z3706⟩,⟨Z635,Z1569,(R (R Z2805 u114 114) u120 120),Z4025⟩,⟨(R u50 Z882 50),(R u101 Z1892 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u50 Z882 50)⟩,⟨Z1121,(R u101 Z2311 101),Z3452,Z1121⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u91 (R u75 Z1384 75) 91),(R Z2644 u123 123),Z3780⟩,⟨Z702,Z1614,(R (R u56 Z2880 56) u64 64),(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z1937 101),(R Z3235 u64 64),(R (R Z943 u3 3) u27 27)⟩,⟨Z1151,Z2346,Z3521,Z1151⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1197 56),Z2375,Z3611⟩,⟨(R u12 Z443 12),Z1529,(R u101 Z2732 101),Z3866⟩,⟨Z804,(R u50 Z1724 50),(R u121 Z2942 121),Z804⟩,⟨Z1021,(R u121 Z2096 121),Z3322,Z1021⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R Z2482 u108 108),Z3651⟩,⟨(R u12 Z557 12),Z1545,(R u56 Z2767 56),Z3981⟩,⟨Z865,Z1818,(R u121 Z3138 121),Z865⟩,⟨(R Z1075 u69 69),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3385,(R Z1075 u69 69)⟩⟩,⟨⟨Z267,(R (R Z1313 u30 30) u58 58),(R (R u50 Z2563 50) u58 58),Z3733⟩,⟨Z652,(R u91 Z1580 91),(R u56 Z2811 56),Z4032⟩,⟨Z895,(R u37 Z1906 37),Z3200,Z895⟩,⟨Z1126,(R u101 Z2322 101),Z3477,Z1126⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1425 91),(R u56 (R u50 Z2648 50) 56),Z3787⟩,⟨(R u7 Z714 7),(R (R Z1630 u30 30) u64 64),(R (R u56 Z2884 56) u64 64),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u91 Z948 91),(R u101 Z1941 101),(R Z3258 u123 123),(R u91 Z948 91)⟩,⟨(R u71 Z1165 71),Z2351,Z3530,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z1201 56),Z2386,Z3615⟩,⟨(R u12 Z453 12),Z1533,(R u101 Z2742 101),Z3875⟩,⟨(R u1 Z814 1),(R u50 Z1732 50),(R u57 Z3010 57),(R u1 Z814 1)⟩,⟨Z1028,(R u44 Z2128 44),Z3333,Z1028⟩⟩,⟨⟨(R u12 Z159 12),(R u57 Z1253 57),(R Z2486 u108 108),Z3666⟩,⟨Z599,Z1552,(R u50 Z2771 50),Z3994⟩,⟨(R u50 Z873 50),Z1847,(R u121 Z3149 121),(R u50 Z873 50)⟩,⟨(R Z1100 u30 30),(R (R u44 (R Z2244 u43 43) 44) u60 60),Z3408,(R Z1100 u30 30)⟩⟩,⟨⟨Z287,(R Z1336 u122 122),Z2594,Z3756⟩,⟨(R Z678 u30 30),(R u91 Z1586 91),Z2843,Z4070⟩,⟨Z907,(R u37 Z1911 37),(R Z3207 u122 122),Z907⟩,⟨(R u7 Z1132 7),Z2332,Z3506,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1470 u30 30),(R u56 (R u50 Z2659 50) 56),Z3820⟩,⟨Z758,Z1639,(R u57 Z2921 57),Z758⟩,⟨(R Z966 u67 67),(R u56 Z2025 56),(R Z3263 u123 123),(R Z966 u67 67)⟩,⟨(R u71 Z1174 71),Z2361,Z3563,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1213,(R u107 Z2409 107),Z3619⟩,⟨Z459,Z1537,(R u56 (R u50 Z2754 50) 56),Z3879⟩,⟨Z833,Z1753,(R u57 Z3111 57),Z833⟩,⟨Z1050,(R (R Z2164 u108 108) u122 122),Z3341,Z1050⟩⟩,⟨⟨Z180,(R u121 Z1270 121),(R u57 (R u50 Z2493 50) 57),Z3690⟩,⟨Z612,Z1557,Z2799,Z4001⟩,⟨Z878,(R Z1866 u108 108),(R (R Z3179 u58 58) u64 64),Z878⟩,⟨Z1109,(R u37 Z2291 37),Z3439,Z1109⟩⟩,⟨⟨(R Z295 u69 69),(R Z1340 u122 122),Z2620,Z3763⟩,⟨Z688,Z1594,(R (R Z2855 u103 103) u120 120),Z4077⟩,⟨Z917,(R u101 Z1932 101),Z3231,Z917⟩,⟨(R u7 Z1143 7),Z2339,Z3512,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1494,Z2683,Z3827⟩,⟨(R u12 Z771 12),Z1648,(R u57 Z2925 57),(R u12 Z771 12)⟩,⟨(R Z994 u28 28),(R Z2033 u39 39),Z3306,(R Z994 u28 28)⟩,⟨Z1184,Z2367,Z3569,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1194,Z2372,Z3596⟩,⟨(R Z410 u11 11),Z1499,(R u37 Z2716 37),Z3833⟩,⟨Z798,Z1657,(R u121 Z2939 121),Z798⟩,⟨Z1018,(R u57 Z2070 57),Z3318,Z1018⟩⟩,⟨⟨(R u65 Z68 65),(R Z1231 u120 120),Z2435,Z3642⟩,⟨(R (R Z487 u73 73) u76 76),Z1542,(R u56 (R u50 Z2764 50) 56),Z3886⟩,⟨(R u65 Z849 65),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u121 Z3132 121),(R u65 Z849 65)⟩,⟨Z1058,(R u107 Z2207 107),Z3380,Z1058⟩⟩,⟨⟨Z247,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2532 121),Z3710⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z1574 u27 27),Z2806,Z4027⟩,⟨(R u50 Z884 50),(R u101 Z1901 101),Z3186,(R u50 Z884 50)⟩,⟨Z1123,(R u101 Z2316 101),Z3454,Z1123⟩⟩,⟨⟨(R u71 Z321 71),(R (R u91 Z1389 91) u123 123),(R Z2645 u123 123),Z3782⟩,⟨Z703,(R (R Z1627 u28 28) u30 30),(R (R u56 Z2881 56) u64 64),Z4112⟩,⟨Z944,(R u101 Z1938 101),(R Z3236 u64 64),Z944⟩,⟨(R u71 Z1158 71),Z2347,Z3524,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1198 56),Z2377,Z3612⟩,⟨Z446,Z1530,(R u101 Z2736 101),Z3868⟩,⟨(R (R Z805 u76 76) u79 79),(R u50 Z1726 50),(R u121 Z2943 121),(R (R Z805 u76 76) u79 79)⟩,⟨Z1022,(R u121 (R u107 Z2102 107) 121),Z3324,Z1022⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R Z2483 u108 108),Z3661⟩,⟨(R u44 (R u12 Z559 12) 44),Z1546,(R u56 Z2768 56),Z3984⟩,⟨Z866,Z1831,(R u121 Z3142 121),Z866⟩,⟨Z1076,(R u44 (R u12 Z2236 12) 44),Z3386,Z1076⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u50 Z2565 50) u58 58),Z3739⟩,⟨Z657,Z1581,(R u56 Z2813 56),Z4033⟩,⟨Z901,(R u37 Z1907 37),Z3204,Z901⟩,⟨Z1127,Z2325,Z3500,Z1127⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1446 u76 76) u124 124),(R u50 Z2650 50),Z3789⟩,⟨(R u7 Z719 7),(R (R Z1631 u28 28) u64 64),(R (R u56 Z2885 56) u64 64),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u91 Z952 91),Z1957,(R Z3259 u123 123),(R u91 Z952 91)⟩,⟨(R u71 Z1167 71),Z2356,Z3531,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1202 56),Z2392,Z3616⟩,⟨(R u12 Z454 12),Z1534,(R u101 Z2746 101),Z3876⟩,⟨(R u1 Z817 1),(R Z1734 u33 33),Z3105,(R u1 Z817 1)⟩,⟨Z1032,(R u44 Z2130 44),Z3335,Z1032⟩⟩,⟨⟨(R u12 Z161 12),(R u57 Z1254 57),(R Z2487 u108 108),Z3668⟩,⟨Z602,Z1553,(R u50 Z2772 50),(R (R Z3996 u60 60) u124 124)⟩,⟨Z875,Z1850,(R u121 Z3150 121),Z875⟩,⟨(R Z1101 u30 30),Z2276,Z3433,(R Z1101 u30 30)⟩⟩,⟨⟨Z288,(R Z1337 u122 122),Z2615,Z3757⟩,⟨Z681,Z1588,Z2847,Z4072⟩,⟨(R Z912 u114 114),(R u37 Z1912 37),(R Z3209 u122 122),(R Z912 u114 114)⟩,⟨(R u7 Z1135 7),Z2333,Z3508,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1472 u30 30),(R u56 (R u50 Z2660 50) 56),Z3823⟩,⟨(R u12 Z759 12),Z1641,(R u57 Z2922 57),(R u12 Z759 12)⟩,⟨Z970,(R u56 Z2028 56),Z3293,Z970⟩,⟨(R u71 Z1175 71),Z2362,Z3564,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1219,Z2411,Z3620⟩,⟨Z483,Z1538,(R u56 Z2755 56),Z3880⟩,⟨(R u65 Z840 65),Z1756,(R u57 Z3112 57),(R u65 Z840 65)⟩,⟨Z1051,(R (R Z2166 u108 108) u122 122),Z3353,Z1051⟩⟩,⟨⟨Z183,(R u121 (R u91 Z1274 91) 121),(R u57 (R u50 Z2497 50) 57),Z3691⟩,⟨Z615,Z1562,(R (R Z2800 u114 114) u120 120),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u50 Z879 50),(R Z1868 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u50 Z879 50)⟩,⟨Z1111,Z2299,Z3443,Z1111⟩⟩,⟨⟨(R Z296 u69 69),(R u91 Z1372 91),Z2621,Z3775⟩,⟨Z690,(R u91 Z1597 91),(R (R Z2856 u103 103) u120 120),Z4078⟩,⟨Z921,(R u101 Z1933 101),(R Z3232 u64 64),Z921⟩,⟨(R u7 Z1145 7),Z2341,Z3515,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1495,(R (R (R Z2694 u114 114) u120 120) u124 124),Z3828⟩,⟨Z774,Z1653,(R u57 Z2926 57),Z774⟩,⟨(R Z995 u28 28),Z2048,(R (R Z3311 u120 120) u124 124),(R Z995 u28 28)⟩,⟨Z1187,Z2368,Z3570,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
