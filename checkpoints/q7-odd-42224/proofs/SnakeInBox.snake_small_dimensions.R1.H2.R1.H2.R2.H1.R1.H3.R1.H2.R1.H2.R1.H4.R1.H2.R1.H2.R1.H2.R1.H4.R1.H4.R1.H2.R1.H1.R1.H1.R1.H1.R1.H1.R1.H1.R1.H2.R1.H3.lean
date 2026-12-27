import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 138550948364346) (lf 24741763391523) (lf 24741763391523)) (lf 565315) (lf 53332555735073)) (node (node (lf 253969) (lf 3342673) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 876635) (lf 15638257893)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 14698602707) (lf 17114718439)) (node (node (lf 121506572181645) (lf 13892812828) (lf 121506572181645) (lf 121506572181645)) (lf 532539) (lf 6376104027) (lf 16846119099))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 647235) (lf 125905424130181) (lf 125905424130181)) (lf 97926090784102505085681668) (lf 1859683)) (node (node (lf 3288473609) (lf 3375457) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 6241755205) (lf 15638012073)) (node (node (lf 118209782161559) (lf 1597575) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 990910679573217476) (lf 130857454665904)) (node (node (lf 12819112095) (lf 13892911144) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 68725987057741) (lf 14093884496544902398014))) (node (node (node (lf 581639) (lf 3522871) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 13893173320) (lf 100616656707747) (lf 100616656707747)) (lf 1630279) (lf 13134568226422340206660)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 663631) (lf 68726792478821)) (node (node (lf 101715631349911) (lf 15436144742) (lf 101715631349911) (lf 101715631349911)) (lf 101717107957911) (lf 999917878962176198) (lf 1859795)) (node (node (lf 87045020344130017658339344) (lf 116559775957036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 139103322218653) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 3342663) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128487) (lf 15435874383) (lf 57727649128487) (lf 57727649128487)) (lf 99135754527523827993837576) (lf 108203214782563297027211302)) (node (node (lf 46730922074117) (lf 3506547) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 123709085556881) (lf 15906480301)) (node (node (lf 10404369013426366930962) (lf 116558433779736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953526425) (lf 123709622509781) (lf 15571026104)) (node (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (lf 9371810785588483047582) (lf 123710025195735) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3359011) (lf 1204357) (lf 1204357)) (node (lf 24741763391493) (lf 109964048269376) (lf 24741763391493) (lf 24741763391493)) (lf 1614019) (lf 12986944728738332016672)) (node (node (lf 1187975) (lf 3473749) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 1794253) (lf 15638257865)) (node (node (lf 47830836387863) (lf 10469212167) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 1744981) (lf 140203773452463)) (node (node (lf 990878240020267148) (lf 125354795368476) (lf 990878240020267148) (lf 990878240020267148)) (lf 1024059) (lf 16846135515) (lf 139105000063196))) (node (node (node (lf 11074084997) (lf 3326257) (lf 11074084997) (lf 11074084997)) (node (lf 1026913085091496068) (lf 14362001475) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 125907840344261) (lf 7181492323)) (node (node (lf 5436219409) (lf 3490145) (lf 5436219409) (lf 5436219409)) (lf 130303739076749) (lf 14027432133) (lf 109412288176133265261609002)) (node (node (lf 118209782210711) (lf 1695751) (lf 118209782210711) (lf 118209782210711)) (lf 417829) (lf 990910679573102740) (lf 974931)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 140204578693311))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 125357748158536) (lf 127005875314855) (lf 127005875314855)) (lf 98531217821735768159698950) (lf 13134568226422339960868)) (node (node (lf 14161191059) (lf 3228009) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 1712335) (lf 13429720636300764741676)) (node (node (lf 119307817394325) (lf 17046757502) (lf 119307817394325) (lf 119307817394325)) (lf 7010591510958326464662) (lf 999917328870719638) (lf 8523800679)) (node (node (lf 106113677910169) (lf 126455380754476) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 139103053652125) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920688686960707141640) (lf 17046683727) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 14027399313) (lf 139104127393965)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 14564384969) (lf 8389615675)) (node (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (lf 4362592289) (lf 140202833862815) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 55528088969221) (lf 117660629778496) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 123710025113761)) (node (node (lf 1302663) (lf 3408215) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1794243) (lf 1908965)) (node (node (lf 47832447049751) (lf 11543085063) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 51132995510293) (lf 16040927409)) (node (node (lf 4228128799) (lf 94569274638376) (lf 4228128799) (lf 4228128799)) (lf 532509) (lf 14698569883) (lf 16980476124))) (node (node (node (lf 11074183301) (lf 3473717) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 15301640259) (lf 30239321546787) (lf 30239321546787)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 14832738501) (lf 15906726059)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 103367511432038939215151126) (lf 1007667)) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (lf 34638576148527) (lf 139103053766869) (lf 140204511576254))) (node (node (node (lf 40134925950981) (lf 3506497) (lf 40134925950981) (lf 40134925950981)) (node (lf 6715398561535624495238) (lf 14227767375) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 1712209) (lf 139104127639781)) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 48934106603545) (lf 7986798647)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309487) (lf 9298167940976408625308) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 3195211) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940892388331929608) (lf 125358553464916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 5839167571) (lf 61030076833839)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 14564368585) (lf 17114833147)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 106115691389089) (lf 8265145767599913156766) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692805) (lf 1013431976714764448)) (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 1679437) (lf 15638241449)) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 12544200349672429617172) (lf 130857723298000)) (node (node (lf 6375596055) (lf 11274838056) (lf 6375596055) (lf 6375596055)) (lf 1024045) (lf 68725718605909) (lf 69826975096895))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 16913031292) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 8634112179769926238370)) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 14832738445) (lf 15772442795)) (node (node (lf 10330573015638421454856) (lf 15033491552) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503578646) (lf 119311441748167) (lf 13651140118577370775602)) (node (node (lf 53330676293661) (lf 13087637548) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672799) (lf 139103322218709) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 15033172047) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535120453641) (lf 108203214782563847118798918)) (node (node (lf 5704425491) (lf 3342703) (lf 5704425491) (lf 5704425491)) (lf 8781505959783715651750) (lf 12396576851988690042896) (lf 15906676941)) (node (node (lf 7969822190145161576584) (lf 13087473688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 53332287332425) (lf 1900728)) (node (node (lf 123708011454621) (lf 12214460470) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 69825498701911) (lf 3227913))) (node (node (node (lf 112710479093893) (lf 3342667) (lf 112710479093893) (lf 112710479093893)) (node (lf 8560118009301034123428) (lf 123159664394326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 647245) (lf 57731273498665)) (node (node (lf 954848893111279762) (lf 3383707) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879686313) (lf 5839151123) (lf 13503584176538449985582)) (node (node (lf 86322065875085) (lf 10469531676) (lf 86322065875085) (lf 86322065875085)) (lf 1126004372998078618) (lf 15101272217) (lf 17114816747)) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (lf 106115624272032) (lf 1843297) (lf 3424537))))) (node (node (node (node (node (lf 548883) (lf 3359007) (lf 548883) (lf 548883)) (node (lf 2751766563) (lf 139650460008506) (lf 2751766563) (lf 2751766563)) (lf 581699) (lf 12986944728738600517712)) (node (node (lf 385041) (lf 3375445) (lf 385041) (lf 385041)) (node (lf 10994736881380318609451) (lf 125359358771296) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12175328519692063703106) (lf 15638257893)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 12953460905) (lf 14430134419) (lf 16040911023)) (node (node (lf 720662262378037388) (lf 116558702215196) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362559517) (lf 104576584825608357357961242) (lf 9372081034554964132026))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 1695811) (lf 125905692565637) (lf 125905692565637)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 5435957257) (lf 3408225) (lf 5435957257) (lf 5435957257)) (lf 130303739125925) (lf 7315497029) (lf 1925227)) (node (node (lf 100615985488019) (lf 13422362631) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 990910679573217428) (lf 129757943038128)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 68725987057693) (lf 14093884496544365527102))) (node (node (node (lf 1122439) (lf 3309885) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 56630687899719) (lf 13134568226422340206628)) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 647239) (lf 59930565189677)) (node (node (lf 119307817394327) (lf 16912449543) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091751) (lf 999917878962176150) (lf 1859763)) (node (node (lf 87046201075363972919820304) (lf 117659287601196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691405471) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 92918464454789) (lf 3375433) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 15436734566) (lf 26940786647049) (lf 26940786647049)) (lf 99135754527527676485877768) (lf 131407277777095)) (node (node (lf 5704458261) (lf 3539315) (lf 5704458261) (lf 5704458261)) (lf 35737416572945) (lf 14027432081) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 117657945423896) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 14564384981) (lf 2056315)) (node (node (lf 8264866511433774596240) (lf 125356540198966) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 140202833862875) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3522851) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 12885549120) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 12986944727638820388896)) (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 1925325) (lf 15638257833)) (node (node (lf 47832447000599) (lf 10470088732) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 51132995625029) (lf 9372022478413690945710)) (node (node (lf 990879889489035404) (lf 126454307012636) (lf 990879889489035404) (lf 990879889489035404)) (lf 3959791645) (lf 14832853147) (lf 16980590828))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 14362894422) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 14832771277) (lf 16040960235)) (node (node (lf 6715326495144419672198) (lf 1105999) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 303125) (lf 1761367) (lf 974899)) (node (node (lf 12819095703) (lf 126455112319016) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 123709890978005) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 126457259802696) (lf 127005338427555) (lf 127005338427555)) (lf 127008023060679) (lf 1062977070778040516)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1695943) (lf 15906726117)) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530086) (lf 1777753) (lf 8523800663)) (node (node (lf 123705863954585) (lf 138550008840236) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3490121) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929636) (lf 17047347326) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 119311039013061) (lf 1071984270166999238)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 15101206673) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 138548666662936) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 14564384921) (lf 8523833451)) (node (node (lf 6644097059) (lf 105565599039546) (lf 6644097059) (lf 6644097059)) (lf 4362477601) (lf 140202699612375) (lf 3358995)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 6778363941) (lf 123158187999296) (lf 6778363941) (lf 6778363941)) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 1433735) (lf 3424599) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 139653412798566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1925315) (lf 15638241481)) (node (node (lf 84023517438318590189256710) (lf 11543830572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417811) (lf 12544200349672429731908) (lf 15906709713)) (node (node (lf 2080595991) (lf 100066832859176) (lf 2080595991) (lf 2080595991)) (lf 1024065) (lf 9224371956933029675162) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 56627600613411) (lf 15302418532) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289221) (lf 15772475619)) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (lf 1062944631225090188) (lf 15906480325) (lf 16040943843)) (node (node (lf 10330320810210796666888) (lf 14362001415) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 103367511405016791359471638) (lf 811091)) (node (node (lf 53328528793625) (lf 102266124582956) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148511) (lf 121510733455517) (lf 140203706269886))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 14228774996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 53332287348809) (lf 7986667575)) (node (node (lf 123705863938201) (lf 12214362166) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 1826911) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940892388331913224) (lf 126458065109076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8560262138234951729288) (lf 1071983720075411622)) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (lf 12953460911) (lf 6107603027) (lf 69826438324271)) (node (node (lf 88521223397525) (lf 100066027552796) (lf 88521223397525) (lf 88521223397525)) (lf 138001260044443) (lf 119311307448473) (lf 16980599019)) (node (node (lf 12013838499) (lf 12482895930) (lf 12013838499) (lf 12013838499)) (lf 106115288670369) (lf 9371954918371161129118) (lf 3326231)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 55530236715013) (lf 1013431976714698912)) (node (node (lf 927837191354318982) (lf 3391835) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 5436448837) (lf 1908937)) (node (node (lf 118207768879251) (lf 12885426183) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 119311307530437) (lf 130857723297968)) (node (node (lf 86441664369572614550798358) (lf 13087604776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1024029) (lf 53332555767885) (lf 69826438225983))) (node (node (node (lf 73735) (lf 3424567) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 17046683715) (lf 56628540203047) (lf 56628540203047)) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 15906480269) (lf 16846250155)) (node (node (lf 10330573015638421438472) (lf 15301640199) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512780695877238806) (lf 122610110881991) (lf 2056419)) (node (node (lf 53328528744465) (lf 109962706092076) (lf 53328528744465) (lf 53328528744465)) (lf 96111964126363120197550110) (lf 123709890928797) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 15034081376) (lf 1384489) (lf 1384489)) (lf 44535120437257) (lf 108203214782563847118798886)) (node (node (lf 1946361877) (lf 3482023) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 12396644407632502292496) (lf 15906676909)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639145) (lf 53332287332377) (lf 1769656)) (node (node (lf 106113677861009) (lf 13893025846) (lf 106113677861009) (lf 106113677861009)) (lf 140200551833775) (lf 53332690001951) (lf 3293449))) (node (node (node (lf 112711552966797) (lf 3178833) (lf 112711552966797) (lf 112711552966797)) (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 630851) (lf 57731273269289)) (node (node (lf 954846693886673028) (lf 3408255) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751766673) (lf 14430150867) (lf 16040943847)) (node (node (lf 121506572230805) (lf 13087506460) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998013082) (lf 14564270233) (lf 17114816731)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (lf 106115624206496) (lf 53332690051153) (lf 3473689))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778298403) (lf 12885450816) (lf 6778298403) (lf 6778298403)) (lf 680003) (lf 106389051217826615441096736)) (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 1695949) (lf 128108608659657)) (node (node (lf 47830433718291) (lf 10200743943) (lf 47830433718291) (lf 47830433718291)) (lf 11879653521) (lf 14698569875) (lf 17114718383)) (node (node (lf 990879889489084564) (lf 117658213859356) (lf 990879889489084564) (lf 990879889489084564)) (lf 483373) (lf 14967087323) (lf 2072701))) (node (node (node (lf 78582687194285503361908741) (lf 3244337) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 774711505958748292) (lf 14227767363) (lf 774711505958748292) (lf 774711505958748292)) (lf 97926681115943859833552900) (lf 7181475939)) (node (node (lf 3288604689) (lf 3440993) (lf 3288604689) (lf 3288604689)) (lf 130303739125901) (lf 7315628109) (lf 7449976939)) (node (node (lf 118208171532435) (lf 13422878792) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 972894631594852500) (lf 1007735)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 68725718556701) (lf 14093884494345342271550))) (node (node (node (lf 1237127) (lf 3211583) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 98530627489893313900199942) (lf 13134550210374361710628)) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 778319) (lf 68726792429645)) (node (node (lf 119309428007063) (lf 16912539772) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 972895731106496662) (lf 1728691)) (node (node (lf 106113677910173) (lf 123156845821996) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 121510330736797) (lf 3326211))) (node (node (node (lf 110511187370117) (lf 3408201) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 16912449615) (lf 57727112224777) (lf 57727112224777)) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 5704491029) (lf 3252619) (lf 5704491029) (lf 5704491029)) (lf 11215841098488869093392) (lf 15101206729) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 123155503644696) (lf 102814874558611) (lf 102814874558611)) (lf 864792845495894168) (lf 123709622509769) (lf 8523849851)) (node (node (lf 8265006124671624741008) (lf 126456051843126) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1581121) (lf 140202833862871) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 2751766533) (lf 13893107776) (lf 2751766533) (lf 2751766533)) (lf 1728707) (lf 123710025212113)) (node (node (lf 1433745) (lf 3539285) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 1794255) (lf 15638257865)) (node (node (lf 47830836371475) (lf 11274616839) (lf 47830836371475) (lf 47830836371475)) (lf 450611) (lf 46734814781461) (lf 16040960233)) (node (node (lf 1302559) (lf 138548935098396) (lf 1302559) (lf 1302559)) (lf 8389091373) (lf 16846151899) (lf 16980590812))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284316102788) (lf 15033172035) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 117111478853765) (lf 15504023779)) (node (node (lf 14026940557) (lf 3539297) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907620) (lf 15906513101) (lf 15906726115)) (node (node (lf 7895918115861830975622) (lf 1695879) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 169328146415636) (lf 47834326425623) (lf 1007715)) (node (node (lf 14966579351) (lf 138549740404776) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 139103322218715) (lf 140204511707358))) (node (node (node (lf 22541666164741) (lf 3408193) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 7896134315035445444742) (lf 1062977070778040484)) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 1827023) (lf 16980484331)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552530070) (lf 53332287348821) (lf 8523800631)) (node (node (lf 123708011454623) (lf 139649520484396) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 9298167940976811344028) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 3539273) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347790445215167578120) (lf 117661971955796) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443769540) (lf 1071984270166999206)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 138001528610987) (lf 123709622493385) (lf 8523833435)) (node (node (lf 87650737709102135901454371) (lf 12482797626) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441187619047604256) (lf 140202699612319) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 6778298373) (lf 125357211287616) (lf 6778298373) (lf 6778298373)) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 139654889193596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1925339) (lf 15638241449)) (node (node (lf 84023517546408279781031942) (lf 12214919222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 12544200349672429731860) (lf 15906709681)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 8389140509) (lf 1810525) (lf 69827243663455))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 15436636262) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311429) (lf 15504007331)) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 13758931085) (lf 16846282987)) (node (node (lf 10330573015638421454868) (lf 14362402902) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437260579116744491030) (lf 103367511432038939215052822) (lf 811059)) (node (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705591) (lf 139103053766813) (lf 1148555359906676926))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 14362001487) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 44535120453701) (lf 1892455)) (node (node (lf 1677893651) (lf 3285391) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 53331750395921) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 105563317338136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 53332287348761) (lf 15638143161)) (node (node (lf 106113677893777) (lf 13087719478) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866551) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 112711552868493) (lf 3260747) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716705222823) (lf 138552693194836) (lf 101716705222823) (lf 101716705222823)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 5704933395) (lf 69826438291503)) (node (node (lf 88521223397517) (lf 102265050841116) (lf 88521223397517) (lf 88521223397517)) (lf 855786745484361882) (lf 14564368537) (lf 16980599003)) (node (node (lf 15235063971) (lf 13893058618) (lf 15235063971) (lf 15235063971)) (lf 869299194036617376) (lf 9371954918370892693662) (lf 3375385)))) (node (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 13422362691) (lf 95119098552453) (lf 95119098552453)) (lf 55531042086981) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 6241787981) (lf 1908905)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 121510599237829) (lf 1071986469257216176)) (node (node (lf 10805829787) (lf 109962437656616) (lf 10805829787) (lf 10805829787)) (lf 8388976669) (lf 68725987057749) (lf 14093884496544902529118))) (node (node (node (lf 188423) (lf 3473719) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 17047249022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670170696942895236) (lf 55531981545509)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 101715094462613) (lf 15301927012) (lf 101715094462613) (lf 101715094462613)) (lf 11437512784544503480342) (lf 122610110881943) (lf 2056403)) (node (node (lf 53330676293657) (lf 11543371820) (lf 53330676293657) (lf 53330676293657)) (lf 96114251527134608856825886) (lf 139103322218701) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 15301640271) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485877828) (lf 108203214755541699262988326)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 14027432137) (lf 16980484301)) (node (node (lf 1269787) (lf 10201194520) (lf 1269787) (lf 1269787)) (lf 12416639129) (lf 48933972287513) (lf 15571026104)) (node (node (lf 123705863905425) (lf 116560447045686) (lf 123705863905425) (lf 123705863905425)) (lf 140200551833759) (lf 69825498701855) (lf 3326217))) (node (node (node (lf 918820095555379332) (lf 3244369) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 745549) (lf 57731139051561)) (node (node (lf 954848892909928580) (lf 3441023) (lf 954848892909928580) (lf 954848892909928580)) (lf 12953460909) (lf 14698586323) (lf 17114718443)) (node (node (lf 121506840682645) (lf 109961632350236) (lf 121506840682645) (lf 121506840682645)) (lf 1126002723126591642) (lf 8265118743802991411352) (lf 17114816699)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194036617376) (lf 53332690051105) (lf 3490073))))) (node (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 3020234789) (lf 13087801408) (lf 3020234789) (lf 3020234789)) (lf 811075) (lf 12986944728738600517664)) (node (node (lf 9961593105864873607174) (lf 3424597) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (lf 1679555) (lf 1908967)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 12953460881) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 990879889489084556) (lf 123155772080156) (lf 990879889489084556) (lf 990879889489084556)) (lf 483357) (lf 14832853203) (lf 1711436586065690716))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284316102818) (lf 14228676692) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 5436088337) (lf 3473761) (lf 5436088337) (lf 5436088337)) (lf 97318390243469) (lf 7315496973) (lf 7449960491)) (node (node (lf 118209782145171) (lf 647175) (lf 118209782145171) (lf 118209782145171)) (lf 837769598262853778) (lf 990909030104334484) (lf 974947)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 105181121531399715726917660) (lf 140204578824415))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 123158724870216) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 13134568224772871192612)) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 909391) (lf 68726792429613)) (node (node (lf 101715631349909) (lf 17046683655) (lf 101715631349909) (lf 101715631349909)) (lf 105015642742935) (lf 999917878962077846) (lf 137454121795762)) (node (node (lf 123705863954589) (lf 125355869110316) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 16913129596) (lf 57727649128457) (lf 57727649128457)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 5704425477) (lf 3449251) (lf 5704425477) (lf 5704425477)) (lf 11215908654132681342992) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 15101272279) (lf 8389615723)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 4362592305) (lf 123710025162911) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 6778331173) (lf 116561118134336) (lf 6778331173) (lf 6778331173)) (lf 1859779) (lf 123710025179297)) (node (node (lf 1695889) (lf 3359063) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 139653278580836) (lf 129205167055019) (lf 129205167055019)) (lf 1925327) (lf 15638257833)) (node (node (lf 47832446984211) (lf 11275395112) (lf 47832446984211) (lf 47832446984211)) (lf 483379) (lf 48933972254741) (lf 16040927441)) (node (node (lf 2214846487) (lf 139648446742556) (lf 2214846487) (lf 2214846487)) (lf 532525) (lf 14967070875) (lf 139105000063196))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (lf 125907571875973) (lf 15772459235)) (node (node (lf 10805715081) (lf 3375461) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 14027432077) (lf 16846266603)) (node (node (lf 7896026205551422750854) (lf 14227767303) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 103367511432038939215151174) (lf 1007699)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 123709890977949) (lf 140204511707326))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 8486430125394151096454) (lf 1044961022799544484)) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 1958095) (lf 15906726061)) (node (node (lf 119309428072601) (lf 94568200896536) (lf 119309428072601) (lf 119309428072601)) (lf 828762948696850582) (lf 48934106603593) (lf 7986798679)) (node (node (lf 88521223381137) (lf 102266795671606) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117023) (lf 9298154428528259072156) (lf 3522821))) (node (node (node (lf 7379454317793297612932) (lf 3162443) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940888539839889416) (lf 123159530176596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 1728595) (lf 69826438324327)) (node (node (lf 981886983952621714) (lf 92369446043676) (lf 981886983952621714) (lf 981886983952621714)) (lf 138001528610971) (lf 15101272277) (lf 8523833403)) (node (node (lf 11208532131) (lf 13087752250) (lf 11208532131) (lf 11208532131)) (lf 106115691389105) (lf 140202699579551) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 1013431976714764496)) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 87421443301523) (lf 12482723847) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 12544182333624451366932) (lf 15638077617)) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (lf 368669) (lf 53332555817045) (lf 69827243663423))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628003282983) (lf 16912449603) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 15772442787)) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 15906611405) (lf 16040943787)) (node (node (lf 10330573011789929414664) (lf 15033171975) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578662) (lf 122610110882003) (lf 679987)) (node (node (lf 53328528777241) (lf 11543273516) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672815) (lf 123709890928845) (lf 3162371))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707362447494) (lf 14362992726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 40136939708425) (lf 61029808365639)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 53331750363153) (lf 16980484325)) (node (node (lf 7969822186296669536392) (lf 10201096216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953526455) (lf 48934106505241) (lf 1900760)) (node (node (lf 123705863938193) (lf 109963377180726) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866543) (lf 69825498701915) (lf 3211529))) (node (node (node (lf 95118293049477) (lf 3293515) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168319113) (lf 139652204838996) (lf 101716168319113) (lf 101716168319113)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 702645114753925252) (lf 3359103) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318390276241) (lf 6107619411) (lf 13503516619794991923246)) (node (node (lf 121506840682651) (lf 105563585773596) (lf 121506840682651) (lf 121506840682651)) (lf 1126004372998078634) (lf 15101272265) (lf 16980598971)) (node (node (lf 11476983971) (lf 116560715481146) (lf 11476983971) (lf 11476983971)) (lf 106115624272048) (lf 9371950412022486253726) (lf 3408153)))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021381) (lf 1013430876934635680)) (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 7315529805) (lf 15638012073)) (node (node (lf 118208171548823) (lf 1105987) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 119311307415701) (lf 130857723101360)) (node (node (lf 10805829783) (lf 11274936360) (lf 10805829783) (lf 10805829783)) (lf 11658900736126495326236) (lf 53332555767837) (lf 14093884496544902529086))) (node (node (node (lf 319495) (lf 3506487) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 13422420040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172895966150788) (lf 59930430971973)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 1695823) (lf 1941613)) (node (node (lf 119307280507029) (lf 15435874311) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957927) (lf 119311441649815) (lf 2056371)) (node (node (lf 53330676293649) (lf 13892943916) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405495) (lf 123709890863261) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 15302516836) (lf 26940786663433) (lf 26940786663433)) (lf 99135164195684672269221896) (lf 108203214782563847118569510)) (node (node (lf 1677893637) (lf 3391859) (lf 1677893637) (lf 1677893637)) (lf 35737416605737) (lf 15101206733) (lf 16980484269)) (node (node (lf 10404224882845128286226) (lf 13892780056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526441) (lf 53332287234073) (lf 15571026104)) (node (node (lf 123708011454617) (lf 117659958689846) (lf 123708011454617) (lf 123708011454617)) (lf 7084410014100092207262) (lf 69825364451415) (lf 3162383))) (node (node (node (lf 918828891648401540) (lf 3260753) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8560118009301034123400) (lf 138552827412566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 876621) (lf 1621353597059760200)) (node (node (lf 954848893111279748) (lf 3473791) (lf 954848893111279748) (lf 954848893111279748)) (lf 11879686289) (lf 14295916691) (lf 16040943791)) (node (node (lf 121506840682637) (lf 10469629980) (lf 121506840682637) (lf 121506840682637)) (lf 9224227823600260169882) (lf 1794139) (lf 16846250171)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (lf 106115221553312) (lf 53332689952801) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd341698b4288d3150c2348548986718a43158aa29863167428a4c2f8d3615dc3af4c2d8e5e1452615c10702061f4a614c20f184f0c341964c05845e0d3a442c417180920b6416888516830cb439b851490332d0440c4c258ad2150a611c5670eb509061208b0c9843042c3a98338983f110c32e4c1d85f60bac04d4be58ade1d6a3ffc55f17c91fe647387f88fa31f443ff47e18fc2021a60dc361157530661b18aba982f03140b74c158d1a1d5a609c57b0eb51f2e3e58818982309241a54c0f8d421d6240bc8e7102d3036340864c8ffb03745f247cd845e1ff413887cd1035302e1398ab187da2ac440b487390e6120a604cad91109301e4588814980b188c3204c038bfa04d2600c04b04e52ffe0718bfd8ab606f409a4bfb86c62fe62b5875c97ef03945fac59f16f92fc632287330a2d2df62ac8bf090eb1dc43b98777140628f4535887516f92fce20b8b3697e3105c28c4bef86c22fb62b5875a97cb06dc5f24beb8aee2fa634b875697cf15745f2c05902752f8e1ae8be18af21d6a5efc1ff06592a66071851690eb29ac51e8387070a263c4e68a990dd21e423e0c4830f8221d25eec07b05692f6e45587fc954f1cec3178aa70f112f6655887f897af15ac5904bd5851a0aca5e9c121069d2d4e3468b5297a31d4411c833695970fdc1ff83cf15952f3e01e803f06752f3633c823904d52f2e11c867b04dd2dee5bd878b09622df25e4c6910eb1223e47c888e845b0c741df8378844f089c005822c908f1f9446a8846978f02d404d46698cd209ea5e2c6fb0c6619aa5e1c5e10a021502178c2f101352f06365862f0c952efe0798524977b1cec3d74bbb8ee22d625dcc30705e6026a437c0b50596026a3dcc7b910de120a5dbc8eb0f752dee3c8878d0d9a1b745bd4b5388962d4c3a0866e976b028404f83ec976706a42c785f2976313c429847a588c2028c22e47a38f4a1c943d14baf8e561cc43d0488791ce221a5d6c74d076a0ce25d5cba101362ea60b183d306f12e861428ba0974f0d843ad4ba58856192a5d1c87109052e861e88376973f273c1c289b0973b0f5c1ec809a97371b5c50a4b998bca1ec25cbc73d0a852e56144837c972703c45c8c5c709f6148a5c7c7770efa2a525c6c31d07a60d325a3c3c1168d2e2e2ec87a096cf06741bc837d03422d9a5c4c2e901352e1e1ea834c969f0d8c5a74b8583a205425c1c69b0ead2e063b8878c96ff1d042914b7d8ee62dee3ba849696f30e3c1c089b296ef0f341e7809a96eb09fc0f7828096e70efc1a64b6d8aea2db25b8cad70a2d2dbe1c9896a96db03c40ab4b6b871e0e4c4e54b69864a0c8c00c4b67859e026a5b2c62d0c952d8e36b864c96c30be41404b5f87ba0d325aec4b309621e225adc5770ead2d6638087ae96af1dc43c44b558efa0dfa5a9c44b0a892d462b8875c969f15ec350875c969b077c2bc815896970f2c3d74b498812102c23944bb865a2abc322407d85560ab425d807c968f0f0c04d48b5916a236c4444b4585922d0e0d0809a96831f2c4184b3f85de026a458c8f111612cf61e2837896771b7c3c54b3989fa148a21fc47508e612a421f47c98f922292598c57b16612cde2788516966b112c23a4b33843e09ea400c8eb10012be657c888496630d843b04b2f85f20c0c4da4b2d8dca1e2a595ca9f1099207e475881e944f289c00c4b2989ca11d2593c93114a6026a459c8e7116527be4f7891900312c96181827e96470c0c3904b218d061d5a58fc79d163b23dc4504b1b86762c6655a8812962f18c43274b15835205b2589c5630eb52c4609a8837906e23e43fa4b0f810e120c3f088eb10e12c361a5834f035604b2585c7410a36193a584c5bb0a452c1e3488756960b149c25987909607171c3c64b018ee21e2a57fc5b90a452bf63418758915322ac4544afb8aea1d7257cc8f111452bde27d8544917f239c45f48418fa2210257ac59f0372181a47bc8f911ed2bce3bb874695e30694065812a95df17643034aed91fa20ee473883a95d714c4574c8fd15cf239c4494ae589fa1d1a571c2390cb52b8636d82ff056a02b439148358fa220d256fc4fb0a812b7609b8adb905a2b6647887f695af222c4194ad581d613fc2914ad386c21d6246ec8dd0e712b460ff864c8fab021c02f87df11d21f52567c07305691fa643087c7810e1f1c3f44acd80e602ea565c1d501351efe3df8a4d0f620e4c50483c5071227c2564c99d158f0d7c5594ac58d222b02561c4110a2d2b0636d864c91171f344454abf856a0ac40f8829691df23c44774abd86ba2aee2ba875a957314143a34ab7915e22ee47c88ba956b23e441b4ab38d3a1d62558c8e7109d1f4e00280870f7623ac3f047bf8f5a1f4c386878a8f7b00143df87bc955f20c4556c8db11691f4e3d88ab10f5a1c0452586ed0eb21e2c35f86df0dae26ec52482130c46190c45787d311762abc4eb83cb15592abe3a8865b04722aba558c7ad0e02292c33a87590f161b7c36b89bb149219e4557c99d06be2ab61c78a08955714042a448538fa2214a554c8f111092a9e2d685bd092d2a96045808d07bd2a8e00284830f7a2394439482f8f9220ba550c4eb060a1c8254fc8f11059075e1b582b0838f075c0e3809a953b27c44fe89f7082e144a249c49300312a6e3a9810b0aaa14ca54cc5b50b92125a54bc42b0a41) (ReplayFast.packedGroup 6 0x23c63c0849111d60c941be48eb82d61242474c01511bd20361d083c514d6176462f42178f6e1ef440688730d8a085a473c2b105561b3c36d8017001a08a2472ca0d051a00345068289051a005446548e381222d22470c75319b5006649c801891b7251446d48d5920e2352467c915119d232e48e88ca91bf24c451348c9926a2322460c941118122ae48588aa913f24f444f489b9292226a44bc90f112d21fe489887e909324944244497925a125a205c049081511462658450889b132c226444f8996113a224c4c30891111e2618446888b130c222444988061122223c403088d11162018444892f248424b4017802e125a006c00d092d005600a8496803328bc00c48db9472006246ac9590031233e4ea80189197281c00c48c994560062460ca35003122ae4bd8018913f28cc00c489b947a006244bc99b003121fe4dc80189093287c00c449189220062205c40b003110362068018890f121c00c440988120062207c40f00311f1642487c49053212441447f390921fca3eec8490fb9120e44f8482810f227c0434005913e00123edc89f0fb521de46a887e90d7239446447ef91ca1fba42fc8e510bd21a64758ba28f7723ac3dd47cf91d21f3a42ac8e9119d07b642a81ec833721540cd402590aa009240ec8551039219e47388668fcf23c43f3458391e2160a405c8ab112d2026455886a900b236c460480391b621a2354c8f90d511f8e47c87e28fbf23e43ef40c191f2030239cc8e10e711fae47187388fcf237c39c46a991961aa22c1c89b0b05120e43b848283db202c0f647e3901207b20cdc80503351f7e401819a81831fac06040878fce021a3e7c7df010d1f0e3f18086804b1f3c01240058f8600123e2c7c5000911562a9845496d312445b44c7799c632aa619cc7518ed30ae01e8c2a97570c745d54871898e21c25bdc40718651ff62ac87fc96cf10245bd4b49812e2d9a21fcb49087d1f5601d87d499b7154466d4aa7881e2a9a671c2fd192533861af8c0e96a715a45a94bd58daa2f525d0c31d17412eb618a8bac969b0d845a6423d807e08f211fc03f047d1be626386f889b3130426c44238802108a37bc4c70ded1096200842488431004210405f8076017a02ec03b00b9016e01d805a8893010422444478082111a222c0410889136e26084da822b00f408a4113807a044a633c4cf18cd1ed61ea87b490df133c4374439881210e2036c04300d901ae021806a89db1324276412d808a04b2097c045025d04ae022812a84af011c12b4253808e094a128c04704a1096602382588be713342f94507881a141a21dc409087510f6204843c8c73103c31c45f7899a17da2f8c4cd0be117d626685f488a3102c228444d88161132385c4cf0e1509560238254889f102c227406f808601ba632c2d118c92ece2668bb295e301145784cdf87960ff266ec6230cb5336e278810b0a612ede3f887e58fca021a423c005176e1fb23dac77d0f690eee42383ba99b3042c4fc47bb8f76001266bc41708c1335611c826e968b02d45a24cd38e6a0cb246ec8f911b9334617f82ed0135333e1448376959b1dfc1bb406780ce2b32438c4830dee21c447588d0999b0dac1554ccb82520d32664c73f0f6116262c485850f61331e25b84b905613316022804706a50d26635809b063a0114023834898d727d46354cc38e821cf435e4cc1863a32fe3bf828d06ed32f637e87ae997725341078966997312ac25b871e996f02c401b4cb588223102659c77f0d561eba655ccab192532c61cd838912e932be1e287b2995b14342894cab8efa0f141798bb902c60dd41bc832318ca1eba654c7010e35201e403808688ab180c22a852e8383021c0e088078fbe23a440343e3811a022c1f14ca7899a132430e4ca58896151a651c04b02a52ef61de8847908e021a3f2c8d50fc90dee3808bbd18ad0dd61bd873f06e9328617e81d51599327e10789c6993b0c345e84b698b16326c0c1807716d1326e2c4858b06f132664fd8a030bb227e2566c4e91599325e0398182990b1b8438f4c7798ee321264ac3a107f5324e1e283fa8d131a24380872099231bf4367871e972f2ddc04d82eb07f515962f28565172e1ec240cc32d103209aa647cbcd191b2064196450d8e6614343224c8b8236150a644c4f10a29321e26784cb0ce132163908723096e1aac24b4c8387423206376879e98ff161c2c2854098fb0f241e3809a98f7084c10389a898f3011c024867098ef1024205846c87b70f6c1ee809a98eb133c264872098e713c42994c71892a172a2e8c6930c9517362e884890b9931be38087ac98db18b462b4c6b9232026a634c1010ba6150a633c62d0c5e1c2a632c6b70521318e10c82890555318614481fc868f0d1c13f45d589ee17542974c5f8eca1e8262ec073039e062a3dbc8e90f6e001242cc8e510b1316e15c833698b3040429947d991ca1f6262bc7010cd5224e30387c98f92224a62ac1850306161c25c85ca98a71b743c44c518a8a151c28085f2989f2a4c3a889e8989b2a043a989e898970bd41fb4c498ace150a623c8bb1025311634e875e98870e4c50d487990f2120a56cc55b01c6167456c4c418db6194a56cc13b105b2b644164c3f8c4619e45e68c070c8530f635f878e98770d943ae476186be1d8261cc30d067530de2e38522986b135c2314b43869e)) (q (ReplayFast.packedGroup 6 0xd5c3ad4e01861a0eac19c4b73863a2dca6c0c20f1b021cd43998b71065937fe222885f10e537f633a86870d3a1a6c3488a91135a29345468623082e157406e8d81841e36026fdc4e508ed37e611c8bd10cbe2d56402883c947300cc21d4931926212c45aa46b58d8628e2357c4f709f22a8a2edc6b50d5e1c7a082c109020a1f4a086cb0f10e6176c3de810d17610c5e18b83190f7537de3a8867b1bee1cd43998bd11bc214ba6fbc7510472197446288c31082202c5e887370a5d321617f84e3190937d62f28ade9be71d0429248938ab6224c4704df18cf6110c3a7846108c61044268864b0e3218846f7c6ed0cb1379617e83fa98db31b43808de49ad31d2c2ec879c85c31d2c44788f70a5e35a43ce420980b219ec3a882391796080419d827104120b846154d538d8e354a6f6c66f0cd60b541284deb8ace1d5a6f4c5171bcf302409b4de58a761eca6f1c4e50aee187a6f0c80b107d2c7e58f86029bbf13c42a8859d0f0e23cc4438ddd81c614526edca85184629f259bc551166d373e2ad859d1b9e1e1a6ecc5511911351e1da83151a8e2bb46104dd786ae37561e583f89ba70d5c63e83f89ba3156c6184dcf91e6221c28c4dcd87421eca6e5c2fb159d28e63128d52833301cc51c418f831e06643034dc985860af41354dc7857a21c264ac2db19293716399865c9b871bf43bc87ac919b24244bc8b0e8d93021c173c82705cd120e3648483119937060d9810702710fd61fa8ccb183936fe1e5834c9b7b101420085129b7735ac6cc8b0e9b7314043a34db78eea364a6dac33719d20ce26becd7d027136ce03b80369b6301ec25e4d7d9afa09c26d7ca67002e003400a88da91d3294c47445a78eea1dcc4af800d0b4d36b636b87889b571dcc3ba8d138dae344a6d4c6dd1a11344e52f86dd002e00346894da78dae271a6d2c2db07f5368e1d087ae99eb0ee41db87e08b4f257c3b9877519e916062c085150942169a16cc03d007604e212ac25505b1368626c860a9b3f127424d85189b3b21f432188590845366e26c88a90c11210e206840f0e8d001600288428f83130426286088943145425085168b4f1f0444e85a69b33101420085168b0313cc2c085149b2f176408a484789e213d44238114900f1f3c3f088570f7613d428a85170942108a0e1c8070385365626384c50f39101e202840711b9364e4d0800d002e005444b4d91870228626b9c0e3041e35ca6c7ca4d1b1b1a6c6ba4d8b8d2e36262b4875c9b0f13cc2cb85148ba310a42e8468588521a143254d8580ea2afa6c1c38113ed23a600688e89b03191445c88b7106a222c1968737153135fe1ab83ff07f20f2460e4d7d845e04041a94d7b936a35e66ba89b09aef28244eb8d7586ae1d62684ca0d1a1135ce2ae8bf09ae31a6c4f84cef801a33ba64fc207193d35be37287909adb137c3914d6b807a00ec09b4d4d9a9a15126b4c4410dda19aa6b3c805106135962ee81149ac70eb41d787c29ac3188c33c86428f7313643dc887a9ab303742cf8d590ff9357e20b8d5d88c2191445888649ab7222455686449ab31fdc5548b7c9aaf2ab43214d558ede0e941d94d538416190a6a8c9db002e003400a88ce9a972aa46a54d4f911e1fd26a6c1290be615026a5c55b01ba167c28a4d4985a6094a6a3c76f076530363168c0c9a8b10443224d4381b2039c5514d418f3a2ba42974d3f882e191269ec5970b3621e269dc6d70f212e2e26b84d31a3d0ece3a58b8a8763042c3a98315105620cc55a888f17b6308419d8533026e0ecc1d8823900b2014c69cc7c310be111a69bc69b1a0534d63a882390cf234c2601c10b09e2156c4158833111e2f6c4458c029a6708e4698c6230cb9300e4708c030a2934be5268d2d8ad22fa25f8c67d082e2fc2695c6db1a531a4438d4cf1801a33c2693c54b0aba1d5c34689f09a4b1a343364d238dbe1e42690ca350659347e2eb85dd161d347602981bb0275346e026826e818313d408180c09a33336c5424d17870a270268ac9bf0dba33ee0068cfa9a27005444f4d11870a26d2687c4f50a29343643a878c9a1715a45044d09802e005400688ca99f3112c3468cf89a0f2bb43cf4cf393ea33ca682c68d1a0715a43ab4d018e761eb2679ccff19e5335e33e8cd699ff1e343c887730eea1ba40064cfd8d0e1d6267dc015002e21fa67cc66b0e82150267bc8f70f3d33d600b801511a933ce3c687910ee61dd43748cf1802e00544f74cef802e00544554ced86ca1d6a474c01711d133a611a8ce88e2b1c543ac4ceb8ba61ec2674c2311855339e09b88371759339620c8518840308c4100826e8fd3130c3f4844899c71a0c316864f0c9a12cc21c4cdb8d0e1d5a65fc74d066d32ae383866a825f0694065812e974701cc1554b558e7a148a5a4c4eb0e452b361448acd002d2cf61928cbf002928f61928c9b0b8a059400a877f06f128e617d84e7017528d654f883894671e042c9416b8f0205ac2f08592945f18bc3a34a2b863a0f545aa4a27864a0c8c2484a1f82ce1e041164a0786220c4c3de49d5896e12cc29349b982c60f4c1ba499b863a0f543be837692f71df459e42eb85d60bec4ac4117864a13fc08b816901a125665a3809b02c60dd2478c58b0f0223c449cc32306f924c639e8524925b1d14293492192de083c4c4490b861a0ce247cc30d066d) (ReplayFast.packedGroup 6 0x38ec5e489fc9d0b3a143014e3b8c76188c71d865d100a22226f7c5d31bdd3aa62ce8e3a9d4f1bb46b44ea586b62aca751c57117053a861e58bb90e222d7e5a587b30e7e06b45af4e9f8f661dec2f84cc9833e068c6644e7983aa071463e8e789d3b0d6c74dc6990eb13a661ad839e821b105c33b86230e9e110c44286450baa1e9432c865d0d8a1b0410a82050586043274bc0ff140227d448c839319620e644f589b306ae0bf46bf83f703aa31f274ac4171c893a4e1c989ea9d23165428a4e8f875a0ebc5874e8d8d422d42745c4f101c630c2744c2b505561ac414b4e878d1e19c254dca9b1145115645484550a253a163e4852e9d071a1c3ae4e8180b20c343a882391796398c1068203185539fe34d8b5a962f1a4458b4cc999920d3273eca030e0208bc34386709cf738ac29a4e79983a0fda73bc78f0e76193273ac6310c9e1934371843896232c444854e738a8a15040d680c30255320647b8c809c7320fc41d880b11fa38e240bc8170ff204ec19582729ce3151c2a28c510e8a06bc6654aeb86960d3c1d0810115d61e8a719c4510ad2113a602ce330c952be657c851286170c2c6024e698ed639a2737c4f10a5d39b622e86591176218a735c4fb0a4139a63b68b0e9ccf14bc732c7330cb1397631987469caf042c2aa8c210e6e14c2728c7330c8d393e348864b09520b2e391871905961c2a720c0db0ffd38fe39187190596319a6b0c20f1ac138e6298872f076535c634d8d709a87165c2cd8d429c6b19bc0f78dec9c6700d421c4e258cee188c7124cf3888619621cfc68f0eb103fe1cf89eb07222de44ba80ff0daa33ca718c5d30f59387e72889f690b71f1442d4dd38ae230526b8c57b0ead33ce4fa8cf30dd2393a54eccf313652a6e5548514873f35c44fc8e3913f62a744a98555073e19d434e86910d361a1c4ca89fd13e227fc02c84431ba627dc2be84f1082e380c23089cf10c6223c54d4dd393ea38c436686dd1c3e38cc6784a9d873e395c1cf8e41174e15d44fb857b13e2105c31d8dd3132a35c44fc84f10a960e7c33a874f0886188c54e852f1c4b224444a88b110062014322846104ba197254ecba70af60e7c6b889f913e2110c3a7857513ee13c42a586751c72174c64c87710f5a1bb438686590f1222f42ca8aa91539374e34e839e9b03196446188bf101623f4297872f1ad135c66b88bef12a535c61cf8d711c7d03fe4fa87910f1616d42e48e3481f303e400480fe967f0d7c1808dd318fa071459f83f68603075418083fe9ae335c44e78e030ad2158c4f889f701c6380c2a5839f0cea39744ba8e2513fa105c6c04e259cca1e343c887751c4939964fa85b50b9238946788e618ee61e2a72ec39f1c7227ec6ac8e569ae335c406980db01c625d44fb8b918ac62e426b8c39f1ae238e44fd839f0d0e27fc33a89ed13e635bc6148e578d2227f26b7c30d0abe08e43a880591cc620ac4198831156a2f6c3e58bd11a3a2f2c1388203041a0aec615439f93ea0e7c4ff87570eb20d841af8953132a35bc4fc85690ac627c44fb8d271cc935be1cf89ff0eb20d7c4ca836112a61d5c2a58d75139e27d448c852b0ea6042c6b789f70ae227c422680591caa034c72e8e310f1a1cf43ba877313aa33c272ac30d1cc604dc11787f70cde2a7c3168c2913f935be1868e3913f6038c601832d185239544fe439f873e340c4fc8e57073e2cc44a98e391aea273c72889f701c608e43a8830d13f6042c601833b065a30a441c820713fa2aa44d98dd90b2a35ba728c5710ead32561078644873f35d44e7830d1ca238e44fd89f10eb20d841af8953132a08e402c8e6113f20e7c4fb87fd8ac61d5a1cfc9f10eb20d844a9835f132a01646ba89cf047238e44fd855f0ea20c3472883e50f0a245c4f680e31cc6040c7338bdb0ffa04ec0d8839f105620c455a87cb17a23254138439f81c60cb4103800584060834002839e9ccf038c4fa88331852399671689fc9cc70cec41b81369cc3157c3a8844302160cec41e883f10062f6c4058463027217fc29a4e5f8b3e396a72ec5750b8e254c06d89749cb713c428a852f1cb32aa44484e57932a0d7c3ac4e519ca227f44fa8e2c9cab07fc1038c0d0dca26ca728cd75139e38e44fd8e5113fe1d5c3ac836106be254c4ca867d13e234142b889f913ee394e0718c031851394633c8677132a33844f84e4f8b6a33c2726c6831bd5392e2b787569a4f19f420b8d269c93222c41f4e47916a144a71cce471c7227d43c687750ee61b746784e479c7227d42de85ad0d9a33c2693cd271c8b038c6c04e43834617da720c68713fd38fe34e89949c7b23744154e3b89e214244f8854f153938e64fa878b0f221dd43b985bd19e138de2bc87569c6b1dcc6784e338eea1e32718c78b0f221dcc70f4e2f8a62353c09a4e1f93ea16c470f41b7836e04d26fbc4431bed38b636b878b16ce1cec3254e2b9016230a714c5b90f19389e40188a69bdf37bc3d644938436088c2494e2593ea1b443718cf09c4718b43374e2190ea36b270fc5c319e12d8e34a8b629c3b0e244f54e1b8ac62b7a70cc2d31c2f0b543d74e1589ba12f2709c4170cfa2df4708c8b50c91381e1668e069c1f08541964e0d9c16236c667c323199d382e192816506f138266108de111c1381e0fb829085e30c141784e058eae1a1c34d844e9c07))) (q (q (ReplayFast.packedGroup 6 0x22ec73285329e47105c28b4f21877e0c741a54dff8bb2175c6ff4ac38c421ccc561864e845b0efc3bb822c961b3bec586444d8092113278fcc7d1996026a122c31d048a0f441a5422d863a08b4065834c9e3b17243c84f1b9c3635342448585123228e429042ef87ee0fe41778adc97eb03745fa4d318cee34c2120c01304813c6633b86231a7d14fe29f875c9e2f135c0df860a9e2b05940c44c1f8cee188c60f4415882a106c5514f098c4619dc20b8ebb1e121912789c5d907661cbc2974f118eca1e72787c71b0e4212b405b84ec9dc71c8c7718720956f2adc32c4f0d8efa0f543d74f0b8a661ce640587389e13202c45b4e318dda38c2783c7510886042c73d86589e0b0114781c04706a13c0629d87ac9dff17142d9800c9dfb149429184b108753bee0228047069d3be60658a2a9c571d3c396872f0cba38ac2994241863e0902140c2f700c608741404ef79b8a14ca77ac4111de72aa454c41a587120e144e540cb81960692778c749075a1bd43cf4a9b8372167c54d4eef8d4215dc3b04eed8b2a1e32775c3bf07ed3ba61e68ee78e0a1eba54dca9b0c0d3b9626784cd0f593b8e355870a9dc316742894b6796ce3b84537855514d93b862ad855114f12d9e4b089650a9a258a328c6d716ce1e2c39d86509dbf06f474b41a5834a04b2233c66d08ce19ca76ec0df009e04ea57fc56115fd3b6e3bd87b09daf18cc37d867280db01b40ac415582aa009c0ac4ed58b4a376274ac55d0cfa3a52764c009002608a275ac0e501b62582677c39b0722286229fc2490d1e3a1c336853f0e860d3a4c0c98119dd360657c86029a83110c3a585530bb2360439687331a812f1e0ce8bc69d2f01642af813a9d271ddc3c08dae83fb0b3c16981fc9b731dec6dc4327802e00540068497064e210a73ecedb067530b661687869cab0f2c1fb4e49841e0c4c06a832c99a7334c32247098e120f343d744218c8a190c25184209adf0af415c865a9a4f1a045b24649841e1922629c5c918a52b760ea8adc99330be45ee4add838a026a03fc185030612e403f486f87960fe41fb8cc910dd27f638087ad035e1eba4f8c0a3013e18224f6cdc50a5d246627d85630a4504360ec83fe81ff03fc0868ab31329245e34e875681ff04344ca80ff14020d7c74948458d421d5a3e9cadd185104366b789ff0d0e3a5c76a852b1ade27fc12d89191a4e27dc7258dd3089a04347628c98877b08d411887d2821b043474b89cf1daa1d4c0858d6f13fe14ac48c8d2713ee374c2268eb513d6392c4fd855513e2016476b825b01fe28041de833b107e20ec5ed880b11fa04e429881b10e5e3b3c50183b30742379472443bd821a3a5c4e78ed50ea6042c6b789ff0a56246469389f71ba6113472589fb0aaa27c402c8e5501be3b5c07f8a01122e27b44f9822f046219bc310862d13fa083c33e83bd184220e441f88b1101619143218531082a1b0435743bd9a4e27dc6b789ff1ba627c476a852b123211341178917021a3a5c4e7875302163ad472589fb0aaa016472a80d513da037c11887bb108a19c4376823501fe28044f983bd19ea39f21dec555010206ec1de81390eca3b246b44d279d2e273c0868ed502161d4c2958ed71ade27fc07f8a01123215440718d2713fa3b744fd8beb13e2113402c8e549dbb038c2a884f102161d4c6188d731806223419687d11db7097409b4d279daa35bc4ff810d1d2e273c72989fb0eae349c2bb89f09db306b40954ed593f235bc4ff8ed51a0a27c276acd6f13fe1a1c4fc87fd021a114c75a89eb1ade27fc07f8a0113ee349c4fe862d1c3e39261cc89b29c3f0bf436d864b0c9a1c8c11184a9087135ce085830d1d16392419d4d6f9d2e273c1868d6f04721d4432a810d04b604c407f8a0112321a6c6b989f908a2042c6f1833b13f620e42aa8aa91d16387a6b9cd371adf3a5c4e782390ea21954086891913e2113c02c867b1da627e46b787570d2227f4186820f1796204c40a8ab5155222c419d8d7302023b526b7ce97139e0c3474b89cf021a08e44f8867b1da627e42b389fb0ac627dc2a58eb513d603fc50089ed13e63a5407189fd1ade1a441968399196207fc4d982fd0db62b845ee84ed0e453b5e74b830d139d3b5657b89f69da71d44085855708863b4429987370e660cec5aa865c9da31d4444c88951082201419d87350cb93b3e3438ec49d9b214c44c4ecb8ab616743034de38aee13942368475005601ac05780b11bc618742c28c329d931f444814ec786ca1d62762c70106f6315c33886351d870b4c1284ec18e6e14ca58ec7a1163a181a75fc4fb0ac6386c57b8e73035a148c75ec5850be53aee3a8810b088631ca75cc0d701c21eea75bc56f19d93ad607f839314013ace18b833a9d6317942b385469a0f1d34337866b045e1bb468388f8821b254c0868d7113e13aa607885289c77083c61f410d92a638ec4ca8363157627dc22980ff1402245c4f689f30eb21d6c754839f0d32152c2b58579110622244ff89fd13f227ec44788bb10062ab40864ea986c63abc62280ff140215ac2bc857513f227ec75489f69d5f0d8c74d4e3b92a638ec07f8a0106c23a4a756c8bd1552144a755c75104722f2c22b865c9c77254c71d8bed13f138ee71d8cfd13fd38ee3ad857913f615d44fb80ff140219ec2298e97139e1d4c11c84430b3a) (ReplayFast.packedGroup 6 0x309435b4e6186be39827adce9513c532f661783611bc530b63bc8cbc984b24544ed83890732273c4d882fd1bca1b3c1468f5b168d05fe35b891513b62b740bb81d502fe3d9c5a3828f06e905fe35b891513b62b740e28bb903b227840e8895102ee06c42ca8c2513ba156c071817f0d7e23bc3fb88a30c161344616872105ae0b441ba8f66985b038c34d869d13ae2f9c4c948ef955223bc616417f83b224544ed8add038a2ee40bb817f03aa3dcc7ba871f0e361a6c2764f7585ae0b441588375173d3dce48a89db15ba07145dc86b709561c7c1688cc71ee30e644d84f6195522d02730c30307fd34ae18189928d6f1adc4f349398efe24e20bec17d13621adc4784ca18d96193235bc5b50b921adc7308d50984b17142d98d5091e30e644f346b7896e3d820bec8f1139e05f436f838913cd05f64788ca105fa05f40c082b1056a07c46f283ff059e0d7c14b82290d6e34aa478cca105fa05f40c0891513b631dc47882b1056a0a2446780c9064a0a1414482fd1bca0ffc1b6835f045234ac633874691e327a406989150d7e1b7c25b86db0d9e279c4f18d510eca23c42c285b30b0e16bc14489dd13c2233c07480c312a2373c6ef841713be30944eb4ca185fa05f40c0891513b6002c07780f50062009c4a889dd056a0aac36d86cf13c637941ff82cf06be0a5c4c98b471d2a32844eb4f6f850a0aaa7b6c7811ed7059c1bc4f6993ce3d9e1c489ce9ecb1ddc3c587770dba1b346a88f638b6a1e327b0c5b51ebf1b346a84f5d8d9a1e2a645c50319152a5e2b88a969eb701cc1584f598b4606e42ec855316393d5e34d8b509eab15bc7014f51841a080c3de4eff8ce219ac39d863516961c241284ec38db21b2c6d74eab86aa0d326f9c1650b7e01ec0c34c618e02338c636862d00163b0c3364c019bfa26325bfc3a107461ec43be80fe9563188c3a682390cf2197446288bf108223f4453cbaf17a120de191863504323182359c5231dfe3bf2302c139106e0cf22edcab104e10d0627d8adf1ce606b477e8009025504ce3ab8691151a1a1c54886230d3a26b434d844f149a19d47a88101041e16344f3812112d63a5453a8b1309f62b7c7018341068a28643878133155a191420885210c1a16142558d4d1b5e1de43d7413389a2174c27d88a70266034c29185950c1a2a1c2af81bd0c090d063ab869d135a1a1c5488691151a1a6c52686751ea204042c689e71c060d741a0458d841e188c186875104720cec41c883d11621f2c4028eab0c890d0650c87570d3a26b43488a8d041e1a1c548869b089e293433a8f51020225ac1b28e9500b204a40938345068229d427d8adf0d661634099838101a603fc4988e928b1b163410786230f962ab41398d610c8a0b6c35f84110e3e176c29087a71b5e16dc2f946b3951a25ac74a8a7515be13ec02c820f1522188c3a38b7f02661f2c55682731ac2191416d86bf08221c7c29285210d66161431c8daf0016171407b4b7f95be13ec06980db1be62dfc4c684b10b0a16ec6d78d4d0d661eba099c8ff10621fec2e980591dbe04cc1968a8707d217945d78a9488ef19e4311820f0f962ab46b086450d7e1044391847705b630026b3c6791acd38063a68e009ea32e0c7a84f538e0a1c6a6b3c6230ea208e46148d670cb93d465268f4f15ee29d43ab875b0cea1a44343869d151a2a444d684170c46083c74a864512d622bc45c836106ba2ad440e8a1913ce0c345e883e717993d3e66d844e9e9b1b843678dae9e97059c0c44f49851a1b3c37d86bc9e8f15e45d2c363188928ce0b38a328ae72e9421585731be5366643a85b10f1116066cc85809c9f1b647274dff880637fa423c405108d14fe347853e8183035c0604aff89f62bfa789c77d0ef21dec6784f0990f61362403cd99100d2bae3a58aea8b0313142c04dc58ea63712755c67b1d5535ce2aa8d728a671d3c299441588021052783c5571e0d2e2e2628b8a9d771d2c78943bd807e0ef272bc7531cad041601e81049bf31d446fc4d1f898a347a732c74f1cc937fe2628dfe9d17155c7844e75801639d2636c68118d91abe20286ae908f00f442348cd92fe2332566c32315992d0e77d8b428a7f0d6c29f424180220902664c54f1d750f761ee8cc899331b8464c4e058ab63a2a6f1c69b1bc50c660248e04833307840cc40c186320302442c677110934ae17e8d2a9c3b0e4c70e46858c5a1a122e8c6d90ba11fa602087e882d7140c0b54d158dbe3452471c08b11c5349e36b8d269b4f1b7c6d34cab8c6632aa67dc9bf19f533c64fa8cf0822f03ac08b4e938efe3a4a719c0491c6511460248450889f01242274f458316061403b816511353cae535800d1e553d0e0fb82529a430c340718d2106753d066108f3f90821faa299c54f088613c43118677082e191445788b7111e2024445853308c2145c79ec1010096034c0ab4f3b88ba17ec2894f39903a09aa79bc6790c4608e4186820f0c8a22bc45c8ab51176207419d88f90cb609ac1378111058a0f9c1c480a117793cd6146837c8d871b0c37c4f338daa1e2a768c10b0aaa06da6e2c33b1da220f429988051b893cb611c8f2c9e6316ac2db80169e5f106c10a86449e5b19ec7694f2b94d6005c00a889a9e53188c33b86429e4f01c4004803500520a741518379017612f40bb816c9e4b17647044e65911e)) (q (ReplayFast.packedGroup 6 0x26fc375808f0612095a63ac7f711622212184c38501fe0c241df8f9c86130c743bb837684af26fc12b838513e9095e12d86870132095c4ed869b1482298c33a87511f7a26fa047c9bf0416096c35f8099011e1324267872105b60c246ba89db164630fc5314b2389960264267866b190e18d4128410d8f6a096c265848d0132133c36f8f4d021a298c343866b190e18d41288d75195d043635f810c901b083c137410d96461d243b284cb091a123c26484cd090a133c6b088af116623dc4798393141a0bf4390869b14820e241cd80ff1302043452d87870b3a294c70d8c1b14ae257c4068f2d07ee0d5c4ed410d8992133408681d90eaa1872591c48514d63b941c48f128f6b268459182f90d3a31d23b4c48d091e133424284cf0ed21d9467887b514d5381e1e587b296472c8c4d04cbf861a0eac65f4b23964626fa631c7b314d50a963b88ee48527123404c848f054a1b7c68a8d130526381c35f8b231342082c6318c8714c63f2445c881d1f9631d416d8f21179a276a7e5c099011e132426783090e413f266b089a098c726843bb86bf0cea1a1c5318c630d361d245208fbd9ac2188c10588af117222ec40e838f141a3c844ed82391796197402c844312be2fbc52b4b238d3a13242678b231f3b0e3c50642a594ce0a947c8c399137d09e61ad8278854b0a8463a8a671f223f241528caf87262832152c6bf05421b6c7e589db054a1a746578a6b0eca1d4433a8a5f0c46132c26689a104721a6c5208d61115e22cc45d88f30cba110c52b8e1b14a61e1c7ce8fbd1f9b3a544af4caf899a133c6574fcb872628341ab8eea9f93298c7e4848f090a1bac150868718e93f2624786db0d02381c6434f9d8b2a123424784c9099a12141fd861b06d6296c0c38f9c9f7b1234247848503be074452d8f9d8b4626027c8c9f50712299a647c5c90b6a005a640c5c10f19318e26784cd0f5a29aa180c301168e0bba5c4c4fb14e924e62bb8567089901fe1b780110016026c0b1807e86df090c0ad42a9832e04d2144ca7101c6259a0adc01105120aa449c815b13722e520adc93900220a24154815b05d60dba0adc93900220a241548c81191e2d140ad821917120acc0b18fbc82b7318c0ad8393132d323e144836e990324e4008828905520dd40b18b9599a20dba0adc28900222e540ad837502c633425cac93905120aa41b7c6e10561056e49c82890552056c37082b282b700445a282db18c6002c5ca82890552056c0ff8f9d06de060c0698393142a285c4e8830d191d24e6008800b172a0a2415480171272058c6408f909f8f2c645e64c818022002c5ca86cf002d176e0de80590bb50cf61078a8a866b0cf439583348487090c15482890022002c5ca8f9d1f321dfc00b86e1056607bc6404fc585d63e627e1c36107fd09b616182bd04d93f06008800b172a0a24175824305523e627d7c0e30b3a156c3c388f511e620d44438b4099030a2400882eb043207d43438cd10cde26e43ac87571f1e0d92631c2a9051200440058b951f5e318c15982b103fe07bc0fa821905b60bac6688f9d02c626e43b18777171e0dd44f389ad14320e845a28fb10e9a060c54880d30d0e30a43368c8110553c861ab8f209f7f22c46b04fbd896e061a7ddc7350e4e0cda7d8c3ab1f61145e28b8fb995ae30a27dbce9514113ed63bb878a9f673a545274bd386ba2f4a7d8cbcd163232727d7cf9b1e99318e008800b172a0a24154815b151a1ddc7ce4acd8b8a062a41bc39313a10aa6008800b172a01ec1548acc8487090c41b4b898022318c17b8b889f571ddc5814f378ea63cda7cbc393142d056e10d8f97056504be0d38b450592026c058815302b60d140974f9d86460a241bb837d034e0aa4008800b172a33447ce4fa1851200440058b951f422b341ba807b02c633446318f989f4300441548fa1168a3eac0d38cd09f5b1d941d94fa39f460fb27d5c2890022002c5ca81871272171400b4f978da63e5a7d4c39314253e9e4e88fa5861a30827d1c1bd16dd3e8615482890022002c5ca8f9d9f3a3e627cfc44d0ce50aa6144801100162e54191807b00e6005c5a38b9d0c6e24e43bf81a717560f840fe82d705521af27cec2890022002c5ca83230432318c5d1807b002e18dc49c81fd034e026a7cdc6e90daa005a7ccc2b10dc2239a7cbc6e7002d3e561c98a109f2714840bd85249f233344158442d885a03d42924f8f8ad615ec2264f8d8ee23e2e3c584b70f1930d602b8c349f130ed465f4c71891631c27bfc5b10b8635425cac1670f02289c5ca4b97830e01cc5cb40d781ae343a686c3c106e923c62e08d0c82fb276c0be81d5122a23c45a38f7e9f0f12a42944f6982561512478c8f11ed22e7a7bec6910ca61c8c3ab84a908d613b27b4cf6911e305f448a89db15ba07145dc8f7d11e13e1639084ad0e353e0e22785489f031df47744f7d850a0dd40b381751f020ac20becf7d1bca3dfc7be82fd02fa24544ed8b4700e6061c0eb81671f031b843678d509eff3df47b4c17d1a463da27becb9f11e326c47b288f09ef7167428c4f798d9a1e427bbc07705693dd63d082c50f393d9e0dd8053027130961e0828f06ed1ade1ff83f9060e2dda0bfc30707fd05f635b8f71184a1adc0bf817d05fa37947b3891513b62d1c039818303ae162c25b8d509ee71cec3d84c2582fe) (ReplayFast.packedGroup 6 0x6f40b080030e560cb4419882f17b622a442782d91dbe34743e083ed075a0ebc3cc87cf02be3c2430441618e56013406f813b15b60cb2001c2e305ba0b7c0de874b0e921c9c001849907260e441c083e701fe3a4c0b085d30bba07b4269849f0936098407180d5049a191c45c88b71152123a130c4991d261d2c3a487290e4e1cac19688331062222c55684a10c8e09362408a7f152229d4526844b1c3507b60de82df05ba0b8c001839307220e041f381610bba126407f8e9308f21d2c3a687490e521cac130832d106620c45ed888b11522ab416c8edf026a04ec250860b0f860404133859510b21fbc21084c9022a12fc0f680bd152229d44f3898d049a03d446d426181fe11e43a5874d01a6038c06a84c90b2a182c45687d105b21f0c04387e10fde208408a847b04be04e20b0c49901fe3a4c23f847d08f21d2c3a4872b02be228445688a3114a23dc41a87d11162219c3d1832d05b21bdc07180d511a6234446c885910be200440f87c70892058423d87df045e097c130810103da134c23141ed8e961d2421081ed0903369c3c541ed94fe2a445a98a4c82bf181c24e860880070b8c16e82df037a1d2c3a687490e521c9c395839307220e041f380ff02be0cb44158833106223dc5ed888b11522ab416c8edf026a04ec3e0810104ce000c24081ed153237742ca85830ba617743e188590846190c35f85a914fe2a445268569194916a63bb878e8b071c9c30487a309b21a946ce41ed83da17740c786090b52136443b889c83db1f043f287cf113a21ec2d48da080071f040f685dd1a3e1f0c00187ef022907b630487a309b21bdc42a887a82bf03fc3a587490e4e1cac06980e301aa13242ca85db0d461be42c18607114222b447b87d10f460b640af86f704be234c46887bd103e07b22c1c5d70bba347c46689430b8e24ba0afc7490e521c9416c81391a3e181c45088a311ee1e8c6e386f70b0623440c9880102bd1be65148979144a2e4451b45db8bb6177e53a898d0b8a16cc6d745db8eee1334267cb3b138113362e385b10b862602264c4c909971ddc3c644c994fe246453a44bf8eee369c3c7448f8f821f4416c874b0e9a1f0c3f287cf010e1f843f7889d10f6208408a813900b2097c23d84d90c1618242eb85a888f71c9c395847b08fe1eec0f6c28303d910863938420891b0c741a74485882e2a621cec5d91c710e361ad875c861318e43a342a584ea0aaa136c4430a5d095e06987d282132c64137409983ee094204bc22d01fd023e26484cf011e33c452f80990212283412b895f06c60d744d089db1562083c531871f05b6025c7d88a6a84af33c452f808f144624a425f84c9099e1c6438f86750d3a1a1c34d82db1342298c520862300b2095c52b874f0886155c10782731026205440d888f11762a7c45888090cba19647248d610c8a3cbc231823704661ef4352849f0d5e1054469852f0bbe1be212bc69b14821a744d08cf114be132c266826c821302646788a5f011e132c26484cd099e0d5c1af83610e32276c55889a112be1a6c5318a411e5a0c2204cc099141a042452d82a512be15e412b42a5899e13240478099141a1c6434d8a410d0e298c0848a5b1846295c221869d134233c452f871f05fa26fc10586230cea0164796855713b63d546af8a528213133c264808f0e321a744d08cf114be1a6c52084cb099a0a944af81090613295c136ce1b1d2a294a084c2a512be026450684c9011e133c38f82fd137e1c6434d8a410d0e298c34e89a10cea33c452f8f2d13b60e7453581090612299a084c5d91e5a276c221874f00b2157c10586231aa61da445788b9116e350444788f7103a20241c6826d0a6a0ecc61a81090f690c2629582a5099e13240478099141a1c6434d85f90d3a2684520868714c6257c79689db1c0615f438f82fd137e12342478485045a27d43c885c707162602152c4cf0992023c38c868714c60c2453382a514d61d2434d8a410d3a26846788a5f15761d6c529854b0ad63b92184c4cf0992023c04c8a0d0e321a744d08cf114be1c7c17e89bf04161a1c53182db0d8e0c2461f89da8613133c264808f0132283438f82fd061226fa04cc08f0992133c04c869d0e3102666788a5f011e132426789a10726299c152871914d61a1c34d8a6314821d2404c89db0eb6152c2ed8a5b1646257c55e856b14a63b9652b8c63882e13c42ec84431c4a14ba591ccf114be133c264808f0e321a6c520848d091e121474a8a53072226042e387908bb7133c264808f0e321a6c5208cf114be2f942bc8fcd14a5026626784c9011e1c643438a630d3629044d0809914b6308c52b8f2d17c2257a04cc9a1099e1324047839314ce1c643438a630472318c34d8a410e3e0b6c33a82a514d633c452f809914ae1d6c2b585db12bd2ac63438b22813317642218ab0812f026404b84cd099e1ecc7728ecd8efa0f7a703c1010a6933c604784c9099e1a4438c406b805601aa631c4cd099e0e841d58c628a2317641d98baf0e5a0cb428886448fb301743ec87c2995f06fc3e3433584720cd2653c21d1eed321e18a8f888f6b24a425f83ba873b13342678e06861312342478485073a0e344c08cf103a20efc1fc42938202152212bc1df194d023e246848f011e297c68986db1f223b0a086cecd0a5d023e3da82930d7e123c242863b021a)))) (q (q (q (ReplayFast.packedGroup 6 0x1df41ea899b06de33141bc8e0b1756059c0b1884300e21f7c270817b096212dc2558f27196e2b3a270c08f0f320d5c43d836f00060c7443383d5198a1df41bc81670fbe382c4218bab00e2058c5d087290e561ec446989291432283c07186e113420cb4419888b1ba2138450949a1811e07fc6688ace9253023c4698071063a33141c98f4d125213860e384e1031600cc25e4929872629d44d685f1125213244afc569026524a6348889c91a703d448c88cd0ade17c2468c6e71139233607a8433886614a244ec223086b10d4329487b99de26341c9897690cf310c54a4799811e000c3cc88750f1a3e2c3c5859510f6219c07f8b9f070a0e1c3a88753139226444b889c3160616d468289c1064e26ec3688c9f0d45219e43d800302621e641b288750f163e2c3c6889d078a023c6598589002e219a44ec00310ea1e342ca89af139a27a410383970ea21d4c4c78a9315023eac6828a770d46293a43dc00310ef21d459d4867802a003424b840d081e023c3d885891aa200343a887531182102c4648ded0bde1d547b4485f811e326c00a800d092e210a3ccc78500060d5c410838f07220e043cc80ff171e21663c68f8b0f1632042d689810daa25c2410ca1b0ee23e343c6878b1042342436a86b1136a266c42ac38501fd20862c485b507aa20064bb87c1870e03fa3ccc78500060e3c1c080ff171e1e644e6878d1f161e2c1ea899b0b121ac467d4799811e000c3c2838101fe2e3c1c88ba110020f541e98949131e2a2404d80730f3229dc2ad878d01c6000c4c787290e5616543e085b51bba3cac4468bd5106a2f7a3ccc98f0b8e1e62400c38101fe0c743c28b8f198a333c3c2838f07220e0407f8b8f06ee1e6464d87c10fbe31943d789cc8fbf023c6608b3d001a210a3e0cf8d0b92263a3ccc785171e1e323b4c5210066148a127c5210a462d7451c40038e9a093c3b4800313cd1da63a6824f0ed1000e127874d0e92279400189930f320e7a3dacaad0c811e663a6824f0006264c1af89d107eb0e0407f8777071e1e2c36f89b0849f1d24127800313561a743a4824f000626ac1ad8758849f3a64047879900061d2c4d289ad07260e6c1c48399132e25bc4ca899106ae0c7479083bf1df6093c56e83f48f333a6400186871aea265c1c089950eee0e3c3c586df13211da61c9875d87361c964e886f982fa25ca351c72b01c616a4394855d1bb912ee05980b904fd11ee1cd839912ee26d42d985c51a121086319877f1e91099e2b184fb0e4e1cac48c852101a6104425d400388f6000c3a5874d0e921a8c13386870841099e1338a1088431ff421046a393ca285c1ab8b1314f913263288a8c88f7023c001874b0e9211ec50b8a11141e1a1c66d85670ad2284c5048e95142a13247168a188993038c394872b1ba222341cc8835136a0cb436d81ff181911ee3a5874d0e9211ec26445838ad2127634d875e88f71d243a6874b08f612742c14651841e1ca439580e31d2a0cb45268a471066222c6e845db948a29b474a8a7a8b532b5c196458393ce277c68289dd0d0e275c74a89e30c5a387c7b8447b88f6132653e89e514e6380c1ab8bc90ad22a2c25fce95149511ee047847b093a275c4ee86871c5a3d6a24ec6871ae911ee3468d05084335d44ef40038726000a0f6c6911bd5000e001874b03da0b6653f8449026507b616c80030e961d240f68a7d150a37ac2108691151510863a4874b03da10840018a8514fa37ac33a85670e4e1cac107832d10622ab432284111cd629cc74a847a8843034c071842083db07b43a58003093a336a24fc77701fd127624e8a790ade15dc5368a451d2a349c53d449d8ace158c2b48a6f148e3a546938a8283db000c394872b0822336c2a5849d0ace158c2b48a6f148e038c0f68a98893b023c2a5874b0e521cac53c856f0aee29b452280e315323a544468a7b106a0cb40ff8650891f1ddc240c38101fd11fe603864485b3000c3a582d90892152c2ca80030e961d24394872b08fe2a1453c85630ad229bc52380e31bba07b674a888d071e2a0c41a89c50c5a07b223fc5670b8211f61c8898488932a1c2b38a7e85b31d2c16c8449026629fa224c5c10e92112223dccdb1cfe292a224ccdb0722262a16cc0030e9234620f6c683065a1b9456840038006152c2af855b03da2e0c52141ed8726000c2ad855f0a9617e43a5874d0e921e4c16c8391067a07b427d8a7f0b8e261219ec4950b62177a0f6c1ed0892171c53f8a91067a2932224c1ed131626144be833d8896353216cc7490e9a000c2a5855f07260cf4290852305b200cc4eb8a4b149a0e0407f831d0eee1d1c316843b09661e3a19ec7490e96000c2a584fb19b629f216cc749152e14842918411084e034c1c080ff1d26336c393872b067a2a44545832d10622ab461e864682c3369c36d89ca8007000c0ff820f040e058416c442194fa246453942d98e920e0407f8393097e2a444e58a8d0db63032131c4bf1522272c54686871881058600181bd0e5216541c882d901c63774446888710a61f44452813b0c0e098c0b042d98726000c103820f0e920e0407f85db0efe120413040038e961d2400180d301c6036c1c080ff07260e3c26485db0efe098426785c7130a262c133c56319b509863bf8a91139609363198f4883db279c4ee85c712e505863cc83ec8007) (ReplayFast.packedGroup 6 0x30fe4c2874f131530f6525874f148930763bd8d92982f275c3a98a44980f301c4ce86771355301e33e8679149507d628e86530c9607d43a1862f17bf005424b800d10852f1e4d5874f13492ee6542874f14f12eae53d874f15152e563a88b94973f27943a98a7c973b0dec38083430ce12e465c88a7e972f270c3a789c8972b1d3c4ef4b918e9e2a421a0c4fb068215125c4c77116052dde63d8c9f13212d76192801896a73b642a04ac1843e18b4560408f811e323a180c08f060101fe047807e86df023c1b7415b811e056a5a3c08f1729090e04782428d67023c3594b45811e3e6a5a1c08f1f3104be047812e8d6f023c35b4b3f811e3cc259ec08f1f412c8e0478bc685df023c1774327811e0c9a56ec08f1e3d2b6e0478b3e95a3023c73c4acb811e39c2558c08f1d412a9e0478adc952f023c6bf4a6b811e38b2178c08f05e10036047800c802b023c00a4a67811e33fa51ec08f1479298e0478b3c94bf023c60e42eb811e0baa473c08f11cd25660478958802f023c00b4a5b811e31f252bc08f16890f6e04783da94a7023c5ce4a41811e2dda51cc08f18ed0d2604783489447023c6684a0d811e2d0a4fac08f18a1276e0478bb8937f023c55349a1811e2b2a133c08f1755071e0478b468137023c04d4071811e071a031c07106b60d7c13382a500c6138433482a51f1a1e3449489d1136a1d441cb8a1712ee1a3c2da87571a121c1c7808caa92531e347c6838f072226c44b887510b6a272467d868f0e0e32ac78087568cd319a41c787088cd326c43a989c2854b1dc43be817a80c701c41af8b3b02f601c41af835b04ce2cec41b87510dce1a3c469887b026237ac3ab8d030a96158c334839314262824507859d0d4607fc64c808f0d1e0d7c1ad89290012001c03b82a500c63422494c08f06de232c192816506fa24a44724669949a29d433489a1043a32624d0c08f0e561ca4071836f11b60c9428187470c5a2a34242888d106a0cb40ff8c988cd3023c4a2836f0262268446d8077043a0a946d780638bd614043d887ad07b22e7409582f700c619a42a449a1864a05941be828d1b5e24a62f58c6e8dcf3e5c54844358dce10d2152c7070c660a34152866c906f20dc4f348d392520e4c38447df93a21d4450b479993420e44384c9d10ea62842133c07106be000c50d824d90ce07ce1c78391070227344c780ff0eee1e347c5878b0b6a1b547954071800604c43cc807106ca07cc0fc824d07120e6407f89b10efa0f143a887af0e022722126c00303f2279c4e58751070a2a4407f877d078a2d620fcc9cd07322a520f9c13100e20d943cc8003049a03fc1c4838713ce26b454a8929131a1d445488d05149a07cc39d877903f21d5c6f5856314ea387c26441f98cea1a0c546820f1d2a29d42ef826683e7023c4f38751152204c41b28003152a24a44a2870915ba1f7c1f783cf16ee01cc0f9848909162afc25b818b182e26fa0f9c08f00e625143848add1a0a29344d681f311a600240fc80311d1107e60c1818b0b1605ba0f9c08f0c6a07cc15581f9051636e400b41f3843607cc54687471d2a2e22469c07304a2234c14b86b90d621c1c6e5866d0d0608a2469c2ab05621b6c11447df80062a544948a0d0f5e1ec42f587de849b023c098807106ca000c126877d171e1dfc3c0894913d20e6c79587510ea6263c5498a811f8201ec68288d307e20fbc1b68b470ca2276a469c08f0efa000c3c0877f1e5601ec4a488d306e63f12469c08f129227d41ba424d811e04c403883650f32000c12688d3078a0fc41f78a95129227a41cd8b470ea21d4c4c7807315262a047e08d0513b619441b58187030612dc0188dca93b7121c0378165017612ac0c348d3849a04c403883650f32276c3d78a0d0736234c4b987510e02262a469c13106ca1ebc6678e0b11a6001c48a87510e022302469c08f11a60a1456e8c7691a7023c03d88d2941b023c3d8872b13ce26b44a289290ea22e642f78a91150e30743848d0507f6026c5268add0156263406d87ff0fee2a7c1968c2903fe2a3437382b493b7023c126813100e20d943cc8003152a25241cd898f13b627d61428add1bc9276e047807b1292234e2448fc48ca301ec1558cc70062062a126c08f026201c41b28799000609341e283c307820fc41f789af152a25244f4839b01361d443a9898f00e62a4c5408fc11a0a094452788d31e56059c28081870b2a16cc2d78a770ca21a8c54781ff0c5a2e8c1b4874691a726bc319828d05560ac435586d30cda2a3c11487551d2a00d40188a77030613ec7c9424d999e09343d888d30b1e17ac2c485ed06ea0de4142832512520e6c4d089bf000e24543a988c8937f023c56e8b96934325cc3a989849253279c3a98a7e91a7023c3d78ccf167a1f7c1cd892911a6001c48a84970ea21c1c460492992e626043a887071315234e0478b3d0f62333c469800d00ee0a3465982eb0561234e04788cf0ea21d4c46088c90e1217bc56e8c1d19251f7e4f38daf0ea21c1c548424d811e333c0018729135e2a544a489e907361d444c78a931c16226c03b824d1e56059c1ba8379050a1d0c56e8187030616cc2d780d3006200cc53b8a891ba2223441a8c29151e1a0c32740718f320d5c0bd807109c32dac50c8399136905ee07f8e1d1b2101c6047879906ae21ec0018867063a)) (q (ReplayFast.packedGroup 6 0x1d2c53f492986c20d5c66848d38ef617ac3d647df81de36ca090cbdf00061f7c0908b950e120d8c5f6470992a21d444b441218fbe2f7c001868f024225541b18bf90e111e6600a88d48cd325443a9896282431f7c3478bdf0242000c15283930cd21e645fd896a8f332cec494466991a619a479987988fbf2f7c6d487de9f331b4467d4f97801a005400b889e96d32da45194da982422f7c7cb8f990ad6336a64dc9c50daa3872121c989138e16d412186d51b511f7e0908f991f2e15ac3ef82a507260e3c64d8d9d0ead3e6e3418e228f331e643b88f8d0f1a3b642da87531c513e665ca8f991f2e3e6c60a8b949f372e547c78ece9f3311347674f97800625441b2875119fa25a27c9ceed0a253aa63b887ae9a7f171c754406785fe073c03340b98e3202e438d4c77973a1d625efc121000634fc63b8bdf1eb625527bbc35d0eb52f7e63b8f5b1eee31dc0018f5b17bd31de63b8f9307262e427cac3a10dda174c3d94f9380063e441ae87710eb20e3c6ce4f9192c61d3c4b44f5b86ba2fb269fc687000634fc7c389549a7f34fc0018f5b0eb13e267c4854d0ab229127c4ca6d0aa6290a7c3c35d0eb134fe001875906ba2f7a090c1211a7d3dc639484170ab2144a69fcd3f189f313c3a4874d13c93d2650d874d13a134fe343800319a231342b58756989b31343a6874b13bd33464b6874d12a12f4e34786a1089d2b2e393867d1a7d04860908f7117c2000c4b68f1f0e96258c2b38e8282433d247b881211eed199e5f68cd08243219c0bd87490e960c7437381211f2a29fa090c56b02422f4c3af866715953dde0018f309ee33d240018f5b86ba3cc27a4cf490eb21d6c7ad856b0d0e33427b4c1f314353d6e7a4875900061a1c78f4f4980060d744aa8bdf87220e3c1c0894b129e254c1b78777063a1e347c5878b0b6a1b545ef4f3196de2552668ccd10e921d2c53e4f1f92da1d244b4440b8b56102a383c7070c6619ca400c80112eb0e441c0897480c71dc403149f994fe0e244fc4f1394ea0e244fb4f09801e001c00889450726232a781ca0f1e030e4c53a4ee5870227ba6c1cd83141d3b662da85c91aa13a867398524945f357c3bc8a2e9d13170c70e4e7982ce3872738c3d5063a0d4a59fc509099a177a56fc1850312067c05581e4881716dc2b08b3f001a00542058ade9c733e1c30f4e2d870e2632714c00d002a005c4644e1d802a003400b80189b530054006889e9b4f00341124da189b2180a6afc4370862355e24b8015002e102267fc015002e003446046e38b861b8c5ab48cd8b8a23325c3c31d170d33c63b88e28991f040409c4c178efa305a636c017109130fe07a8526982f0c743a34995870226524afc6cd1b5121be1ad8c4489930114024854487bb257c1ee44499d2a271a1eec9ad0693266c526406390de2d2a001c00300c61d6c224834919fe13241ee8c2314262a143a88add13c10f76031875b00060d2467f84c91772112463b83dd1729266e5468e9514e90f761e58dd70c1e1ec43d9873f07b914f61e587b10a7a0d341a8831f0e573864129434999fe1124031800306921cac60b8ab30006018c224872b0eb61d644cd8add19360e2407f877d078a1ebc38883f695bb0f2c6eb83f7016a30fc39f8efb06960b1c56e4c3f87962d2c3d8886f0a7a3c0a4cdc7df02f60a9418e83d513360d2c3d782d11e85305e63b8b9107120e6407f8b97078a208617e83f68e57252450d8a95152607e41cd8751131e27a4351cad1152d0d26001844919fe2084395806306922acc3514b8f910a22d464046a39aae000c43a878d0b2a1e2c03187591abe36743868c7b16961a8c647482190421f7a395c44900c61d6c00181310ac6199463b8c3f070e03fc1168b94869333fc2fc806306922f24559800310ea1e342ca878b0f0a1124031875b0a961d6433a8d5f0e5615a45048cf10e1a2d2a395c7290e5632dc5d58bc701c6145410785a88693018c3ad857106910f7677d886e8693000c52784491412018c3ad81310ac6305c1e58dd707ee0f7405a81e30cca29341c4839901fe0d244dd877d0126099a332c875160513265448a930ace31b2224c4c907ca018c3ad875900060e4c5c78a95089214ac5c8866511a535fe541888515092e3e031875900060e4c1c080ff171e0e3c26483910f1a367454485c1131d31f63c686d50b6a23a2264c063156633fc2fc80630eb2355c6af8c7d1afe0f941c9838f054a367453a84c9135936763c5878d0e1a1b3468a85850f59364659d89ba9aff33fc6ab8d5f00c61d6c2b18391187e0f941c982a5160629fc3a786e698fb33fc6ab8d5f00c61d6c2a587590cea1ca439585690ae232dc5e38bab01c60e4c107832d106620c44458aad0a2a165463e4d5f80c61d6c00189af15262a3c3a78a81162615a47d98a769aaf018c5e44d19949a2cb44dd4cff80c633f2678c727133a290c4eb8a4d1492083c0718c290f1620c435f8d568ccb0f941c082a501fe0c741ea834b0cca1eba668cc6d1525331611783a106a131b63a78a80955717ac5554c618e0231b4630866d079a07bc1284cb794e61d3c5364c9f8e0219b264dca910ea2279a647c9dd0ea229ca640c55d090931f63938bab041e190c35f8b5717212e7e2e18d08972b2e545cf4c7794221d3c50b4c6f8ea2275a628ca1306ae2782294c5950a51) (ReplayFast.packedGroup 6 0x273e4e384171375229e55a88f7114d0e961d583a5139d24a628189289f233bf401a85249ee317ec22e47df885e088c3ef4b618d3a2d8273dc0f31195381e0218156986f03c461b46d196f21ddc3c68f8b0f1616d4368838f19f52bd62a68af4998b223c7038cc49aa7307c2a984431cf52e7e1c98a8c9597083c299403b86ba00ec3ad45919596148c2d88b9e8a0f16442834b9b871e27222b9ca15173615ca64ac6230cf2354a349c6230cf232522b9c6930ae53d0e05486089b530c746d4403b80760d6634e83590eb1397e0728e5e9df70e444c14ef1872222aa75dc0ef1d75331647b8cc49d7703a400c4d5591ee223c62f8a4d1aaa29fa662c88f117614bc39787330f42331432e4d5588863aea6a4c79f1de21bbc68f4bb98e5a1e5432d4b918c46105c723864480772e442a5803b1416281448d8a1b132e284c50b835d0ad615ec2ba8a111412283c2ec84f1088619ec29788910c4e2f2450a403b80761234575c393150d1236246848089272cec36f87730eea1e442e48e1c891b1ddc1c78b3b1389053e20b8e2480772e4401d814f10cd121e36d8a230569100e18e848d1a920d320a7c14f0aea3c0a0a7cbf10af61b9c0bd814f072629320a7c56b023219ec6a084c70a96110c656889106ba0c7477d8509072621ec5b58a371286056c575862715ba3a4c546814f090e1a444684119872629fa01dcb9100760d742b5857b0aea2a045278a7709022ee408c838f139904664a4887508060f4418e8ba9013626bc549867b088629a451d89470a96056c0398253069e040408c813f18e6317444885b50b92189c7958a8f09262f5201dcb910a9600ec4d5835d0ad615ec2ba89a5133a268c2ec84f1088614bc5e4889115ce26a445888fd110a355435f8fb501fd00ee01d8f429eb315d44c14f4390023c7e1c8838f1ddb1ddc715cb3b12e12e864e186df0f221e2c2da85c90ee638a2201c31d06ee0d2c01fc2cd1e8500ee5c8854b07020e3c07f856b1dda15ec2018ba1007a010401d803f12663154491889915ce19ec40e88fd1c5609c41f383b29ddb15d43bb84ce88070e0407f838f172215ac5d084030af63c7c2638a3f0cf635025d0c509063a1ddc5d4854b139229f41ae857b02b62e842ec84f11df6292c129809b069e040408c813f1762210c62e88910b2a16d42e48aa90a0e00342898747082e18bc5454403972215ac1c080ff071e152c1ae857b1eb2100c2008a1d1dda38945e48a309eb31ddc2a5835d1e3e2bac4dd867b1eb12bae27885d9063a3bec2a5815b1742099c129809d06960d3c57583a1020204fc37a8bb118ba22444478ae70b2a2aa445088fd0c06181c28983b3093606d47344f599376110c65688911792189c4e34f1f863a0d7477d87771386056c5d0826704a60d3c09f8c5d0b6a17247998e28814f029c0e04eed8806101451485d90a5d3b862e48f2a9b5336a46a14eb5888625f23dcc3ed02be182417187b89cbb0e3c4e14c97801e059464b809a9b530d4c0fb83769a870d4c1bb82cd04a534e63cf87a30eca176453f4c898b3e03946444cb78db62a0a434c60702be165c434405d80ba09a2656c5d91cdd31862618d3898ab00f40208c73126530f63e18d6305ba0fb2313c41711622aa4107862697e30e4c4d646278c8a2f845f886250c4e350a5f0c41711622aa46568b7c978f06d43034bbf94ea1d947ac4bb98722263a5d5c391130d2e561c8838f12e123c64d289a312de1764478445589e223ec4808aa9101611525c8c35d19f92b7607480ef11b5053e18e811902ca03440a78c5491e313c44784a0d89fa28ca0a7c14f039e2832565c7731cb92a6e4fa85470352068c0c1492982ca034202dc4610f4a016a384c7090f6123c60728a9a916b170c3ccc00d002e1e620a9c7790ef6005a030c0ef00c2073c0a94437886e2efa394c7e908c51a2627486888e1317bc04d46698efa382a333c4b10b9504860ed81c90135000e09086690006198e1b08be080070484334866318361c9c394856b0af62e545dc8cb7187a22d433a8003172216743338bab082e3dc44448ea5155a32545e346678cd2050e1b08bc880071ca433186690ad62ee40018667183632dc5ca88b50cea15ec61e83610e4e1dc4384831f1dda050c5d584171ee2222455686410d7e2c020a1c3cb0ee20d8474d8dd702861cac1a848b58ad635d45ca4729974e19a2384c3cb1df63aac5a5834b023a0b5404d81db15620ff2334c0030cc63e4438483570cce2b7400186631c061c22333c9290cce3c7a331c68715a631846d4800312ce19a43318b1312c21d64347868d129a32ec4ad8acb082e22dc44588b512d62c4c4b087290eb6308c2a58ee112c922d639487710eb6152c7c946638d0e000c331896b18c20d7c65d894d0cd2259c68287571bd6256c2b1896512c2167445a8aca8cc7000c1ab895118c20d7c65d894d0cd2259c6d487930ee234144ad8f9d0cc6258456588b9116e20d4445878d1852165475a8f71129623c44b246638eaa000c3b8835706822c0c331894b1d520f143e04f9d8ee2000c3ab8deb0ac625944b08acb116e222c3c685951ee119a634380031aea19a2630cda900061a0c3168afd164235d41b0835f0cd234b42b18c609b672a543a689e69b53000c4948cfc916b22d47b84cd1952a1d245484bf995121d2c53c4bdf952a))) (q (q (ReplayFast.packedGroup 6 0x2a34107865b08a6145c086883d107e2ad441d87cb101622a442588fd195a1e843d18441088e1dac3b686ed10c21ee433887dd037e0fac117805c821b0c341d58e0111f2043c08882310219145e073841f0a2d04367c987bb05c606fc42e83ed088e043232dc54d089a24ca287c36f0db62c8c31686d10d0a236c7498daf064a2ae224dc54d075637dc64e88a71076212c44188a111fa11520c7c39307560e3c4e58a65128628dc1c080ff06de2b740dc852b0236236c03b8bbf151a143c5488687031e2934032c44b00ca2a6c394803702821d6a0c7c50f0756156420b867d0cce189c220884d1072219445188fb1c0223e411a849b031d143e10783ab193a19e428788390c4e196a5dfc9cb0db62efc1118c0d15212efe348863b0caa327441d88fd18be1e844a289cb02c21dbc07f811b06de236c03b82230da21934243844f0e82047c2a246278ab2189a5dcc7770f1a3e2c3c585b50d9a23a25d8c5410e8237b25d0c20f061a08e464e86790c4620e441e8a9f116220146148bb90a1a1f9a2fec5fd031d2bd657a8480964711340f74af5871e1ddc3c6878b0b6a2b9e3668d1494530c940b28f35002923c60b3800c87eb00ec1fa883690d308e466e48278472321a3f4c0a90fbf021c41382e48e5310fc01a84728bfb17f42fd83ed05c6097c394450f8cf232743118839153e22c4614850f0c89196e1d582390cf232743118839107a20fc55a883b155222c440288a9109623f46b086450cba196c22a86a5083a37fa368c0650fbd1166051860a823703a408d44558f421e8c397876b0eda1bd43dc81b508b106e62ba81b8872b16c474441c18472307a0dcc1c103722eac50943838d2229aa0dcc1c10a9600ec0dc89770ad615ec7c78a110bb22824507899713a232240728e5f111a110c41a8a17185207bc50a41b98382152c0dc856b11e106e60e0854b007615ac2bd838308aa0e541d581b8872b0e544f341b990d206e45368bbf148506e60dc859f072a28dc53f8a4d0bb213c457a8df7163a228445688a30ed61db447b885315521e8c1f687e90a2511562a589731eb226344c2897d075611521c1c6d10706274e78f80fe90d306e44e989dd13be275c2cf85d909e2181c58e88a1115a228c3b5876d111e23dc4298aa9195a1e8c1f6851308861fa62098dc68da33e3c2bd856b0a9625cc7ac898512fa0eac2ec8df7131607bc36847b5836a32ba368c97d13120eac4c285d91bee262c4bc897f12121ed20e0c5750381090e017843a83830704121448f99fa2a120e0c57b0ad607042a5803b091e265c4c989a3075633f4288c99d134a115428889ac891f15ec01d81c1091e15ac4e8813114122844507891b140a282c0b8854b19fa285c43486d0891f3e3c2bd856b0a961fa424781191e0624ce2ec83ab061a0e4c5738a3714ca29343688a9103de2e7c3dac6870ccd07be34181ee891f1fa42bd856b0756152c2478a6d148617646fb8cfd14e5123e499848f0a960e3c5148d9107560e3c59d87b495cf00f41ce8bce8f6b152c4e3867d0f6928a61c7878519fa34641d5838f0bb237dc59d89c892670e3c5d047e987ea1b561c989e68c931ddc59d40a78c0e029c30145ff86de247408d88cb044601dc15982b5031606241428b2282370c9408d89288937118422e825f0c020fb20c7cf17031e1fa4230845d04be134c1f68e690bfe1e82249c76b10e111660df87c71cd234f4301849b0a2507060e082438486284a199c78b0f1a1afc2ca8e470c91090e1c98a87071e124c4e241c182e2152c01d81310ad615ec7c787550486282c502891b13a2265c5078a111412176436a83b9076e21a450b81ef142a083c33e8627112220544518bb1195a0ccc137805708b207043044869876e0ee42ec8239088619ec6568895111e200c40288a1186a197c0e08cf50dde21a236aca0f0bb228244cb89d11236281450586d1142e07bc3338a148da3110c64e8de11959090e121899313460eac1c989ad0a22264c51483a48a2326744d289ab088632b457388fd07661d8c1d2c78d1f161e2c2da86cd1b25090e121838f1382360c7818fb50eee1ba463e42438a22090c1d583a507263d944f3424383de1b44499824307260e0452680ff0eee1e347c5878b0b6a0e3c4dd836f0daa00540068848848711541218a37146219f469c424388aa17640b882430cfa34e44a18a650ccd11562ec859d08aa3eb2333c67d0c4e20e447d88f90cce1e8a69cc7b514531cec3b18d068f6b105c27885d90f1a1e2c2ca86bf08aa144c1d988890e5a1ed2121cb9f070203fc3bb878d1f161e2c1c7824292670e4c1c089e701fe1ddc3c6878b071e3b6436a89b08da3277c52a89331452291453d867d0c4e20e447d8e5d11f208bc33786710e761bb459d8d3883df18b46f6866f001607bc67145118a220eac7d089de8a233e742ec8fa10da23ecc5258a49193a229c11c8c07041e20ec409882b114222bc13588fd0a220fac3034fb38bb237dc5cdc6e7070203fc3bb8b3b17351b462ec86d11bee0e4c1c78381149a26ec07f8fb18dca3ed2368c6e7070203fc3bb8b2d0da13e864f289d70726110c4f38cad029e29ac4f14f9d94fa277c52a893314522914186811917a219ec41c862714d629ea7a1c0a51e853e4e19b8339021e0ef2333c6ed045e19c201bc0770316060c01b858b0ccd) (ReplayFast.packedGroup 6 0x19604285dd00c9029e073841f16e2029a097c5dd178d045e1f6860b057a1fa2075c0e7083e029c56b851880cb019469e88290f6a0fb47a182e4815306fc1f680a90c15029e0738e0e80cb131c26287a280bb0ba47b7403b8076284c575803b091a284a01dc1b900ba10b40538a1900ca052c01d852308f605ea01dc03b13a228643b284fb1422176408b80eb05c1045e27d8a19123a23b41cc89b510f604bc0bd40d9920223fc40588050a1d019621689970076274450b8239014e286402e81b9061a045c0328a1101b20e841da89eb0296149420882b3142a10dc29184e110f62cf451e88ca80cb045c01d89d1142e052c292811b0822285410786790c46191445788b311e6019443d414b81e221ea08dc9190a4a10ac2278e1b0a8a06b475e4117943200ec4e88a1709f6284406c80eb876a27ac1d08a19123a1384286839b12ed03667d68aed1939029e08d8117085a00ec4e8805d0372052c1da89eb014e03640da80eb1cf506d629185250b2216c42e181b51a11029e216803b13a206e402e81170236052c1da89eb061a28444cb8a170472145c06980eb01e6232c0538c291ace20ac55a84d50a5a0cea053ca150c62029a28bc42d132e00ec4e88a17047206e402e81170236052c1868a110a4a10445838a150567083c33c86230c8a22bc55a88bb09aa0cec2968d32829727444cb8cdb029506d661b897705660c940da88ca829728442ec8a1708a208e464e8839107a20fc54f88b1100a202c2878a090d361d7c28b80d3029630a4239842b1429145e292857308221a4a287c5530cf6110c4f644d58cf2188c45d88dd0f2e21a208dc42d00ba13f439e811a85c31d0455a88f711f21e8c11786ed0a2d046e4af878a822f01742168997007627440dc84fb02360e841da89eb0eee045c06980eb01e6232c19180a701b218c40fd8a17142a0dfc6b38bb30882386a08bcb9312ee13ec48c85250b62170c68482b3036a232c08b85f3191506d601a802f17aa0e5c4da411b885a265c01d81b900ba2e4c4e8811b01a603ac07988cb100213ec05380d90c62285c50a82e10369046e21681b900ba24642d885c31a122e4c4bb8397023626d2159c637014d046e3b98b3a80cb13ec50c876500ca0ed44f584fb143203c429185250b2a17142d984e10f0e239408d86bf0565019618680648237046c59e88ca885b10b426a8bf0856701dc01a82b2825f2cf407887450e7a13f427f850d081a233403b800d051a0df409781d705561afc01a85290f0d10b626a887b09aa00ec287842c8a1b2cf43a2873d09fa13fc2068377119a0a34006442d8a1a017426a81b9007610b441b45179a4a3e7a216c39302f62dac59e838f01e205c4284894514fe176428885230a4a17142d985df1d2628a4204842d149a154c6fb82608a23251459e80f10e8a1cf427e84ff081a233403b800d051a0ddc1be812f11cd143e1d588368a1b017407889190b6617140dc84d516d605ec07884fb0a4a132408d8b3d081201dc0068035051a1b3c15944d580ba12041facfab1e3d0b8655a88a718d20cd206cc635014f0c8c57940678dee21c446c84d50f8d019655a88f7067231a462f405d80ba283c2868a190b3a1d9401d89d100ce0edc1dc891b141604c4186839b00ca28442ec854d09e2029c450888f11ee23746568f110c42195c50b868705c1019602e803b13a2283c2868a190eca0e6c4bb8067076a27ac4cb859d09c20dbc14c83b707720e8448d8a05141606e4098811b1196006c07780770a1e285410783f5142e1a1c0328a090ab219f420b86270a22205443285d30a2e2ec4220845d186a2e2c1de86c101b2384a28bc26b04de015c364406580ee03bc03245118ab2189c45180a687eb0c3411c867907ea20e445e833b1a6604042208a9a87eb19e4311820f061a2a7c45883f50fcd143e08d836f119603bc34886db044622742ff864d18e21cec3a1885e8a1b017401d89d100ce0ed44f5877709372cec3c6878b136a257c2da839712ed0fd62868c288497088c46541b5905630a20c7c39d1215019e01d805d141e265c4e881b900ce2e0c5044067923628145058cdb0eae285c33a8691193a2854313883880bb0e4402e8bf100ba25bc0dc80670ba617644d28cdb0eae1a6c22785410e7a0e92033c05d12de06e40338cdb1355019e02e803b132606e4033411f81b2343a033c9a30756019c32a890d1332267c3ab86910d3626a44ce844f082e156428881b5023e15640c7823b9106144a0dac4ef0e5e15143d0810112062104485418f8ab206fc0da83ab156a23dc65f87a104761cbc73484d31b01019e3ab86910d3626a44ce84170ab2019c08fc59509962652033cb1d0c0e1cbc57c405d872201741c98381071e263477680fe80bb2bd47818af507ea01742ec839314fe0e3c1c989cb128a250c51b85d3037200ec645818f15221a1c1f58a8d093629342258067194a150408f8741013637b4125866e893717642ee84c50756156420b867d0c4e213441c8865114623ec70088f9046a17f21f5c63b0c5a0584326864b0446086c204418f8ba6322c1d5838f139619545d08a8d090225141b788db00ee088c3688487089e047c2a3405d95ea01741fa410d8ede321c57687a080bb0eac01d8131071e0e4c51b894314ca272c1c080ff031e29fc2a684f109362a44130850f0d0e)) (q (ReplayFast.packedGroup 6 0x2f6c44588a90f962ffc76f813b020201341a9822f04d6000433c82b318c2166c69e8cad1cd218942c8811480030c740808353045e23dc3f0881f100e19fc000862b0caa04543f18d430bb20a0c35387630f39008626a887b0a5a06f41c080ff09c20dbc1c7839314ca250c51b8f090ab6038c01d802117e21a7417c806503fe0ca464c8069106e2c4428b8103010a3e8c04187df056e0fb415e82b911f220e441f883b15522f6c45488fd0276045c3cf804b003e165469e872f04f61f1454c8259040a104432a82628107038c2ad81bd07261a7417c81ff010a2c440808f2514fe040c5328943146e2ed409d87f50ff22ad445283371e8608bc0f485d304f604bc10a87bb0f8a203c041412f951a0584620864d005610e43a08468810b212c4278ab50ff20cdc09d8081845e012c13d406990f6138464c8e9305f2038c18e835b024609e45d48b6100e62b3c373804b00d2121c35f813b149a31d4546406587261a740de838101fe0dbc5328943146e156c071825f13ce0d6c0918281013a236c05e80650102212c426884f10a2223c54f8aa908461fe4454832d0b361232040c085072628dc4a18a6504be156c0718fa3057a0204196882b106623dc5ed888b11521e7c5ff82e9022d02060de855b01c61cc439b879f120623ec48087d11552202c4548bff027612840404065872628dc4a18a6504be156c071818d0bba124c7d182e5104a0b74196883317b6222c4548065025d0b762ad8737175e126450388fb083e3bca12fc0e304be309a091c36f06b6099c1228e93013632645c6821d0246236a0c6c39314ca250c07187c30f9e1fbc41182e51f4621344278493153e1fe42ec8c27065a2ffc189811480430e3c1c98a65128628dc0de855b01c61004010808505ba3e8c425884d109e2ad447b8aa90ff22ffc76f813b149a013434d818d03fe0ca4101820f1b6a211c5468cb5153106365548d87153e108c196859b0e62281c3cf86f310e50086071855b080206f41c080ff072600840c685dd1446145c4f3845503fe083c54681610d222b3c32685738e76099a22ac0e30926115228bc1071621124e425884d11ee2a7c5d7832c88ab0e4c5328943146e06f42ad80e3092618ec24c832d105620cc47b8bdb111622a43d087a31dbe115224cc1bd0ab6038c3988baf163a240c47d89010b361f44554880b1152145a249c39314ca250c51b81bd0ab6038c546899b09320cb4415883311ee222c45487a10f4611566c3845502be124a24cc55b0e62165c5d78b1d10fa24042cd8d9a8043038c2ad8401070203fc1b7839314ca250c51b87c3004207fc1078f51151a058405e86911882193446d8033005600bc39d8743006e238c243402181c6156c200839314ca28dc0de8021061a309c4158833156a2f6c6da804d027510061718d1d17b23e8a010c39314ca250c51b81bd0ab6038c3e18401109621344278851111e2a7c55484230ff222a4196859b17fe04ec2cb802088030e4c4a18a650f8e1f0c4f38a37037a156c0718fa305b615cc24c8a8d0b2e0cb4415883311ee2f6c4548bff0566166c69e84011cd218942c8c4f511b912661c080ff0726038c31d86910db6126454883eb0c5a2d9470587631d2617442548a4d0e3a3b7c3768cf70fe912661c9894314ca1f0c3f78a37037a156c0718499065a20ac41988f717b6222c4548bff1dbe04ec22a804d0bb2201c00081148933250c51b81bd0e62281c00d804d1c1a04ec74987f5093223dc6a48bae8ae70e4c4a18a650f8606f41c080ff146e156c07183d307a2026c2b98a9104c21a1c2c88a8d1336293463084e90b2e0cb44158833111e2f6c656813b14fe012c2b48b348b2f038c39b8a07009a107c09d8c091531164634383d107a6026c039831d0db60fac3168b6503ae0ac41b687470a0a03246d784b1031115ce1c9894314ca1f0c1c080ff146e156c07186550ae62a3433c8e45083a107c7348a07065a20ac47b8d490f4115ce039855b0726038c34886db03ae0ac4146870b0e3a13a405b8a4d030e3b7c2ca882c8a5b00ec798425f81c606f42ad8b11020e0c3412f418f8216063a294c88d106a309a1c6c6a10719145e5fe8021027513561c080ff047f1ddc054c391071e2bd47154083810606f42ad8bb502761fd43fc823f114a34f405442798d1e092413c448d97fa020409d447b8b9216d43cc442d98a61e343c585b5085910de317864c885b1b343cc442b8b921ba43c74423953e3d8208bc1bd1bba04bc3978116847f1dac55a88f7066e1e7c377823e87db1dac1d586f30f3e240c429884118b60fb212fc3ab105620cc4178ab517b6213c19b813b07da0ae45da825f0fbd01960de882f109e0fb441988a9105623dc2cb859b0ab61e843d1876b057a01946dd4117822e1e7a202c72f0ed61602040c0810041100617483b30f3e045415e8bb685d3166c3b58e691a7a0af43f98d970f45008639b831106262a6401087bb0f6e1fb442b842308b6115c3048cad1ac9020639b83110626121454c841f0f761f5c3f6805f0102365c4f842e1880a10045128a9912ad0ace2ad80e3037a04bc3038c3d0bb21fbc159888d01ae2d0408a883317b62ffa159c8350fa2392408a8bfe807700ec433803b1ed106fe7e38bd083730dbc46541b591e622cc4438e510a2500ee01d814b86c62aca073c1e9047d) (q (ReplayFast.packedGroup 6 0x2aa4202438d8aee0e32225c54f17e510d63c887730eea345220fc3eb0505056e14183eb02b5107600a800d18d910063b9877513010fae1c0849f07220e3c42c43a59c9a2c8a19fc5c10995056e141840107660a0c1c982d90a5610044b589ad0a1229344cd815b13ce2c8c7968a9082b71424526899b0d220a0c16c852b089a25145e4815b0c5a19ac33787030df60cfc1a18391131a0e0403880ff071e2dac1748df307d5056e284899b0d223a544a282830f260f941c78b6b10f605ec0b0806502b6088c1d288da85b317e416c44018506100434d8e3688030a0c1c989ad0af204cc53f84f10bf229342a7840113ce0eac186841d151a1a445908a910cf6327411c84431bee20e441e8df91b8a2aa440188050dde04041c8838f0b0226340b080d303a6328c6f8441d87260a0c4d68a4d0802279c2bc813314fe107466d8a90883b0eac2a78ba11bed10062bc813314fe0eec1ae8bc90d0e2a345658a9087db122c72743bb8af20d743af43b38aee0c646f143a5874a0f441e98a231692026a1d2c31d19823db416584df14c50ca679689e2862701c40c3431182ca0b940c2430b8f02382a174ce931ed636ba172c5af0b7e0b76514877f00290b161d083e906961f3409c42b98e5a22ec15c8cc4857f1a5436b89bf0c950af645d86231a620c2c46e42b98f2a196215bc69f165109b6278854f04d90ace36b89bf16c50a0e3c9850907ca000213cc16515be3c54068807b0e7a141451442638d82190a12fc02f087109265748bae842f088c24341b5836a1e1a0f4ccc7097232e41688abe831b31cc6a7813683030e944b7413b8a16191a097c96f13222cec36f87910eea1dcc2e48d92824b1e343bb8a9c814719f45f0404d85a21c2a012c5c90dba1e42000c03b000225545058a051236284c48e8a0f01c6028c50c887b09c205ec1cc802503fe0ca402683a1024a28541078205042a265c5978c9900be1afc15682b511ca01dc093c78102ce289c1bc405f8b3a1d942ad8dcf0f0e23bc31e841d11da23cc3fb88a311ba221c02f812f09e613d40dd87bb0f8a1f8443c82c5057e1aa2092c36f0d221b6c326873b0e8618bc1bc8e0b02ce232c44e8d088247282405ec6a11a0501362ad8a190b3a0ca40ff887b02f613841b7839901c6246c5028a0b009a265c5978c99022e2854102821502461afc36082ad056a239403b857f119602f410b41238b3a1d942ad891b140a282c6ef8dcf0f0e23bc508863d083a105c47688f30fee228c47d8a0911ba221c02f879f0f4215a427784f309ea06ec0d985d30a821f143dd844b10f21f843788a16822f326434e836f123a1b6c620864d055a0ad456781170e821d0c14288e500ee026c0d581af06d628cc204818101a101360ff817b09c221ec48e820f142a1a4436d8c0d1882193450b84110e7614640108883106e2ad464e40258076284c4aa855b1432167443d817b09c20dbc1cc83890eca038c48e891b140a282c7d784230d7e20e445188fb004a265c597869d009a0e840978117142a1b04362812502460adc1db82c513a235a418e835b14220d34665812701360a04465412581c6156c2ce8423114606ec22c8ad882472c3c1dd85291b0d045e34e821f0c9a326439d87430c5e3dac684404d8d3a1afc3b2891b140a1e7c3d083b30dda1a942e98a110e3a134430581bb009a28543628d1f0dea0b0c50b88f90a7e2742026c69d06de247410f864d19320ab415a8acf0e821d0c3178d09050a01dc04d8a33092204940c08928804b00ec4aa80e31426156c50c859d084623ec45188150fee1d947d786bf0712246c5028a0b1a3a00940978117142a3a5436086c502460aec1608f7504d209ac2eb804d0c7e21cc28c8a070b51048e3e38d1f1102368208bc95501c6156c21188fb102a1a440918116825f17740c88eca82470aec16082c504d235a402c8a111a5a282208bc95501c6156c21187f71a3a096c40a891b140a282c1dd832f184e0d944198c031116284428c8d8b082228245b28e81142d0096071855b0b3a108c3fb8d1d11f61d947d7839912362814505879f0f420ecc37686a50ba6175c2ee8a11004a3a543628a091a3e15a437a8cf9142d009635280e30846205424184a3094e14644468835065a0c441898025140e1eec3e188c7057a372437a82c30cfe01641344025809a0092041c7730105028e000806880bf156c28c860b0276028c6cf845b09b2017c08ac7dd110102163728e76810717242da8d0880d3126c3bb87750ee620044af8f1d1a11000626a8f0309aa000457540658d221b6c326873b0043099c17f8ace80031354296838101fe0e4c784838f10f6138401083a107560f9c4f3831d198200045f8869d05f20d6c091824505020d2c70682491d261c2c37084e30e3900061d0838101fe0e4c1d589e719820c7400081ff041e2a340b086910c9a1cec7068379086a23c2000c3930756279c1c080ff0ab6038c000809d1a3a014c13387f70ff61cec7498a9f1552108c3e586e100f60cb42ca82730e6e19d454c84110c9638541a4400187260eac4f383ad075e0e840de838101fe0dbc5328943146e156c0718d630fde21ac032832d16560002032c943146e038c39b8597140e2a340b0801b009a1a44706813b0e761fdc77a864a80031f1c12d831d037a0e042ad80e3065a20ac4198831111e) (ReplayFast.packedGroup 6 0x158c583439595063a54537432b8d22336c6938bc50a3a357c3ba8dac80e301c41958480869b1dcc1664347930a25cc796898a867f2fe40ad8a6e86570fd4001815b0f260f94000833f1df509162a48af10b25046e121852680e303c40388393048a0cac11086990f260d3408d8db302b60d1a08dce9902350d365268a870abe29fc1a689e70756063a1a6c94507ca13841a6887a86570e4c122807101e226b4195822102621e4c1f283951b66056c3338a74872b046c3418507068f1ff453a411b8f2633440ad8a750ac6046a195c0f10726091403882210f262f7c0ad8a75150e29fc2268a4d00b2157c0de832b15221a0c316866f045e0d1c4f383ab021618121a3c62d0d062c8418e839516ca0d1c15943958862146c7498746865729fc2ec879317be293402c855f037a250c51b8a65088619ec796868f1a82279c26884d309ae1bb437786f50d220c741ca8d550fea204c76f81391dba0cac3234395837a0e84747857f0baa0acc44c871d0fa2207416d8d7c848b0e4c1ca824514e90e563c9815b072a2f7a1a6c21f00c9046e27d84c9063a113c08d8af71c36353406185850f0239ac3b487470c6210221a3c78115c90b16341862d0cd638d46f6864d0c9e2c2c19182c485ef291c53c89e11e5a2a12162c6ab0e8e0afe3c08d5e8503087c562426182162ad4447869e848b01c4120c56f160d057e001800080e303c4321839300e226b40af8221149a2a1c2af8a8d026209044f383ab031e29fc2b18606831f000c0c74241949a2a1c09883e5063a0d6c589824514fe09042ec82610d3a25141e9809b063a138443d82f70502236c27f80ed02ca325c06880af068d0986608834d06962a44080822f09a9057e1c980710c861ae44d6407187262934078864302620f9412d805900e22a1c0de8381072203fc0af8ced131a2a34526867d041e096c4a2826107420f4c1e88c0b01360b6c16f89cb06de01cc15f82a109fe13f446d82b901ea075c0c442bf8a120afc2ef828d16850a8633f852284c30f944c689450a121384660836f0a1a177c33f86b282bf2a1c2af80030ac629fc0af89e70756063a0afca870ac629fc02c8a8d041e0e444c681bd0cfa096c4a285090f26057c1c789cb054209842ef8c0b05b60b1439e84fd0a36099c15c8daf00e6138c25e42c586de0c744a286a5058a0f4c1e885f5013628cc15c8ace858b3db417482b917b90a861b785d90abe110c6a0868f08061bb426882a082bf0c742b18a7f0bb20164546855f072226340de867d128628dc53283e507420ebc1d684e1058a0f9c40b8f6d0eaa229447e82b90c12057c26884d71cd23a9c38c40718ade03c412d813107ca0e444c68b6b04423adc2dd89450d260dbc1e983d10d0a01c404d84ff00e6236c362c0f503151ae62b789168d531b8439146938a1a1a4a353c0ed01ea0062352c229006a30fa34fcec11841181e30383408d270dbc34242c587420f9c1a6810105890a863aa87190e42288c15089b88d1f18247138462880719543a58cc508061fd464746858b762c2433fc5210ed203b420446678ac633b232dc56f19b50d062b183408caf158c27d8f1a8c8f09bc11981048c870f94001815b1e05190626f86e11b6118f63178ca08bfb00d420445118c4e2c1a078c5fd0f260f943138ba5072617f431e83e500061e4c01d862707220fac0bd84e1131a0e540788511161118fe36e8f5e8c7b17f4001815b07ca1e4c01d839307d629d2313c5790c4b000c01d460797a61d5a2ffc0ed01ea23522fec00302b60e044a9839312d6126c1c8894a8b53188c79f8bd08b371b742d34597896614822c8cfad12c509e613c858d8b8a16cc16e45818d8a190229fc16506d603ec0188ba28a5b28d461445078006056a19cc6b903f618e2067c0cf0a0d065600680171085064e47b8ab5032a064c5d783388a171224285411785f2045a294c6771721145e3b88d9c821b1d3408644d98006136224cc7510931143e2a68c8889271534249450b81163c9a08bc21f022d141633e862680cf131c03344f58e9e143a086c3b5021903663a780d889b3153472f44d58e9e354a253c36f1e89128e0018b10893f1d4c6b94217800e085a24dcfab1771126633c886889271d2c65641c18ea60702248c5b71c71123633d858c890b000c690426d8e9e09b222dc04118c111663a78c1e883f1a0456043958ace04ca19eceef19790c6600188f8859b16e41ca41618c76058215fc50906790ae636f8f4c85671b5c761428392720c62121c4b504850266166809884430f940bd415b883e056c15c8699050608841f286e685072b045b542218572056c14187930a1219540f6845108b60acc36b82bf044226fc22c445b85060ae40f6815b1e8e2dbc22d8485072639fc5264485861a0eac1c98a7f090730846f08cc888b7056c75286d488b30fb421c8577185e09dc15b44558b5e28ca15cc28307d60ae2202c6a116b50ae65cf828302b63d1c2fc839312d60b64278855101c60ae45488e9913ce0eac1868405184238247a083911072189422a42b98506056c16c84f11e8e25ac2fc86230572279c1d5830d080a3d0215ccf4712d6038c16c855109e20d6c6178a4d0cee110c24282bd0572220a15ec4f117e6220c221888f18b20af2202c30d07561014704445595521602202c30d01c6154461083911072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1a251c3a107aa32744e843138efa1ebc3d688d307420f542e98a111cae274215bc36f0d7203d446542a38b5e0c4a13bc00310ea1dc4000408393d634443728801165a020c3c8421981ba3b4207bc07114ee08844b6404f8daa00c4027822704523b2413b82190f26000c361803b0de203da13bc6d5009e00c4114822710ee086643d836f02f5079e3458c9e809f1a7402783630eb1013e34e86d5142a000c06981ff12aa08640278a130ade37ac32d886f050631145088a1713a209dc0858c27056e20ac5048ab5111e155c22186771f4a14d43cd8e64809f1b5450a8031009e004c151822a809f08644aa803103fe232c0f3869d01a63a944e88c27105620cc55a888f17b6013c3fe8a10809f0c3400180d31236282c50285550bb2042c7d28531067604d409b82c1077213e40dd87c31d461ef40278a088433255434e80030062034c0ff891b1416286c72589171d4a19ac7518a130a9627445088a09089a0c34613810b105620cc4188ab511762f6c5568fa506763b4409a83a1058206444bb81bb06f6021c0768a1711ae232c31184a3043226d236ac3830da91bbe3c886ef0f191bc62e38b030f221bbe3ba8b44852b1cec317829505220b3c1bc46e38ac61132151c0310432232c06280c701da21ec400877706fa0a8c3c785b10b862392202c0c5018e101236ac03110f61384076821b11951b462b18e6a8d8716e43c8878d0eea257a35cc0ed04f10dfe0228e06825b067c096416f89fe13f40b74273841e09ca0fdc01303f607ac1bf450389c61b6439142818a060a043b88b3a8d2b22644628e66883f0c741b78cc10542171442f428197e20f9434a817a84bf0be434e821f05021b6c20f86310e463df4059808d04b2097a34ac3e510f61a54281836f0d860be435c821d843a01dc6538c990d921b3c00646b98a061a5448b856f02620f941b786c30d7209e619282788d9316cc7a546c381ea03b435cc39311b510de36984368d5316247a5469584423c02335cea30ac62c1c66d844f0681140e2818b94894719dc2218f290d8619620fac6e30ee21e4c36b84a31b3207d2333ca6f0ac629e2330c70106f6315c3388a530e76386433544558f5e11543d846438ea2226444a8841100a0cec39a86608a6f17142d98e1c8a0708845b5838f13823eac5bc44a38ee236b2241c5611be911562e986ed1e0d0fa63118f06844301c4110838f139a0f9443b88668693178c22a4309831202ac0c2422180e2088443a8391071e38ac7c6807110ea1e342da838f0f161b7c3668cfa85d3042c25142d9864a091a15cc5010bd6150a12fc6991665091e1b781650a061014184422184422dac1c8877d072625144c68247063a0f546608e0d0c860ba2123c3e90a120f9409889e7048e2a1c0de825f17e20d943268bc90691097e0718391131a2dac11083e90a12096c17c869d0eae152c2518101021629fc05e825f05721c0421088d31f0a36ba15cc2f906de251422782d90e8a0c942a488db0bd60ae465342d986de1df429b8a530a460b6424a869485b30be41b782b905ba329c421424793ce0c340988667048e0b645268483152114de3be87b106ee14dc14683088d4b026c5298ee686871a1c3368cdb09aa1c043ac853b06861eca34fc0dd1da91a5631c8db88d2716d464d46859506291c74a89a6848b14042f582448cff1b3468942618ea609822f6c5ed0f6119b63438c7689ab336c34387010ce219b429d8d00848f0a0c767869d0e02135463c837b1d0e2a8439d824714a619ae4fe83de8ccf15dc3ab875b0d420d92326c69b0eb1191e5e88b551a6918261ea834a87d301c41c983e903e707cc54a43e980e20e841f48875071e0e043c6878b01fe16246598d148aff16545c043e987260fa41c0857e8b37179462443e98726038c00183a107ca166c32383e902f60c744f3864d09e21822326c3930c8e0f940bd831d13ce21ec1d084e11c1a142453f83e510f6138403b89451a6e2dfc52685eb0bde0ae410b8a23194e266c5f84647872625141f2887b02f60e8427083771c1a3db414686431b5d166e2ad85510b35190e1bc816306ee0a1404d8f6d0572288c271850b17b918260858ceb1c5d181e36e85c916ad065624b81948c0b1c343c444f389e614520cac0150329177e4c685bf150d166e53f8b99150d15fe3b8877d140115960d4858f0be1148e27182ff0d51146e2628472855315442958c551a9e35aa0c8c1910551141e2258e5904d9135e1a8831f04a513563438c5682bb3ae418b815d0fcd13462ed89a4897b19e464a820b1e7222e225ac5e50e7a15947c14473898639bc52a41eb8b1e2c520aec72703d60cea060c15d018110c66ca876514c9109e3ba8014880b1dfc79a42a7854e0bb4189425f97e22dac34a86db043e0be415a8c41096a097a1e9cd6d07a3301432643ab8ee63e5a1c6c59b0f210cfe007800711a903c62aa8aee80e301c41e986a11a0603c2124c10b0aaa0922078c0f100e215c442283d281e31e4c1c68c4d02b603c409889dd14da0eac08583d1067e2d9c124c5d904910f46038840507a50e3603883d306b63a341c683d087a701c475183d307a1100e3b48521084e355a1fac9c906de0b7446043d381e201c409883b287a31e4c1f2815e867f1e4c19f43af8ae22fa21cec04b116235142394249873a30841248e56875b) (ReplayFast.packedGroup 6 0x1d5c48e805f03fe081c10789b5142a0c143ac873b0e8601a40bd887b15c2091c133862706c9017e12d805f14121d5c2a58021123a01a40bd887b04f628640328a110ace158c2b58a13141e057c4aa80e30b3a3a5415286c308462854123883902d6148c03984a30d521daa032c06902f609ec43d836f14121d5c010891d03ca15e42b78955141e3cb474a89d1142a1b6c032822311960c440b282e50c2a0a9c39141e580d205ec13d887b06de286450487570a96008450981e50aea189c50782a509e2167413085290e860c9450a824b15890796295836f141225542be8f2d04f2274446580770d921dac2e28523031606240b181e480bf1d5c010891d0ae215ec2bb8569141e057c4aa8a13142201a40bd887b04f60a9450c86c3048e381404582ff00e613a402f85f10d521eac390430583fe081c56289b4856f1e5c46e428380422474034817b10f609ec1b781d30622232c03b818b030616fc2d781631a12239451186cf056109863128021123a05ec43d827b048e073c62e852300e6172c0b38182848f294c35287b103520de210ec70108420c4c6844055861a000c20b855d01c6246c50584f10896042c6f48883111a015455a87d11f4a0cec09a81910582070a102c0030c4619e455b8d60837326d4597821c8247156c071810b1bce3812058c0b1011a13a4771404f914a03c2010c04f14121a6c3ab804f141200842a585710af615dc2b48a0f12aa284407d80f902be032406281b90ba6048c441888f11c227440348a19071227ac3be86f08247283c5098e05024506e60af8a0f09e2284c6e1805f1c0a377450c859504ee181c2c98d0880bf220c55a805f010727ac1c4812280bf1df43d883a107aa3e9a02ecd5b0895013e02f8a1500ba013c583851f0d7209ea02ec05f142a1a4402e8b07029a1d6202ec08300ba017c50a81b9132e097c13d41b980be2854041825b02d71a44763408380ba017c50a869108a6008474e8bc90eae0d740af857d01f60d0c06180c5007e27ac04183891431017e02e80d300be06e4507841702d62844225888d111220d4556820506b2265c33e820f19a50816507845312aa15f474a886f132d05ae0dc805f1eb625545078e950de5031e1a085631e9d017e4e8863b00ba114c01080d302d61a741028a17089e0a0c02f8a1117f60d0407d80f9018e01a40bd827b054a091a02fc6770d3a000c02e8a130aa6110c15b826100be255215bc0d31106112c0dc8a0e84c3042c44782611cca3e5429a428380ba0a0a102c05d040a0a0e0dc815e840b0174069816b08a61c04102844d11a60a0c29d8cda85071c0434e8dc30f5a342439d8f8503ce09d43ac42058e0201740a5869d08a624745e28cdb0cc20c147c28d0911a606e42be416b93a2284c22989970546285c343816b1d8a11341028f8f19b50816102866b141d05ae3128ec680bb034c02e8a1502d63d1c2bc8997050627441518cdb142d0a8e6148831155a1f2c33e820f0c46359c5e584570c890a0e2bc8abd056e283a0b5c453004201740dc843d141e255450a80d301f603e474a80c9018e03144cb806902f609ec172864105ba1e040b583491eda28cc1be8a11035e174c142850707c23a6450b41b9804201a40bd887b04f603b40dc427b80d2138202ec69100ba392c507405d8a1201747a380f9022f01a4270811702f501764cb81ed14221424141845300ba27440f78a171e5a25542bc8b0680bb14243488453004224745f180fb01f2004c062805d19c618b411286db07a60f442df82a680bb031406185090d22114c48e806909c205ec36d82e5080a019401f82a705960f4c2758572804300c401980690042285435c84e08043009c0198021142609ec5048069005a00c448e84e102f621ec07780f512aa283c74a89970eda326402e86cf001a059c151427b8aee09ea15bc86f132e083c74a895507760d747ad8687142214cc50b427b8d3637ea010c021024504fe2e98e6e824701a450c405f8eb205343ab40218f0a008450780f510f50086010878509c100862848785006600b4013803101a61ae450a8021027e255407c805f0d3a1a6c7db899680bf25544e88a15053216741028b2f04f608bc02f849f16fa048c508420592aa27444cb8c3b1ca63a546858a1082bf057c50d405f845e0a64597825b13a20c3400187850036002c48d8a0b140a220c4468ab5106a0c6419683a102f608146538c9900ba0aac35f825911ca017c3c08b59143504fe077887a804300c400185090f0a17e4013800b056e0e244f5831d00420d7401d813f0efa1824343872a804303e4010815f10cd008648e82a507aa1b54010413f86ba00ec3af813f170d1ae63488c40856f0d6c5b0421d86de1ae415b821d119518c63188ac48edb0a645978ca68ed7247468488e50efe1b3c15882ff04cd05762ce874d0eca176427882490216224c47083b9076e06ec44c88910fc221045548dd101c2057214ac29506f90afe3bf82be8ecf3d2401d46c18ece1b043c3473189d21c82394cf2d14d91c9e1b7894e8d07176429a427d8e3a1e32115c27d04fe0be411543a58d062c846ba856f07491c762d888b48e330a3417582b08deb2a9c1428d0c8de73a944cb46f1863a0f541bc403f945600fc73846d58efa1ebc38686c30dfa1ec448e83790b1e06a44af8d090d4a148c27046c3863a)) (q (ReplayFast.packedGroup 6 0x1ba41c289c88017002c4ff818f070e262a0c7c18f15220094133827b0f19063e005838913fd049e0e88fc28017049c1ad89ab0596285c4a082c10016292c12f8255031e37944e4836112d23a545398fab07322a420c7c2cb142e2504160825f06c20b2c50b83bf13ca0e844a082c104aa28e4549835b1356002c525844f024e18ec4b4855f1d2a29cc1a0818f14f909564a082cb142e0b0412f835b1356002c525812707e607441f88aa7038a25a474a8a731f562a4412a839913921bd4142816702ea2d1c67f425f80fe075455381c704bd01fe1fc83bb07fd002e1658a1705820d6c4a083e1038e002c179807f04ab1dfc61286ff051e0c74191825480ff0b2c50b894105820f840e3800b05e60fec34d82d900fe1c8c38d84dd05a233fc0b3837480ff2a4416081270c760b2c50b894100fe1bac67f81670de901fe37083991391002e1658a1712820b041e983e1038e2a9c4ac8de5080a0a44009800b00fe3a8c07d44058596285c160894106b60f4c1f081c7154e37944e48a39152625644b481271356083c3588fb51d462a4453987650d8e3eba1f0c941011a0c1c0ea84e914721a6c77143d385960df450b43bb860e071a1bec36118250b064c5839b072e0b0454842d98eee0b64265427b8f1616d413d435b85962b1c50b434994821c221a1c58d0309049e0938a8a86271a446ba4127824e2a44182c6d7060a3ed4188c98b070e27fa093c2cb142e25041cd83990712262c4e489ff06de049c18881bf80e601dc03d81c7118206fc70543119282285c36d82fd0e320ac40268d2886132a9c37a828502ea0ac2093c9c906de0bf464983c50cd2049c0e2821711810c1636b8f1d04ce1e2a17cc5c71a750b961b08afa85b316d42e4827b0f150b2e1f28b9a858319244e441279392250403b807300f60fd4529812680cf1bdc46c85d70bba019c43885a10c1606ec3e342a78bca12d43d84283888e116c42e82351d6509ee3668cfe84cf1dd43b98cfe84bf0bcc1fb404f910e013a076ca9107320e6c1c486e71392262c4ff81d90b760dbc12f88c101da0c4212fc0770d89092e37a8186837f1e043bf8cfe832301c41408a92827b000c2808541178617ac01d4069829a04f42a2401f8216038c18680031106223455a888f106a1f447d2833b18e60cb409b813503220b0473e801f013e1f540438443102201a20aac003061e1dbc46e412387fe0fdc0ed81c6823b0d840918c1b023a2f24538406d82aa01b208ec361023a29dc0df821d87963d6c78286631aea2ac466f81c902423ba43828e9e84331a1c3808efe837f304c52189a313ba0c345f68a6d089a05fc7678a72823b268c10783611826290c3c9811d13ba0c34569868714e6113c24681bf02fe040416d8a6d07fe15ac0ef81c913e905fe2218646823b0d8467e811d03b605fa08ec11d05e60f1c1fb411d964e04741e484d71d5506e61cc89c082bf22c43f38f2f02bd06262ec817b907a20fc402880b09e9057e27c84f70d5e10542c0412386c22aca08bc5e5173239ac3bc840a81cf32c47164083892e005c006801508121034290408181a6036c6e980810f0a020c3c5878d167e18cc355867281071e1439e877308022cfc58240818b8e2c0c3c8873d0eea1dcc29389d5001a10ea034c25d01cd0196103826a80c3110c6e2405f8c4608e403240558c46105c33e847f179500863808f0c800301544cb824b00422474034827b010621ec03080810eaa017c50b84210002342403d852304ce1df408b818906e6058c5a341178b7e17140af4001800624743c0816704ce1bc41848a1b0b6616bc000408186ba25541b78021123a1d5c348869b142a282474a8a0f01021cf427e84ff04ce232c03988cd0ed50206359852509161254121876a80c3020c034887b04f60dbc50c8055132e092c010891d13a20d9414187670f260a940408757160e1a1c34d8a15142e28242468101022e113c50882d90a8a232c3a28061048d045e186891d1236282c79b84430822105c3238a0f07421434292408180aa265c12587551f1e017c10c405584960d8c34e835b12aa1d5c4e88055141234dc73f85711422284c50780e3180609ec0348c2705f228640ff81230102127a02ac06900aa285408b887a80ab092c034821d14220d8c34e875706b627444aa817b037217e42b78055141d06e650c84530afa21ec1cc81b8843b01a4125869d0eae159c1ad821d142a097c270421d84960d8c34e87570ace284c2b18a0f143216744aa80e302be0d6c4e8863b16fa220c4468889156a223c41a8aad0712309c1cc89eb04f621ec15281ff165e326410e836f142e0b6444288cb0d7e329a125cab304950156677805484f3036c768424b854e1d6c50482cb0d22285467e8a17132e0084125820f14220b944aa80591d2a3cb450789d117ca0bfc117806904f6020c43d8279063a2c3217fc67b08b2311c13742e58886083c001854b0cf6246c5058a050aea15e45078a1309e2105c0a785050a5214bc4328f70859733f450b805f132d0a9e67e8a17132e1a6c02f424b8c462c4c5078417132e19f40018e95041e25543228f5b0ad622e44e88239049507d634881f5160d098629d844c84970c3441a8841103a309c19d8f3d04dd08667628a1681c3038467241e589e208646a587f682d7137416540658fd6210419d405f84b6) (ReplayFast.packedGroup 6 0x1a3400542538caa094a12cc65504b10f4e338800a877719bc00543b38e02002a19fc6550c710bce316800a85b3195422842d78caa1c2a147c655089d095e340800a82db1a1c005416b95fa002a07ec011000e003c07e822b121e05b416c816b04ad05b600880fd0af20cfc00780070ade237c2b38935051e05b4492427b8022003c00388df044224741af890f02db0c4413d416b801e024424480fd02d612b425b861f03b205b40038011115601140218b4d067e185c147892505ae17dc264875b0e8a1cf41f88379070e27ba147c0fd02d612b42598049008615dc23740fd82d612b425981910092010c0088007001e006407e828f124a11bc23885710ad21a8434b88df126a0bcc487437f8092011c7cd428f832202240498091051e2c9c0b584b709661b4449a875301fa04c40088007001e0064245832f0092011c11586d90dc2243c1a7829112823b3c34389490cde09246a3873b0e860e841bb8c6a851f03f40b5822b0db20a3a188c45303220cbc024825b1e5a07bc4a040fd8022001c0078019120e08ac487837f11be0ecc49280fd0ad624d4278855903ca05ac35f86dd0db21b844a2893d1226167420b820b1c22144a07ec907000e003c1bf831106c2010c02280fc876705ac25684b30092010c2bd846e86230044003800f119601c4188889a86ff05ac25984b703221b4449a875318360c4401d41598086001c022800f01fb05641bf81d101f90c161e2877d0f61063e1e2818e85af01640c88093012202240088007001e0b5c49a8f2d0aae042c4a08b21127a3a5459387d301a6036c24881d9115505ae0c8804900860044003800f02d619d4115890f03ca249426e83050ad215ec23885710aee24d419f842911be0064179ce53127908ae0088007001e0bcc1158257919601c44a441e58cea0124023867b0cfa2504711893c82d7024c048808903ca0ecc593825702d624944a48071123a306c4a48071123a0bcc4878191001608e4008832f00920cfc1a78ed30d2224d43ab85611d7d095e044809301220ecc59381e5129201c448e82f3121e004424581910092011c6e986870cde336c67e8c1b124a1cec3a087430c5a152c2b1833f00b224f449a810b07761c8c25584a904ae149a1ddc0930022001c00782fd07de244c1488377070a27ba1d9c1e5129201c448e82f3121e0044024804700860ecc4a086870cde18b466d8cfd127a152c1b0833f1d2a3914492841109ba11c21d9c1e5129201c448e848b01261954385816b124a0eec06980e3120e0d841d943bb85e6243c0c8823905460d6c694893c82d7122c34d816a87672524038891d05e6243c0c882390caa003c00880070e9a010c0228b4d06fe00642a5856b126a110c2498895029e201449e865d0c420fb20f2c191065e01240088007001e0b6400c822b121e3b3c005831103ca24941d98c1b06c2237c5e4893d06c206440218011000e011400782c105450ece0088007001e0b6400c831103ca2494115890f032201241978ecf001608e4044833f1e5a24d433588df1d2a24f418680e306b63df40ff8c8d037d0d6e0c8830d05b60bf4489820710310796115890f032201241978ecf001608e40218011000e003c34d837d1d461374182833f11be1c8c238856905b60bf42148935122624f40f284bd1156181c4a2435383220044007800711960cbc04980910ad624d42f8830d08862dfc6fc86ed0f5a3b343d9434f88a60644197804900220cfc1a08f2d12690c467c68f088457011c0218011000e003c12d869d05e6232c140890706c62f2411542f38d3a011c021835f16490b6616b893505b2336c00582f305f50c1602480430d3611d217dc011001e001c46583eb1e110bce0c88049008600440228b4d067a0cfc4928f2d121e0bb61af8c4485b30b5c49a8191008e010c0088007001e15bc2bc857711be0cfc4928221123a0b640058f2d121e0d7c181869d04fd0b660c8832f00922b1c76742d78092011475842d18b3213ca165c6ed0f650a5e2d985c5092d06fe02c8cd48323064414b81bf122a011c0088007008a003c1c2838710fe22ac1ab834f0e7e10ac3c68f330b6a125a160c0d301ca05440e888aa852f0044003800f119606441b38ee4851f243c13dce95127906fe0c883891289066602480450ac62bda0c8c9150126024404480470022001c022800f18d60c74738894906a60efc03888ca8053005c14b400b8596285c0058ba70051063e3be87ae801700a40058579150905e63be87af0f6205e4632837706ea0c940f5417980260c8c0f5837881e703cc21940f985da3d4a076c2d70e1500a64b48179152200a44d58191142e0d7c4a0839b0712262c18089fe805305e4548896900162a144a080ed07360e241cc86e714e6262c4ff89c903b203e406285bf0b5e33fc1fa828d0e320bac36983fb05562a2c0e38029033212fa062c18b018a092a0bcc00b150a05e41f58a1682f3002c542817914e616e40c7417980162a140bc8eef076505e64b48a4b02f226ac74a8305151505e64b4855d01c6002c530893f06be376c0bc89e5003e37642ca818e82f3002c1af8a851846250456d822d062103ee3b883cb0f6103e61b78941037d031607c8173018a058c0bc80fb14be00c466683fa82e705cc37a426787fe0fe417d81c684ab0d5c351418f8f1a132c3c8826713fe))) (q (q (ReplayFast.packedGroup 6 0x64374842688131dcc79989c516060e5c4c343db86be0e7a1b8c38513890d6e1af8e9a858f0d6c1b8429b94260d7c6288c29134d065e44788bb1ded02d61df8eeb07f20b1c0cf80b50091028611c830d00060cec64e8197179a203415d80a10fb109c611c8623061a000c0718485184e359c40c810b020e20ac418844511761f2c4308d6f101a014c3e3426784ce048c0e481e4818b09bc14d8270800f001c0624173800e05ca133c00704cd0956003825484bf001c12f407f800e01fa1a4c00706910c2600383088497001c12543cd800e1c62123c007048d0dfe00386f486e7001c2fe4123800e048a1b8c007083d0a8600382a086b7001c2864353800e121a031c00700c50d3e0038b688243001c090433d800e2d1a180c00706010cae00386b685df001c1774311800e2b42178c00715610bae0038aa68583001c54b42b9800e0bc214bc007108508ae00388ea83db001c51341e5800e297a0e3c007081106de003840e8333001c1754191800e25620acc00714b505460038a568293001c1ed40fd800e294a04dc0071481024e0038a388123001c5114089800e276a042c0071341020600381c68093001c04d404786c2308a022c5c7160636ac3c84043800e12ac25b807702c605dc52f8651056a075c142837306e2142c04d403981b606da008c563001f2d4c2a2400b8e0a0f343d940078456003c00380110072002c75188488017004400780070072225c0c8832f01fa0124229804311b6002c44d81f508a210ec1a78c1b0aea232c69f8ef0801700440078007007201c4465800b18362352005c011001e001c02188db007202140cc88c9112e0644024804700b23cb4085832b001602043e94043801e004400380390332232444b81ed003203f40c880910092011c04487930bea010c46a8f2d1a8e12fc07f8497073622ac14b8a0c80870044007800700e2232c021804506c22db41cd88aa81131e140078011000e00e40cc88c9112e064419780491136114479688d518363c22042c011000e003c0f68019009201142a5855315ee232201cc04900860044003800f010a235401c88490af62fa418840398112024c0488b27001e001c008808511aa05240c88361000607b401d88cb112e0cbc02481e5007223242288151113e2c1c1a9877b071e21fc5968f08807300440078007000607b401d889701fa0124022856b05721d5c2a284970e7a0644024804709ae08e40088007001e07b400c891f125600e434886fd113e1ebc28283a110720c620a4c011001e001c04288d50112024c0488b27182621240a4815917da23220acc011001e001c0ac88ca84f722f4461826d1552202479d41598022001c00780711136225c0c8832f009211440088007001e05445e4889e82a30044003800f03da00640c8891f125600e428288bd038105260088007001e021446a8c131092225c021804504f6227c0058159029205440e888ab07360e1c1cb88db01fe3ec443f41498322079411c80d302920d6c1ff427b8022001c0078089012602445938c13109205642b588c90322010c0088007008a003c1608fb908950216008800f000e021446480890126024459388970092010c13d889f1d2a21242b483118d3610fa13dc00f000e004404288c9112e064419780491a5a07bc3488011000e003c4648d2d10920164044809301222c9c07181ed0032156c13d8a6b11b509ee0088007001e34b442480890126024459381ed003206442ce82fb03fe081c13d887e85f72f2c211881484f7001c07e8d2d08721ae2042c011001e001c044809301222c9c0f680190ab6064444b892b007213c413d88491ca60c34071889f003e300c34b8c311bba0cb446d859503fe081c042887e84f7004400780070112024c04882fb164d07b6049809101120044003800f03da159c2b785770af22324593884911aa09ec17dc89706223a5444f427b8022003c00381ed0af223540448093012215bc59385771092159c464827b09e2152c0c8892b0072007c6408e9b113d07b61158191065e024c04880890092010c0088007008a003c44b82fb169a235419e884903da227c1bf88c906823a54593437f8022001c00782fb00920cf4424804500862d3446a889703223cb42d0827b0b9107b60088007001e012419e8849008a010c5a688d5112e06440f683a51e5a2322005c93d06fe002a076c65501d9013632a804c854f195415343398caa0ce2058c65501610086010800a8103020400543a5874a002a01fc655007d079e0f3800a843308640054607993e002a26ac4d50015175e336800a85ef195417b43478caa0d1a162c2c500150cae195800a8b972f1400545c99d06002a2d0c65b0015166660a800a8b2719546d4458d9c6a002a2c0cb23001507be0f7800a8ae733f400545618caa35fa29ec655180d147e32a8b968a031a2400544f58caa313a279c6550a79135e383800a89932e7400544218842002a233c467001512fe76b800a897b338c00544b58caa38ca251cd0700151246762800a86f70dec005447f96ca002a238cdd3001511be5dd800a88b7349c005439f873e002a22bce9900151146767800a889f37b400544479952002a21ecc0d001510ce655800a8853336c005440d9a0a002a205cbd700151016590800a87eb1c0c00543f38df6002a1f7c63500150fb6345800a87c3) (ReplayFast.packedGroup 6 0x25742b58f5b027a27641868df9074603fc1c78ae71f69081626284c30982016433d846310c6223c45d852f0e66067a086ca65098e130c14e80190ade16e40868a6916ae1afc1208a5d040a245c4cf410d8b7215bc26280711416132c7aa89f313b2043411c82ed133d0a7653280030556228447b82bf053a2e0453442bf855622b43e888a11176223c53284c50986000c2ca85c712fe0afc53482e50aea15c42b1895d147e295472082790a5e0a044ec8733141635d433a819e85cb29a43ab8675033e188c0fa8a5c857f17e426284c7098613040018793163e00ec396872f033e14bc33a8a551a0635d4172828f1d7d0aae1558a64853b3654265829c8557131426086030b2a132c4f983851a4626f214ec76f13e5090e26284c306ae0f2c701834b0a961cfc29784f314a9069e4e08ea31375067e26184c70cb105be58389c682af11c43718756824f2c1c71086910b8616c428e8bc11e5500ee0008071000600ec07b8391131e219c038866480531324248401980322a0c0ab81270a12100c4d3843f02da11c43ac8429148e152c333857512ca0164014832f02161f4c1b280db05fa261c0b782eb07ea3c3a0b7c12702ae05b423884290ac611342e5857512ca142433380290216291c20189a700b20064541854b0fa6036c4c38537087e1d64197836505fa067c6f2818b030a107c12181a702de149a014c12702ae11c42148563089a05b43ac89e118a2175c2044019853a10fc0ab86db087a0064111802907290a7614e8127087e1b6c0ab825708fe0afc28289fa853b049c21f81570db610f410d825708fe0dcc27f842682af055c14e81270a12199c583429d82ae049c1d781570d2214ac0938403134e0aac2ba896505ee35d45098071151200641c4839113f60a744c342ab960e055e0938403134e0064541844b148e0a3c0cf820f0556278411c848d020212e479682ff12ca012c2ba815706c23ea225cc1270a1229e43338af68557049c2258019157a2594155850513f60a741cd89868557291c20189a700b22a0c107828f0032049c544865700e229e450982ff05560e520cfc127087e00641cd8389130e067c4fd444b9d46049a155c403134e08bc11c8f2113c10a761ea877d024e0c7421f82c706f2158c2b287b083330664155429b853a0662093c4b90536049c7d48018824f261c21f82fd024d0a6e00c829b072b0e244fd429b887e29bc4b2822114260bf425c898708960a6c21f8a6f12ca088450982fd0806269c0b682c107f612fc4f080e307422a0c2968394853710fc25c8a6f12ca088450982fd130e100c4d380190f0a095407184d713c214144fd844b04be324c1fd83a1083e3274638883901da2a7c38d829b196d14161c4801889af100c34d86910d0912fe17e86db05e6101423f872308d6387a25cc39b0031125e34e8d748807100c5638a12891f3ba41a4434d8ef60d321a1c1650685112e21f830906fe1b843678e788807100c0a5896482f33e0422581788657094c1a541db86560fdc0ed809a890f0c74304444b85d6024a222c25705e6181a1cac32f12ca3e9453c840d148e031c1ca443f80320e644e2442b87661eba213c2f30e8d107e4c3808100e60dbc0ea818b04963aec353853e853f06640f2829f02c6092a207c25f01fd10260388a88880701c454483df84b60a02174c2e907630724044437187661eb21a6c09b0bda0122166c2cd08050b2636f8d23069a1e2a0cfc36f0d4d05261d983ed01731ebc3d6871b017206bc07e82c902920f7a095c12b0356067c1fd42f581020de2174c27707ee0f1c090427786aa0fe41ff830702b1056e04d87b080530c8c5ae4019803229bc543800300520f940ad827715120ba45d589c508562e04349878a85d30e3c01442838af616620aac4291f1e114205ec2f3080a05ac12b8f8f0af60d741b1858d1cea113a014c01914de2a1c5098155151221d40148361167602f45e48a82817b27142bf837080532a1c00c8a6f12ca0a0c1748a1306b602f40148a4685d334dc1c1868485072a1c00c8155151225945098a6f126e296453c8b67050627846288e030c9a15f2141c0e3003e15fc6ec415594de0e0c509815512ca00a45238a83126e296417482130506160c53c8b671b1a278417a8c0f134d0bd627880e31852007c1d88dd901fe1654265428394de0e0c509815512ca00a452380e31506000c49b8a2d18a20d7c14d830d134e20ac55a888f1a6e29e45b384f10216308405384850fa631cc1dc823900a60a0a174ca6f0706284c0aa89650052291c0718a83138a0ba44d382f518a20a6c69b883311162594537893714b229e45b384f108110bd64b289c505d2269c53780e3126e29642c18a7916ce13c417a89e11852007c204c3b11bb2165409242f58b06095411687c1130d0ba6537896501c60d7c35080bd05ea312c6ba8a7916ce0ffc1d089e103620ba2014c0e31506284c22984170aba1a141af83db0c4619dc20485950a32222455685610c8a1afc0ff82131f6a271417a8c4b0f160ad415687750ee612e4167802882ab0554204c7910f1a1dd43b986dd1c3905560aa837d148d0556541859506e227141b0826701fe2fb453c84f1082e153c289888302aa188c2b9437186c22fb453c84f104260df4523854f0a52123a00cca8708120b3426580ff06e21bbc53387910f1a)) (q (ReplayFast.packedGroup 6 0x3ccc7bf428384860d6c6a841c381261d5a04fc09f03850286141840b0b0100ae01580a084e300ac13840678056019a0aec02b02b9007e015801e82bf00ac0af450580562a8a20ac02b08290ef601583bc89db00ac5de410580560412104c02b0411070e01581c289d700ac6da44e78056201a272c02b19e9137e01587e4810f00ac04344d7805633a2264c02b0f85131e0158b7a898b00ac61542258012004c11244c3963206fa260c97301ca277225fcc87067633644a942e9802e369a13bc2e904ed001e0038de5079301cc040431186220fe41ff83c903c912f64a78221136912e617281e10031124612183e88907095c12183ea88f308143c84473833e1e32232c04901120fd439042718cf209c215ec74f0579017e3a8805e86ab1d442d441bf8cf606fa124c74f0d2907d63a9824883271d340c9412783ea049a0bcc3c502f10ba61aa82e888c71d2c3414033807600ca22dc5b31419039e1b380e683c717e40f1444b8bf215f221fc5f909d910f62fc85f2886317e42f844258bf217d220fc5f90b99006630e80188813186c00c44038c3200621f5c61700310fa630f801883bb077400c41e183c200620e5c1cb003107360e68018874b178400c43a38b5e00621cac5ad00310d6e2d580188697184c00c41df83be00621a2c60f00310c0630a801885ef13ac00c42ef8c220062172c4e700310b3627280188583183400c42bf8bce0062155c5e900310a9e2f18018853b179400c425789be0062121c5b7003109062df8018840b16f400c41d98b7600620e9c1d3003106f62e08018833f16e400c41178af20062086c5670031024e2b78018808f076400c403b8ada006201bc0931f020baa019c73d0ee61dd4166402b807605b401d810d12ba00ac505822114a201c45348047022e0d940ab84c88057045c023899f021a257401d835713b20c340cf8a3f037a29440718e9514ba0bcc12b83a50032081443688350fa20cb43ff8e9703fe081c4bf81b1087a193c25e89bd006600ac3728036840b00ec023811706ae067c4cf810d12ba28fc0de8a511d2a297412b855d00b2130c260845f082212fc22d89bd073229920dec11706ae06f452a803b0ac610a20dec10d12ba011c4cf819f147e01644ec830d144211e449384c5098613040018557021614d444c88950fa2210440181370676117c23180e301aa037c118867d10b610920cfc9d9021a2574023899f00761314261800308e22944071840d14aa067c2a88e6f003222645f58835185229720cfc10d12ba156c071830d008e267c0018a550a36042c6018899065a1f444208e7c82ab15dc00c410d821a045e01d8572821b0d84505807114d20d74023803b02a9011e34e875906c6257412d835f141601c41408a688077011c01d8393141500ee01d804700060d8460d8a510eb6131426184c10a9615ac2bc8a55003216742788e84807725740868019022e282c01d8221037a0a04528819f1d4628fa0cfc4c5098613042af867b00b21a3a08bc10d0032257402384c5098e130c2608003158e267c08b8a3f0abe19ec02c846310c6223c45d88f7033e197c7888733045e08e4534824313b1045e023895d021a2b1c4cf8019098a130c001869b040a29442ad859d01c6045c72d835714aa27642b48d6717d22972102c95d040a15541204205933e25745a8835713b208e410282419a062952102c4c5098e130c08586430a69045e26284c30006156c2ce80e31cb6362452a410d92ba043402384c50986000c2a585670ade15dc52a8a51147e088407182051416396c4cf85a506be25fc1c4830101fd04364ae80470f0a131c2618003021a380c4ec830d022e09046118deb06be19d44cf82390cbe22fc47e84308483257426284c714aa090477787610d3228fc33a83e914b909064ae8a5505b2267c7968de3147d045e70189d9098e130c53487570eb619d41af899f047237e432f83a1118a210419d810102160a9c52a410d92ba000c505822100e22944534875717ca0a041ef8365021a295416c8de3147e155c102410d97ca13ec241859b051e11941a28116808f2994086854b053a0a3c51f804712ba157c2ae85570032294452a84fb184633c457f8a691ce601c41ab8a0a808f04342a58047174a267a023c2ab053a28fc0868a65057e29442a78a55008e090215fcabb06c20fac50542ab853a28fc147810d0a96131c2618003003215642a98a5114aa2c4c55e84fb0a8a0d8c4ec87570202267c18682390cea197c5aa833a853b04342a58b82821b299426284c3021a294414e899f05561a845a7895d0442282c1af8d751dde160c4ec801914aa0c3470484d907420bbc4bf42ab94ca0434528829d133e000c51f82bf14ba0aac4ae822106b6282a15fc4c7098613043118677082e39b2155ca65021a294414e8eaf133d0a7626284c300060a7423982ab147e053c1c18a5c8557000c262829d08e6225440288911552226441a8a5509e20aac50582bf12ba038c6ee8595099627cc1878385065a26f410787910dca297215fc4c709862cc42bd86751c06197c11c89d88557131c110895d0af62fa43ad8a5d06ba12644ec429d9a6e131c26184c1000628fc33d824117de2574071805908c6218c43688bb106a1f4432f819f17ce1cd40d8832d0472081c4ec82c11379090651f867b051e131c2618a0b0442) (ReplayFast.packedGroup 6 0x29342e38d2285bb161421842b1889a10ca0e5c1dd039601220e7c2e5009103a63be80e91c1603f41eb83d9039e325a01dc03b059a0fa214fc48904ae10240d785f685370e244b5427389f2043c298421f92a6252c39385fe805b0614016818683f31cdc198853083db25847da84cb0d9a1c720cec1df07f905de02b82e304e5027e09a809f026d058e0498a9510ea067c229863b02c61d5c389878882c7024c0cf824f07d20fac27e84fb1c8503be3c28389073607e45018027131d03ae10680df184d03266e083bc80df05542cc404382ee0dfa013c36f004e122c24a82dd113601dc36783cc804f010c14f806f02e6009c795878102ce092c0398077017707b417a402786de01ec0c3816502c6226c0188651004e0ad414284ad01760122037c043094e0dfc0ce82eb02ea059c142833d1e55010e021837f00de12dc79585870b0a03241a783c90305032603784b71e560e8c021837f08ce29dc2ca836f01a603bc4b6855b0db6287c4f4830d000628ec54780eb1cc237944d783a10102083c04e8423107213aa037c06f1b96020417e830a80df010c1bf846714ee16541b781ff053611b41d0808107860efc03989e90562060c1b4836d01a600c444d80e90192030c4b68c27105620cc55a888b1f4a2a042138f2b048212ac21e80bb08d2293c0378b7d043e2a3a213c595074616142a185490ad212d45278b7d084e2a3a021c16700863caa236c29b06120fea021c36f02ca010c44d44678b8a16cc795430b86de2f7415a82ad00ee0a3444d830b1e5508461088d1a886f000c61c442f885e1b3443a878a885f10bc69189cd086e0e145014437899610be2da8ee088430e8464e43f3859a30ca077c0ef01d2226a1f8c19f0f110f1e3bd8c7f04890dd614e810d0a81029637e8dc30556029216bc22502aa07ba167c69101310ade0408376838b07141e183fa84c709ac623845883e31a840aa875e81570ad415680ab03e1082624583f7078e36140ac41f183420b3a05ac69115c10296048871e80cf07340f080488073146c53b8003016a0d841ab835f12c227744d1830d00ce08e401c882b10622ad43e58c9d06760edc0858a6d014a270417e8d371486016433d81bf101a07fc53886910db618f438d804d0559029651282091a6e290a01cc0b506be268c1ab89dd00ce08e4186836112c2000c05281f10a96098c2b48a6d02160cec41f8bdb0072260c15b89c1070a0e644fb849b14e90ade28d8a77000602d41ab89dd06be268c03380a503e2098c2b48a6d0bb20c3411c836112c2042c19d883d100a20ec47e8755056e1bb441c88b105fa1c6c35f86db1ac229c215bc4991e220fcc5384263816a07c43aa80a500ce0d7c4d1851b1486098c0ff8207041e270453882fd086e387c62086db1c7e1c6c25482d7011a10fa131c0b5014a019c1ab89dd06be268c1b089610a3629dc0df84c310360e841da8bdb13ee39044c1849b14ea0e644e082fd04c507c603380b506ae2774186835f13460d844b080030a3629dc5838a710c46083c5c18a43051e3cb40df84c3091a29b440981011176151424c84ef056d029603380b506be268c1ab89dd06c225840dc80a481630b34035c46d08ea02c403541b982aa043428e40a580ce02d41af89a306ae27741b089610a3629dc5838a711852036c4c18047014a0e841da83fb1bca27dc16d89c11c760e6435f8fb514e902961078c9d098620f4521869b059a11da04cc10d0ead019e03383671e2605b404c89c105fa2cec36f8d230ee61dd439184ab11d102661c2806793ee019c53a87771676126c4e083971305019e05a8429014a27dc0b6835713ba0d844b0835f0a3629dc0338a7103e20bcc1cd89830372174469688e914da059c0fa83a11eda0dd419181ed013210bc233864b0db631920dcc06714e20bcc0b68e1f0371019e4fb8399073627044c182fd00ce098e6f2830906fe059c286406793ee02d41ab89dd014a146c53b8399138210841b0896106be268c1cd89830eca10a42a5816d000624bc51283a101020fc40398523000e23a42ca858b0306034c614882b106620bc55a88f7115223cc18c8c5f0f3e1b0411a8066814b27dc0b680b506ae0d7c1b089610a3629dc05287568273011c1fd40a582da277418689a3125e28942a58155044a043452181ef14da0164538810b041e19f43e980db01aa037c4c1849b14ea1d9418f822f04620eec3dd862102be20e43fb8815184204e413980a509c9057e00188b104c6057a18fc30d00062c6c40640b58ae602d408e83a107ee02d408e83a1011207241fc431186a20c7c12940b586220e8428d8a77016a27741da89f704be260c1cb8821138102d605a898304be27dc12a8d16816b0f941c380b513ed0c461888ac713450c46326896107ca290c5e48a71041e130c4ee80b513ee0c441c389828987130c64e43118006083c19b89dd0622345a19bc239062a06fc58c83368a3714dc3b88b3b138205e428d453794ea3c4c1cd8037130514b61788cde8a3b1ca4521451b870a27da286c6e10d9e23a2167c2cf0091142e14e87b085730aac3d582b90e41133e507807114ee3c0c1c782a5099d0fce1c18a74844b0554086844c816b283c1ab8f21016a2dca0f8c2f307e618f45e086cb0efe1af4210822503e20dca232c1e1039a1192205c1e1060e0fea1adc7710f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x270c69b89bb00b20c3407180030ab626dc441888d156a20d43e880eb065a0e2468e8137040603fc27584c502f20edc4e641578ab6055a082c051013a018c4e580330ae604144d88239093e270c69b8bc903a104160198051013a156c09884bd1aea0c4c33a869b138e273c722409d938200cc0288197138615544db825d13223a8c4dd80590322040408589b1034e35d418983570cea05b44e38b7708860bfc3118d5d045e08cc11b841b06a2041404e8158832309744c88ea300c606444e384e10d22065c751844d137609744c889c3006601441f28d751af63cb40418405139a0b146a389b284bb01441b48ac7136906460cb844d137600cc02889c30aaa018c4e589b704b6016433e825d010605b42e589cd00e20e6c4da8d7b12e20c7c3e98d4703ea08bc06f80d501fe0ee41e983bb077a0fd41f7809d0522064212ec20f00a201640318f2d05fe26c411781a71e4206944d941a780c613820cbc0631a6e2c4c2b18757137610a4583869d051e26440d383c882af007c7024125847210da05ecb130ac613ec1ab8ea080c7014403189b500e204c425e89c1072219944b840838ae605b40ab802880c70e0c4e383e500a204c40018083136235ec1ab8e03017a2ddc03189cd024a26ec2c1857107c2270c11689c10c4626cc07184f1061e1dbc71e832c824b049405e89910706271c0288e95138205be58185c70869049602880bd13220e0c04189b11c060d5c1f28d7b138e00cc09889710d3626ec6ac89c1070e158c04b40bd81063a944d84083958e020c4b880510706271c0198991017a270c72989c10b8e19946a38124817b264419789c700a204c469b89bb1d2a031c4e0408380a20e0c4e3803301b62b1c4c88c2910662f6c7208279137634dc4e14033817a00cc1cf806f01060894049816f02d60d5c0f7416f8106024c4e08033073e2644028806f03a1020e0cb816f139600cc03789bb073e26440288405138e3a544e0819f08e6093c39e87730b2e020a0cbc16f1396065c0b7878b1395074622489ba806705bc4e580330f1605bc4e58033032f1dcc3ba847919f500ce35f8033021a270c04989c109e205544dd8051032e2e3c4e3419782de0582019c0bd02de272c70189b10eae1d6c33a80330706271a019c0bd06be264411c80510c7600cc4dd828f1da6065a019c0bd06be2644107816f13960144488845304e2270401984728383007c640416f82de270c0868757017a270c08682ed13222c1c0b6869b051e26ec0cbc9c7138602f402881a71626065a0d3c453138e014409883570682065e74a89c082df02f4028891102de26441af869d0ebe07c42a58093137627042788197034e115c0b589b1139e007c54c41a7817a1d7c04989c100a233246bc41978d3a02f41af875f01262704028889115521a7c4b880471cc105be05e83e500a2065c4e38691062635ec0d389bb02aa05ba0d3c25b0a56114c7968405012616020cbc051032e26c40e081a71d2a070c4e041a7832e26c40e080bd00a224444dd8155059a069c238846513820fa407184f10aa2007c74841a78c76096c5bb8051122209c40d341c180a205b434d8f2d1375065e05e8051032e1a6c4dd8e951382024c70141979aea02f64da8b6b136a01c40288131097a270443a847280a3253c12e81c1139a01444e1856b07a1014602889b504ba070443a89cd04f614ac1c8897117023e343c585b519f61aac75487ad035e0b72028c3c31382253c12e8bef138613c41b081c10eb6152c4e687590cea0df443a83db136209ec0a5899100a2273c19989c680a30df44dd8bef13860d8405e805117023e3458085b51f3101463ad854b0eb219d44e089710b3e110c11c89b71222014420c8413032e220c28741c187b609ec12e83c3129e052c03889b5028627040e88bef138615341b089b1132215cc60981c083a30d842ca859f12e207443c8871507fd0f6e13d825d078627044a7814b13220d743ac816d06ba2fb44e184f11eee15ec4dd87590cea152c28f844307b6273443a8bc9138e273c3118427829e09b42e987ad0dda39b432c85fb1d590f6e4dd89c30886147c2498bc9029e271a13dc94f022e0f6c4a781170852052c4c8842700e209ec4da4427929e045c12e89cd07a3145c3ab425d878627044e5894f029626441e8854b022e15ac2bd859d138626ec278842713620d745e489c7139e144c44188891176200c7c3816d08861164294825d19ad109e4a783d10af615ac4e189cb0786270408b859d1f1e152c0a58991065e109c0e08bc906c213820cbc753111e22ec0cb85d50cba043c26340518cf6110c11c875309e2144c4418889111e22ec0cb88030baa1974087845d08c218ac31484d300a214120e0c4f11376271c4e78ead0381109e4a7814b08a2273403889b507d70d842b943db9eee26c21e8c94f174e0f265b589b48787253c1e18b6b07910f0e1e1857508522af44d8814b132209ec4da80710a2e273213dc36104f5093e2d8877509fa093a1e4cc1b13690f0e2ba8756873f0e7c1ed8363136a253c1b4c07107be273213dc75117da304c4e189bb088619ec5e4875b1576271c2a581171382105c69a8e2509e209ea1a7cef9170d0d2e1e58b4b0f660cf63bd84308663019c1fe430b98ce0f4217ac34b07f90a860ec82a085cb1eac3df42e387220e3c1c9897d1376) (ReplayFast.packedGroup 6 0x2ac0194007800e00ca133c267006505e614c8178858f0b1c01942c9859200ca1a1c34300650ba614c82e8869f3ccc01940f981f200ca184c3090065092e1258032867b0f34019433b8c6200ca19bc37f0065069614c81a4866b3ec40194217842e00ca199cac500650c5e14c8b6a86272cec019431186a600ca187c36f00650bf6468803285df333c01942e79c3e00ca16bcde500650b566e58032859b348c01942c3998e00ca048c09100650ae6648803280fb01f4019407380e600ca143c28700650a36146803285170a2c019407780ee00ca15bcabf00650abe157803280f701ec019407580ea00ca113c299044d0ab61568032856b0ad401941d783ae00ca158c6cf00650a56370803284471b7c0194139844600ca07ac3a1027101e607a807915990a4604d83fa850b1dd47b1427d850a00ca077c78501de219a13dca7f192a29ea13ac94b021626120f2c1e507f500ae36e8478803b08e424c820f118a20d4420881d18520074015421b82420ff2043c08705cd02760338ee900160bbc04e402584ea00cc3bb8953043600942d342758eee169c3b981e98dd20bf40f48d2284a73ccc13e4237870e252a10dc38b1295080639c852e81f71dc407d8b4b09e608dc16e860483ef121c786834f05aa07dc12941ef8a9e110c6fb8e311bf106ce31181ee817702ec0d986cd040a169c3c541ef910a079e05e88ae82930ecc1f6814906e2370c39d877b0f32079c13a8f8482930fb43d482b9053a0a9c0a484ad059a0ac43cc41b3872a08143cc4199990a00ca0c5cb811eba11ea08dc11b031505d636d803282e72b8401941658f0a132c7da83970d9a2cfa021c36f00860754175837f02e60a140b2817503320dcc49685270e7a0ada0d4c2d70809061e5478071142902ee1c6878c805b1e0402383a302ce061c01680730175061610d803282b70e2407f41098ef60a9c0ad40df88a2135422640d581be26b40388a190192293469b806a81932a343c98db313ce04c40388a1908a6157c0638a7f0bb2032406a40df853226b40388a1906ae2c4c6ba8e03035e29fc035867500b2042454680df041626342b982ff045e3c841c580fe821301c450c8185021201ae526857100d6380c4f3406b949a15c43c98bdf14fe04c44d68a371286042c1d78471151a0b6411c820b0cf2188c34d806b059a06cc0cbc31f073a20e20c2c5630265042653f8453089a26b402c86910626279c796810b080a0bcc16283bb01fe08bc5d682070211037e019857512d615c4526854b0bb21d2c54680c904be215206acf2d0ae5032633e8059146e250c1ab89e702161f4c100831f01be03547b380c881c3024c02381d908062ce42fb81a9030903066a380fe800b158c53a856b12d6088450c827b146e250c1b3854b1aea279c4cd80e301c206c474b87f50fee2a7c6138207006605844c6800501820dfa070c56314ea15ac4b58221143209ec071899b1aea279c02c825b0ad2152c0708197040e16542cf8c27131a20cc4188bdb10121f2c5f381bf0c0207bc220853b0a72117c5198411056611fa070c96b133629d41108a191aea279c1b3803302c226340708595000d0386019830d01c6000c02c8221143228dc4a1811f000a20ac4198ab517b6222c68e80e109d60e846f2400581c608840028c26823f038c08f81031bcd05860718e410b3e1fdc55484230a3207fc20881610ca5065e1108a19146e01646ba89e700060c340718207065a108c41988390fee205444581371a3a038426b819709d509ee1108a190eaa37f412f898c84e71bb4059c7211f0a10fc25d808d016609665ba825884df0a044a6426984d208142ef42699b5e06f44c04201841619f43fa87f70ff6223c45887cb04e614c4100873309ee1ad420a864484bb310401940c5847219ec02c874d076a209c19b883d03fe1f2c62080c5006505ae12a819a81433abc0b5835d014108f63a88ab51176197c32e86ed1b463eea05ec74f0886223c45d8def04d9004670183c709f62bdc0088341017a03345174237879602540d68233862236fa108c7b3067a1eba0fcc6b90065074617e8032839f13c420b867d0c46110c3a784268393022c0e481ad00d9029636780a4839b02445a141bb8a4600ca0d9c6790bb21554085823906760cd40fc88990fa220747b38211062e13920adc4b902b506be049875a822b1e3479984cc808b29c454680451311016e26d811500b5018e401880500c6016c3ed8810834f1bf40d38dc28337066c01c8a0e8337171c26580ff070a00ca083c1b30772041a0c9c06708060fa415581ce820f041c0c985dd0335069e3d781af0861007600e802304dd06460858436820b139427540eb87f20fdc0e680888077011c0ec803a81af002c0338408813b1e9c15580890e3d018e32c865d058608f2028c3d50b2500ce0288131013a12f40198ac7132100ce04e805101c6000c0198063139616742ad8131097a26dc488810506ae26c41868157138634dc4dd805901d6035c070819103fe108c56c8839102a06c40dd81b309d60ef40cbc3a11b4a09a20c8c051013a24440198063139604c425e810506ae26c40ab89c31a6e26ec74a89c70d22156c07180eb1ef610445e086530c9e2c5c36c873b0e8633ec1c4839b01fe25c40b3829481d70144488803300c6272c04e8131097a04141ab89b102ae)) (q (ReplayFast.packedGroup 6 0xd5c1af8129006600c400583610dae05d4108830510a9084622985eb07320da204ec45300ae0d5c1af8129006600c400580870d220d840c7871b0dae1b2c0ba8207013a03ec3d783270bd60486177836881f71cec3bd8153001a005417481c70c9d02763d987ad07421dec3cc84c31aa1002e5838219076611141e182610f5a002c0a98250810f015c1af8033025200c41c1812080af00cc5e48031060e026c02b87af0e221d6202bcbc9006207443b88399151900ce22980fb089a027412d820f0cfa086402b80870066306c01c81e7043a277a0f3cf19116e2024457888f082e110c299854f09e209b408b845d0bf614a2019c033010e015c22980fb089a027412d82190c4619f4107896312a204b46eb81af008e00e44a580e500b900ce043805701f6027412d81311d2a00e40d7812d0065021e02b845301f6113404e825b043218ec19782a3010e079c4b180db0422176a0f3c0fb013a114c226825b0432015c04382a301a61234080820f183600e402a811181ca012c5c28984810f08e4186867d041e05fc13183a105b60fda02bc45301f6113404e825b043219f410783e50f260d840f3830d0472123401e821b12c605fc13182ff02220aec02b84ed070a021a10dc0fb013a114c226825b0432079c151848d06c20d5c74a810b01b600e4108c347171200dc4fc41e786c20d5c07d809d12a23a5401c803387ca1c941cb80330eba279a07dcac701f60d5c1b0866b0072079c4c98e9512a1079e563863b01be04a60e8817910a903ee563863b162615cc01c8bef0252079c07d821b0421079e4c98e9517da25420ccc25904fd02765638453089a269410c819913260d5c0f3894d025a06bc6eb8039013a13c435f8b8e83cf06644c9835704390666229844d043214f431189a508860c340cc894d1836076c01c830703a213c42a7809b04260b2c78c876303cd0666229853d0c46110c001810b0aae0a4c1d083c501363e9407f883d107e201440583850cb214d437685d30332370c60e87ac8527114c29e862308aa1dc4090c121135907062ab84f10381037e5f780df052634dc4ad429381be00c4197866b007208441d9816d088e0f0c0c788d30f3203fc1c282b08423114c4a68211054625ac0728771085a252a06fc031065e19ac01c80e301be3a54149821b07ba1dc4189821300e90a4e1d9816d088e0f0c4698d9305621b341cc89ac81bf0cbc335803901c60a246148041105608641d9840d01be2ad41178429063209846e642899a6e2672020c0e31ace0104138c20f04e1086e74a8120842325344ad82a301ca252c01b815a81f70cbc335803901f625344b587710ae634dc216895b1296039415140fb865e19ac01c80e307ba1dc42b98d370626084c1a880759e322abc6134031958e26a410881db12ce00c4546877108de0c4c63d807513c608e407d8a491d4634dc01c8a7b0216121207dc9e306960c344b38c8d037d01d63b88ee908de0d5c7018d7501f60cc2018c03100ea380c4f1407583b62b1c4d48031043600e44b38211185a0e7c7cb80750d3613743918399052901d656389a9042230b40ed89670062086c01c839f1f2e0f0c11c830d0512000c524828f1e5a01642ae8a7b1cc604042a38545053a1cf42ce87571dd21ebc1a482fb07321c3403a81ff0569086e4b38ea31c0610a452489e30cd60dfa018cac71352076c4b383e50f2600c475185630126020c5248a7b1e5a08ca018c211185a076c4b3803904360e7c0188f968437278c1ab821a80630f0c25a83bd03b60a242a58211073200c43aa83f680630a5456389a9078608e418681db12ce000c07c87230092095c25784dd0062292424785ef00b21cf41498e6287870ecc0b68f84877b00e41088c2d03b6259c10d83570eaa278c1cf8f97073206ea1cfcedb12760a9c2f5815714f5086e1fb8211878a03fc1c48a8d0ee20e1418941db86c2076a04ac3610436067404a870517de08421a5c25b065e0a244b3866b14f6020c7968ea31491086e1b0821a85df0f140ad42dd84321404226429185d601cc148412187360e244b7803701fd00c60e8834b0efa00dc1e28305192610ac0d182ef056a0484024843105ba07fc764822906e60cac05b858f00621c8c4bd86750d3624b401c8f890b3a0d4411d84d112c50d464ad892304e226721a5c1d1034e0ada195c39b1311069e24a81a6846700043ae8357073e03bc094834b025a1c146ba81210a5904a66ba816d07960d5c0948dbf06a208cc39f8e1682530d5c09480891ca90c86279875a825b36341e58357089a0d2c10c8705064208cc0968dd484670f2c119432180260c84195439f8002125c3ae41a78ef2069a1a5c3cb16be0d2a008c56300210e7653f876515010a2e31b828b0d790e3620388831b790dfe7968a7a809f013c6ec437193a22774110895086df1dec572436993ce0da44b5434792fa0d1c4a5423b89e2188c20b80bd047507be33d81ee86d329fc7968a4c85971d3c3f38201117a174c165865886cf055424e434f8ee60d3a1adc10b19cd017620b805c853312cc25b852080670d6c01941e583ca00ca0f4c1e90065094e12980328087010c019402d805a00ca0e6c1cd0065066e14c819a822b04540194027804e00ca074c0e900650296052803284130824019425584aa00ca1a9c649006502d605a80328157) (ReplayFast.packedGroup 6 0xa202ec00b0002120400580170066015c152850b04b60d94028c31d06f2032c028401d83f60cfa00bc0570066002c000835d022e10a400e801700ce0a941078c2d0cf6142c3d787b10e0a0a9c15581cb00920bdc1f4805d013a3544714823907ce098a04ec241040a21ea033c017185a015c08b8429003a19ec583803306ba000c4f1823900ce142c3d787b114f61bb438285d3054e110c32f81cb1f2e230c12b880b07d209b41218a7080cf002c152401780160a940058001071e002c000811700ce005c05282f701fa120204dc30d02fe0e3c1c9831314fd019e15387ad0e0a072c2018395074621ea00bc00b0002019c17b825701fa005c00680151dc9019e00e811708522c1c019835d00ae002c000806703a6072c1eb897480cf0e841f480190ba60a7402e8a7b1f2e278c6fb82430a9e29c202ec67b0c46083c03389df1aa20a0c12089dd09820172033c30d02fe11f41208e28803b045c2148b0700660d7409880570016000449189d7149219e41c0801d01fe1bb43be87ad0f5e0a9c07e81dd05ee0e3c1c8839307d2029413440578066002c000828100ae26741b1895a80af019c019800b00020a0402b809b06c6045c4d18b070eae027461680ad0f5e1ec40598705054e072c2488d92815b1dec6c98257048624c40a383e8813b027405687790ef61ea42418d92815b02b405980b50f5a006438281ca816b0a9c3d58d9304860a641f481510e3d02ce38782570f5a0a9c6c940ad8dfa370c1c780a505620b04145876915aa225a04ec7410e8a1cf427e84ff013a0aac3d580ad1b260e3c05282b105ee330c1438048815b095c12180f307d20a5c0e5815103fa1c7c1138294813b13f439e87451b86120c0ca409b92c22534049891680cf00cc0058001050205b42148117044a25340a4837a80af00cc005800105020a3c02b806706c6045c4d28375053a1cf43d685470eae1c3c0a0801880cf258c4a6810d122d015e019800b0002015c140805b07261d5c08b80bb12d5016e348869d1351015e311867700ae3c6445780bd0efa120202bc281042a0e4c02b8771135a0d8c4b540578cee105c311854f088608ec05e81b3094a218c3d2805b08b900ce019875a806f083c0f34033835e002c0008117021a15cc01983df04420a040dc837103ee1202019c00b022e02ec798401195662532005c00b0ee200cc1f28793006e015c1198d8f0021015e005877b0ef200cc1f28085083a275c6bb825706ae0f2c70182f105ea015a01bc03700ce02160aa8b8280cf002c3be80ff0ee200cc056403780161df407f8771006602b4005877d0ee234dc4fc800b0ee22b1c1be8d371d4600e4018869b0efa03fc3bd87790536394c1c481a501ce2a3415981d101f20a4415b4031921a26944a68157135900463c9823313cd002e094803300162b2434d87591d4600e477480b306fa002c019835706be264c486894d0512156c4d2801f02ae143c0c089ac8017004475180390d360df400583b30dda00cc04e8067006e0e8404d82ef00623274535883912d62a7c042409d9b1a0272059c69b02aa064c08483f2813b0f943ae872513ce02561cb831280cf1ec40088ea300721a6c1be800b07661bb47748033006e00c4583815514d60fec17581a303c602dc073872301fe05e40ba40378cf20104482801c8023096c00583b30dda00cc0338011179200c401b8a450166275c11c8499118a0254420809c812b002c01982e5012902ce1e58095025900de5e4800b076600cc06f832113ad004600583b3051e096c37e8ee900660d5c1b089d712b608e401b80110692037c01c8691010a20ac55a843702022aac281841c810b038c61381ff040e02d201bc00b076600cc1ab89d704720d844ad80670dda3ba43c98a45016620f441f880517b6126413c8031068e2c1c01b82eb089603fc0938a4d05de0e1416b40678066248c00583b30dda3ba40338dd713ae31bc11c808517922c1c34882cf06c2152c0498a4512b60c3401c80b30216038c41e84851cc6007c40281ff04ca2b0c571408580160ecc0198ee900ce375c4eb823904b61bb401880df09322914462884101660cc41d083c5010a03fa059c361013b06444ad400b8066063c5a587af01fe0e841e7809b0112030c4eb800b062a0bdc390871f0d221a740b686bf006226745e88fbf10710216019899d062a0212005c7af01360f3c04480c3169600cc005899d06be1a740598572801700cc5a587af01360f3c04480c313ae096c04e800b01be0b72061c69b0e6102760c780ff006602741c180ad8712293204ec7af031e03fc1e78089169600cc4eb809d12b6248c0188271070a0bbc1c38039022a2932042c25b00662f2401880df0c8e29141c380851d6902761e7808903b5021e53d832912cd015e06b87a9068a0ff2019c033025200c434880570db23e14391870509c612a404d80490c963dcc0d183fa80af00cc09480310d22015c1af809d0dfa021c39d877b02a603ec0068015038e05d43254087813a1bf4019812900621a4402b835f010e06540068015002e1d0c0e3864b0c9e0ba40ba40878e0a114c02b835706be04a401980310016021c3488361069a022c10c8723016e0bdc05680c30f6216245ab821103c9030e1ab835f00160a3c1b08383024200441228aab083e162c09580c303050866043845300ae))) (q (q (ReplayFast.packedGroup 6 0x114c011801d0002005c1078e9500722c4c2b9802903a200cc017838707ee03fc1df835306d100ce00e800104be095407f817d076a130a017c01d000207442b98017131a0d1c1a9831304460824200402996263a54229825b0c7603540cd8397068e0e1404b402380162a5443a842f06260e5c4c74019803201c41f28c42803b0e4c00cc00b00e207ca00bc00b0032144400b40198286005e0a58d71002e0cbc0058019003a0d84011802901fe00cc1c48db3149a00d44d68a95076a0474017857280670e245464029803a0d840198123060e0202011c01d1836005c00e83610ae62fbc00c800b0072008c5478a49135229ec11c84430312002c54785d909b2321c20789888047007401c8bef06c215cc00c8017001614f418680230052293c52284f1006e03fc12f8267072e25f201bc3b50ede0d52014c20f06c200dc24682a300aa04040698110804714f41b089a5135e26742ec844303ce1364010cc7b025d006600c801d8002002c038824c8033045c1b081df0ebe008c1ff4017803a045c00b802106c20bb43af867502da008c0ce83a1023a00f400e8117002e00841b081df05da1d7c011819d0052002c17b801907d216145f785f6807b0d840ac89e313ae264c01b8bef13bd00a604581ab00d9008e0ef80890e2e072400c4021802e002c000818700e227a40148a4f00420d7401e86750d3a05b401b89ae803b002c00e816d0046000403889e9007b0d74313875e80470fac00ec1310016007401e80ff007e0df41b0827713d213d44f189d713261dbc311867705da152c2ba856b0072277c20b84f10bb2110c0f3826d0a0e080401188950636018a01fc01d001600fa01ec01d001600f401fc00100e227a41ac89ae807b00741b082771a56048a019c3f90762048a017c55318c5007600e802180160084000807113d22af453b4021983600e200ec01d004200a4038800117de09dc4ef4029801627a47ad8a8080431564001800b0886008433d8a8f13d20d7401b402180e2124c000814f04ee278a00ec0170016293c4eb807104ee000200bc00b06fa304c000835d00e227a2005c00b0002005c3b880a8802f00740058001002e0e4c01a4017807a00cc295844d005200bc00b805d01fe1df4010803f001600041c9854d149a073c4d64029803a15cc0b68363005100d653f856b02650086010800b00020e3c00e8bc906ba00d43be8691066a01944f3839b12e603a402888cf0e8604e40b98246806b1df400e8b070ad600bc28480a10066002c000830d006a0e3c032806101d2019c1c8898503de25f2033c3250012019400e8b070ad62f240a68145002e002c00083a116fe019c3a080d102d208ac21840678efa0074583856b005e14243a380cf06f101960c2833a80c3002c348877d0002005c019801d005e2c1c28480a1006a0e3c0ba80b9066a15ac0d3854b00a218843a181b705fa065408c86ed061a1df40018061013a110c0f788c316fe202c09f40618efa1efc3d583911ed625f2028c69102ea0ccc1b9864a806b00747578691001600041c7817500a21d0c19183250c960ccc01a889680af29ac4d640518efa0cd44d6839b12de03a41878247112e022c0398216807f002c00083930042002c000823f151900f60a5801c805f002c000848100a200742ba84290eae00f402d8b07157a278c11c830d00662924001828f0cea2aec00b800b00021df40308bd1107a1f2c03283d900ce29ec27d806900ae3e4477e8525005e00fc04882b1051a0aba033c83d100a110c0bd8e310cbd0196028801d0aea10a455d8757007a016c5838abd13c60c340308bd1047200cc524828f002e002c61687b100ae174c0bd8a7a80c3014400e857508521d5c01e805b160e2af44f18239061a28c449d803314920a3c33a8abb002e002c00083a116fe0e9c1d48c2d0f5e174c376805714f6154c2218061049208f4087881d10c630d42648f5107ce09aa02bc57509f601a409e89190a4a12c47cb403d80a200cc005800105c6014402b8065003a019c019857508520a3c3ab86750262002c000848d05460e0401e8101017e03fc57b877d01360e841d383a90f5e044c37687f10932137c462881d02ed019e019801d0aea10a41478abb160e2af460c8017001600044d284fb00d2386c09e89191f223bf429285ef005e12c46c98c2d071e024415c82b1055e10fc1468aa480af0144005800100ae00742ba842900ce116446287570cea002c000820f04c6019442083e71939019e00e85750852019c005800100af0e3c00e8c190016000402b8bf080cf08e4032c01d157a002c0008837071e015e152831280a3002c267403f85be019200ec00b0002019c02b801d0043017407f401d80ce005c00580010efa020c75283d500420c7461687b1014a0c5c028801d182e0dbc27d84ff086207ac0d6803e80a30f543be8051058d02963be808307aa00847528b0700a3158c02840838106019c4b5800b07260002041c66b001600041ef808300160004033803307be09bc1c9836880cf002c000805d01fe019c3b8849b0442062a033c00b0002274c02ec00b07020002019cea300ba1dc4019831280bb2e0c2bd800b0002015e1c9896b044229d2019c00b071e000200bc08500160004019805704b6005c1b2806700ba0f54240409d8cf633ca033c05704b600cc0b68429044a) (ReplayFast.packedGroup 6 0xb3431080610eca1faa01fc017002200cc1ab805500b6008c16480c7007e024c001802d001601444d789a9132626744d287650c460c342ab844302163c2c277804f03b2012a027c04f0a41014600b801100660d5c02a805b00460b24063803f012600b400580511492293c4eb8a450eca0c3408583890736017c07f834709de0c3c1504051802e0044019835700aa016c01182c9018e00fc0e8802d010e083c1f2839b0eba0d1c07a84c28067005c005800100e203dc0198a8f1d46293c1c981628047005c00580510732008c000818700e203dc0b18ea3149d008e02a806300d21a6c0118d3705b101a6031801106ae01440168017051e01a4036806f1492275c5228041068200e2037c06d00d200441ab8051005a005c03789e313be031c74a803880df01b4034806300aa014463d8003005a005c005830d047206fc4098815156a2a7c458806f04f6134454084bf033e132a037c011061a0a3c1ab802d002e0d0401c80e3065901b6034806300aa01440088c7b06ae00b400b89a9132626744d280c70072038c03a406980c60154028801118f60d5c1f28399005a005c295803f00d226a44c9899d1d16066c1cb896e80d3005c008835700aa018c1cc852b007e014463d83e5005a01a452489d7072e01040cd834680d314ac0088357005a005c33d8059010e155c2218f2d0c463a546ae80390822024c0cf824f0a4218fc39e83f080cf27a44d78f2d149d018e214810d00220e6402d803900de00b4071816d00060d5c0288055089a172c26882a900c20e141cb80ff09960e54134406193ce29340e08a8c80bb27a45478a4f03822a0202dc09308510156008801700161a741af8001038603da028c011002e1a4404c803300020d5c1af803b05b2008c1c18399007f0da44d6403b838606a2019c017001600cc07b4023802e002c01140338d22070a016c017005a25840498033160e259a019c63b002e02ec4b58399002e00b44b08011001625b4038800106ae02ec4b583890736087c4a5803b018e0382016c0110016005c4b6807100020d7c05d896b0a1200cc0e88389073603fc4a581c5008e0b5c01680070102090403980378f320a340e64033802e02ec1cc896a80470554058401d82761faa008c03700460074000857300660044028839903a20fdc1d0803f041e130c1cd89731dd632c201fc023002200fc752804b873625ba01fc01d000215cc0198011007e012c1cc81d107fe06c4011805b00722c4c02e896f0b46015202ec01d000215cc008804b073207441ff801700460fdc0d081e3015e023434e81988047007400080230021016e2b9801100a200fc0258033003a000420b859d0eca038c1cc8b7d1b9e074444486bf155a3c640ff83ff01560fda02ac55f13262694221810b01e21f242314051802200740008bc9071203fc12f832a809f1da421d848904ae120c72183e88097004400e8001071203ac07f808103c201fa01fc00b01de0042019c011003a000400b800b006612742c183670ae200e401f894712da2a040ab8232807f004400e8001006612742b8803906ce16742c1803701c60e2407f839b04be261402781b100fd00de00e800100221e1400b829b073603fc12f894a806b2614484897902b900ce008801d00020e6c4be802384be056a008c75b006600441b3803513ae005c2b98023003a00040498039158e256c020899c806b00441b38033149a002c00b801d0002380c086822d01fe00d41c3897c806b011c0de828501d63de414f841c80671d6c00e80010022024c01c80230066005c01a8e95017500d600b8e9512d500ce2b98035006600740008011012600e4086854b0046005c00580bb156608b44d789a501fe1dbc07182bc806700740008011012600e40868023002e00cc05d8ab3121a26940e089928067024c01c810d002e25ac4a189e7038229fa011cbc90eb600441b38a49003a00042b98a8d005226240118017021a021c11687c080470074000857300162a3c3a4801712ce26a402d82ed06063a940f880990a96024c4f18a4914f600e40858cc90886037444c818d0fa2012c09a827f033206c416983fc802300440118bc9003a0004014898900660e5c1114033805226247da809501fe1dcc3ba803f1f2d00a6142867f0f163c741d5402380222f245464011804600740008029002200cc01c80371eae0074000803916262acc4d28573002e2674221803d132608b40b580ff070e25ba01fc38b03d100f62aa810b08c622643e8803f0dba3c7401e403f807e1dcc6db403f960600f613c896e806f00740008033007215cc3118b13002200a401189ad14fe1a741818ea519c217644f38a4d0cee09cc7834033805200cc01acab3135900ce0088029003a0004019835306260d3c563877503d2364a019c573003a0004109864d1566267478c8385116e03fc445825f17ea25ba008c029002e0042014c01d0002005c014896b004a10b42b983131296082c019895b006a07b411b80fe806b3c6445b888b17ed00ce00b801d00020094216894b0d3612742c18d750a9615c44b1895112c213c4072859f1f721452014c01d000200a40198583149a00d44be825f01fe0e140174035803a00041cb802e8067193400e80010052005c5268a45005e0e5c4be819b0a12394c392844b1c0500be1a98313069e1dd40f4841c8053)) (q (ReplayFast.packedGroup 6 0x5c0088039001200b42ad80e306ae003c00e86f9001a007c0138c271066222c1708bdb1a3a20ac55a802300060d7c00d8399001200441ab800f0072007437c802d01c6003400f8027184e300c7da835f0065006e0e8830f038a0c240f283a1010213ac16a801b0451009e0ff820705aa0744040830907f5007e01c8009005a156c00880e3001a0d5c007801d0df2008c00186bf004e00a415484f11ca6007c6018b371bba0cb4208859503fe081c26581f9151900a635f8027000a00a436b803b9a5e29fa014c6bf004e00b4008835f005200ce1ee8a7e80531afc0138005005a00441ab800f0072007437c86dd0d9a00a414280411c52103420e40058072004401680e3001a005c0048357001e007437c84531d2a00cc1038c2710621f2c0df8429089600141c180288067003c016800d06a6001c4cd402780720024016855b0022038c006800b06ae003c00e86f90046000c2ce8399004e001c019876500b23a547d7838d11de047c49d8203041a20e43fb87bb1a3a0412019c00900721674016855b0022038c006800b06ae003c00e86f90046000c01380070eca3ebc1c6878711de083c101820d11da23d447988390fee24ec08388871a3a13ac1db84e6805b003401c800f0012005c005896d002a25ac3b2859d0732001c4b3802d12b61a6c01986bf05620a543c3879911da23cc0b388f711660cdc6b082d7081a0e842c8403383a20c2439182d709d20202016c017002200544b58399000e259c01681d10012002c4b680390b3a1d940068357001e007437c80030ab2105c051883911f606d435f8309005e0b5c210816c805f0744184871b19060b5a003c1d1001a005c005869102ea0c24391871b05ae001c04083c1095613a4185402d801a004400b801512d60e640e881c506be002c0ff8cbb06660c44348817504ba38fc03b807b0eae11ac21c400d802e03fc017800d0536005600b80250859003607f802f00160e24006842f1529003600880ff070a07441c4800b06ae00240078039003a008c37c802f005a0d7c1da8f25001a27e41ee86911a5a05d439182e7149a10fc17984a9018900360078383069e0b34142802903d2023c00a8e29001a3a5469b8848805f002c00b801100120d5c0078039003a008c37c894b131e0ed4792898501ce0e1469b8383005e3a544c4402387ca0c34392401d80220d5c011801d0736279a00ec39b0072002400b80230026156c4a1801d14fe007c287401d8072005c00880090046004c0b88c010ab6003c1af83dd1a5a29341cb816080270e6c4b5400f80220d7c009869100ae0e6c008835f0016004c348800f12de00741c4839901fe07440ba82e70e360c24179862f01da0b5a00ec399003900c61628404803b00441af896f00261a440ba815b03a2010c16b808100e606ec0eb833d049616cc6c94013801e00441af83571326005c4a6800b135e00240098039018e269400e89ad07360e640fa8d4712de00860e88020803b00441af80130072003c00b8357018e2694226894d001226744c9800b135e00f4221816d0b960074011c397004500ae1a980fe803b1e141f2896f167e066c166401380220d7c4d48017129a0024007899d0abe0d5c4c9830d0006038c00989ad005620cc418883511162ab45be8f230b2a1cbc39982cd18f61e4435f801c805b0c1c0ea83e307f500ae008835f1352004c4d68017129a038c1ab8993061a0cb463d812f00470d4c3e0401380220d7c007899d082e005c4a680e30012157c1ab8993061a002c4d783990eca0e6c7bd81d11b9e0e244b7888d0d7e03fc41a8309065a0b5c0ff82d50101003e009800f17d1004e751801280430e8407f804307f5004e008835f06ae264c00b8009007234dc4a6855b01c60c3448689a50062007c601850f00420cb2007c69b00220d7c1ab8993061a243400b894d0012152c2b88569007226940718031003e300c287832d14d60082004c08500121a440e18023002200cc1ab805500121a4401d81d102ea1c6c391800b05ce18bc58380ed06020b5a004c02300aa00440198357009e264c186899d1352002c4d7804b021a00fc00b8429051e188c02885450a8239cc00780cd15e20afc1d2800900263b240298747005a00aa023c3b501fd00ae0e8802b03c20bdc20583e307d20d4c1b682c30b9d00ae0e8804900fa09f435d8d9300561e0a016c0550066008c0168171008e0b5c0c1812f00e60f74040815a80a7074419c833f0d5a0ab2028c0330072008c0018055005a13bc39e8c810626220c1ee876511b9013e025810d005a008c019803f0072038c008835700060154005804f151e24ec4f18a49061a01642ae8429051e08e4731810102061514277873d06260f743b2839b1312011c16b83a109863274106883915521f9c16884a1098d013e025810d005a00cc01f803900220d5c74a89d7008210a2025c02d006600fc01c80e300220d5c001805509a20aa402589a9132607044ce404b801600b4011801100660d5c01f80390006038c02a84d105520174278855107ca012c74a820f143a275c0178c27061a042c3e98061105620cc053848500a60e6c55a8bdb046a13ac1dc809e8097002c0168023002200cc1ab803f0072000c071805509a20aa402e84f10aa211344f18a49061a3cb4085801f00b2398c0b68dd9026e08bc2ca87d10776) (q (ReplayFast.packedGroup 5 0x6c0b7801d002a003c008801302e200142848003008a083c00b800906ae05f40038a7f0aaa042c006844d149a0da433e805902da172c3e9831f167e034c11783d307760fd43a082eb023500560098017002a25aa00ec013003607440058017002200241ab835f000a000c0038171003e00741c480ff043e0c3c02181c50686109446a845b00ee01e401b401f8012004c00d81d10016005c008835706be00140018007071203fc02181c505ae1094040845b00e60734146836b1c521714125401d8026006c008800906ae00140be81f51a8e008200dc3990026001428483e50336005c00883570006001c007835f001225ac064806a800700441ab801302e20f943928005075a00441af8017075e113400982f90d220d5c0b88023001e000c004800b003a25b44b1895b12d617643b2801f0472062406c801b097d007600283ad00220d7c1d7844d00260be43488357001600745408a9500ce0bcc227839900c9007600283ad00220d7c1d7844d00260be4348800f00060d5c005801d148a29fc1ce801f004a009c0df881311ee006a013c20702ea009a012c005075a007400982f913f1007e1798031008e128a00ec005075a00441af8017075e113400982f90d22003c1ab801d06d20bcc018844f01fe0694032401d821600141d6801106be0ebc22686910026003c001835700121d946a380ff0062049441d88fd00370e640ba802e80270014007801106be0d5c00480170016004c1d783ad089a006c4a58973131e0d1c4c28405058a030200dc00500260eb40088017075e003c1ab801d0706006a00ec013000a0eb4008835f075e1134348835705e6113c1cb806480370e6c1b44013800a006c751800500220d5c009839b072e279c166834f1efd004e002801700220d5c003800f0012002c0098967151e29ec52480db0736155402c839706b600ac5464013800a003c0048017003a004c012839704a5007606d8c2910662f6c13c87ff1489006e002801700220d5c003800f06be00240058023129625cc4c78909131224844c28275001a0d1c4be844d02da016433e831f045e08c41e983bb0dda188439d801b131a0c4c0b2885480371764001876502be23ec788400d800a003c34d857108e2188c11c812505b219e40cb40079a6e031a002c00f00220d5c00480170072007437c80051296001c4c48e951ca601044be840d1309001e005801d000a263c00b894b001a0024008835700721be43488383131a00d41cc8d2d03a205d4173871b0e761d0c179862f01da01341bb4005801a00240088357001e00e400e86f9005a038c00f8fb5004e309c601801b000e0e64002803a8037) (ReplayFast.packedGroup 0 0xb0006006400040038016004c001842f01de2a52001c013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h64 h90 h120 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z865,Z4063,Z865,Z865⟩,(R u37 (R u1 Z1666 1) 37),Z2450⟩,⟨⟨(R u7 Z304 7),Z3696,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1022,Z4146,Z1022,Z1022⟩,(R u37 Z1885 37),(R u120 Z2674 120)⟩,⟨⟨Z493,Z3885,Z493,Z493⟩,Z1225,(R u121 Z2102 121),(R u120 Z2837 120)⟩,⟨⟨Z696,Z3970,Z696,Z696⟩,(R u30 (R u26 Z1501 26) 30),(R u37 Z2278 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4081,Z906,Z906⟩,Z1734,Z2488⟩,⟨⟨(R u7 Z340 7),Z3758,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,(R u37 Z1910 37),(R u124 Z2693 124)⟩,⟨⟨Z529,Z3914,Z529,Z529⟩,(R u121 Z1277 121),(R Z2164 u122 122),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z739 71),Z3989,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2343,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3579,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z4104,Z945,Z945⟩,Z1765,(R Z2562 u58 58)⟩,⟨⟨Z410,Z3789,Z410,Z410⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),Z2758⟩,⟨⟨Z578,Z3930,Z578,Z578⟩,Z1370,(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z779,Z4008,Z779,Z779⟩,Z1581,Z2371,Z3324⟩⟩,⟨⟨⟨Z178,Z3651,Z178,Z178⟩,⟨Z977,Z4122,Z977,Z977⟩,Z1842,Z2620⟩,⟨⟨Z455,Z3840,Z455,Z455⟩,Z1194,Z2052,(R u120 Z2795 120)⟩,⟨⟨(R Z624 u5 5),Z3951,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u124 Z1439 124),Z2250,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z804,Z4043,Z804,Z804⟩,Z1604,Z2409,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3477,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4067,Z876,Z876⟩,(R u101 (R u65 Z1692 65) 101),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z319 71),Z3712,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z4152,Z1054,Z1054⟩,(R u101 Z1891 101),(R u120 Z2679 120)⟩,⟨⟨Z500,Z3897,Z500,Z500⟩,Z1229,Z2117,Z2850⟩,⟨⟨(R Z703 u94 94),Z3974,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 (R u26 Z1507 26) 30),(R u101 Z2310 101),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u90 90),Z4087,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1750,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z344 7),Z3762,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1121,(R u101 Z1932 101),Z2722⟩,⟨⟨Z538,Z3918,Z538,Z538⟩,(R u30 (R u26 Z1293 26) 30),(R Z2169 u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z746 71),Z3993,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1559,Z2354,Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4108,Z952,Z952⟩,Z1791,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z422 65),Z3795,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),(R Z2776 u56 56)⟩,⟨⟨Z585,Z3938,Z585,Z585⟩,Z1388,(R Z2222 u123 123),(R u57 Z3010 57)⟩,⟨⟨Z790,Z4012,Z790,Z790⟩,Z1585,Z2375,Z3333⟩⟩,⟨⟨⟨Z186,Z3656,Z186,Z186⟩,⟨(R Z991 u28 28),Z4130,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1853,Z2639⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,Z1209,(R u120 Z2056 120),Z2799⟩,⟨⟨Z637,Z3955,Z637,Z637⟩,Z1484,(R u124 Z2257 124),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z814 1),Z4049,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u30 Z1609 30),Z2418,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z4071,Z880,Z880⟩,Z1712,Z2470⟩,⟨⟨(R u71 Z327 71),Z3718,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u69 69),Z4160,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1898 101),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,(R u57 (R u26 Z1244 26) 57),Z2135,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z713 7),Z3980,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 (R u26 Z1512 26) 30),(R u101 Z2320 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,Z4091,Z919,Z919⟩,Z1755,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨Z546,Z3922,Z546,Z546⟩,Z1353,Z2193,(R u57 Z2925 57)⟩,⟨⟨Z758,Z4000,Z758,Z758⟩,Z1564,Z2361,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z157,Z3618,Z157,Z157⟩,⟨Z964,Z4114,Z964,Z964⟩,Z1817,(R Z2592 u122 122)⟩,⟨⟨Z436,Z3820,Z436,Z436⟩,(R u71 Z1171 71),Z2011,Z2784⟩,⟨⟨Z593,Z3943,Z593,Z593⟩,(R Z1392 u123 123),Z2227,(R u57 Z3014 57)⟩,⟨⟨Z796,Z4035,Z796,Z796⟩,Z1590,Z2381,Z3339⟩⟩,⟨⟨⟨Z285,Z3663,Z285,Z285⟩,⟨(R Z995 u28 28),Z4134,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1867,(R Z2645 u123 123)⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,(R u120 Z1215 120),(R u57 Z2067 57),Z2819⟩,⟨⟨Z652,Z3961,Z652,Z652⟩,Z1490,(R u124 Z2263 124),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z843 65),Z4053,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1638,Z2430,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,Z4077,Z891,Z891⟩,Z1727,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z332 71),Z3724,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,Z1905,(R u124 Z2688 124)⟩,⟨⟨Z522,Z3908,Z522,Z522⟩,(R u57 Z1251 57),(R Z2143 u58 58),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u7 Z723 7),Z3985,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 (R u26 Z1518 26) 30),Z2335,Z3230⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z926,Z4100,Z926,Z926⟩,Z1760,Z2537⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u101 Z2745 101)⟩,⟨⟨(R Z571 u28 28),Z3926,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1364 u28 28),Z2198,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z774,Z4004,Z774,Z774⟩,Z1572,Z2367,Z3318⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z969,Z4118,Z969,Z969⟩,Z1825,Z2615⟩,⟨⟨(R u26 Z450 26),Z3825,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1177,(R Z2034 u56 56),(R u120 Z2791 120)⟩,⟨⟨Z597,Z3947,Z597,Z597⟩,Z1428,Z2234,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z800,Z4039,Z800,Z800⟩,Z1595,Z2388,Z3353⟩⟩,⟨⟨⟨Z291,Z3670,Z291,Z291⟩,⟨Z1018,Z4140,Z1018,Z1018⟩,(R u37 Z1873 37),Z2651⟩,⟨⟨(R Z489 u90 90),Z3881,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u120 Z1221 120),(R u57 Z2080 57),(R Z2830 u56 56)⟩,⟨⟨Z683,Z3966,Z683,Z683⟩,(R Z1496 u94 94),(R u124 Z2268 124),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z854 65),Z4057,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1655 u94 94) u128 128),Z2435,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z866 26),Z4064,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2456 u64 64)⟩,⟨⟨(R u7 Z305 7),Z3707,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1047 u5 5),Z4147,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 (R Z1888 u5 5) 37),(R u124 Z2675 124)⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,(R u120 Z1226 120),(R u121 Z2106 121),(R u120 Z2839 120)⟩,⟨⟨(R Z699 u94 94),Z3971,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1503 30),Z2299,Z3155⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z4082,Z909,Z909⟩,Z1735,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z341 7),Z3759,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1109,(R u37 Z1911 37),Z2700⟩,⟨⟨Z531,Z3915,Z531,Z531⟩,(R u121 Z1279 121),(R Z2166 u122 122),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z740 71),Z3990,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1554,Z2345,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3603,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z4105,Z947,Z947⟩,Z1773,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3791,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),Z2760⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,Z1372,(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z782,Z4009,Z782,Z782⟩,Z1582,Z2372,Z3325⟩⟩,⟨⟨⟨Z179,Z3652,Z179,Z179⟩,⟨Z982,Z4123,Z982,Z982⟩,Z1843,Z2626⟩,⟨⟨(R u26 Z456 26),Z3841,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1199,(R u120 Z2053 120),Z2796⟩,⟨⟨Z628,Z3952,Z628,Z628⟩,(R u124 Z1440 124),(R u124 Z2252 124),Z3105⟩,⟨⟨Z806,Z4044,Z806,Z806⟩,Z1605,Z2411,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,Z4068,Z877,Z877⟩,(R u101 (R u65 Z1698 65) 101),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3713,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,Z4153,Z1056,Z1056⟩,(R u101 Z1892 101),(R u120 Z2680 120)⟩,⟨⟨Z503,Z3898,Z503,Z503⟩,Z1235,Z2122,Z2858⟩,⟨⟨(R Z704 u94 94),Z3975,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1508 30),(R u101 Z2311 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),Z4088,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨⟨Z540,Z3919,Z540,Z540⟩,(R u30 (R u26 Z1305 26) 30),Z2170,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z748 71),Z3994,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1560,Z2356,Z3257⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z956,Z4109,Z956,Z956⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3801,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2780 120)⟩,⟨⟨Z586,Z3939,Z586,Z586⟩,(R Z1389 u123 123),Z2223,(R u57 Z3011 57)⟩,⟨⟨Z791,Z4015,Z791,Z791⟩,Z1586,Z2376,Z3335⟩⟩,⟨⟨⟨Z188,Z3658,Z188,Z188⟩,⟨(R Z992 u28 28),Z4131,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1855,(R Z2641 u123 123)⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,Z1210,(R u120 Z2057 120),Z2804⟩,⟨⟨Z644,Z3958,Z644,Z644⟩,Z1487,(R u124 Z2259 124),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z827 1),Z4050,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u30 Z1620 30),Z2420,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),Z4072,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1723,Z2474⟩,⟨⟨(R u71 Z328 71),Z3719,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1073 u69 69),Z4161,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1899 101),(R u120 Z2685 120)⟩,⟨⟨Z515,Z3902,Z515,Z515⟩,(R u57 (R u26 Z1245 26) 57),(R Z2138 u58 58),(R u120 Z2897 120)⟩,⟨⟨(R u7 Z716 7),Z3982,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 (R u26 Z1513 26) 30),Z2325,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4092,Z921,Z921⟩,Z1756,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1127 u94 94),(R u101 Z1937 101),(R u101 Z2738 101)⟩,⟨⟨(R Z567 u28 28),Z3923,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1358,Z2194,(R u57 Z2926 57)⟩,⟨⟨Z765,Z4001,Z765,Z765⟩,Z1565,Z2362,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z966,Z4115,Z966,Z966⟩,Z1818,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3821,Z440,Z440⟩,(R u71 Z1172 71),Z2022,Z2786⟩,⟨⟨Z594,Z3944,Z594,Z594⟩,(R Z1393 u123 123),Z2228,(R u57 Z3015 57)⟩,⟨⟨Z797,Z4036,Z797,Z797⟩,Z1591,Z2382,Z3341⟩⟩,⟨⟨⟨Z287,Z3665,Z287,Z287⟩,⟨(R Z996 u28 28),Z4135,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1868,(R Z2646 u123 123)⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R u120 Z1217 120),(R u57 Z2070 57),Z2821⟩,⟨⟨Z679,Z3963,Z679,Z679⟩,Z1493,Z2264,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z845 65),Z4054,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1649,Z2432,Z3430⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z897,Z4078,Z897,Z897⟩,Z1728,(R Z2485 u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3735,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1087 30),(R u37 Z1906 37),(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z523,Z3909,Z523,Z523⟩,(R u57 Z1253 57),Z2145,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z728,Z3986,Z728,Z728⟩,(R u30 (R u26 Z1519 26) 30),Z2340,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3575,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4101,Z935,Z935⟩,Z1761,Z2541⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,(R u7 Z1137 7),(R u101 Z1941 101),(R u101 Z2746 101)⟩,⟨⟨(R Z572 u28 28),Z3927,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1365 u28 28),Z2201,(R u121 Z2939 121)⟩,⟨⟨Z776,Z4005,Z776,Z776⟩,Z1574,Z2368,Z3319⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z970,Z4119,Z970,Z970⟩,Z1831,Z2616⟩,⟨⟨(R u26 Z452 26),Z3830,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1182,(R Z2035 u56 56),(R u120 Z2792 120)⟩,⟨⟨Z598,Z3948,Z598,Z598⟩,(R u124 Z1429 124),Z2236,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z801,Z4040,Z801,Z801⟩,Z1597,Z2389,Z3357⟩⟩,⟨⟨⟨Z293,Z3689,Z293,Z293⟩,⟨Z1019,Z4141,Z1019,Z1019⟩,(R u37 Z1874 37),Z2657⟩,⟨⟨(R Z490 u90 90),Z3882,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1222,(R u121 Z2093 121),(R u120 Z2833 120)⟩,⟨⟨Z685,Z3967,Z685,Z685⟩,(R Z1497 u94 94),(R u124 Z2269 124),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z856 65),Z4058,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1656 u94 94) u128 128),Z2437,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3467,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z873 26),Z4065,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u37 (R u1 Z1677 1) 37),Z2457⟩,⟨⟨(R u7 Z314 7),Z3708,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,Z4148,Z1051,Z1051⟩,(R u101 Z1889 101),Z2676⟩,⟨⟨Z497,Z3895,Z497,Z497⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R u120 Z2841 120)⟩,⟨⟨(R Z701 u94 94),Z3972,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 (R u26 Z1505 26) 30),(R u101 Z2304 101),Z3158⟩⟩,⟨⟨⟨Z61,Z3547,Z61,Z61⟩,⟨(R Z911 u90 90),Z4085,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1737,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z342 7),Z3760,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1112,(R u37 Z1913 37),(R u37 Z2703 37)⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,(R u121 Z1280 121),(R Z2167 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z742 71),Z3991,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1557,Z2348,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3608,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z4106,Z948,Z948⟩,Z1787,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3792,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),Z2770⟩,⟨⟨Z582,Z3936,Z582,Z582⟩,Z1373,(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z787,Z4010,Z787,Z787⟩,Z1583,Z2373,Z3327⟩⟩,⟨⟨⟨Z182,Z3653,Z182,Z182⟩,⟨Z986,Z4128,Z986,Z986⟩,Z1847,Z2627⟩,⟨⟨(R u26 Z459 26),Z3854,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1205 u56 56),(R u120 Z2054 120),Z2797⟩,⟨⟨Z631,Z3953,Z631,Z631⟩,(R Z1441 u90 90),Z2254,(R u57 Z3106 57)⟩,⟨⟨Z809,Z4045,Z809,Z809⟩,Z1606,Z2414,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z878 26),Z4069,(R u26 Z878 26),(R u26 Z878 26)⟩,(R u101 (R u65 Z1703 65) 101),Z2463⟩,⟨⟨(R u71 Z321 71),Z3715,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,Z4156,Z1058,Z1058⟩,(R u101 Z1895 101),(R u124 Z2681 124)⟩,⟨⟨Z506,Z3899,Z506,Z506⟩,(R u57 (R u26 Z1239 26) 57),Z2126,(R u120 Z2886 120)⟩,⟨⟨Z705,Z3978,Z705,Z705⟩,(R u30 Z1509 30),(R u101 Z2316 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u90 90),Z4089,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1753,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z364 71),Z3764,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1124 u94 94),(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨⟨Z541,Z3920,Z541,Z541⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2185,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z749 71),Z3997,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1562,Z2358,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z155,Z3615,Z155,Z155⟩,⟨Z958,Z4112,Z958,Z958⟩,Z1813,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z427 65),Z3816,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2781 120)⟩,⟨⟨Z588,Z3940,Z588,Z588⟩,(R Z1390 u123 123),Z2224,(R u57 Z3012 57)⟩,⟨⟨Z794,Z4016,Z794,Z794⟩,Z1588,Z2378,Z3337⟩⟩,⟨⟨⟨Z190,Z3660,Z190,Z190⟩,⟨Z993,Z4132,Z993,Z993⟩,Z1865,(R Z2642 u123 123)⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,(R u120 Z1212 120),Z2059,Z2806⟩,⟨⟨(R Z647 u69 69),Z3959,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1488,Z2260,(R u57 Z3117 57)⟩,⟨⟨Z833,Z4051,Z833,Z833⟩,(R (R Z1631 u28 28) u64 64),Z2424,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z884 26),Z4073,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1724,Z2479⟩,⟨⟨(R u71 Z330 71),Z3721,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z4167,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u101 Z1901 101),(R u120 Z2686 120)⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,(R u57 Z1248 57),(R Z2140 u58 58),(R u120 Z2898 120)⟩,⟨⟨(R u7 Z720 7),Z3983,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1516 30),Z2329,Z3225⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4094,Z922,Z922⟩,Z1757,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R u101 Z1938 101),(R u101 Z2740 101)⟩,⟨⟨(R Z569 u28 28),Z3924,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1362 u28 28),Z2195,(R u57 Z2927 57)⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,Z1566,Z2365,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z967,Z4116,Z967,Z967⟩,Z1819,Z2594⟩,⟨⟨(R u26 Z443 26),Z3823,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1174 71),Z2026,Z2788⟩,⟨⟨Z595,Z3945,Z595,Z595⟩,Z1426,Z2230,(R u124 Z3098 124)⟩,⟨⟨Z798,Z4037,Z798,Z798⟩,Z1592,Z2383,Z3351⟩⟩,⟨⟨⟨Z289,Z3666,Z289,Z289⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,Z1869,Z2647⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1219,(R u57 Z2074 57),Z2824⟩,⟨⟨Z680,Z3964,Z680,Z680⟩,(R Z1494 u94 94),(R u124 Z2265 124),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z847 65),Z4055,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1653 u94 94),Z2433,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z902,Z4079,Z902,Z902⟩,Z1729,(R Z2486 u128 128)⟩,⟨⟨Z334,Z3746,Z334,Z334⟩,Z1103,(R u37 Z1907 37),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z525,Z3910,Z525,Z525⟩,(R u121 Z1274 121),Z2154,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z733 71),Z3987,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1520 30),Z2341,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z4102,Z938,Z938⟩,Z1762,Z2551⟩,⟨⟨Z387,Z3786,Z387,Z387⟩,(R u7 Z1139 7),Z1957,Z2748⟩,⟨⟨Z575,Z3928,Z575,Z575⟩,(R Z1366 u28 28),Z2203,(R u121 Z2940 121)⟩,⟨⟨Z777,Z4006,Z777,Z777⟩,Z1577,Z2369,Z3321⟩⟩,⟨⟨⟨Z163,Z3644,Z163,Z163⟩,⟨Z973,Z4120,Z973,Z973⟩,Z1839,Z2618⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,Z1187,(R u120 Z2049 120),(R u120 Z2793 120)⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,(R u124 Z1430 124),Z2238,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z802,Z4041,Z802,Z802⟩,Z1598,Z2392,Z3359⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3691,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1020,Z4142,Z1020,Z1020⟩,(R u37 Z1875 37),Z2663⟩,⟨⟨(R Z491 u90 90),Z3883,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u120 Z2834 120)⟩,⟨⟨Z691,Z3968,Z691,Z691⟩,(R Z1498 u94 94),Z2271,(R u121 Z3144 121)⟩,⟨⟨Z859,Z4059,Z859,Z859⟩,(R Z1657 u128 128),Z2439,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z875 26),Z4066,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2458 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3710,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1053,Z4151,Z1053,Z1053⟩,(R u101 Z1890 101),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z499,Z3896,Z499,Z499⟩,(R u120 Z1228 120),Z2112,Z2843⟩,⟨⟨(R Z702 u94 94),Z3973,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 (R u26 Z1506 26) 30),(R u101 Z2307 101),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z912 u90 90),Z4086,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1749,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z343 7),Z3761,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1114,(R u37 Z1915 37),(R u37 Z2716 37)⟩,⟨⟨Z535,Z3917,Z535,Z535⟩,(R Z1282 u90 90),(R Z2168 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z745 71),Z3992,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1558,Z2353,Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z4107,Z950,Z950⟩,Z1788,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z421 65),Z3794,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),Z2771⟩,⟨⟨Z584,Z3937,Z584,Z584⟩,Z1384,(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z788,Z4011,Z788,Z788⟩,Z1584,Z2374,Z3328⟩⟩,⟨⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z989,Z4129,Z989,Z989⟩,Z1852,Z2630⟩,⟨⟨(R u26 Z460 26),Z3861,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1206 u56 56),Z2055,Z2798⟩,⟨⟨Z635,Z3954,Z635,Z635⟩,Z1447,(R u124 Z2255 124),(R u57 Z3110 57)⟩,⟨⟨Z811,Z4048,Z811,Z811⟩,(R u30 Z1608 30),Z2415,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z879 26),Z4070,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u101 (R u65 Z1704 65) 101),Z2468⟩,⟨⟨(R u71 Z322 71),Z3716,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,Z4157,Z1064,Z1064⟩,(R u101 Z1896 101),(R u124 Z2682 124)⟩,⟨⟨Z509,Z3900,Z509,Z509⟩,(R u57 (R u26 Z1242 26) 57),Z2132,(R u120 Z2891 120)⟩,⟨⟨(R u7 Z710 7),Z3979,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u26 Z1511 26) 30),(R u101 Z2317 101),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4090,Z917,Z917⟩,Z1754,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z365 71),Z3775,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R u101 Z1935 101),(R u101 Z2734 101)⟩,⟨⟨Z545,Z3921,Z545,Z545⟩,Z1341,Z2191,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z751 71),Z3998,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1563,Z2359,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z156,Z3616,Z156,Z156⟩,⟨Z961,Z4113,Z961,Z961⟩,Z1814,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3818,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2783 120)⟩,⟨⟨Z591,Z3941,Z591,Z591⟩,(R Z1391 u123 123),Z2225,(R u57 Z3013 57)⟩,⟨⟨Z795,Z4034,Z795,Z795⟩,Z1589,Z2380,Z3338⟩⟩,⟨⟨⟨Z191,Z3661,Z191,Z191⟩,⟨(R Z994 u28 28),Z4133,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1866,(R Z2644 u123 123)⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,Z1213,Z2064,Z2817⟩,⟨⟨(R Z651 u69 69),Z3960,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1489,(R u124 Z2261 124),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z840 65),Z4052,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1637,Z2427,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z4074,Z887,Z887⟩,Z1726,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z331 71),Z3722,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u101 (R Z1904 u69 69) 101),(R u124 Z2687 124)⟩,⟨⟨Z520,Z3907,Z520,Z520⟩,(R u57 Z1250 57),(R Z2141 u58 58),(R u120 Z2904 120)⟩,⟨⟨(R u7 Z722 7),Z3984,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R u26 Z1517 26) 30),Z2330,Z3226⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z924,Z4099,Z924,Z924⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u101 Z1939 101),(R u101 Z2742 101)⟩,⟨⟨(R Z570 u28 28),Z3925,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1363 u28 28),Z2197,(R u57 Z2928 57)⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1571,Z2366,Z3317⟩⟩,⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z968,Z4117,Z968,Z968⟩,Z1822,Z2606⟩,⟨⟨Z444,Z3824,Z444,Z444⟩,(R u71 Z1175 71),Z2029,(R u120 Z2790 120)⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R u124 Z1427 124),Z2232,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z799,Z4038,Z799,Z799⟩,Z1594,Z2385,Z3352⟩⟩,⟨⟨⟨Z290,Z3668,Z290,Z290⟩,⟨Z1010,Z4139,Z1010,Z1010⟩,Z1870,Z2650⟩,⟨⟨(R Z487 u90 90),Z3880,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1220,(R u57 Z2076 57),(R Z2829 u56 56)⟩,⟨⟨Z682,Z3965,Z682,Z682⟩,(R Z1495 u94 94),(R u124 Z2266 124),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z849 65),Z4056,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1654 u94 94) u128 128),Z2434,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4080,Z903,Z903⟩,Z1732,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,(R u37 Z1908 37),(R u120 Z2692 120)⟩,⟨⟨Z526,Z3913,Z526,Z526⟩,(R u121 Z1276 121),Z2158,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z736 71),Z3988,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1524 30),Z2342,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3578,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z4103,Z940,Z940⟩,Z1763,Z2553⟩,⟨⟨(R u1 Z389 1),Z3787,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),Z1958,Z2753⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,Z1369,Z2205,(R u121 Z2941 121)⟩,⟨⟨Z778,Z4007,Z778,Z778⟩,Z1580,Z2370,Z3322⟩⟩,⟨⟨⟨Z164,Z3645,Z164,Z164⟩,⟨Z976,Z4121,Z976,Z976⟩,Z1840,Z2619⟩,⟨⟨(R u26 Z454 26),Z3835,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1193,(R u120 Z2051 120),(R u120 Z2794 120)⟩,⟨⟨(R Z620 u5 5),Z3950,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 Z1438 124),Z2241,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z803,Z4042,Z803,Z803⟩,Z1600,Z2394,Z3382⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3692,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1021,Z4145,Z1021,Z1021⟩,(R u37 Z1876 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R Z492 u90 90),Z3884,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u120 Z2836 120)⟩,⟨⟨Z693,Z3969,Z693,Z693⟩,Z1499,Z2276,(R u121 Z3149 121)⟩,⟨⟨Z864,Z4060,Z864,Z864⟩,(R (R Z1658 u94 94) u128 128),Z2444,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
