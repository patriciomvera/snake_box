import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (lf 155653) (lf 2751782947) (lf 1679437) (lf 8389607516)) (node (lf 2214731785) (lf 3288719403) (lf 52232641470487) (lf 3211559)) (node (lf 144128933447761928) (lf 103915996881045) (lf 8523604059) (lf 13422878792)) (node (lf 18144022470681) (lf 532528) (lf 68727060930637) (lf 105565196386356))) (node (node (lf 1368199) (lf 26940786663433) (lf 15906480269) (lf 17114734785)) (node (lf 3422724115) (lf 35737416622121) (lf 119311374647496) (lf 3293509)) (node (lf 32437539397651) (lf 106115288604825) (lf 6308986912) (lf 10201194520)) (node (lf 87045020344130017658339344) (lf 5704851525) (lf 1135037413930401964) (lf 126456320278586))) (node (node (lf 110512261243017) (lf 32438613270563) (lf 5436416017) (lf 3350935)) (node (lf 46730922074117) (lf 97318524526761) (lf 122060556427418) (lf 3227987)) (node (lf 3394345040695296950284) (lf 103366643761306) (lf 7382818854) (lf 116558702215196)) (node (lf 225203073663139875) (lf 127008023060679) (lf 9372026984762365821102) (lf 126457259802696))) (node (node (lf 647199) (lf 26941055131685) (lf 51132995624981) (lf 3227925)) (node (lf 1677910035) (lf 3557187619) (lf 68725718491165) (lf 3260783)) (node (lf 1302559) (lf 139101174472861) (lf 549499634927362090) (lf 131952670539816)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 679987) (lf 117661971955796)))) (node (node (node (lf 1335431) (lf 6912548903) (lf 5436448781) (lf 16980484285)) (node (lf 5436088337) (lf 7449468971) (lf 51682885550102) (lf 3195179)) (node (lf 17593863929864) (lf 101167217803412) (lf 8523603999) (lf 14362402902)) (node (lf 2214846489) (lf 4362469408) (lf 8389500973) (lf 116560312827956))) (node (node (lf 40133852209157) (lf 26391030841352) (lf 647239) (lf 17047617728)) (node (lf 3025491222364862709779) (lf 26941055115281) (lf 1794139) (lf 3342663)) (node (lf 10404369013426501148690) (lf 1531963) (lf 1892515) (lf 126454038577176)) (node (lf 88521223381137) (lf 5167947781) (lf 62129856929839) (lf 109964048269376))) (node (node (lf 42334217805837) (lf 10994736874783114616866) (lf 132505178579089) (lf 3326217)) (node (lf 46732801187861) (lf 132503030849705) (lf 6241869853) (lf 3195229)) (node (lf 88521223397525) (lf 139101174472891) (lf 132506789404873) (lf 138548935098396)) (node (lf 11476983971) (lf 1646665) (lf 62129856716849) (lf 14227767375))) (node (node (lf 1433745) (lf 59926672416805) (lf 50583239802900) (lf 3277079)) (node (lf 2080563219) (lf 417811) (lf 139103053766813) (lf 3252619)) (node (lf 2080595991) (lf 139100905906333) (lf 16040943787) (lf 102266124582956)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 8389615707) (lf 139652204838996)))) (node (node (node (lf 2483101701) (lf 10847144907794660253730) (lf 3984911095072614285324) (lf 69827243663455)) (node (lf 14026940557) (lf 12819226795) (lf 122060287959190) (lf 3211569)) (node (lf 6789122479188201341064) (lf 3355754518) (lf 1004422578034032798) (lf 17046757502)) (node (lf 2214830105) (lf 12953559217) (lf 139104396091627) (lf 138550545711156))) (node (node (lf 40134926016521) (lf 8560118009301034123428) (lf 1695943) (lf 3195139)) (node (lf 46730922074131) (lf 62125695672337) (lf 6241869851) (lf 3260747)) (node (lf 119857371906203) (lf 67074169061402) (lf 884804) (lf 92369446043676)) (node (lf 864779649745649808) (lf 13691846853) (lf 69826438324327) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 129204227498147) (lf 1080978823360118928) (lf 3162383)) (node (lf 83418980840616371454885892) (lf 106114751766673) (lf 6241820749) (lf 3211615)) (node (lf 121506572230805) (lf 103916399599773) (lf 131957033582792) (lf 102265856147496)) (node (lf 24741763391523) (lf 44535120437257) (lf 62129789599792) (lf 15435874383))) (node (node (lf 1433759) (lf 97318390292621) (lf 121510330671253) (lf 3277083)) (node (lf 118208171548823) (lf 29140480991253) (lf 139103053652125) (lf 3309947)) (node (lf 10805829787) (lf 140200686117039) (lf 68727060930667) (lf 13892943916)) (node (lf 88253503491431971867082756) (lf 1486246157188972620) (lf 8523833403) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 1035923583015338118) (lf 15906480325) (lf 8523726942)) (node (lf 14027202705) (lf 1450033) (lf 119311441764553) (lf 3350935)) (node (lf 7969822190145161576584) (lf 311318) (lf 6376103969) (lf 98966247473176)) (node (lf 35736342700049) (lf 7121298999747529801888) (lf 139104396091565) (lf 12482895930))) (node (node (lf 9740205152083120300036) (lf 8560118009301034107016) (lf 5436448841) (lf 3260675)) (node (lf 15944596496389) (lf 62126769446929) (lf 4501428942933745877018) (lf 3211601)) (node (lf 51129505521691) (lf 855787295844155546) (lf 7248314404) (lf 105563585773596)) (node (lf 2885984291) (lf 56630687899719) (lf 110621361578709332567638062) (lf 139650862661696))) (node (node (lf 112161729937549) (lf 129205167022243) (lf 6107619411) (lf 3293455)) (node (lf 117110136348821) (lf 132504104607913) (lf 6241755165) (lf 3342687)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 7449976939) (lf 13892911144)) (node (lf 3020202019) (lf 43985364615176) (lf 16175177937) (lf 16912449615))) (node (node (lf 1187857) (lf 8707709976289488486540) (lf 118761551593620) (lf 3178789)) (node (lf 18143619768341) (lf 29140413874196) (lf 1135028616763637916) (lf 11543830572)) (node (lf 12819095707) (lf 864796144299262110) (lf 68726792478765) (lf 131952938975276)) (node (lf 99517413531813) (lf 1794255) (lf 2072701) (lf 138554572243056))))) (node (node (node (node (lf 286725) (lf 56627600613411) (lf 5436448837) (lf 68727664902236)) (node (lf 3288473609) (lf 3288719399) (lf 51682885648454) (lf 3227943)) (node (lf 17593863946260) (lf 846777897163456660) (lf 6376087583) (lf 1105999)) (node (lf 35736342749213) (lf 532512) (lf 68727060930605) (lf 109963242962996))) (node (node (lf 1630343) (lf 26940786647049) (lf 8707854109071898083468) (lf 16980517057)) (node (lf 5570207763) (lf 62125695688745) (lf 119311374647448) (lf 3211591)) (node (lf 50031738724379) (lf 105565532881064) (lf 6308888608) (lf 13892780056)) (node (lf 88521357631641) (lf 46734143692805) (lf 1957999) (lf 131953878499386))) (node (node (lf 900803498022609030) (lf 58827831877675) (lf 7583965201) (lf 3178761)) (node (lf 46732801155093) (lf 106114751783085) (lf 1810525) (lf 3277139)) (node (lf 414348759850500116) (lf 106115557187765) (lf 6912786470) (lf 117658213859356)) (node (lf 11208532131) (lf 963883583378350214) (lf 1974385) (lf 131954818023496))) (node (node (lf 1216014783430770704) (lf 59926672416811) (lf 46734814781461) (lf 3277077)) (node (lf 47830433718291) (lf 3557187603) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 2214846491) (lf 103915996946589) (lf 16040960235) (lf 138549740404776)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 8187953202) (lf 126458065109076)))) (node (node (node (lf 1327238) (lf 3154436131) (lf 6241755205) (lf 16980353213)) (node (lf 5436219409) (lf 7449468967) (lf 122610110881991) (lf 3244331)) (node (lf 119309428007063) (lf 103366241058964) (lf 105785658223678075989245982) (lf 15436144742)) (node (lf 4362346527) (lf 12953575609) (lf 7315497005) (lf 117659824472116))) (node (node (lf 40134925950981) (lf 26391030824968) (lf 778319) (lf 16913400000)) (node (lf 1220629) (lf 62125695672361) (lf 6376104027) (lf 3162443)) (node (lf 102815008792731) (lf 32438948806682) (lf 1925283) (lf 131951596797976)) (node (lf 106113677893785) (lf 5704818693) (lf 69826572574823) (lf 12885549120))) (node (node (lf 9887797112474236461060) (lf 10994736881380318601250) (lf 132505178546321) (lf 3178765)) (node (lf 46732801122309) (lf 106114751766697) (lf 68725718605909) (lf 3244381)) (node (lf 88521223397517) (lf 103916399665325) (lf 132506789404841) (lf 139648446742556)) (node (lf 1368227) (lf 44535120453701) (lf 62129722499121) (lf 14228774996))) (node (node (lf 1695889) (lf 486415151055323172) (lf 46734747664404) (lf 3326231)) (node (lf 5838659603) (lf 3959840803) (lf 139103053717709) (lf 3187075)) (node (lf 6375596059) (lf 106115691405487) (lf 1925291) (lf 105564659515436)) (node (lf 3557138469) (lf 745549) (lf 8389615675) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 127004935774371) (lf 14832771277) (lf 69827176546398)) (node (lf 14026940553) (lf 16040452267) (lf 118761685827734) (lf 3244337)) (node (lf 7969714099905612644488) (lf 409638) (lf 1144036915530023070) (lf 85772107743256)) (node (lf 35736342732817) (lf 12953526449) (lf 132507057873069) (lf 139650057355316))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 1827023) (lf 3219847)) (node (lf 29139004465171) (lf 35737416572945) (lf 6376087635) (lf 3293515)) (node (lf 119859250970779) (lf 549471593488007194) (lf 884772) (lf 94568469331996)) (node (lf 864779649745617040) (lf 14228717765) (lf 61030076833839) (lf 126456722931776))) (node (node (lf 112711552868493) (lf 129205167038635) (lf 5839167571) (lf 3211535)) (node (lf 99516339658901) (lf 132504104607917) (lf 8389369941) (lf 3244383)) (node (lf 121508719763613) (lf 139100906021037) (lf 131957033582760) (lf 105564391079976)) (node (lf 29139809902627) (lf 43985364631620) (lf 62129655382064) (lf 15436734566))) (node (node (lf 1695903) (lf 130303739076749) (lf 120960776315076) (lf 3326235)) (node (lf 86871620378758) (lf 3557179428) (lf 1135028616763703500) (lf 10201653272)) (node (lf 10805829783) (lf 140200686117023) (lf 62129722712109) (lf 116559775957036)) (node (lf 95119098552483) (lf 1695949) (lf 8255266875) (lf 131956831289446)))) (node (node (node (lf 2508919334607006007301) (lf 1384489) (lf 13758931085) (lf 140203706269886)) (node (lf 7674638256168252833928) (lf 26941189365801) (lf 119311441764505) (lf 3178821)) (node (lf 7969822190145161560200) (lf 106115288703145) (lf 6376005665) (lf 102264782405656)) (node (lf 2214797329) (lf 1613893) (lf 132507057627309) (lf 13893058618))) (node (node (lf 92919001391241) (lf 1400875) (lf 7583965261) (lf 3285391)) (node (lf 29139004497941) (lf 91880723694654925561987088) (lf 14967087323) (lf 3244369)) (node (lf 18143888187405) (lf 104466222637226) (lf 1892455) (lf 109961632350236)) (node (lf 3422855203) (lf 1468220762757857351) (lf 110621361574202983892762670) (lf 13422420040))) (node (node (lf 253969) (lf 1053937981860438178) (lf 5839151123) (lf 3326223)) (node (lf 116560313385109) (lf 132503030800529) (lf 8389369885) (lf 3309933)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 7315742763) (lf 116559507521576)) (node (lf 3557072931) (lf 128107668906183) (lf 8892402629997261095088) (lf 16913129596))) (node (node (lf 1140957193) (lf 8707709974640019669132) (lf 120960574849172) (lf 3227941)) (node (lf 13745439023113) (lf 3557064724) (lf 1135028616360984732) (lf 12080701492)) (node (lf 14966579355) (lf 1144019871287591070) (lf 8389533805) (lf 138550008840236)) (node (lf 94569275629730) (lf 1925327) (lf 68727732019293) (lf 139654083887216))))) (node (node (node (node (lf 286739) (lf 3154452519) (lf 6241787981) (lf 8389492828)) (node (lf 5435957257) (lf 7449485359) (lf 51682885648406) (lf 3309863)) (node (lf 13745371906056) (lf 103366442524836) (lf 8523604055) (lf 1695879)) (node (lf 2214846493) (lf 4362469408) (lf 62129722466349) (lf 12080242740))) (node (node (lf 1122313) (lf 26391030841380) (lf 1695823) (lf 17047716080)) (node (lf 1812127763) (lf 62126769446959) (lf 119311374549144) (lf 3227975)) (node (lf 10404368998033204142098) (lf 101716906541208) (lf 6174670880) (lf 116558433779736)) (node (lf 106113677910173) (lf 4899512325) (lf 62129856929895) (lf 138550948364346))) (node (node (lf 1155085) (lf 32438747488291) (lf 101553901283135817486237712) (lf 3211529)) (node (lf 29139004465157) (lf 132503030849709) (lf 6241869909) (lf 3342675)) (node (lf 414348759850500108) (lf 106115557187757) (lf 15503777959) (lf 126454307012636)) (node (lf 11476967587) (lf 1035941177416278150) (lf 62129856946257) (lf 138551887888456))) (node (node (lf 1187975) (lf 59926403964965) (lf 51132995510293) (lf 3211543)) (node (lf 2080579607) (lf 483379) (lf 139103053766869) (lf 3309935)) (node (lf 2214846487) (lf 139100905971885) (lf 1941739) (lf 139649252048936)) (node (lf 3557105701) (lf 8560262138234951729288) (lf 8523849851) (lf 131955623329876)))) (node (node (node (lf 872488965) (lf 6912532515) (lf 7315497029) (lf 139104060407996)) (node (lf 2951695242168969035784) (lf 12819243183) (lf 122060287959238) (lf 3309867)) (node (lf 119309428007061) (lf 846777897163456660) (lf 140202699612375) (lf 16107233392)) (node (lf 18143888220177) (lf 12953575601) (lf 68726792233005) (lf 126455917625396))) (node (node (lf 22541666230281) (lf 101716168335497) (lf 909391) (lf 3162371)) (node (lf 15944596496403) (lf 35737416605713) (lf 6241869907) (lf 3195211)) (node (lf 120407194837147) (lf 67074169126954) (lf 15705358498) (lf 138548666662936)) (node (lf 106113677893777) (lf 11953868503918762827780) (lf 62129856897071) (lf 13893107776))) (node (node (lf 9887797121270329483268) (lf 102816082665643) (lf 1080978823360118984) (lf 3195149)) (node (lf 83417800140907063963435012) (lf 97318390276241) (lf 51133398294557) (lf 3277149)) (node (lf 121506840682651) (lf 103916399665309) (lf 128108608430249) (lf 94569274638376)) (node (lf 1400995) (lf 40136939708425) (lf 62129789829200) (lf 14362001487))) (node (node (lf 1302663) (lf 486415151055323148) (lf 50583239688212) (lf 3195163)) (node (lf 5838725143) (lf 3959840787) (lf 121510330736797) (lf 3219847)) (node (lf 6375596055) (lf 106115691405471) (lf 1941613) (lf 109962706092076)) (node (lf 3020201989) (lf 876621) (lf 8523833451) (lf 131955757547606)))) (node (node (node (lf 2483200005) (lf 127005338427555) (lf 14027432077) (lf 8523825262)) (node (lf 11879587985) (lf 16040583343) (lf 999917878962077846) (lf 3309873)) (node (lf 7969822190145161576596) (lf 409622) (lf 1144036915261587614) (lf 92369177608216)) (node (lf 2214830097) (lf 12953526433) (lf 139104127639725) (lf 105565599039546))) (node (node (lf 9740061028098951421956) (lf 8560118005452542083208) (lf 1958095) (lf 3227907)) (node (lf 46731190509587) (lf 62126769446953) (lf 8255168603) (lf 3342667)) (node (lf 1286173) (lf 549471593488007194) (lf 7248314404) (lf 98966515908636)) (node (lf 1335331) (lf 14228750533) (lf 69826438291503) (lf 131954281152576))) (node (node (lf 112711552966797) (lf 102816082649251) (lf 6107603027) (lf 3244303)) (node (lf 117108525703317) (lf 132503030833297) (lf 6241820701) (lf 3277151)) (node (lf 121506572181645) (lf 139100906021021) (lf 131957033337000) (lf 109962437656616)) (node (lf 2751766563) (lf 40136872591368) (lf 16175194349) (lf 16107044943))) (node (node (lf 1695919) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3178785)) (node (lf 117658348609670) (lf 3557179412) (lf 995415378645057692) (lf 10470088732)) (node (lf 12819112095) (lf 140200551866543) (lf 8389501035) (lf 117659287601196)) (node (lf 99517145063587) (lf 1794253) (lf 8255135803) (lf 138553901154406)))) (node (node (node (lf 1122439) (lf 26940786663461) (lf 15906611405) (lf 17114833137)) (node (lf 1543675923) (lf 35737416622125) (lf 119311441666201) (lf 3195205)) (node (lf 1269787) (lf 106115288703129) (lf 6241787937) (lf 105563317338136)) (node (lf 4362346521) (lf 46734412161093) (lf 139104127393965) (lf 116560715481146))) (node (node (lf 110511187435657) (lf 32438747504683) (lf 5436448785) (lf 3293443)) (node (lf 46731190542357) (lf 91882494582086001678942224) (lf 14832853147) (lf 3293521)) (node (lf 51129505521685) (lf 104466222637210) (lf 61029808136231) (lf 10469629980)) (node (lf 2886000675) (lf 1468229558850879559) (lf 140203907735783) (lf 13893173320))) (node (node (lf 385041) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 3178773)) (node (lf 1237015) (lf 434227) (lf 68725718556749) (lf 3211631)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 8255299691) (lf 117659019165736)) (node (lf 29140078370853) (lf 128107668906181) (lf 1007699) (lf 17046683727))) (node (node (lf 2214731789) (lf 8707709976289488437388) (lf 1761367) (lf 3309861)) (node (lf 18143619768329) (lf 103916265447573) (lf 1826911) (lf 12483354682)) (node (lf 14966579351) (lf 1581121) (lf 7584194637) (lf 139649520484396)) (node (lf 1368103) (lf 1925339) (lf 68727664902236) (lf 139654889193596))))) (node (node (node (node (lf 141839281831940) (lf 56628003282983) (lf 7315529805) (lf 16980484317)) (node (lf 3288604689) (lf 3154468903) (lf 47834259308566) (lf 3326247)) (node (lf 17593863946248) (lf 103366442524820) (lf 6376054815) (lf 14228185172)) (node (lf 35736342749209) (lf 4362469408) (lf 8389501005) (lf 13893009460))) (node (node (lf 22541666164741) (lf 22542538801160) (lf 663631) (lf 17047716032)) (node (lf 5570224147) (lf 35737416605737) (lf 119311240331416) (lf 3260743)) (node (lf 10404369013426501156891) (lf 105565532782744) (lf 1925351) (lf 117657945423896)) (node (lf 106113677910169) (lf 5704884293) (lf 69826572574827) (lf 139650460008506))) (node (node (lf 24740957888517) (lf 58827831861283) (lf 114912724066449) (lf 3227913)) (node (lf 46731190509573) (lf 106114751783081) (lf 8389369947) (lf 3178845)) (node (lf 414348759850450956) (lf 106115557187741) (lf 1071984270166769830) (lf 131951865233436)) (node (lf 1351843) (lf 1035945575865442438) (lf 62129856946225) (lf 139651399532616))) (node (node (lf 1302673) (lf 26941055082509) (lf 50583239802948) (lf 3227927)) (node (lf 5838675991) (lf 417827) (lf 121510733455517) (lf 3342703)) (node (lf 6375612447) (lf 139100905971869) (lf 15906726059) (lf 98967589650476)) (node (lf 2751766533) (lf 8560262142083443769480) (lf 8389615723) (lf 138552693194836)))) (node (node (node (lf 1409359877) (lf 6912598055) (lf 7315628109) (lf 2089087)) (node (lf 10805715085) (lf 11745452199) (lf 999917878962077846) (lf 3178801)) (node (lf 119309428072601) (lf 3422871575) (lf 122610245099679) (lf 16912539772)) (node (lf 35736342732825) (lf 12953559225) (lf 110016824881924623630434348) (lf 131953475846196))) (node (node (lf 40133852274697) (lf 6789194545579406164104) (lf 1712335) (lf 3187075)) (node (lf 29138736029715) (lf 62126769446957) (lf 8255152219) (lf 3244363)) (node (lf 120409073885339) (lf 67074169126938) (lf 7315431461) (lf 139648178307096)) (node (lf 106113677861009) (lf 117111747322053) (lf 69826572574767) (lf 116561118134336))) (node (node (lf 95118293082253) (lf 102815948431523) (lf 941365585509941392) (lf 3244301)) (node (lf 83418980732527781374738436) (lf 132503030833321) (lf 68725718605853) (lf 3342685)) (node (lf 86322065875085) (lf 139100906021045) (lf 132506789159081) (lf 98967321215016)) (node (lf 1351717) (lf 44535120453641) (lf 62129789829168) (lf 14362992726))) (node (node (lf 1433735) (lf 486415151055273996) (lf 121510599237829) (lf 3244315)) (node (lf 10256777031044749778962) (lf 1482805) (lf 139103053717661) (lf 3277179)) (node (lf 423355959239458838) (lf 140200686117051) (lf 7584194667) (lf 11543371820)) (node (lf 3557072901) (lf 876635) (lf 8523833435) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 783718705347707014) (lf 14832738501) (lf 8523825246)) (node (lf 14027071633) (lf 8781505959783715651750) (lf 122060220711062) (lf 3326257)) (node (lf 7969822186296669536392) (lf 3355754518) (lf 6376104017) (lf 94568200896536)) (node (lf 4362346525) (lf 12953460897) (lf 139104396091597) (lf 109963645616186))) (node (node (lf 9740205143287027277828) (lf 8560118009301034123400) (lf 1712209) (lf 3252619)) (node (lf 46732801122323) (lf 62125695639569) (lf 6376087579) (lf 3178833)) (node (lf 18143888236565) (lf 105016045559963) (lf 557092) (lf 102265050841116)) (node (lf 2617548835) (lf 1630279) (lf 110620845065368920025317422) (lf 138551351017536))) (node (node (lf 112160656195725) (lf 129205167055019) (lf 5704933395) (lf 3260687)) (node (lf 117110136316053) (lf 106114751733905) (lf 8389369933) (lf 3318163)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 1925227) (lf 11274936360)) (node (lf 29140078338083) (lf 43985364631560) (lf 16175177961) (lf 16107823216))) (node (node (lf 927837191354318982) (lf 8707709976289488486564) (lf 120960776315028) (lf 3277089)) (node (lf 1253401) (lf 29140413874196) (lf 1135028616763703452) (lf 11275395112)) (node (lf 10671579287) (lf 140200551866527) (lf 7315742765) (lf 126455380754476)) (node (lf 99517413499043) (lf 1925325) (lf 114248139091603012690067514) (lf 139653412798566)))) (node (node (node (lf 1237127) (lf 22542605918217) (lf 14832738445) (lf 17114833089)) (node (lf 1812111379) (lf 62125695688749) (lf 119311307448473) (lf 3227973)) (node (lf 17044376608787) (lf 101716973658265) (lf 6308986960) (lf 109961363914776)) (node (lf 4362346513) (lf 5167980613) (lf 1080994218401956012) (lf 117660227125306))) (node (node (lf 110512261177481) (lf 58827026571307) (lf 7583965257) (lf 3326211)) (node (lf 29138736029701) (lf 91882494649641645491191824) (lf 14967070875) (lf 3342673)) (node (lf 144131132739452940) (lf 855787295844155546) (lf 7382818886) (lf 13892812828)) (node (lf 3422904355) (lf 1468229559387799623) (lf 132507192058031) (lf 116561655005256))) (node (node (lf 385055) (lf 1417261) (lf 1744981) (lf 3195157)) (node (lf 17044108140563) (lf 3959857203) (lf 68725718556701) (lf 3244399)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 7449960491) (lf 126455112319016)) (node (lf 24741763391493) (lf 8560262142083443769540) (lf 1007667) (lf 17047347326))) (node (node (lf 5435957261) (lf 1433647) (lf 52232641470535) (lf 3326245)) (node (lf 18143619751945) (lf 101716973625493) (lf 6376087639) (lf 12886007872)) (node (lf 1318945) (lf 4362469408) (lf 7584194605) (lf 102266661453876)) (node (lf 25841275035683) (lf 128657491869900) (lf 8389607532) (lf 25841275035683))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb436e4a0389fa123220fc41d083e09e237ec79b0df928062f5865c93ff179430149fd83ca1c524fdc0c305e927e6061896693ef037424b49f584ea15b44f9c1cf0a6527c61b7833a93df270423349ed876e124a4f5c5a30b9927a628f83cb0905279e38484fd091d279603181a10ca21bac33a49e388d217744ed49e18b5615024efc1fd062512561e0849493bb0374012811293b715ec2fe46578dc6195a4ecc0c312d9275e2d1854693ab055c20f805893a702ac4b649d185ba245a4e7c4bd06792736064882293970b7441d43e7804a0f9a4e4c2530675271e2bd860493870b744e149c58bba17f24e1c605136614bc17949c188c614da4dfc4350862151a4dec70b001526ee1d089b2937312ec24649b7882e104c1ef42c785ae0b1a04dc03b013526d616e883e936718044d8c5dd08cd26be2298486935b10fc2e944fb91ca210227bc4fb07ea13da4d5c5e50c0126a606e8490934f007c01184968dfb1bf403b49a591ca0bd24d1c0dd134313f4248499f83e6093c13a499d88b213fc241499b8bca185a316c6eb0c5a001a34fc6e90d3d266614185ce932f039c0824995808208da4c9c0e10209191e37486469323107c02b498f819225964b282f4931b17ac4c5c4db0c01262618d83028d6b1ad41f8498786960c2a4c2c1e50455260e16e8316915f12644574981893211da4bfc4e5098125f622083d68ad315a42ed497b815604224bcc359060525de061810892eb01041f2497389a611a24b8c5dd08d125be07280e1105525b60f282f892d70e842984969887e0f624b3c2f712cb1784234496389fa125a4b0c0e706290ce6095833892bf0ee42a1495d85a20b0c03b481585762054031495b832214924acc0d90e95194e329806292af0ee429f4955854e0e1a4a9c0d7060d254606c8306929f11ec1cd83d4924b1674492494d832e0e1a4a5c109020600b4319494988a611a24a3c0ab08d1251618d8304928702f44964941887e1492357c6af07e1063e0c78382927f114c233493d874214e249dc19d020524e6064893789aa24c249ac57f0a6524ce15a838892630e84236492f855e0e22496c191125700cc084492980aa057a358c1df045518ee1f8863b0d61249e06e889e924b015413e463385ca038407280070c6218cc32980631247081418949218412150a48fc033020924761a9825304f5246e16f8840923310fc1eb491784120c4a48ac5831031244e104822492230824113490f89ca11ea486c0c305f5242e25e813092130d0c182465d8af617fa067c007019e18b4375865c920f05fc1c14905839e0bca164c2c900ed240e294800a8d57165c1ff462f8c5e1aac1f849018b56141430c48ff862a0c4c075820f041a20aa47ec6ed0c6123ee15c85638886174a14ac5e50bfd0a4e2b185c1052a0a4c19d48f98b56204247bc08301020e1a47ac5590a6123ce0bd84bf0a2523c6229848491df0f5404283d291db178423548eb8be20cb2474c5df0c2d232616588c891cf093c19d48e58bbe1802471c4c308f523862d585cc91bf004c008853691bb15b430648db8782125a46cc6ad07e1235e172832e91ab0d2c19e48d38a9a1eca468c3671199233e1b38306919b0c7c18348cb86ea0ddc03b48c983e608ba463c24f0681231606a88ae91870dec19e436d86d60db2460c5050c2d211e423833a915705c40bac33d068205d445548bf858201da45ec31f1177034c18348b986ea0cea45bc5890c0922d61b8837300ed070e11b81c3047122ce127827691630d5419e48af89de11da456c52b07fd22ae14880769153105c1da48a786ca22960fb830a90e707dc43948a383f20b3c11c48a183f221ca353c6e30d4d227e1e08492913b179444dc5890bfd226626f88978bd6180243ac1f910e9225613a82770842015a1b6c36d00ed224e146817500ed0b1e1638076912307d4182488f85ca0c4a446c35b0609222e332866d8dda19b2444c70d0015221e37f8812910b130c23b4883859607e418d822e9103220416582cf0f6922063b582d90ef121fe37d800a90fb0924344868090f71be4005487989aa11b2344c6ed0d1121de19082cb045d21d61ab830490e70d941824871863e0c843c0486f8e0e1f2c03b486d8dfe002a435c6fd001521a618e831f0ea5219e0bd813090cb105c1d848638b5a1694430c06307e2194c37686ac89f30ff427c485f873611e242ec0d706b60c1a42dc4d5032e148242cc17701e5215e09784c090ab0a9c429c18f07112146277860c909f018c01c86510dd6190a426c0d90615212e1a6830a90930b9418b4847849e002a422c4c30c090c3606b831f0619196e354864180c6190432d484389b61482420c1dd05e520fe0f582f28433072410c483d85be20ee0f282f290731624299483785be0bd241ac27d04f2071412e4833833a0e0a418c197070520be0f08532905b1784196482b800e018c31886ed0ca50be616e82f88c6f001c31ac6370c6920a60f58532904f0b7c179482585ba0bca411c2dd05e9208624b881f81ba0c5240ec0ab0615206e00383f10c6a1ba435748198bd617fa31fc0070c8218fa40bc063057a205632886eb0d1d204e0fa800a902308242a0480f81ce121a406c4e909e20ffa405c20f0b5a1502404c0ed0a0e201e24285e10629201621d880389b21492400c4c909fe14823ffc2af0701) (ReplayFast.packedGroup 6 0x2c9c2f88b0b099a20b6084802714d113362f884cd0c2e185428c8289105a11a2266caff0be22c2c3298af915fe17c458586530cda064456e85e308ae04942f88b0b122e2a3225cc4550246133458d84b8964f2bf457f85f11616194c2f88af694cf299c59380c30f262cb45844b27964e20dc3c98b2d8c3a29bc3c74b2b830e0e0a594c2a107012c9e41b8b08964b2c84591c7b90c3a1ed2590c61f0c461fea584c7930c3e1e02533c5f11616299c05580c3017a030439a85bb14d22c7c07c87810c460d843c7815f008a2c22533ca9f15fe17c45858a67031e29ac30b861505ca16ec48b83131636038410282011546194c2d3866d024a2a3257fc5f102ce2c3c0814a678be22c2c41b878105ca16ec53486230c2e185418980e100061e3c58d85a7040a299c5518aff0ca52c7e1598199070d2c760c3816d02052c6e22a84ab08d12c661768af2962b2bdc05880c116292bde56e8af6962f066c5844b15960618c2589c455098a140425c4b1186c21832586c4b716192c3e2f8816d0c2d059e0b38616961b02945024b0b885a10ac3094b09805a0adc221808c96070bac5814b078be22c16284861696070754580c9c10bc52bfe1558aaf0ae616143614aaf8ba6173c21d8aae95fb17c457dc5af0c292bde57b8af98bc20bac176846b075618c257bcaf515df2b7c577853695eb07540f3863115e7115c2f14af195be14e4577c3a70d852bb63ac83fe95d7229c3744ae98afa1aba573c1ef0a6d2b961d0846a95c71dec0fb86f495c3148c2e4861895bf15bc2994add88aa13142344adb8ade173a56cc39b08452b5e0ce838495ab00940844ad38f5a0ffa568c56d159f07942994acd86d21832531ca6302052b2e222862f0d6d2b2631f86be958f1d9c2b6882e958b1e1c1ff4ac391ba14ca560c0bd09aa11a255fc5f111812af62f88aac95770e6c29b4ab986c2057a55bc57f0a712ad626284d10d692ace0cf81d303c62822558c44108722a82557c5a70d852ab62d58614955718f435283bc95530794553c3a10a6d2a9605e87489547018c32b868d0ce209240928334954314042848860953f00b40cd8108953b00cc1154a9b89fa236a54cc109020600b44b74a97804e089a54ac45701c202a2355c7710d561de2533c19114cd2a4e22b846895230aac2e74a8f81760bd2546c5f10c2a0cd4144855f1517018c37285b6950b2a1431b4a8983ee0c12543c39d07b12a160da86f495071ca429486f2950321cc4444a7f90e61bc253ec0dd0b7529ee04f80e1020529e621d886094ef13f41db848e94eb157c539c0070d1a0922538c1cf0609222e0528125111603ba537c19d126529b60e7881c94d70a9c1c04a6985ca29942dd4a67817a04240818027005a1354292842714cb29741894a639346148248cc033123129860f0826e94bb081452e4a5f85ca17c4475832f0c2e090425b8a0494bb08044b74a5b8afe20ba52cc2ab0ba5295e10081d1044d2956214865b077d294e15785d294a317c430b4a4f8ada14ca526c2e7149708041894a498afe174a0bbc2e5124503d60bb80f4948f0a942b888608daf1b5c4154a4585960c841cc4a4385c20b8c31b4a41883611ea19cc41d083211ea161c34505860b4419c4a3f8a02141431d86550bc528f62bd876086730db419c8076947718142ff84cf09c2179c3574a39897a0d0251bc11b0222126c07a4a3585ba0c52519c24d049e1a6403b4a318c6e161c35748d984f2164c1ff48ab849e21b2383c06d11551bd6387800a8de71bcc00546f18e0e002a377c70900151bb637a800a8dd71c4400546e98dee002a371c70100151b8638283fe8daf1c0c00546c98046002a10cc02104310f1e21883c6878710c41e143c588620f1234cc70500150efe21483be877b10a41de43bb88520eea34bc6990d2d1a1e34c86868cff1a6433f46738d3219ca335c6990cd5192634c864887e31b5c1f840638dae018a003c6d7000d1a8636b86a08d7b1b5c35e46398dc618e2362c6e30dc11176374845c8d071ba4341467b8dd219ea333c6e90ccd198637486608d4b1ba435246c38dda2362318c6ed0c611b0637686c88d3b1bb434e465f8dda197a326c6ed0c99194637586508bef1bc42fb46b38dde17da22ec6c108b91966362845c8cab1b0c22e43f18d660fc2031c65900c5194632880628c7b195403140078c7a001a31cc639000d1ab621686ac852710d414948ab80e622aa50fc321143d24762ca891c8b770b9418a45b9885a16e2222c427088916de21685b68a1710b42dd44518856142a021c01d0085113e217844e889b10bc228428f885e113207ac01f01e903ce00f80f284330a3c10c42178042085a289c4330a25170621a85c08a2310cc2884515886614520a8c151121523ce21988f290b3007c42c4a2f886610c4516c4970f9d28ae4b8860094530b744fd4a2788a6039c2424975878225d2512c6690caf195c03148fd81de001c47e86649447134c3004a21818620da318c631000d287e01d88c8943b17342e985a7056e218250dc0ab05f1180e269860294330e841e94a17845e07f450ac2dd0625224e26989c2812b02544494a1389a6278a508c21f0625283e26989c5938a25ca162c2d5058a01da506c2dd05ea282e23085e2941302dc4154a078dfe071c0054a05824a18d600386350cdd1ab61f885b70d5a)) (q (ReplayFast.packedGroup 6 0x1e9457882b705461f645b786410ca62cc420089290d6a17cc58a4b318fb22bdc2548b3096df03942dd4b31856e0a8c3298aef05460adc31e81e703aa18dc0588b3095e31e945b787a515e224a622a8add158202ac494874896df2bdc2548af1929606245b68af10fb22b7c112822b004e14cc2be86b5040218fa5b6c0b101be040a5b5c6dd0a152bc602d805f0fb2079c0ea82e512de0c524a5c7d912962b7c112822b005a2bc42be86c3040a194a4a5c7d903ce07545b385d308861f642e785d308762d3422b80b108d214744a54b678afa15bc29786b50c7e115c058846a96cb0bb431b4af18b9e2bc4145865295ef1f6c1ff406180c21c943ce8af716ca1f9431188330f5d2d965b28789167a246c3d7835f0ee52d961ad83650f5e29ac3b94af78f3a2bdc3064b3781562a7a57bc56d16ca1fa43e48b670ee629ac0f087af15ee14e431187e5160e0aac2e98a9d166e10ec22183ad0d3e18f25b3cb650fd215b43e485990b3a16543f28afd160e2dac2548aaf056e14cc3e48b6696d71f2c1ff4b6986fa18a25b3c1e714d12d9630f861d0f5e29bc3f24b63855208aa5b0cad30b2e1ed25a0c02d031a042257bc5f105361854145822495a316642ce86758fae0ffa137ca6b0ecd018603087990e3609bc3ca861f0c461e9c3d186750156030c05e80b101821dfc39b8b4702be0564022811d162e2d043188ad10b5e0a8c57b4ad192de194c284818902dd243610082e7062e03ec11446758e3609bc3ca86750efe2434568860c921b0d7c48681dd0ed1215652186ae8ceb1e5430f87a715ba2a7c31187a30f320d6c33a82a30c1a2154329850903122b8233acadd0f322bdc2d385af0cea14240c48523165e040c08485c50d6a037c013863f16bb07542994af791ba173a42ac2a30f3215b457881d503ce088c4b781048ceb1e645ae426f8e361e6413788550efe030c0ce8109004e19d41c382a104460bdc52188e9163a18f242ac71b15ee0d941b3876910aa1cda57bcaf704dd2d060da886a95ef2bdc3d1860d0ada1664417876895ef183c1be8af894cf17bc30b4675805a2d02137c71b0f4e187453787a280c30184533826f0e3a188c3958b0715fa17c457b80ab0cea1c6448d80c90e2e1c4c1af8159023a2c4c30687210ada2abc4fe82b715e2194a33acb070be20b942dd83130402185c55f809d0a0203bc33a8665018e18c257bc26f15ee20dc38c4b5f8886174257bc71d0c461cac56e8b0715fa17c43908b5f056e2bda5afc35b160e2bf43908b5d91ba2aba5adc1950a4919d638e86230e562c1c57e85f10e42185c30a85a716a22abc15b85c90ca22a8433a84d1034214925a8c35b11b92abe2e98aaf0886194a533cb3d0e5629ac38b859910622b34389446185be0cba137c7210e5e187c30e871d0e560ad4533894d0e261184055826f0e32209c05b80cb16520e1c0e98631033e194a137c3670c1a0c2c0af856d039e0114139826f0e2d118638e82b5129a1c4c5338721106e2b7438c846106ce18342b68b5111f6174c2e7843b169a2d5c14586530cda1b0c09285f30abe2d66172833496af0894008822896a306d43794b4d8c6218dc32985a90d5d118641b871908ae1184234856d09aa18341b3871294cf062c4994461856a174c22b84690a3a0e1a030ca6708c20182530c1b510d9118605e80ab14c220cc5a38b51005a066c5a685f10116149423082e50bc52d460608b5096ab0a1430a4b538066089a5a8c5f1161629a25a1c4c50a41298605e80ab16862c945a3860d16a20aac5304b51968e2d4430f8b4996921df25a8c73906161dac5a7c27302bd298605e8b43168e02ac5304b4d84562d2e0e7830a968f0d6c1b3873894c318342b68b470c3e1d2c0af8045169229843be4b49914e1baa5a3c56d0e720c2c0af81cf008a09cc137876a968b140c2904b43815602f40ce8387054e2b6c18581cf15851336222852480c3299c2668a9f00c12d060cc8108967f109c21685d0967b0ad41c04b33880a100c2364adb86ca0d9c399406195ba2b6c03081891256040c084816d01be05a401385230a4213445998387056a091e22286bb0d7218dc36182eb0be6091c19a4b33964a2ccc2ef85f30d6a18fc0ea85330b9608940de832a96672ccc2f0832e96672ccc56f856f0662088c2af85ce96671ad431f82eb0bc52b6e56d819d16662cee1508386966706745998109004e24ac49d8a6f14c92cce213842b0a4529960ce8add0ca2194c32b863d0d6e1b545328b2d166617cc3614a658bc22992599cadd165a111429184510bc6038c175863695b72b745998b2516620a8c59d8adb0d8610ec26885d3167310342364adb85462b7456d85df0bba11ac5968b370d6a2cd459c85cf0c7e14bc122c24503fe070259cc2a308d611a459a85d10b9e14742978103044a0294143832a966b0a2c1894adb8da20a8c56e8adb08a6115c2288b39165e009c59a4b3b8b52173c2b685730c1a0d6c1b2876a966b2b7459a86b4967308141144b358c7e07fc0ea822495b70a8c56e846b165a2cd459b85e305d618dc35785a915b52cde013801904552cd617685e296671f7430f87aa96632b743298af70bba17cc59686c295ef2bdc3294b2f8876134428f4b2d88d2102c2354b27963e17c4585819d10592c6e3078af98b8618a2266ca9f09992a363188680899b) (ReplayFast.packedGroup 6 0xe6c2984c1b887e148a60ac493182a123260cc59d0c19305e28d85d0982b05f40794c138b5614fa608c5c914f217b430a4c0f870e1864460818b033e16bc2d385ef10c22abc53c840f0a3d012e328864b009530062f68c00981b114c2414c0b91d20c4a604c2a5070d2ba62b78ae8980f0e945214c05833e0e22601c5ab155a18642f68aa0980317bc4304bff873e0f4a5feca4305ed299e533886097f726a418a4bf989ca11da5fbc5ef0c252fd61db853e94f3110c53c4bf381ce25842f08484927b07ac49e4bf1887e17425f7c57f0b9d2fb605e893697d7079429b4be983d60bea5f3c41907612f962ca83fe97c715942cf4be1901625ba5efc19102052f761dc892097b707d4435486590ca11da5ecc49f08f12f5e0c5838297ab114c22b854317a718c435183ba97a307bc17b42db91ce1bd2164c2db05912f3e2f887a4979b07e41a58304962b078c58a4bcb8776196e35286ae840f150429f82070cb52f262b7881a8cb7196c1dd4bc781aa11da5e2c027017204225e1c5df0c292f062bb882e977f116422d881a977b0784155891297770b9c174863097730eb434e8644976f035c4c34bb586b21cda5d9c1f70de10e762368add073a21825d8c589105d156e196832f0ab6049433986b4975f1cd41ae876690a70ad442948638ba6173c221843b10c52eb60fb886c9757173c10e8540975307dc4444ba78c26178c2828654974b048c5894ba38b121da25d0c45708d52e7e2f5889a973b05940b6852082c7058c1c14b9b895a178a5ccc017172f005429b4b9585160a14112416382c60cba5c9c50b0ba12e4614286ac92530a8c494424585d607541224b8f839e14da49dcb4b0a6d235e193830480c3235c3ce806112762dfc3d1862116621e9a5bfc57b17152bee57d886092772e3c46b87950e361e7449d8060963f0a9c56b493b963e1e642bd85750b0e2e444d58601136617a436186b9033a24ec5bf4b91963e1e642658b29165621825c7c8d70f3a01845c5c4d30c09235e03088d716fa1c925bdc3ab03ce14da598c4d31355235e03088d716fa1f243c48b3105be17ac41b82f3112e17fc05780bf03a6103c31b86af09620cba598c2df0bd60fbc59887af16f61f9431087e9052a20dc1798559015e02fc0e986130bc618fc282865896631f245984b7b8ae217fa598c2df033a0bd41c380af017e0acc1508b2b05e62c5632981d30c61235e03085eb16f62df43e487e5171618843f488190c02103c26d84c70e822c5435a8359166202ac0ac811d11ad2c562f58b14971b0b9448b4b31960e1f2454f86410c2a0a2c1428b3097171f242f587af16522cac58f85ff0c0219042078b8b098e1ad25c5c5eb171315d42ff4b8780c62e1634a82be97070fc436d4b8188aa119a5bfcadd12922a7c49886c30d721b4422285250a3e06242284b7d8bd6288a5bdca0100c12de60c480e5020d2dde1ac83570e652dce2c085fc96e3109c215851e96db0c5c5b2c0fb044d2c76213842d0b992bd6232853094bf27cc185406180c21d443ad87150ec6297c3118a9b90661d4a52fc7150ec61d8457a87530c3e1d945838a9b0156030c05e80b101821d3c5758a5f0e992a6e54d8b1d16ab066c0178108963b10fc5838afd163a16ec0738abd01fa2c9e52a83d6963b2bf43ab843f0be2250429184d115422bfe2d3861495371d542f885bb01ce2af430b80dd0eba2a6c3af4af590661c52578c60f0c512a962d2853e950b0ae41c346b1804e1ac2532c1d104020892510c31314ba0c524a5c1990c7920b635286338776150a231c02703ce08aa123c5dd0be617d459686b480c3018439687e70f4a091c231863316561eda319ca210f220d643a480bd03030604072810288c728843c887d908c61edc1ac8749032202f45a0882c88c7118c510879107020a9c3bd8363154a1f64532446394421e4423187b706ae252a231ca210f220ad4429874906c6252a123c0610fce1e9431987f915e2091c3db8621160e1ff2123c72d15e2091c05580bd0e92056402d805f030e29ac08e80c101621f6423185dd0be617d454286bb0d5e24ec268846688c703040588b030c6e1a2c172846292770e9c1d084650999118e19a82490ab6178c2318530848f016c3fc87d915fe1ff431087b703122b7449d8b1d16da24ac08481690a42148c0138405048d2bc63968af10e5a2d9457a80ab017a02c4060874902b204743fc87d9164e1edc31087fd0be22c0c30a8637050a1a2c31e82a90662157c1244b2785660a845b84af58ff21f6456e8a9f14ca1edc31087fd0be22d5457a4a65953e067449d82a1164e24ac532810896cb1cb45b2872d16e600b4536822a96eb0df41934b7381821f645344b718c8218f431b81d5160614dc2f985f5074e1ad25b2c7f90fb22b7454f8ad70f6e18843fe85f115ea18541458b3196ae29a257ac5f10fb2190431e86531662079c57a4b318be21f6429b83a70d6a14cc58ac5590c292bd60ea8b6515e929960138a6495e328843c8463380c218cc4a5ca5b0ef524a62d485ce84d709ac13681df009518ce030872d0c661f9a486c2070a8118ce3d28b6f0b861f6449485570c660a8c15b86570ca61b543128b6f0fb2183c48685f5162924363618b2f074e134449f84508c671f644a5845515ba2b0405580c10e92057c02282e5121a2c5c31983149253))) (q (q (ReplayFast.packedGroup 6 0x9d26b6c8c71ad935c60bc80769adf231c1a884ef0c1a2f962ce8be49adb015445648d984f2166c46c4d6b83ee32c26b4c35111cd359e2bd85389acb0ebc27684729ac710b432980630c621b945ab82b50b713586018897c89f30fdc27c4d5f818a290a463c351025e231a657c0c317a232bc17b4d5d81622a4a6adc2b705462a826acc5c50b5e149428f819b1541184e2f785010c26171428f4d57872a01826aac36b067d354e5e5853e9aa318dc6274d4f8b12180a6a6c12f02b5352e269846c9a930c741834d47805a041a6a2c0630dc9095e1b582569a870b7c41f425784ae0cea6a0c24d04e934fe097833c9a7b159c19d4d3b813a041a69cc0d908f534de2c384d70c0934d62f28b89052a18042c384c710c130f617d82f3187a33ea667c0d3199d34ce0f181d30c6d34c601b86490d5134be47489169a5b312429b4c1194da14da461c59b0b262bda287c12f0a1a143c4614c0f884e304259fc02d18f12ade0f08ab6952b02c454a4a3f885628fa58ec505181d291e15c8a4695f72c2c57d4a1d963a2872431cb3f10c52d362168b4c956310ac5584875863621d2616c42d185929e62138a78988710ac62144b98bea12e2550c42b15412f2e2158bca9a571f744304d298e7a2182547c2df151d2e962fa8ba4952b0ba454a4b138bde2c4a355cad10d551c1e0338706975f2ddc5d74d2781b21bc2692c0d30de52b462ca8ad09a471dc41ff4d218f360ffa1e3c023078d0f1601183c49a3f115422b863f0d521ad468ec3bb1549346e15a822498d300b40138c689a33094c1a04d1781ce2f7a68ac43f07a5344e0fb86ea95cf0e945734d118fbe0ffa687c8910dd534361b58341038a096a685c56d18390f6e24b83db09212f2e282850117950a7e2bf829f0b9d342626188dc9a0f15b42e64493803e008c2494caf83b632ba1e1c023078534161aa860c9a070ec423d4d0183ea26f267fc441033e149267ec4410a4533ee5c48c4e99f311041ec4cf7873e0e9440d4cf58a0a23042ee848299e722444de4cf183d60da43b54cef8762243a676c8910de933ae26d860490cb219423c4ce9839e0c22673c1d70c6d339601283e299c716d430a4ce1832e1c4a66fc5e515593376055830899b707d43794cd9910e0c1266bc30519ab07d43774cd3860a33460fa887a999f0d341834ccd83ea1baa665c1f511110ed620c83b4999307d437a4cc78af614ca582cb050ca533161b1830299870ed41ef4cc1808208e20dcc19f065a06e4140882a997f195c3388861024a17cc1974cbd81aa127c23a4cbb8bca262a65cc73f07fd32de2a683c10a8d32d62188433092d1b2600586ef0d92007c24b4cb386160c241ab832698e731cc18b4cb186c621325c4c5e7171132be2978b6708aa11aa64fc4c90a0214825d3c6af0caa285e2f685e28f3310fc28f4143986214da094ccaf0f4a04a426a84d9099220c43ca879905ba0bd417980b3018a076c31c86370d5e187c31187a70f46169c2f68ba68253285c38d80bb03222a3c17d81030286148417082e303de2e7425b8128942f327c4188795064232bc3d282dd05e60bd40e781eb03b607bc05987690c620b2c30f86230f4e1e8c50b853b0b5615040fe8231045e01042a84a178d46285c01280410f2e10fc28f83d70a0a0efa31ac57f105104a631a8128995f136c3cc86050c0223942f4857505e632b64d281db03de02cc5184c5389b602ec4d244cf899e314a61ac2fb05e602cc06285df05c2239431b85ff099e138461a4ca783d6162462ecc5d05e5327e653871b0176327a653c75103ca329c65087a4994f329c3cb81e510621e543cc861f0c461e9c3d1843f05e60bec2998adf018a15f452186af19571324280851e994f079465384c309aa1e7424f8abb08e5329e0f283c9194e0bec17985330a6e02cc06282e1195310346524ca78192259a42fc85f0a6d32963168ca38d360eb2650c4db11ca0bca64fc96d0ea1327605d8822993707f41194173823605cc08b4c99816618da64bc28505061502476c8ed05e932560ed81ef148618c4649c0b305e9323e0f28c8e9923076c31b4c8f83d60af2646c1e50a71322e27885970c19321e0d68c8699130b6418d8230990f069403b4c85893212324eac9d502b1050609481409907020c04285d2810302140408522990306dc1794c7f8bce15e42ff4c7d8c761b542284c7b83b60bca63cc19b020d31de1028201105531d62618c3098e7087c0824c4185ea310430049ed862e150c06e89ec98e3039c1dc84870bc20c5a637c453101d31b62bd853098d7134c2904c699776194a633c57503aa206a632c10518c702c4060863098c302c40824c5f815a18da62ec5df0bfd316e2018860989b0b74626838098b3131c30240f581ea056262bc1ab01aa045262ac4c718a717a43004c5189ae16043024c4f8c0217fc20784c70d5d3136189821d05e5312e28c899a9893082448883cd0a85311e06e8318980b0acc6024c4582fe0442621c50709fe2182620c0ab110930fe17d82f3187b02fc5214c3b8ca618f43188a43015e0bd261cc57b159d30de2c18604986b15d43574c3383ca0892618c39b08f530be2b88c2e948f0a945238861185f179c2ff4c2d8b5e169c4304c2b887e2382614c1911085309e0558a62984b0ee41eb4c238aba178a610c57b0529307e06b8308983b) (ReplayFast.packedGroup 6 0x36361f983f907f628b43eb83dd0fb6299c1be807500e618743ef837b1b1a364669088e70d31363e23285369b1b10946b4c2df160e209c41b85f1065e00541c08383013e06e2533c7711ad21d640f08a669ad328b41ee87db0ee226d43c38383033a1c8c1f983f907f6065c65c80d306ce0c7c18181cf14cf28b43eb83dd0fb61dc41c0829d055a18743ef85370a6610342bb8a6707052e1e1a7830694cf2a84212818b14cd0f761ee8787170e329c3b84b87945a0f743c38d69045a1c141fc807300d60fec1f984db19722e1c2ef85eb05e634840e7835107020a646c84b8787ba1e1c3eb8d691b1e1d642a787bd15ce2e1c6c64d8f87ba1e1c2128cfb03ca0bcc17d8537002e290a6b4c9a50c0a180447285e90bce0bcc00a8425142a28d40db809d14610f765168d691b1e1d641ee87cb09a6288c6c986049b2f03644254d95833e19021eeca2d07f20fec1f98275145a35a46c7875907ba130c30286011b2717a42f38bd7084a0e0c1c0819f0542161c43043dd81b20fcc23d847707ba0ec26c8ca3304ed363e3eb854b0a9e1f4c3de842517122f5c6c784c709ae0e0435a86c3192e1b4436e86410b72067c045853f0a460ee42284d8f97ae2e2421286050c0233fc2c385e910c2325c1c04d8789a626ea6b4ca2d0c4f17e41be860f0c4d311e1048318945b08b43eb87ad145a1d642a782d90f7a188431187df0fb61d643d683f907f60fcc6238d690f0e329c41b87711a420d146c34d8d884a33ec52182f49b0f1c14039806b0d3228cc0f982769ad335cc1ab889d0ee1311e2f287590f5a0fe41fd83f31356136c65c8b870f0e0d646b94b87898e10945738cfb171217fc52182f30bc6076c0518a30966f07e44c44a2d8f5a1f5c51686230fb528b66b48c470e460c6407387ad0fae0fec1fc83f3145a348431087df0bca311c39183190f9e18544108a150f0e0d0c59b85b5050a1f4c114854900661ef259bc0e5084a31a411381cf170e0c2c59b842503aa25ba5c3c425002a2d5c0ef8a9f170d311e3eb87ad0c421f7c2f28d870f9e311c2188433091e126c6c4ca230f95361e3d686211af21f7a6b4c2091b1132c657380ce81e710c4039843301e6125a64cc1e1044920862188433104128b644a86210fbd225621884330b762afc44a44fb83ba13ec461c0bf05f521560fb869889f7109427d884118fe131c26b8854845b1f5c2eb822c912b03745164217937e086c03a81cb042d08b6116821b0ada1f5c1fc807519322b444618cb1112a1f4a658c5ff0bbe245a64cc56d105e1dc244ac9bf0a52085a2d0c1e5044d09d64188cb8845b1f5c2d083f915a2230c1168274876b326435742758eb235a43e9825f0ada109429985ff0bbe17a42f385310c0a0064205862f0d5e19e413a81f1041a0c4a13ac01903b6208c31b825d813a28d2116c7590fae16841fc8ad1118609746c387870bae0b3c2b6822d10321e6a116c1f900d60d2c13a8895069607e42b68431085e32c43e583b51b16053c181822d07c625ac3de4d8b86960d026c3c1fd0fae16841fc8ad1118615b46c34d898fa614a434c4d87884a17fc3028b890bbe17a426b82f305ea1ad40ed81ef0c7e027418b45a18b421d626b6c2ad10c116863b88d6d07f60fcc2d04d838d860a7415686529aef0f7c3de4d6d8fae09746b68d770f5a1e6c172856d0c3a1f7c2f8832d1aff0e0413085329aef1e6c6bb835b1a861e1a6bbc79b1a861e1c6b9c8ad0d3135b66b986231ada0cea6b9c56d069e20a43c34d6d80ea01cc30e837a9ad3152c4df425d80ea0fec12e88d9839a096a12ec8d904b90c46174831091b3093c34c48bf87f20fec1f981ab09b632e212ec07507f6073412e48ad8636224220ec4e910ad036e294809586a200241278d6d012a0b0c4fa4095915a0d44004824f1ada35a420e809501b607cc45f827b025635da06dcd6d01b61d4c1a8841d118f0a641c0441d849e35ca06dc351083a036c473441d918e22b41a8824f1ada09e413a859b03ee272c3c740db918e086c45683510012093c6b68299012a036c46c827b083a166c0af87f301a6360448948d98532231c0e788d91b0d036e00480950532231c456828d06a2093c6b68d7f04f6073c0fb80db1b0e055c09582c49aff0a642cd87b50fe61cac1048d82918f086c1a888c703ee261c18280d3064d231e6b18b3d1afd22b646388ac9b0f244c3f94d8583ca1e326c1c387063203f4114431181c20c426bdc0dd146935de20e815a9ae328d44d1c9a30c2d35be05b86309ac7231c6b18d6f17ca230c3fc4d6f849e35b41a88d7a9ac7358c1278351067635b41bb88bf13e2231c6b78be51af535be3db8b3d0ec5358e1a8824f1ada27d414c81c706a2231c1278d6d04f615b45f287fd0b9e16ac29487f499bf027463b428d8a520d4414688e6917f00244cf82cd117d27d64fa8278851b35b41a8824f1ae6358c1a88009049e35b46b78d6b036a0a6414682c31aee05e446c807700f2071c13d856d19be14ca6b1cd6d06a200244cf82cd051a35c46bb4cdf9b02337c1c0875299bf07943c887810f1a337c1c389171022202c10482e90b4a0c640b28d629b031d840f2878e9aff30e43c04d7d8f1e0ad43a748d9849e0d4419d834102f235b400488c7058a23626bdc1c704f535e62f288c09aef093c1a883409aeb0b744b04d73838e)) (q (ReplayFast.packedGroup 6 0x1e6c3794ce98b3a13c43064a7781ba29da65cc4eb07fd32d62618940990f117c07a814e97cb0ebc1ff4b618b2a299e2988a3387fe0e6c4874a2f893235924dfc60d12bb13ac2728d109203073c11348cb888a147a45fc7b50b222d82202c4050ed522ee27483fe916b13ac569489581560bd241ac1eb03ca1d3236cc6d908a1203629284ab08a11f6e06d86e88f97036c375406b80d6203206dc06b01b502560358094858f01ac16347ad80d62f923cdc06b1ac50a36035828c8f0f01ac64342c980d60b223b8c06b12b90b0e03582c287ff01ac1ff473f80d6232a391c06b11690b1603582c482eb01ac0ba436d80d60db203bc06b00ed1a6603580db001512f62748777084b149c691440580d6036c43643fb854a0e021fcc06b01b61bd21f9c5951a2104ce0ab815f097a04ca1f2c5290de10ed60498099046d0e4e294888887230e6c1f24379876e0f520a8c521080a148a0a7c7e70e9213b42738af681eb13bc27284eb197103ce2a5862880eb0d4c306407383fa223a035c07500e610941da878700d603cc1bc879b112a0e42079c3930fb603cc1a7860d029e0c7c07a81f9130e02ac39187ad033a040c06e88ba81eb0fcc07a85c307f6167a0a7c0f50b8603cc1fd83f3179a167a035c0f5084a1eb403587ff0ee101ae1da878701e607e41c987db06ca10940a7879b00d61f2c261830b015625241728d92829f01ac1c987db0f5a05443b88607029d05463ff80f4829f0e4c3ed834f07e60fe40a784f480d70e4c3ed80f50f5a13bc39f81970d3205441c987db01ea01d403583fb07e60e1414c82af0ee20d9402b88348d330e4c30387da82a30544497877082a303cc03981f9130e1a640a8824f1b151f7e0ce892e8fa70ee468a47cf87360f8a1dac0f5084a1eb41c082a505720ed23dec19f15090e461c887de885f17c4197442587261f6c212842e8e0b110c5ad4425884a1f3c3828787117e28d2212c0f507261f6c0798abf11821414480879b0bba17b42f786190fa60d2424285af01da03ac53c851f09861c143c38a1503fa26fc2a687bd11ba1094299853103b633da516c63f0d511d660d58a448e0b03cc1c987db06b635ca1c9c0f514021d643ef870507261eb246cc0af017e18fa45fc0dd196921060208864904315ec3014759984203d233ec0070cfa07c2382c0f50af617fc2ef85e70bd220820a7c0f303f21c14039806b061628cc6c5814f04f503ce0798758904303d42bd8425062a0e041c185310c0a059415c82a5081621823ebcce90a6512061dc8482876b20944118015084a0e0c51a8a15013a05940e2c1b7105503ce07a8a2f07f603cc03a88d9038903ce079870500e601ac51981c581e60ed40e2834081e71e6c07985eb0cba03d21dac3b50f0e03cc07a834306ae1e6c48a8770876b03cc07a83f907f60fcc16e8481185e208c179884103c6074c3b8835d068a32e43cd83b509c2225a240c0f309021e6c2f587d689030b7407988bf06de208451a87df09021f3a45fc1c506791f5e16f81c501ea03cc21283f907f60fcc2ff85810ae220dc17988970156074c0f184c3076a32e40ac88bf0e4602bc6a843b581e6109426783b4886b0e9c2984433873614e219bc58109c218120e2c3f900e604c40e283fb07f20fcc19b8d21069a0d443c387d70ee10e4e1fd83f907e63484219843506de186a0e2c3fb07f20fcc19b8d2101ea03cc0e2878705ba0e4c51a8b3d10421eb43e7836f0fbe12062f286170902178a1c9c1c50f0e1f5c3b883fb07f20fcc19b8d90838b07141fd83f907e60cdc6908a2d072528be59e87ac866f0fe40398329026507161fc80730266071407980f50e460fe41fd83f3066e28bc2ff85830ee20d441a28cb910a61eb2517c0f3086610d42f2861b0fbd07161fc8073038a04ca42acc77062d071639181c50f0e0b746cc47d783ba2092218c5830bfd071621883f900e604c419d80f501e61c14039806b038a21343e5830b015628cc3b88583141d071603a83fb038a215412d443188620e4e1c987ac886303cc1c5890910aa2ec43b840f387f20fec1f987db07261eb421889cb0f0e1f5c690861f0fbe28b43918d990bbe23043e780f3145b0fe403983fb063a333c484813110aa231e686833c9177039c51747d78fb60e4c3d682e510421f3c55f842e89f70c744a9443187261eb43ed835b06920d7c3c3879b12361dc2217c61f0fbd0f7609a8130872f357c17d4393967a03d21c8c433086a186a1bdc647006d09d60698978845b0d9c45d40f581ea0dec21a842f045a1f5c13a85db07221c8c14c82d315ae1eb21c8c7230fb60fe41fd83f30ee20e5c3d682d907220e4c31087590fbe13ec3c385e5197632e44a88d4f0f950e5e14c8ad6842f034c18540f586f61f6c21a842f045a1f5c13a85db118e1eb416c8391072e0e4c31087590fbe179407a8d890936127c3e787bd17ba085c3e940f587f20fec1f983dd0f9e141421887cb1356130c26d8cb901aa03d462b4431886210bc2698453127e0e6c4f48d7687bb10c4219848c86f709d43eb8435085e08b431187ad118e176a13ac7d707ba1f6c5168a671b1a1e1c6cd837d00ea01cc307837b045a09d430680731b3a23540a88855130d367644a879a9b1b28b41ee87db14ce09d46c64d9b8c3a1f7a6ccc9611b2720843e7427587f20fec1f9836904e9) (q (ReplayFast.packedGroup 6 0x29ac6d9809e941337745048e509bbb04d407b8ddd0f0639563c88e5389a624c26eecaa91bb9394607b8e510f061eec5358a35142a1db40f2896d1b4238bc05b80cb09860acc5ce8c769ca3391409a88bb81ee22ec71587671c9f36a4498c3a113de24c423381d503ce115c726c6390cc6033245dca6b1c9a18a464585270b3222ec3064e4d906a389a722ce450792127470e8e491bc21f8a725c19f0c82300455a851f0806119a724cde10cb5387670e87ea9c8b03dc250847d1c8a391e70b87e29c8b128423e80f71c53385c3c68aa90f81372667f8b9d0ca618f47148667000203ba6cdc3a7127e14e62078538821b04bc6e4410b8646042c29d8d9b0f561d4c3d7810d09421ec41e48e439b720ef435186a50dbe390a6fec0871bf9390e28288c111d218642f685ef06261b0c1028b2f0b6d0436086849d0f5204d43d78e3b1c562eb63b58bad061539060f085369c772d1c6fb4d9b821614ec6cd875b1c7611f432d83c9094138ee6cd875d093a1d54191875b1c7e043471d4e3f86ce379271dce150eb5366e6cd847d094238ec0854e3d86260c540758c7699bf337c2344e3b8a760f2432d87c90a0a185c2ef85dd163a0c4c24186190fca07f41db85a30a92151a32dcdb9118210a41de85ed0bde196c35184d10d85366e085853b0646366c1b38363180a370c594838307022f5c28c8e39856a2a2a377c8a70ddd38de5dd83129517185c30c85ed085a2a2a6cdc10d01ee366c25087e1079238d61858e338f9a073c71782a70eea07dc3774e31875614da717c387044a08ac0c5819f040a18f43238b7b006d366e086849d1b3538b64cd877b0f8a38ae0f08aa69b370c2c7158bb31b3538ae1858d9b03ee1b8c0e78aa69c5318c45dd8457062a02742344e278a6e38861d0876c99bf2dc4474852106260c540c5819f19bd042e085847d0a0a12841e48e210fa21d7c3d987e30c2e196c712cb1d0bbe17b42f784d10c320c4c711c2050d5938860858de11c3f14143ad8e1b8c2e177c1898db91c1314f430c4de18a0a34ba085c3230216043c0868e1b0fd61f8c24e83c50f8237841b38e089bc30e846f084670986372c0ac4e1b9c3638743d4849d0f61387607b8e1d093a385c3ae4e1d9c2e1d5270dc323021a386c3d78b310f6e0d9c70a4e1b864603dc70b875b1b0e0e843b18367127538664b188e89c2f082448b8c4710220ba4474842d0b6a142407786650cd22eec32b82b316ad38561d0893a99530bec17985370a660b84171801719512c565948b149c2702dc17a481390260104706481381ae045c184801f1025221644289aa9bbb1f1459887be9b6336c46ee4e11803a045a707c7cd1ad21e7a706c0d710c9382e1a98766916b139445a4e0996621fd26ddc7891b761d02559cab30f19381e535877693d3114c4f4893e95671f4455987a09c0b0d2c3bd4dbb8f9236ea6fdc777012b02544de4dbf88be149c6fd84769b7b36fc3c64dbb9b7a324c6dd4dbd965236f41c14ddb8552376a701cabf0efd37161a783049b4f37146d34e018f361bc26ffc60d0b321ed2566c4ef1599242e19e890b08ed37f604585229bf703d43a04df996621e426fbcb310f6d2ace1c18b2917ae2acc4134df58a46022c1c34df38a022d0a6f8c6dd0b7137be3f0885b0e8537b60e186f09bd72cc43f74d5183463542622c0ab188937862ee8de09bd3185467185b11541379e13185329bcb2cc43b14de38a320e0a6f0c9630c2d377e04489e49bbb1d0465d87e6851b0a343774ddb810208aa6eccc010bc5375e2f882df0bc537562788d109ba720c43a14dd18f161d0c4e687e09b9f10a41c381511b9a0a841dc86ac9b4b36943a84dcd870e054429182b31595348600e8d20963b0ad458e4dcb91e6125a6e4c4e902b136be1c181971b5e1d026e3c8310dd937162f28d7914461f826e1c9ab0ec629ac3bd4dc189aa03244a44dbf8a5221fa67ec19519f936f60c181930c7936ee699839699270b8c6494db98a0a3032555c429155536de38887a70d321df26dac79d1b67368c3b9465b8a0a230467a893f0a3e17b42f783bd0806196a6d8c9cd1b5f2cc43a44397872e0bca6d6c743157e1cda6d5c2a712992cee3c181970f261e1426a8cff0a42142459d84d5126e27bc05a80c703aa18da59dcb3b0c7936262728d889b53130c6d04da78fde2afc3d2409f813e1d6a6d1c0db0de12c2e5858da70ec92c2e585809f093636a448d8da29b531dd455f87689b4f1d6c3a8849b1b4b2afc3ae409f8f921e7416f85f10706209c41b832f0702078c04f45158eb6126c27785150c1a18a42c8859715da04bc4bf4da18c1a16643144a0986d20d5450487930eca2c2e3be891b0f4d2826504826f0e9d282650487510e9a0b7c2f88827065a09841c04a099b422ca46d185f10706209c58388371616067c0e98a089b4729ac3b44da183c6032c17d4ab3956620da4f7c3a113de24c26cfc3a308cd36760c585209b3714a40fd4d998672167a6c9c3f90ef506e61ea88ef0069027e04f81b89b231dec1ae87489b1b13c46c5c05102bd36262758d778a4e0ffa6b9c79b0ddd35960bf89409ac706bc0d38076807b00f408d4d5f8ab2142a078c115023603c401d80769aa306a403b4d4f8a16001c37241b9831606e2690c03d00ed2fc615a8bf093af07f41db89d69a2b1ecc294886c9a1b) (ReplayFast.packedGroup 6 0x88413780d306ce1bbc3e487e10a0a230430c85ed0bde0c2c6f081cf163a14cc29b8b95081a1ab2377c22104de0d9c06980f70eae0c2c282842b039e2a9c71782a70dde1dd23abc6171a5e23a430c85dd0bda17bc189842d040a2dec66f8ab509a232e21f2c619085a185c2f785ed1c922c741f289e8844309bc110875b1bca38fc3ab80d3013e17e455984fd0616073c5c8875f092a2b1a5c8c5010a6e0e841d38b270c2a2ab46f485b119622cee0cf82ad070d2c9e2f686111aa52ace3ab861711d218642f685ef062a0c4c14580dd0616073c559875f113e2b1e5538754956717e42d58533196215b42c5860d0d6a130c4d8852087f3082462380dd091e0edc2a1422184de08843e483f90fce266c53585090ee634d46d1879c87f303dc23e8e4701a6027c1b383f8934717c44d185ba87f31f2418581cf07f213f424a87bf0a0213f45fd87bb8bbe0b9c17485330c2a14dc2ac8cf687f323a418a80dd0a66227c2b687bf0c1a130c59d422188fa027c07b8e170f760fe41108a0287f303dc23e8e1707f2088627e842b0a0208841e4849515661fd2110c501085611f470b82210f8a2ace2f286030af6161c30a85750d5a18bc5c8805d040a190c4d4c22916ae00da110c50909fa11f411089a906310fe623e8e17133623a43fa831501ba227c1fc8e2c94130d341b18dc307061464501c99b0f9b2f3c30b47bb84de027c3e687ba892b0f0450184948f9b0f241b380f708fa385c069830b039e1f3421589271411280e06e8a029413073c71782a70eee229c4de47cd879211f470b88e90c320c4c21682050f9a38bc0c5819f1c711eee50487bb06ce034c07b830b039e38bc153876d114e1b8a110c42b040a080411088ba94130d9c0698e148443146428b83870566088459348bb99fe37243298315177617846cf426f84de22ec3ab875b0eba1d3c2828e1f0cb6185c2f685ef142a27a430c828b09a22ad435689b1183522ee13788bb0f921f843c48505101233d44608de1163a285430c85ed0bde2b1a45dc26f01ee22ec6d38aa90f161e1449885051182378471248bb81ee0f245048e491c2e1faa1f2c4d10d5909be13783e51bca1d6a1f2c26f07ca03dc23e8e17013e2acc6d38aa91ca909be5d988bb06d2313413748bb88fa027c07b8e1707ca22ec559cab3124f0f044938a03862a280c47448bb91760f9607b847d1c2e0f943f148bb81ee11f471488bb1b4f31343c14ab3956602547034cb98d5a26c44994cb18a6614dc1d38b839706163a608c6170c3217742f685ef0b6a16ac6e6818b1c950a362728cb8813f0a3424d849f013e30443d587530e721ec465887a89b2b32ec3db4cb18a0a33f440388c111d2186459d80ed06260a2c26c8c0098230a3424d849f013e20c4398873d0e861cec2828bdd163a202467a88c111d218642f685ef158e0c4a508c8730015064e1598193070d146e1b28da109863044236428d813e0a343a987af0e7213543d583a3093a1ec42828453127e14844748469002e06540c28e3c87471ebc39c84d50f520e8c59d851b074227bc23383d90bc2284259dc6171a5e23a430c851f0f3217b42f783130872388a1d1c7af0f520e8c26a87ab0a4214942848441074224dc23380b516750e8e06383a310f12cee2f08c7706250a3604f828d161720c439849b183163652146c09f1b5e027c146847d0a0a12841e48e490f921d040cb87cd9266185c2f685ef1b990a3604f828d09421f343f08743079213540cb8e1d12661fb41c38def0a4a152414c82b305420a9c28484370eea19042cc86bf0bb611142d184030a2b26c430a428d90620a3428a8a6b15b5145624e873b051a03dc28a87330e761d041778e4e8a2b38ac3a0428d851a11f425083c91c9236ea146cdd1093a31343c48b3b0e69027e04f849b051a1ec428a8d790f6d145604f828d0ea6127c3d4849b0f6203dc6d38b0b0f02117c09a896d0a0a201c50a80eb040232c2146c09f093614541468dcf8eba35e43b1428d851a14146f08da5901235e44608cf511d218643ec85ed0bde3694189428d89361f343f78a6b0eea373c146879e9b9f179430b85091a6b05dc6028d349b4b2c74563c2051516067c6e74515813e035424d845f09de369c5858ac71b4a0d5428a81a302560562585c36712a12b1e04f84ef08be2b1c1aa83691bbe2c2c7014ddf8936117c585878a958f377c6d08ac70c19377e6d0860d106a293a6d3c4ef01aa127c087832306ce18340af84211a051f6e219890e82171f6c3a6409f813e1d6c0858da701a638fc1834da7813e1d4c5d9c7570e9e2ecc6b4875097671d3c3ed88351049233e2908ddf0a3d027e46787af0216027c06981351c760c1a467c10b013e034c5d9849d1b4e1f8428288cf13361f9a6d3cbb3093a0f2406980f71c92233c6d3834d1c660c0a5d9c0d31c4e29ac3b9836317660c0a713c0d3119e389c1b183831c5a14646e14e2781a603dc18181cf1c4e1eec3e28e2f0bca180c4cd82b305422c142ba85870a021b0a713c0d30606073c07b813505de29ac71381f71ca61bd204fc09f0f561e043d789d11bba0f2424e8e430f6137763d78aa90f51027e722853b013e0f2424e8ddd0f121f243f085050c2e2c742f685ef142a20246e68205033e2a2a6eec49d141128b651683bc94130f2429d865b189a1e2a04fca090f12))))) (q (q (q (ReplayFast.packedGroup 6 0x27c07982650f5e1e243abc5d506ce20c43a045d5863e128644886f084cb03cc04f85d510e21e0466c8b4709aa12841b282650ed5128625087b10082141422988f108d2148406e8c4484cb12743d48cd9168e0d3c26a879505ca0e844f788eb04ca14c22eac5d501e6027c3ab84a10792196c3c5831f10ae21cc6e347578baa027c658842b0baa097c079809f043622ec39a819709aa216c1c38df30eae149245dc49d01e61e0c23e85d501ee2a9c45d879b8f361dfa45dc3a1085617c44478b070c2e18540db828b11ea22ec5588ab507b223dc320479b8bf21e6c43f45d581e6027c2ea84a10792196c469c78b1ba6215e18f836701a63354181465b8a0a386c32d45d581e6127428ac47d013e03dc2ea89270f76145418f88911b8d1eee2dd83150ede0d3c1c181970e6d1dbe18f85e111220c1c055846909aa1bb22eac47d01ee1754116842b0ece1e0c1d08aa703b207b43538457013a11aa2eac5d5045b0c7c11645d5862a23a4280842b0ece1e0c2ea83a10cbf14c413483808bab1eec3c14515869e0e0c0cb87370a2a1464528451588562e7428a84250626178417382e908ce11a400b86a68a2b067c67f8387055a1db2212c42b084a11a42ee8b010c2a19a41458656884b10ac04e80ef0cca19a432f8657019a0a2c00b851481e717e407984250f5e1f246b4879d106238043a0442581e6027c2ea84250f560b742fc80f708fa12743d482f3074224e40ed81ef0e721b8c35385bb0f2a1e6c43646e3816e2e82353c63f0c7218c433480ef00be016c5ce8b050bda2ad22eac5d509420f2416e80f308561b8c17c81ef0d4d1b8e21583c905ba032c353c6a7110a196c404819f11fd1a9e17785f91ba235cc70745d5893a11f4079809f139a10ac41281ef0d4e35a42ea46a7942a28d412f821b01ee1a9c05b845715c91a9e245842b885a10ac30c45d58bf21cec3cb879b0dc5122e245805f00b614240c58b9d0c2e306c1c385ed057a1a5c55a448b81de199433486670c621a9c105820d077e18f447b897c81e70b7407b80f30f5e1dcc17a8a351062209404e81d703d2033a079c9b501e5109625087b11b720e8e2828a150c320e8c29e88d28747141450a8619074614f43d940f3813e03dc50a8d09093a1db43b58a151a1211f40fe89cd0e661dbc6b4876906aa28d455381db19be10943bb83f507fa13a442b860d0916167c07985d50a8d34262508775079214146dc8e090cb5109623e876f0ed6337c3bb862919161092086c3550219337e107896b1a123722658c31f11410b061608d4097872f5c1c08383053a0ab431e86531786134428c8c010c2d2f0e4b280cb1ade2c2e52181d705e51e662c883fe882f239448b42218a0a1e6204fc4171616027c6ca8738813f105c3a98221013e32c43d88bc30f02035c28287ab1bc2201c46088e90c3211dc07685ed0bde0c4c261820509f2147a658c221082e027c5e18781196232e64d1879499630d3c06b8beb88f22f3e1cd893a9787088420b8753013e0b7444a847907362faa585c4170442027c4628bcf0f6d2bde62087b682630cec0988340924f20c439a4417882e2c2c6e780f71962249c2828da4924f189c3f748858a0a185c2ef85dd0bda17bc189880909061864291828b0a7a13e653c85b70d5a1b9c21e8640882f2f0c110809f1616105c3b188850e9d105e58582211786027c07b8cb1124e04d40cb8cbb0fb21e443fa80d708ee11e427c841715ee12a425d848d09220f0406e87c506320c541c3821d0f75249e65c89270c4e1d22493c0f71962035c43289270fea26f444e8d6b0eed32e639a8bcf0f21221606b88849617088404f8cb9118a2c2a65cc2211786027c07b8cb11062231439a874501ae36fa5c1c407170532c66f08e169787088404f8bc313961d8c607888498b7378c30b4c0f8156208a5e7c0d511092f0e110809f118a31345854a19891a0edc50c4bb3985a300430a4b1d8c32185c2d78b2f18012b8657083869603114c22b80ee952702dc5494ac785ba178c50a820f180129fe53f877295032a043bc413182f204c2559c1f70dd928263bc89e981b622224ebc36706d21d9a491c7670a37036c43f43a3942a36e44eb86188443027c11087530a361ebc09a87ab124613f428287b107f21ecc24a83a29247135430b88e90a42147c2ee85ed0bde0c4c0ca818508ce081462d451b84421d4c04f851a91670b740f28b0112d9146e3d780f7116613f428287b107f21ecc24a87a9155224c471583a10f02134c3b5851b0f6d22ce3d787ab0c2e23a42f68313062a2dec1028201116603ac076863f156a233a459c7af13361edc474831501ba34bc3d987b1113e37743d487811c560e8428d876a8eaf14241f286ef85060a142ebcbc306250f960458063181e1a5415e426f83ee22ca110c831044236bc11087410e6209bc3a185050ead09be04f82210e6209bc3a080f708fa385c3a283e509fa125439d83a11c56146c39943e58e8a185c47485dd0be20c545bd873701ba337c1a7889f09861cec6d08e2b0e6509be6268734844309bc11083e50eb61d742828e1f1b9e38fc30b875f0cb6177c1e489e90c320c4c1e184c30b4607f430685470bae18a21f2c22104de034c07b86ef07ca1f846bc87e687cb0bbc50483e50a0a1fbc26989311c690f964cd8d2f11d21fbc49183e48ddf) (ReplayFast.packedGroup 6 0x185a29cc40b0a710af65eb82bc87470e8c1c047cb9a260c123cdc0d319890af66c1838080af015c3dc82bd0ffa1f743cd87930f96136c26b84c70e962f5c5c4838107461d943ab83630f761df23e5c0570f720af43fe879b0f262f5c5c486010c0a17ac2f485870b121e9c1c0877d06961d5c3b283a3980a0e8a3ddc29d0d4d1e6e02b87b90fba1e62332c6650ef91e6616e878585ea2f5c0c188248edf1f2c3be46a797ae31fc6b683808307005451a809d03050e8e1508d2a857b015c15e87930f721a9c3ab836707451d5e18f8d0e8d4f015c3b280570f720e8c02b87b9057a1e4c0698a6b1691199647386ea8a2b073c4c344958412346a21ec6dd172510960188c76857b015c3dc82bd074720c43a542bd80ae0af43f487b9118a0b743ee849b05ea1fc451a8809104a03ac00a8182857b015c3dc82dd0fba0bd45eb8825019602dc0c141c583ae18c459d865283070e041c18a15010e0a0c0e240f387020e0c1fd80870306099204fc5970f31015e04f80f3057a015c1d187b7060235e43d843a3813e03cc02b82bd063e035c5c38795072e126c55f87b080af03cc15e878100ae0e8c16e87b70bca2bda1d1c7b70bca126c46087b0873b0d4c6d04057857a015c3d88505013e2854460861903fa17742d18483076e14f43d985470a9a1ea415e80570f620b743d580f308be03dc17a82f3002a141450a8a350c3206dc07580ed0516033c3188cfd0ca5015e16e8895057a03cc24d88c508be027c23c8477073613942758ad308fa14dc0e781ef03b607ac3b580570f2a17c416e85e3146a185c05384b3059b18fc32c40578b2a0d4c129891d04ee0b3402b42c98936219215ec0f3013e0b2415e83010c4e0c7c3ec87ef0a0a22140cb8749199e1f32180c49b072d0af616482bd0c4e1e42164c30101e6027c1648397863e204a180c2bd124e03cc46282c99062027c07982bd09360b2439a80d7063e2e1c6d642c9813e03cc16480d511a10b2607980d5013e0af424d88d30c520b241aa8e02859313bc3c28885157e05fc3bf860d191616440868ac4857b0b7417a8a15146a10ac5eb83830702209404e819f050606dc00a882a84cb194c31e8c95072d03ce13287af01e6189c3f3426584ca03cc6fb82bd01ee2cc43c88383032e1d241a687a514060b9428c83e4857b36c4164835105790996079809f1bee20c4132865b1bd5099623e821b01ee10ac180825f04ca37e418f81f9060602ac1ce897309a61784563426584ca36ba180c2c91bf20c04598839d8e92034c664830286030c7c6fc426584ca0af659882bc85932cc43ec8bc30ef50af63ec8d690f49099606d8b310de908f62bf843f14a503ce07987af013e1d5c04f80f30f5e08f428287c90bf21e2451a88851ad203b40cf81970f3a1d0450a8cf50c3214f41458a8b0ffe38043b9423d8eae1f242fc80f70f120b746b4879d146a20c43a08e010ee6289404e82f481e703cc04f8265057a21c43c08cd9069e1e5455f8cd9069e1e541b2876b168e0b942f88ba5065e23ac11e824302422c1c3d885f109aa1eac07b82c9109203bc33286690d86195c21e8b5a859318542d186170dfe1eac0fe839d0f52010465b87b3155a1ed42a78237046a0b241808172873b13545588525032a04dc1ce42bd84ca1eac04f821b01ee285451a82bd0a0a37046dc88c101da18641d1853d0bda0a2c3d488cf156a1a1c55381b704210af651a8a1501ee0af416e87ab0916384c35342bd85ba3202132c0f304ca027c15e8365069e0d9c18f82ef07061eec0bf819701ba04646d680410a290af617780f7057a0f9426a831f112208b437643e58cb62b8445d883108490af645e876e84cb03dc13282bd0706196c0c5819f032e1cd41aa877f0be20b9430b851908490af607b82bd09a20e0c0c5819f0a32185c50a842b0c320a2c60042bd8cb60b7417a80cb11fd099607985f9013e086c07b82650cb61e2c593825f07ca135439a82bd05ca1e6a15ec78b0f0a0c4c18a80dd13422ad4335867f15ca03bc5808005000202740f8846b07421e0c15e84fd1722125215ec4c50c320a2c15e4ae5898a017c28482bc934317b44d0861687cb097c3c2821b15c22b1c2ef82e911d218545728501032e0f92563c8bb15c20c4c2128197193e0e1c56385248cb7141432d8c0a964f1d9c59d8785013e03dc28a8b2709a22e841898315188a027422b80e908d60e6c658878d0a9a25d2658c20f1bb1311606e847d0ece1e1444f878d041a1a9c1d581ed0a6d2e862ef88e91bd213f424ac4950f192c9e23e8767167620c407b8ae1084a2c761748ae4884b0c4c212831495cb1784173846908ce0eac7264ae18a1236721f2c3870a4a0a141f24ac785060f92512c38117ae0ab414e8a2501dd09962fc8a15085609945e1865b1c1e1dd46b98dd08cb710ac28288850cb620246dc8619033e0ee41458b1d15150af630c842b156a2b1c34b89b10b560e1c6fe82bc958f134430c842b156a1ab44d88ae084cb11f407b826510ae36a447fc42b142a28d45498b9d01de1a9c334820b0cae22ee0cf83870116149242bc0cb03de0be2132c47d146a03742158a1505ba03cc04f821b01ee09941e489b5113e1ddc106848b0d4e02dc22b80e9165a2b1c2f1819f164e37d2245c0cb17a109962158a15146a26d4710876d0dc62a9c0f7848a81e7)) (q (ReplayFast.packedGroup 6 0x7c7084b8f81b22e3c1844e6f8ed639b60f08752971f34e41cd8b8e9cd7078454e4ba38c0218142f58ba284c717ac1968163070217fc1408263102d39a60b68a349ccf358c02b4c1d983a11ea732c40b0a6135162168d450b71396672c81e9187d398e14e83809cc3258c60d4e5f983a243a72ecc1d08f1396e35785e9189d396652182f5015e2c2a648c1ef1921395e4b18c6a811f057404781588d572b4435585910ef139563be88730dd52b2656484449ca70a0c1c0437f992e0dfa1edc49707b60f12364c0090d9120ae268882a9ca3173c5ae85ad0c6e206c281863c8a371d9c39a85eb0a35393e06188ec9c9b00bc0148df29c9707543184a0997622822724c2e905ce206a448c8911111391e5ce83148cb738ac645865a8f9f00943e74e45898601d2721c5f30bc538fe05e84d5129138ee22185249bd70c2c6f583069c7331dc112486790ce186a71ac5f50bc538ce22a8468883b143420e42db85b61dea28dc51b0efd38be645881a90cf12fc433484990921cca715c4dd1c5538b62c48b8a9c5716343024e29839e331a713cc8b11ca070440d4e259916180430289b30bce103431d4e2389ba387e1d389b2991717a46454e1d810625da70dc1b510f5385e175824111d538560c787469c27348c295887a9c1f204c1854c679c0614dc63385309c1704bc0ae8159009e05d2704c0cb03d20bea585cb0b0c6d1f263c487c90f31228e18f854f114536a6201853097b70c7c44886ed1b52034c5ed4e07800a08425e6c31f1799070e3e2854f0082070c37a4e05881e14c2701c4cb1701379e1308de69c03364c3a44df9819220da476c3a111d937de307837d00ae0a4439248a38082228a6fac2e511d537ce1898315041e08344b74def869e18326f5c1f9064d37a62978b9497e714145f94de5838e26f26f1cd6b0015378647289609bbf1cc41b1874c9bbb377439a83510ecd37761a6834b0e65376620c860c9ba711ec2b3c33907610d062b383409ba30b944b04dcf86ce0c2a6e6c58d0af21ad26e4c47b039e10ca6e1c41b08f5196609286730cb137061a68950884b0e941ea402b805610921c9c3930fe5368e3b98da30e812e4e5c9871a9b7f1eb43064dbb881e156a343c2e5111e23ac30a828b0abe34242db86870dcd36e62c385309b630d9c3064daf83f2261a6d6c81306052f6e5ed83029b530d5445e4da7863e35626d2c16502ce177c18a4d0985ca17c4684888e8baf16bc10285d69b3f05ac0b488e9062936760db867c9b2b1e3465b878297430c7c5d04d6f86aa0d4c3994d5991221bb268fc7770a5221ea0e2c1e903892ece2298d1e92770d3c49d401b8172006a5b8c0cb1add25d62a689748d7f2dc435f442b88562eca6abc5a71ab1006e1d2801a89f310b427c4cb1843632c25c1c21b1aad109e2138b8280c3086c030406b86d201aa66cc31f19b125d624e897499d30da4674486586aa2192442c353110909be1a5826e9b07034c43f48ad86b622b259bc357166d09d618e82748837106c1d84a8b95162e1a6b9c34f1c1535b62be84349aa7095443f4d4d816e350617182f49a6b2eec18a419983322a123cdc31f0f3534be18f8ccf179a1cca692ca830efd346e4bd830a9a27042c3a849e993d21e8a686c4dd0b0e17f2559c30515661cca4a5c2a703c2244a0c3c187129534261968cfd837a0842541ca830ecd33d6019822899c302543a24cdf90260c125d4cba90609011e5d487788037011c0f680290035335601d811a99a30abc5f74cc5971e0c22658c1cf102624d4665479b83f21e6a64ac4530901322e265860098b733243b14bc38ea20d3439848d391a61e941b2876891a70d3c70248139026232e0fc8cd090272f0c3a6465b853a234a287c1cd04ed0a461be860f00ae117c3ec829110661c621f2c76711ce21fa148c8331662204c0e7860f06fa117c3ec80570e5a2b94465837d0c1e015c598872d15ca20c4389845f0fb202ac32d872707ca130c148871b0be2316a148c60d0c52165c2c883ff083a04bc28788b105220d021f2c4690bc20f92640c1b7111d311600c846c80d70554274806b0f5a094413d4c118626178423348138c1e0df422f881298172b8c1824bc383ee1ba25d0cbcd19a5009e06080269727036c3794a838a361cd2409c0571506204a5c8c34d06052d6e2bf89f2969308146344b278856288459385df16092d1e07283148217042c3984aeb95d61d32599c0fb06312c9e5dd8a2095ab02ac56a823295ef042400986488ad316442b44a8390662a0a545c36711223492541c0570fb21c645418a8b0e2a2b9457b84c315852bde05587210bf211a42f085dd08a6185c30a872713de2e442d1871f0e52277c65b4a8b80ae1c645458ae586ce2b1e670838295171c5438c8cdb11952a0e02b87210bf22a9c5418b911821232e18587188d7f190455086bf119528962ce8ad29407168c2ed464988da1494084808516660f4422280390c921afa3ecc7d91343015c3d78a290e39249e1d58a4291ff10ec5a648d398fe35b2468c1fd119f00941194027804e0422462c69f075922162ca825304ed21962748d4c9093239c376482b874e11b23eec4d1087614923ecc0570fba1f6402b881390662cc439647d980ae1f643eec8330e491f6602b89cd10661c4c02b87211ad21c6c5e187170bf234323e6c5ef0a02) (ReplayFast.packedGroup 6 0x17146ab85250986103c5c1881b0c5e117c5e286c709c501166f2831b0ebe0c7439484310fea187c3fb85d70fa2011412587a116de17c452886150a02169c6ab84f90a49092e125826b0eed092e6f2831b0ebe0c7439484310fea187c3fb85d705561ac42e98443164d011621887f50c3e1fdc6f2831b0ebe01142f887a104d63b12022c4c31bca0c6c3af831d0e5210c43fa861f0fee175c1c5838f0fa2092c3bb804503222014264843d1d821e8221ecb6f14a2145c50e40458eee379418d875f063a1ca421887f50c3e1fdc2eb83950fa21d1413587a117060b945b785bb111e2944746861501c2080428080450b4e2c5c551426b9bca0e2c1c78ec084970aac53286b10ba6173c221843b0a3a169c5348b050c9a1a24361824b193e09aa218cde5063a1ca418d875f0fa210f43bb84311a7a110c15586b10bbe288221ec9db0ae2379418d875f0fa210f410282a316ae15ec2e9843b1c920c4a21ec5710b8637942fc86250c1e0c74394831b0ebe1f444238a791d9616043618e93087915c62f385710bfa180c26d89310fc5211e6f2838b071e0c74394870b16de211c3d0499b9bca0e2c1c7831d0e520c6c3af87d10aae266c3fb861f0c421fd43f98ecf08863b2476987771da229e45b789c89da7160c1558a650b9e1ac4285896f1a6a1b72764cde506361d7c1c5838f02ee3b22767cde513361fdc30f87f506361d7c31087f307160e3c69e87771da23b3c0bb89c993921e82768c99b0fee187c3fa86210fe6276e2f484c713b53b3e6f2831b0ebe266c3fb861f0fea18843f9831d0e52155c3e8857b1d9717342e9850b056e1b7437386c30c82135c0c485249a7b160c52c499b8aae37941c7831d0e520c6c3af87d113361fd431187f31d96140428485d714f234f43d08d570a4a130c306856d0b2a28743bb81e10a71355e44782010b7603842f882e50322066c5348aa305561ac269ececb0a12155c4cd87f50c461fcc2808de506361d7c18e87290bae29e41c5838f0fa20cec69e82530c1a1ddc26182ab155e17442c28d569d9737941c5838f14a23b2676487a09337183c2ab8de5063a1ca418d875f0fa217e42f286250b863b2c3d081770c2a266c766c5b70dce140428484f90d5a135c292819b0c813b2e6f2838b071e3b2619d8259137929065208e8c9d8f32ec3fb4ec5905e1dda761c1770c7a18dc0908a949a8f06346a34ec18e16211a6f2cde506ae1ddc1ad87f50b120d0c40c87a09d7f0a0c52a4ebd830a148275dc4d512b53ae61d586369d6f16242984eb1906637da74cc56d086534066808308945b31f45164de59bca0c12679c19712651e163d087b30fa233cc16f878483072f5c0c14cf38f1a0d9418f8cf29b771f44157865b0fe618743fa44b18fa204e62f582e5062a0cbc0b183830bfe180405284b1027236ea74ac82503060bd2713c0d31aab20cc39442178fea0d9c6aa82170e51378e48387b29aab20cc3d94c7d83ee26f2635ca891379118e17285e5111e08042dd8b6f066a1854070855f049229cc346868908c6018c36e82b70b6d056e1a88d5502b5294e50586008f5b1fcc3d9860d14a61f0424f856d181e2fe43d688290eed294e2b6843f14a61ddc2ce8c3f01aa20c43a24c3f8792340a55cc0d5157130f66fd87a0945b2ec43bb48d783ee235a498c70b1bc61d1235fc0950f411af62f286bb99f6324461e46b7992230fa34ac4850906038c516468f83ea2132140c7b71d2a1ebc26986050f6e0a042c4876a85031edc74a87af1b0e0a02266c4d3026a03dc49842818f6e15ec3db8575099a161c14044cd9d2a2dec3d74281899a0a021bdc37b0dbd13364368eb10f020d8c06988a485031afc307825f1d2a1ebc3db87ab0e3a134c6ae8c670a5e3ad414084cd057e08ac347844515961adc56e865101fe2d12347c525031231aa266c68f0d2a194435e818909990a062698d5d0d760a041418e2698d7147c29280ff15ba252463e46bb9d6a3574112822b03fe206c31b8add0d7603fc26646bf8f6e3a543d784d30f561ee42f280570e3a35745bd8d0d1d2215ec74c8c670a5e3ad435f8b950c291afe26986bf154206246354eb5833600b4292808b04553a6668683a118cd3a5675887811d2a3a643b54eb38a6a31d44ff4e958f6e086c74a4e9d841229526a0c0af1a8138be6a68e2e880b101474e4eb183ca1edc74e8ca7080932b630286010bce133c6564e2b98fe38ac64586ae986f136c61b4eaf88b611645df8cf71b713ab674080150b76223c4758615013a06dc53a4eab958a14ac43f4a25944a1daa754c2f305f60b7c05d879506aa1ce2753c0311d4b0adc1144ea38be2185263cc02f18f13a8605d8d16944b16545124e9f839e07ac44082389d3b209c3ca485585ca2dbc42a4e9b880a1ce274ccd6b10d93a5e1a687389d2b2ec43a94e6f839e261c7374e93856e0a8c4304e918bce15d42fe4e8f8e2e2e4c3894e8d86b203640af4d0589de3412745cd970e253a2663f8e878c0a135c3574d5586a21e1c1268d549d0b096419d4e838af63172740c32d0512185273fc5c7122539f61fa83fd0b3d39ee22988f1090603ac5164e79890a120c0768aaa99330aac64c4e7798fe313a050c103020e003c06880a30142178a73ac0ad021139c673880d9119a20cc3794e73893e11da738c34d10d621ec5cf86f49c23))) (q (q (ReplayFast.packedGroup 6 0x7c055811302fe0024394c1ab04970e0c436421781ae0c7c70841f38b3a1b8209ecd4d137902565c484cf1046209406280b3195a076c270881a808b01143c6809513961d7a04ac24b0e5204f426182170fe601143c687c10fea07cc3f18965131e1d1431a8777012a37ec3c240958eee01143c680950f42187c16f87f705e610c62f88eac83e71f043fa813d09de1d1421887c10fea04f427284eb07fe01143c682170fe618d43bb861f03e61fdc3d087d185be11c62f882f31d5a0bd2237c46f08e2046a3e0c2170fe604f432cc4c3138d10be1fe813083e70b2c0f98884849704f41258659085e1fd23d9c49909211eb622186bf856e174a32cc0450f1a02ec06187e309de1d12217c0450f1a04f426182170fe6314c3a28897085d19365b78a9f02ee295448c442f8c0a1e842c18dfa827b04f435f87f5085e19343f1413d8a661afc3fa842f0fc601143c6813d0e8a19640e781eb1b0a1ddc3af83690f5a0b2c4928b6110a11eb635f87f5027a1d14022878d03d61ddc1b487b31aaa10bc3f186bf0fea085c02287ad0f191afe022878d042e1fcc09e8745194e1ddc32e85eb0d7d193609e8745042e1fcc2b6857f159a1dda217c2170fe635b4022878d042e1fcc5bf87f50c9a10bc49781db03de2b743e887c10a621b8c5e447c1827a1d143fa845f008a1e3430787d906c2073c0f587771b0a1d7c1658925042e19643f987d10e160e8429787c1130a16541ff8e0b0f42375c4a884530e5224c43f54985827a1d1422f80450f1a183c58887d892a317c457e8b0716320884557819b1c3924c60d583210082127408d492f842e1fcc56e8537074e24c2217c0450f1a085c3f98b7f0fea04f43a2845f0c9a183c3ec83610cb2030c39481ab02b22b0c08e80450f1a07ac1788dfb085e1e82326c7f70c3e01143c6813d0e8a19341b483550eee350c3d0464d925e25443d989850e5219344ed4985808a1e3406582170fe61d7c15a8d85155226146198adf040208145b886450dba00dc2858b5e8c9b0114326878c93b704f43a28777012a1e124a8c0450f1a04f43a2883717d230f2497c7f7008a1e3410b87f30186284c4a887f4827b01143c6813d139a1f8a110c63d125e218209ec0450f1a04f439480bb049504f632c84330fd628b424f87c10fa201143c682170fe629a43d9843f13b61fd430f87f704421414291813d11d20bd2534c197129a1ef460d82a50a0e0992516c0450f1a085c3f9865913b61fd43e8847517f20e6c51687b3032e324c29b880119222ba42984a2d808a1e34516853503d61ddc1af8dbe945b15b42bf860d06be1dda4edc2170fe6273e2bd8cea9393316461782950c0a135c3618b6a937b2c2c715499b80820c8411c49519066187c3d94931808a1e343e88adf0a6e1abc1d58bfc925f324456f484799221aba363c4d51d791aee1088a148d632cbc343cc2d0c31196e6d28c1a8cb302ac125464d8c1a16062b6882884970114411878c842f01143c687d1042e1ecc125875f03ca188c3fa8ca7186a1ddc3a288270d7d15c609588b08963079441c424b808a1e3416e821b042e1ecc2e186230c421fd43fb85e5107e1ddc34387a10496338221ecd410d7510ce24d847686670b7c199426b9cb239da125c2170f66188c3108ec70fe908b66028b14842f01143c687d10f3107ce0f989bc808b01143d9826b0fea10cc4198df70fee085c30e87f2842f01143d984330fc62f5c4198df70e5209ac3fa87d107f61ef4320863d0dce191c12581970e8a085c11681cf0ebe0ad41158adf056a20cc2858bf10ba200dc53c800f15b9092e02287b310661ca4125826b0fea0d3c497893317421d7a219c24b04d61fd41a780450f6610cc0cb819d0e8a1ca44a88057063e18743af8b3d0fe510ce02283830f6510c641887b2871f137c515426b808a1ecc6aa826b08621f8c1c78777008a1ecc18f8a6b0ebd10c613580450f661f4441984d314461ca42f385e913660c7c3af8bd7180a1814206843107010e3e125834b008a1ecc1c78deb1062389c3a2438f849631f45db426b808a1ecc3e8826b071e1ddc153875f10661ca421987e301ae3402219cbd70cb50e3e1c7824a88630a84430426b849609ac3bb838f869631aa135c24b04d61d141a689510b122e2c3f1426b808a25343d9424b8f42092c13585c3008a1ecc25887f505ca18743fb80570be2185c39485010a12067418986150516156435684f904e7103c292426b8fe601143d984b110621ffc3a2877718fa085a125c0450f6620c402287b30f4212c41728745042e092c3f182910fee0c5413584c3173a31f43bb8dbb070109ae02287b30f4212c410b87f506ce389c306861d0fe61ffc3bb82731bc6057a125c745008a1ecc25887f509de085c0e78e27086611ea022c7d11bca0c7418d87290ebe01143f986230c421fd43fb85e504961e841728b6f02ee26342dd8abf14a2185407085011d9a15642af86030bc6196419a424b808a1fcc31187f51bca0c6c3af824b09a6136c3f18745145a365a125c0450fe6188c3fa862113561fda022c99b1bca0e2c1c7831d0e520c6c3af87d108621fd430f87f70bae01142b6824b1bde130c4e7861307fe100427884eb0e8a1f8c05e8a9f030215bc430424b8e521fd430f87f70bae1f443d08b6f0be216ec4478a510c2a038410085010ab2) (ReplayFast.packedGroup 6 0x1bcc089843d09321bc4419823715821bfc37689f106de34fc2f08ac10bbe0024376806f0ad61b8412d8ce914461c3a21ec1830012092c37580a10e120b7417482e70de6044c011801f0e02129c22f849709fa2e6431c866301a206444218c1b0f1a1c3a125c1830bbe185c050843c8307002437981830de2092c4fd86fa849700240c186f1091e02843848023003e092c72b870e8497002437988330dfe0284384824b10d60a4c52884fd134d10f627e86c885270024210424b80121bcc0c186f1046e20cc37f8113094e123c0508709049610f426184d1098a37bc30f87110c461c3414984a50a46110c5a386b0894b008428b85cd0ba623842d38d5b0e1632dc37b443d80121bcc0c186f110661bfc08984a7091e028429085250c3e1c44311870d08861f7427e8d5d046e20cc37f87030a021424616843d015603041858b87039e0c6c37b8c7716d910f61e487090e06007c21e424b846e20cc37f83c90e121c0c00f856d1bde187c26187110c4614842928d5d0a121c3427e84430b961714125843d894a1bdc46d82070089092e41986ff0e0602ac060830b170e073c18d8e390ded08de41986ff0e5228a437d4183891e028438480090de61c0c11b86fb04960bd417980bb0dda10f438784cd0fc617ec135887b06ba060a21ec70300120d840c1c18310d9092e11b86fb01421c2408984990e02123c21e86d704961c342cc85910b2e1be437083b103d6286c48746d781421c24011801f0dae183221ec48f00121bcc0508709046e1bec38782f30fc610f4266c023003e133221ec7030bf610f23f1cd410e0631642ff86050bce135c423424b8046007c7304237891e002411b824a8f4301b403281b301421c2408984990e0200243798023003e1e8424b84fd0a26306c386861d0e1e30a437680d90fb3370c0af4237846e0284384811309321c0424780090de61ca43e0800900da008c00f849709fa144c60d870d0c3a1c3c614884d0dd91f063e080090de60284384811309321c040368023003e073c24b84fd0a26306c386861d0e1e30a437680d902851f0605087090f43008c00f86d7898613364b18520897700cc488423781421c24011801f046e12ec24b4237891e002411b824a892700cc54e89111d7e089a11bc0090de61ca41fa80a10e12044c24c8701091e008400e87031a0602ac49581090dee220c18d86f9128a073c49a870d05b208dc2a58e4d0089123e00486f3022605fc0ce81910dfe1bb418a80fd09261bec26684a701b2123c2738dc31d19123e0bf80090de6067437f81910dda044c253869d0e52123c37b86e1109a073c48885270e151a7606c84ed1481133624986fb00121bcc18a80f9033a1bfc0c4819b01421c24089870309321bc425286f716f62882252c021003a0c6c252822f046e153c65844a5803a008444186f906362b7414c82d90e1a12945ad8234894b1534022857f10c5124e00486f3062a03e4411448f8012117c693821786360c1a050c0090de62fcc0738217090a028408380090dd6067437f861f0e1e14646f040a180121bcc073811308fa12942518217090a13fc283880f17e61bac22f89611aea0c642ef82e705d2124c37b848f11be1b5c31c819b11ee0214331852501421bfc26d84cc891f0f2401180210516083c38583bd0a9a1a8c35285470d3a123a249c7031691123e2de870d07921c0c57488df0a62173420183ac842f17844b0414d8a6600642984113891e053400481130de6085c249870900463052249c0ab0012345c4a48d270dd9085e0558216891f123c2498708891f053400481130de61c0c073848f033a202408181070a4a003c04283191a6a0e1c14186528f1b1874386448f8012044c37986ff091e35d437d4785817e2f423a2ca7903361492247c00902261bcc394848f17e61c42394c00906860d6c1ac886b0e1e2634376448f80ca01bc036848f10de002408986f301ce053430f870f0e521bb423b84ed09ce1b842938045060e0c2c18d81cf0dee082418b82250a8218842ef870d0b8e17f2394c06f00da019409a898d0dfa0dbc485448f8012044c37980e7029a20cc51386ff0a0a1bac24784cd8c3e1c3a247c8e50629053600481130de6124c384814d0156130c23b86f11066134c51386ff0e1e1414210c61f0dd5016621086e10b2a01620a6c0e702061464403411981ca06240814113803a007c08c86fb029a303c089414d801205343788023003a007c0bf84cd0a42149427e8437091e1c2449f839b07c20e8438044cd82fe00240a686f109aa1ca4376421790461bea08cc009029a1bc400e801f042e0c7408c8e1102fe06ac05586ed09aa008c00f894913ce148210bc2ef001205343788023003a007c4368217022602ac6c186ed10b6135427e8949091e1c2210bc00900ae0534378806d00ca05fc0d8800905de360c708831f0dee21b410b870f0c3a24cc386421780120bbc6c18e11063e1bdc011801d003e134c26685210a4a1c0427e843707c2123c1cd893f0e110536037806d00ca0074004801f0e8a035c10b8e1102261bdc18e817f10da06c423b84ed02a6139c0a687850dc2149c0228b8d1a321bf23c2c9550df107ce3c280750b2a07ca3c2c06509d6264448e86e08e8b1bec16e82f5003a007c05581131c221bec03680650e8a06c43bbc3210ebf272c37b4745803a)) (q (ReplayFast.packedGroup 6 0x33a41f944058872135c292439d8a56002a02bc0570d7a1c7420287b7193a1ce41ce82f319e2015c35e871d073a0bcc20287b71342327439c84ef03d636843b5439d873a02ac20286bd0f6e268402b871d193a1ce41788ea90c5221442e1856d0fb622fa1cec4050d7a1edc4d080570e3a327439c84ef05ea0bec16f8795073a07ac3b5470d9b261e9235ec833080a015c39687210e5e37dc6b4871b10621c4c2778355073a18342c08716880b015c35e84050e1a1cbc38787170e4235a45c9470f8e1e26ac62583868e1f1c844d584c709ae1eea386c833080b015c35e87b90f561c742f2826b1a8226ac14a84c7081e10145c488468d7b015c386874b0e261cf46a086bc8e1b314c65d872e857f021c3498187057d1c2e0f28c3482eb039c623408f811e05d40ac47098af6324462e4095904a076c00a8b89012a033c30284dd1c5d1c0e2a78cc08e03137c4e2421383ea084c10c8c888dff07d418d83088dfb0aac73543378a6214cc30283371476006426f88c48df706bc66a46f986860c1a1cbc49f072d0b0e0f58e8284e30c844ca40098586149c138812b00111bde0e3800a8dc3086409e46d789320a4a364c49908e51ace12d8c148d6316bc34ec99914291a660848105031a25ba2dfc88f0b7608440708a8c8b7b35ec088459187320cf409582c68ad7035c2194553805e25f22a8cccb1211026e16b809a8a9b093c06d8130871b1e8c3da854d0ada22240e381cb039a08dc19d853306da0e341c58d81046208bc01f80208a9b15b429981cf060a0e2c18d854b105e1d822a5c77911ce002a0adc31d10b90026004815a8a9300247334547801228422a2c0091aa114ee0048698878f00241e3452d8012358a078c00901e10b1e00482c68a5300243c3452780121dc2161c00905851336004873e894b002439142c580120b120bac00902e90db6004836c80ef002403b448f89be181221ec2130279059e28481670a41108605d8bde8017002400540459aee01121edc53b07b50fd66c48044878f240c02243c592ea01121e0c8db00890c8e65b80448527227c0224215842a0112109c2130089096e1e08044849716fc02242378a52011210cc54b008907ee2a6804483f3152402241f38a76086209ec5470089044e2de8044821b151402240a18a7614b2032c5270089016629d83c6804714ec2a940218a76154200fc53b078900762658e328013002402c86f1003a007c4e686fa803f002402c86f1003a13540118113003e02ac4a48709093a24dc380401f803e1ca46a48022803f002400e883110d9007600480590de2008c376801f0142007438784d315260b743818857144626cc645860505e604f42f3840d039e21ec35780211a661bda00fc009003a1c3c02c86f109a6008c07b801f163a0c540f98065002e04320f9c009003a1c3c02c86f10307134c4d9410d94561c3a032c70f09a628ac38780f70e0602740668e250cc5007e004886d0e061e6200ec0090dda008c00e80ab1046360a00ec065001221b437689070046007400f8111021a060c6e783228307008c00e801f022200244368703063e1e6437d410d8046007400f811100ae073c086831f104a1bea086c00910da1bdc19181fb06ce073c30e8ce90e1a125438585270dc213a45a78db080cb002437680590de2008c08980a100ca1c2424e8701021a0c8455486f6821b008c05081ab003a007c6078110814306ac00e8009003e1bec6c1831d0221019616e890500ca008c010875e80df089404182268043008400e887680cb1be4032806d81562fa2032c6f900b20024376802303560df42fc86f101ee0074381801f02220c8437b891b03ba0be406580b71782366c6c7806511e214846ed80ed13ca31dc14d822480cb1c0c28284ff0c761acc45940598046044c004849b0e12060c0fc870f00ca1bb41b0805880cb028437d82dd05ea0bcc0e780ab03f21c3c0c181130046126c384849f026a019441f86f880cb0024032886b157e1082032c1f307ea33ba02cc06f00da019406a81ab0c3e13bc55c8711157e1bf4428810d00b107e60c180a10df60b74011800900da007417a80ab03f21bb40d58777146d07e605086fb05ba0bcc0ed82dd05e60bd400a84cf1926136c30286010bce1c0c51841838012028437d81130046126c384886d10120b743818e948143008c0368065003a002400f80d7014221b411b8183063e044418181b103f22e3c2778e70830708dc050800910da008c02b80d70226126c384849f0e0201bc03680650dee2f74385852704961bf4183810f1b8e1bdc0c1815f02b204bc370805514d61be2125c70b0a4e00244368703027220c43878c870c3a1834386856d087e0ad42e942378142002443687030706065c376834d06ce21ac09c870e8307139c27686e081431ca427d802382260024037806d00ca008c00f86f301421c240c185e105ba0b9437d86fd04961bac11b825b10de126424b870109fa1434149870f18521bb41a68d97087a27c43e0856b02fe1a74370443d80da0194037818305ca1bf416e86fb00121bcc2f0824b046e096c437802301421c24375801f092e13f408984990e020a4c3878c290dda0d34286886d033a1e82149c4fd0012187c436819d18361e3212dc83312e61bfc149870e846f01b4032806f03060b9437e800904961bac05087090bc2) (q (ReplayFast.packedGroup 6 0x206a518c7f5044d28b65bc87f4944f079c54b4a239ad6002a3e5c7cb0ef923fe5bd8a27044a07541888a23144223fc5998adc91ff1f6c2e988ff0b9d289e511822315be2ccc56e882b0232246a511ca2116f62de44ee822903aa0a8c3b88c650ca528860168ea4943708045bd87a114360fbc1f68adf0ade087410f85cf16f204140588b4c943708141008a1b0fea18fc0c488610a421f74281881a9437115c0588b2d15ba04643d549dd96f208ac11382a3056e08043b88c610fe9168616e85a113ba0c5a4f2c0570f26170c592836710661cbc0698b4b149e170c59280570f260d9c30689e510661e4c3ab87651436252c0324a1b8f261cbc069877d114a1baa4f2c4e91ba918a602b862887a3314c3fe81910176015c3fd862902062a3c40287a706920f4430684c312ba25042ab87c709321fc440080e30d5e324417d43d18176064462987fd00ae1fec0818805021215b4641853303de076c0f5877d0b2a167468884a91d42060407087f1169a126429885cd07a21f1a4cac5ff0bbe179c2f482f50a62181424780b3081621bc6524095812a314c397409581ee133c4118825018a02cc0ed8b890eee02521fbc3f713291d5e50d87570f720c6c4f28d0f0e960d0c4c687a694371ff450d87b90eaf1d5c12c4a1b86360d6c687425990661cba098c259026127961ac831b1a1d26be1dc83a1192a26bc4af853f12d623bc1e9816d051623d42e28d448eaf28843e387570e96279450d87fc93cb27943f487570e96135430285890af61df445187fa8eaf27943f4831f01a6288c3ab87fd0c0617ac29987a7039e2e4250dca1b10621ee2511c79b0efa16243fe875786ce1d5a4f3c58b0aee279a510c9e50fd20e8451087fd0eae0d941b3877d0e9625ac2c5857709aa2842510c9e50fd20e844d984df0e961e6c75b877c94370d6c3ab4a1188ce11b422a8457018e27044f3c1d910352796666872293b71b0c6f849c997ae3014594863c91d70b9453988ea830f32440c38a850c7926f626b84c70d4d26c64888524934f01e448149a1874a14da4ccc92f18861202350cbbd055607842bf85d30b9e08ac5ca8bc10a6a10fc21d80130a160eb435086e482470c6c25041218242048c40d499587fa13d24c8cb890d69263e12d89b88bab09bc378429b8fce0d6c2ea4233841200cc25d8cf514ae077c14d82a90ee100fe01f8232930b324417185e301460bd24becc9114860bca047c12f011d231e4198b2486830d6c1a088c7067a0e2c6e24975875a1a7c357496f977200e2204c0d7114900360068409009912261dc843f184a121c244802908b6141c35ec6370c7910a621486bc92cb10a472d48478852211a385c4290e150afe21482be8f3310a43cc40958852025219bc429066d1a66214869892c710a476649518852272209cc429027124f62148ec2844310a411044638852118a116c429045924be2148eae924b10a4744491d88522ba248dc4291d2521562148854922310a456542638852098a485c4291ca1241e2148c66920b10a46e6481b8852206a481c4291be503ce21480f2805710a401541878852061a132c42904c9071621481c4902f10a440b42bd88520af2353c4290d4d23f62148c0091ef10a471e48df885226c246dc42913c9235e2148d68918b10a45d948bf885232ba459c42918d120562148814913f10a467d487788522e9a437c42919ed21862148ab490bb10a465f485b88522c12427c429148d203e2148c028fef10a462747f5885231da3f9c4291875012e214804a8fd710a45df455b8852156a3f1c42917c1081e21482068fb710a45b347d588522aba3e0c42914411eee2148aee8f5710a443043f188520fc2317c4290c5d18ee214863a8d8710a436146b588521ad2320c4290c81195e21486568ca710a432940638852018a328c4290ca11e862148a5c8d5f10a4357463d885218f23c6c42915311e1e2148aa28eef10a45184771885225ba287c429109d0e2644785bb157e080447e430f95fa2c1c21f83d307b200c452a42478ada30aa0e6c30f0a8501ae069873f039a01ac3a9886d01b60e243ca406b839a034c39f886d03ee0d8c123856d0a1e15ec3db806b0c19143e1b1886d03ee2204287424781a6073439f886d048e1edc06d87950bd6086c0da82ef0a6614c458c80190cf9091e06981cd0e7e0d8c43681f701560bbc035824715f237fa123c0db0f2a0b9410d81b50c1e2c944b58237085214c41d383ab048d073621480d30e7e0d8c055845f05de20cc6fb86f30e5e06d406d871b039a15b43b8872d0c3a1cac298896b07560e9c46b821b05ca08dc123c5331766178c0f8867f048d1dc60e6856d01a620cc37980db0ebf206438d438985ca245c11b41cd81a620cc37980db0e361d7c1c4872d039a0b3c500872a871307dc0358db0839b20cc069845f0e2a1d7c14c86f301b607dc1b1838902fe01840aa81cd04f51d7e06988330de607dc1b1850e8e7f1c5c419876a8e7b114421486d30da21a9468e86c2876707e41d9472984b601944dc8be48e470c7c60f472184b63212214c429078d0cde2bd83368e2317c474046fb83562ae22a4c57f127909c62a78270835f0c8437d409b835e026a216c0690a91015e311861d00ad09c616c8270885310a4216853e84d71f54135470f8a4a14840458c428d7b2e2474343f3959a) (ReplayFast.packedGroup 6 0x1be43bd425d84ba035423b84e709da384a12ec1ab093e126c3b6825d098613bc27384ed0ef6348c5c1877500061df444b8769068e2db41b7859097070c845b6c7750e9a2d565ee806496932944447853d1d452bce2f58ac295b71734142881492a31bdc3b346ff80062a8428086150d5e0a2c2da86a506220c4c1df82e70c6e21bc01483d48a533a442fe85870d6909fe109877b04ba1c5c13f87790af610fc62c89ad0b9a0a14294874d00662d7415b8b7907b2190432983a5073e1ad43188adf043a0c42294c2130ef61bfc18d821b01b21ccc409898d12121da213fc27f0ed20d0c29489018e9a0c6c669452984fe1da41a182130ef6097438b80330dee1ccc0c884db125a02e408385250156110418587a1120109fe4a882ef04261dec12e871707922dbc4c68733175e036423d839b0836057c294827f0b76038403f874d00660f5467c8e9d0926194c5138e4a92a3000c5a446ff8dfe002a109c25d0e2e084c3b484870c1a25443b380570ef2167c12e871705ba1e142b6843f0b9a174c1428339015625b417c811903b6282c5aa88149417067447d877102052546109876904ba1c5c243860d0792374c177825d0e2e121c306856d01560364399887b032224b40da853302060534070867c8427097438b845f05ca2dbc47587671ba225443be85f1111e16ec7518a5101c2282c29e839b073e11ec51f80ab01b2169c2d8873310f61de4109892d0e9914f614588f515620f641e9802f0a79282e12e871711d61d9c6e883c9111e3a8c1458a5116de1dac0c7873315b6036423d839b083623d40af815d156205c40d983d300f214f629e8a5492a3187c3b5818f0e6603646d8861d1b3123ae12e87170f321dac30f877d111e16ec7518a51051616fc05580fb08f60e6c1ec88f5156116fe447828b0b760384172878512da0be40db88eb0b6216fa497cd390e65121e6b98c9d1add0976505877504ba1de44b9877b090e15ec21f85cd135a0a144a8448792be0ee4636820d154a0e944978487133a03ac437497395e61df44b98b118c3e1daa4b9c25d12e62c445b5c7990ecd25ce306856d12e63072579ca0b1333000c3ba425d84ba282c3ba800311df18743be425d81ee117c3bd88ef05ba208c179801503b62b0c5c485e91332033e12e80ce93330054675877781661dda477c76701ae1dec50587751a3e257c1dc820f041a14fc23d839b0a6e14c41ea88ef11ea161c0088998941710cc4b9c0ab01ae2bca37cce1b0df21d9c4b984dd138525ce4b986f90ece02dc065863705ba2d9c50586f913861d9a5b3c5e70bd21aba529c45714a52d7e2f28b498c421df2529cdb9120d25e60078015044d1be637c874d12e625e42328a0f89ba14c45bd85fb13be241a4bcc6f90e9a25cc64588e51366005c0df809d06291be64b986f90ed620c439f831f04360bbc0558dad1bba1da417285eb14a51be618d821b12e602ac37c8733102625e237cc31b12e602ac37c84df174525ce4b98a0e9673173c5a485cc92e715ec4b94af390461d9a4b9c57512e5277e1748af292e7277c3a68b7b003a134c4b98457037d277e5b5845f16be007459c8df70ed61abc5b387790e2e2db44ef827096db38846a54b6b89a61df43bc801d1672352c4b989490d5e0e841d585e108ae1dd43b68637062607f4100820d0e9a044c1914b678bc20b9c1748eb908d52d7e5988b5e96c318843bc4b5f8efa2d7c2bd877896bf03dc310873e9673137459c4b5b8ca2328a5a7c40d080e0f625a4c08b10292cae44a847a830f35042998b2b030d2d1e1c082a500ae1de24c8c2f303b60bd430088d909ae131c4c84b458e661bde37b8d96838f071c43d4b2d8dee2132593c8ad10f52c760cb894088e713942394b17814e039c22e4b159bfa2052588c367160a0e04157883115b52c16418874695f32b6c3a44aef97621ff2486c0370c8a190c36186510ab22432216c42d03612ba660287aa86570cac2ef8330959b13145a244618be21182565c02104692b0e30084d70bfe15d446189850fed2ae6156829d0c79205e1418816956b07f4557c0dd13052a8e18d8d5895331cc445686ec952f1e6439c40098e8e1de400487a2951b116c07584849517022446d852085030a0439c4a859d161c92539c6a50d5d29a61a184fa94bb1d443988dc10eb523f647e83431d2d23f65da879491831d84403c6230ea51b7e434871d06361c522f7c8ad10d5022604485208bbb147c291819509c516de271852089070d3c1ad8794881f2f6c3898a8b0e350ef6020849f02350a6e456800a81db0a6c392407f8d1e002a015c7f906ce1e3a001cbf30a0a201c460861911d203b407585dd0bde17b41898483051614f427c851f00fe19440318e7911fa190c342840b07b200ac01a8003042101fe28288c10bde18642f6880701da23a4189828b0bba120c29e84f90a3e148c6bc83bd010206541ec840b0c761b341d084e280fb01f403f85228113022428f43bd80b61414460861914ba17742f785ed090613e41de851f0d461a9436186df081e174c2db4a5d8a0a37f252bc4c319fd291e31d86d4918731742ba82f30a6e301c4b241e383c6230a416c0e701ca20b431e4a43977634d418980e1040218c20dfce911476161c357881b148206fc5254a418c6e07540e0c2e70402070251dce9116ba14c45bd8a37874e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc58980c1033638ea060c27f0156030419b427f80061dd44b5882b08da11a408c876d075630b41e08541041a23120a3c2130ee6071c079876b0c461de430f877d0986051c39984e904fd051e05e8191097e3aec4028c9f030225c40a384430ade2bea13fc0f30ed60d6c2788d2304fe01944088900866f0c2c0e7881313ba286c599427f81e61dac31187790c3e1df42d5806484bb0b942f88afd16de223c197832d1d46294455e84b70abe06f427c8ebb0a4a066c3c3414789aa064405e8879074e0eac08481471aba01ec026864f0a66191c31b81d50071071e38b81c701e61dac18e888c842703cc3b582130ece0cdc3b6825d0ef60d6c246827f098613bc39984bd097f06444a0427f84261d9c19b876d04ba1dec079876b06b609fc2b2860c891b03cc3b584878c461de212ec25d0ed217ac243425d84ba1de41098767091a262c5a2448d81e62d7c3b5425d8cba17ac3b483370eda10fc109876704ba1c5c20c87331c52365a20cc4db12b50976079876b04ba1ccc4c68a690ed10cde109876708320f24079876b066e1dd425f84fb0e2e1234399851106361d34359859f83222f142aec9210776290c351451181e61dac27d871703220c1c182887b102602ac35981cf036a08241128811050a2f143c644bf8ece03cc3b58baf06b60d0c3bd898d0ed112f627d8716891b1d9c22f8b831099106624c8775066f000c3be8419091a1df419b849913310cde19b848d0efa084c3b384bd18421dea25ec77d00061dd435984bd11f21d3225ec0f3164e1daa19bc3c904261d9c079876b04ba1ccc0ad83370ef5123625e848d0ed112f6079876b0c3e1dec1e4821312a20cdc399448d81e61dac30f8a010ef5121e109876701e61dac4c5873316ee2cb2200c4bf02f61442109c4010ef6084c32c84010ef6084c16e8c6d07362caa109c2130efa10660798b610ed51006109877d04af03cc588421384421dec16e80f30ed6084c20084e509de13ac69180030e661dd441180bb093202ac38b82f3106a10c419081af00821da40b980770692095a200c213104602ac4c08998842708843bd82dd0eda0bcc4118213080225cc47587170ed2121c3064401906a02ac110877b01e61dac26184ef00061ccc3ba80bb0e2e126c420862306421de46b2811a84270b743b682f303ca08843bd80f30ada084c26184e509de1aac21f87330d6225042e983c5832a061440a42138ada0b743b682f303b60794411801504421dec079897304261c5c1fe80af12fa236435586930d521ac4001843f1856174c1df85530575088616e81878bca0a542ba858705e626ac4c28b9b0d5d03ce079877b0df21dcc0c388bd0ed21bdc5b5419981162442079c0f3091a15b44b584bd080212342b6819911f622f43b480f30b3e0df439f85c907de14c41d583c50b9e24bc2ae85a90abe18f44ef8a4104421d345d08766878b03cc0cc848d0ada172429883ab15be22f43b4859f06fa1cfc15a874d17421d9c0ed83c51a9a18c21e2c199056a1d3415285c90eda123425e84190ada23ec1be873f0d46194c404877507762a941e245c9833203cc45e87690b3e0df439f85c9056a1d345d08b6a8b9312f4200848d0ada066447d80f30522173c373876705ba24bc59a86530b922852497c18b070d172614582dd0d862b742628e4716e219042e446e7833212342b685cf097a100447d80f3117a1da42cf829106fa1cfc4198ba10e9a24bc104828b0a161b7437386c30c82237c566492f844a26a40e7864506161b0c0558adc897b06642e1848d1cfa1594691448d891a03cc45e8769139a35bc25e860c91df2a9440d44bd81e612344e6873309d213c46918065091a0b7407984c31c8e0664304880b0ca6386c24aca930c622dc462282f8891b12341e480f303320df439f88bd0ed21d9c6b98ba11bde1d3426184bd092a08245bd81cf03aa0c2c5ea89468c13067c71d44bd83320df439f88bd0ed22e843a68cf30e6613c425e448d891a1db22e4c6e7041a142a246c0f312d603cc1d088bd0ed2167c0cc857d091a1d342e487671bde130c23389ef19fe25045f8845708aa079c0ea818b1699172655480f28b3f35cc4e68d6e891b06642be856f01e60e841be873f117a1da45d0876705ba122c3718aa703b618fc40d8861170106663bc80f308be20cc6fb88ee81e71dcc0798779117a1da402b87670dee061e4188732820303946cf850902dd03ce2e18773091a15b430385c90b3e084c20c876d02021d9c0798733197a1c5c5a3818682031dcc24686070b92170c2cf8419125e22f43b48773091a181c2e482130b86167c20086090ada065c60489330e9a2e8438b81990a6614c40e7801912de0c2c055800b020206d43b8470f875a005c00981088b931594246c8bd0ed2341439980f30ece37bc26184e509d6065c6918c091282155c3b683870a4a201429085c90e1e13f43ba849900ca2fd424648bd917a04e43bd49d781ae0c7c1de48bd90621ccc45e84ef0706067438b897301aa39cc3b648bd90621ccc1c082e506fa1dcc419873f06260a0c6fb877d17261d9c4eb88bd0c3a2e425c9c2e51a9a0bcc5eb83831922021c31e4b918e9a0ad43bc48bb906622ec5ce863d0cc2199c580846708d2005c04e8637019a06dc4134b8f8ba6357c2e84b838ee61d9c06c81cf10bd2db637c87728b23) (ReplayFast.packedGroup 6 0x21c1314659809607ac65446279bd60302146cdf70c4e1cb4146871b11ae1c6432c88310e2613bc06c8abf07061c9c0bf88af0fb11966146871b11ae1c643138ae50e590a36313872d0c1e0df414686290e310a3632c86270e5a0d3c6fb8def1a0a139414681310de51966313872d069e37dc32c80d9158d19662b68a5e8c170ab413145c990e603022dbca15050e0caa1e8c49f0e5e0f443a545b3940e0c12142c5d3050a173211fc5b3047e1582018c3bf14aa1a8c0188b4f0d8516a62848b9d1b3e36940b7459180062c822c2c4990d6514ee29d80c08b032cfc51645798f7e134c3e245738f02398c4de88b6857b2e2c2c6857918aa0af22b2c57d0ade10fc01983d90a5e2a742e38d5b0c31158e26b8b728a7b1fd418c448987420ee65bd8a5308cd083e1dc855318e2039c106820f0911147e2bd89ac8a23075411342d385a603021a2c345018113262698d5d096b316451d44b39d6a24421afc35f018112b61d083a711890c8e1918a010e910c8e191861f0e950c8e00185f105ca086c1918a990e6a2af42dd8a1514a22c1c57e8ea31a8614042d3888b066a06f443e8cfc8647000c3a185f105ca2ab408085bb0626294475180e103fa168c2d383230e7614f41d0839f147d12ae352891c89032a3c09444598ada397a1edc34506be1e921e5c4590bc612d4240404b9062012a1c2cc230d85023639687250e3213e4389404b9cc6012c040838717ae0ab4329407d811a1492025c3db07420e7c025807d0a7e0f2c1c283a51776178c25586c30aee35fc2b043858d820e1436185e70bda138c292851f0316237c36c44ab896612b428f4385896a12bc28f426d8a022fda03ec23d00fa0fbc1c1818b033e1f346a2408d8956148a040c18b033e194a03ec23d07b60e7c13683a1070a15dc11e83db07420e7c13683850b62012c1d2853303b201f43188bbb1a6a029c611407d8da22f5c228865300fa0ab40cf8441010202321c2c6c30c760e1436e86cd055a16e42718ae10f5509b62c4889d18b22e244ed404b87b60e7c1dc895f0a7e267414586a712be0ee429f828b133a0f6c1d2839f0742012c156826d036e14cc2bb863b0d6a310c36688df0b6d09b61dc853f0516267440482bd0ca618c45dd845b1845012e4af83b90a7e0a2c4ce83db074a0e7c1c285770abe09b44048387033e012a1c2c6b511be0e121edc65f0a6d0d06262846686731cac396861d0e5d0cde233845708aa206a134c53704d20e1a17ec5430a7e0a2c55085b91a8a1b7428186c2846b162c2bb83a1142107a649285ff1616177c0f482f28397320c01a41238c16030409187810906072c11a857f183908d659280030f62260421987a908f61c741cd81011691072e03681230f02120c39c80ab05fa035c503871d10da0cdc592819100061ec42dd888f14a2042411b81cb01ba082427e80250ea60f6c11a43378e3a01b439c80c10afe06d40c881090206320c11b814d0fc5048e060805700ff18d43da406d81820ce4091806d01820cdc3d486230f860d043c1807f14b61d521a0c6230c6a1f0a19bc3370a221e0402b812306821322288c3410246188c26442b18562158a264cbe310a112f63d1838d1a090cde09184ef018203644c083370c3e188c03f84bd164a000c3f644bd897a000c52d875c875f1cbc0018726866f048c06084ef01b226043d88003164a1a8419b87528683048c06083af068213e4264878089f313bc69c44c98b022142246c82f0e9d0d0606083af145e13bc23d8623015603641a084878f16000c5844341906e0d042c08d04868318d43d141238f5e048c31187e4824703043d7812314b61d6a091c3610c6a048a045c5ab07761a941a088e10b9e022c21d880e868315cc2c28bcb17ee1aba036c06d01820d043d7875b0c461f94155843f14910d063d783610682048e09187888683188c31a87e4814b17c416e85bb065e385c30b8b0705e6029425b81e9140901b6060806d06730d841b3878106aa350c3ca406d868201b41e480d509de370c37d406d868201b4060861f0672121c24684bd8d421d92246c4ef091a036425e8a5b0e2912f600181010afe10fc61585cd0ba616bc1588a5518620f4a246c7190dfa1d3a243c3390c3e01fc3c9857f185636f219cc623164a1e3c03f84ef0f1e1cac3b080d9006607840018101153a12ec5a98283055229544a7406d80da214419c84ef187d01b603680c0868303041a0878103d6350c3ca8a4f1a090d0627780d908f60f245f38850866f1a3c436427f917e25aa12ec5531029095e017881484271b4c0c882dd100a12fc60d84c910ee11420e3c4ff1cf506e63fa8316828f2c5443140f38b562ab42ef8c13062a29dc30c40c184261dcc2c880f30ed6121c060876713961d340a382dd04261dcc079876b0b860bcc17a81cf03de076c05b80c30c7e18c438b86a90c8a0c8400187750626071c0fe876d1c4210fc1ec81b9004a2b2c1df41478efa051c12b877a838f03043b382130ee603cc3b580ab0192030c39989310e2d051e1098b6c8183084c3b9859104261dcc079876b038e187c311877d0ef2030426884c5028e09740808c2d0d0e145c2e64101831204020a3c14701e62d443b5425d8336320c57a81088183051c1098773038e03cc3b586230ef2187c3be80f706b6357412e87691bde0d042b6811d10b2)) (q (ReplayFast.packedGroup 6 0x1fe4015878f069e054a015c1d70ff200ac3a3879903ea27343f241f58f6a069c1a48329071a03c430641d783ea075c3c741f5911204b4395831f03ea0c2412a812d0e5600ac3a380d7091e1f9212ac12d0e56075c3c7826b179a069a0ebc02b0b821d1a0c7c58d16162d9a096c18f0f1e00ac3a3812d18a61fe20c7c02b0e8e075c0c787b483af069c18d8550837b09bc0604131934e0db2096c12d0f6a00ac3a38131193a1e3a0d3c1a70f1e1e8c0158747151e1e8c015874703ae095439587a3037a1fec00187ed0936268a0dec61f0379069e3d1802b0e8e06f409881d682230c8411782c7034e2254088426b8b12030212ac7a30fca06f4015874704aa1fec2f884d505ae1cac6fc878f04d618043fc426b864209aa16bc02b0e8e09d626a821b017a064457b887884d70d6c4484255837a1e8c01587470c3e075e4c687f8837b1ed40158b0482a70c7c448412d9c2a00ae015872b025a20cc3da412d82a604b43c74153837a1fe41b0802b0e560df40a982dd097a1f9406182f702a627a432e415380561cac0a987fb026a1f3441382df05ea02bc05f84611b3e320450241bd82a617e4312415380561cac0de87f902a61e3c12a87a30bd609ac0eb42558a7600ac39581530f1e06f409987f883af00ac395853b0f46209c44b8c551a82135c13a415382a61ed4096c359025a22420dec1530c1e2c92096c1bd06361e3c015872b025a28a43f2413385ba0bcc62a82f503ae02bc46c890503d104b609681bd068e0e2c1ca8889067634fc19e846f1d0a095433a812b015601dc2768d8a825b117c0de831b0f1e0df4015872b0f460b5c1b0806d164a17c42c883950fda185c751885109fa097c2778ad10b7e25fc09680ab026626046e1446f837a0c6c411878e85af1e8c3fc81bd06361e3c2f582dd0056264439542759712211a0dec7b502a700ac419872a805700ac18f8321014b1e3c3cc87b4805700ac0698c0f0f1d00ae13a87f902a61ed41b0861f0ff611bc0d581350056097c0de8399058e0b5c4ea812b014a1e8a0dec5bd014a00ec1b687a28057054c3da802b04ea11bc3fc83610c3e1fec00187ed12621f0c24d87e505ba06ac07b813501821d642de8a35142a1f34012803b06da1e8c2f88ea3160e2944145888b066a06f42af8ab104921a3454383f084eb054c3da81ab0bf209d43c7861101820d743ac85bd00761294312461184ea17764da878e84eb054c3da8ccb04e9054e3cc815308df18443c741538f321e3c09c87a3069a1772015c02b0fca199c3c7847908ee210423781531121199e01587e50f321ed46bd8c5682371e643c7402b8cce045408d80dd00821f0c1d08a350f1e1e6c0608eb70f1e00ac448466783561ed43cc878f0f36030415e8611805617766658302826322b444440f189de13942758349001604c41ff4071864201c40d380f0849b09340604231845e08c402080208bab0a2c50a405d80ba016c22886d30daa1a9436283bb0b7214fa2e0c4db19423a444d28605099e076c0f787768b5f17b457f45558baa030228ac0d7114e002a215c0830e590fbe1ab84090de902264a48add08d22c0433486670cae1b4c2288088870b039c0b7852500fa1b4c36884d709a62c5c1c243ed8e92316426b8d28875f1c4c073874286d71154580866b0d690c3e4a5853703431454060416f901a148a09dc063170903a667a8b5717a5020e09d86230c3e1cac39780e9010504ee38d861f061e1cba074c3c9051a1c740d0828d0e3a183c2e180e9075e1c540fd830f0e360d24146871d0c1e04ec12d860f06d601942e0813d03fa0c6418980dd1c3103a6146871d0c1e0ebc187871b0692161439280e902770cf442c88f3078103a62eb836d00f203a421d857d1cca0e9c41587dd0b52104409d88da81d31f342eb842b0a12367c6d2861711d205bc2f68a4b01d22dec40d41a191f2000c1be808b8b56304c405826d0776022c35486a50d2e24742e685cf08860aea041c37d0e3e10fc04188f90b5630ac13685d1101615b42b7857f0afa030436186910576021c722852481071c7c21f85c300060df4041821b0bae15540d085091b4a148a0d0c43f034200c41f6856f143900c621f8687087e358415b80310ba506861f583ef04da06842d18d611d4e0edc0fe813c810710fc00185f90f9a16bc2f680830c2217741e98531095712ac1df45dd873e0e841d286c30c761a8c32286cd077e177401a83d6810717342e8891d0d4a191c1df83d307ae0e9404180348b5f1f3421f80030c2e185428485a70b5e1acc1e983d9077e29542558c828d67185c3e68715073e0e8436186810db21c6416e8a151c0e28fa187c60f075e000c2f882e50dce117c311872b0d661c7c21f8aad14a22bf430a87cd09fa169c18787150db21c6451a8a1501ba125c1db83d3073e1b0c51f86811c0d0c3e5838afd087e0c3c1cf8aa1143a00c46b046b38c1e0ebc2f884991ae21acc38c8b8d0def1b6438a46e78be2183c1d786230e562ab45288afd160e18543e684fd0b4e29e43738a7d07811b9e392871f094e286236cc8ad0de51b061d082350a611aae30a87cd0e221ab2353c28d0e390d961b280c08d1f0aac5f746778afe29620d0c43f0cae2a843d58677183632ac0d0468794aa19045ff86b48cbf1ef45eb8381054a18f232ec1eb0181098e17283830702) (ReplayFast.packedGroup 6 0x1cc20b1c5890bf607d439b84cb09ba2c640b185e105d612241d58b9708d5122626584dd0aea206a0b1c1830e72058c2ad41f58bf6060c39c88330e2607d43988a0d1a5e1cd20fac45f1d62204426e84cb0ab21b0c36e857b141e37a42dc41838db61d240fa82950db61d240c1857b0e8d060e2b686db0e9207d42f287290e6a16242ba858705a61bb40da81bd0e6e060c58c83ab091107d63b4874b0db61d2426987290e6a18844e381f48ed31b6c3a48e2d0ed21cc43948735175e232c4a247698db61d2402e87470ecf15ec26447298db6224c3a446db8e52188c3a3458f8b1e0fc436d47298c3e1d2c2d588110c3e1d2c4f081fd0b860df4398800301160f241d08aa712d610fc01081cf0afe0f6416588ce8cc30c6c6e24527902239fc29944b391fa3562244c7cd103512166218c0d090a2e7455543eb85fe11e2122c8e5107507762e4886c817f0c6c293405d8c42009e01381910e9601743fe80bf0eca1d5c3c98d41194e1d643b78c91104e1e9a05fc05d0ffa009c0c4819b03221d2c05f879303ba17a462c85890ede1e9c12287e9003a380c07f8b030a5e089c631822b0506194a122c1910cc1077605f879317621dbc3d385eb04be1fa42698b7b1aba343474885290c7e0914695418f8f4e329c3b740df8eae1d943fa822880bb009c4f281910e95009e2e181dd00ba009c1f580df0ffa27943a584d90a4a109c6d440df80ba009c26b8525080e36a202ec18f0f26077402e87e90912037c3fe44898aae0d9418489be81bf063c3c9805d0fd215d42988e910736130c26d895908f501762e188c70ffa134c74840278b86063c3c987570eca1d9c02e88c7004e1ff426985251aba206c269848903aa12ca02ec5c3031e07743b380df0e52039c02e47298f261fa43ab8765167e041c0198911083219863a580d18b261baa02ec18f0f261d5c3b287e901be170c3b3863b0daa1abc3308769015601740198107013a1ca442180d1002a2682394c16d08a101763f885c30f8e12644c0847909861ca4292852100ba24423b4c63b0daa2a7c4958103122205bc0b6852281bf170c0c7879303ba1d9c1f886db0c761b543ab87650ffa163c4f2874b178a2d7440d80ad01c62a7c49581031222037c0b747678ece31543fe455d864e1b420b5c55d0412289a0a2c16b028907760ee85890ffa1d9e2e188c68d6f329429b40e381c602b408141e98932217a0eec18f0f261d5c4178764831f063c35b87fc831f279464e874a817f31546a08c530e96077405f883d0f4e1dbc0f48c7f1616063c3fb41dd85f620dc0ee8db68d6f350435b87588ec3049433686528eb3227c69b8b6687472e245eb8d3718aa0e8a3a6c45d0d5d1cfe419872c8e6720cc38f47178146195237ec02b0ec11bee1c08383192e021c64746f985ca391a05ac457016a11a2373c51d0ba518463088d4910d91b6616882330f2912b61d584ac8da3199c00546cd86c6002a362c61100151ace06b86f28d2f15340054691849e002a28ac03312f501ae44c806b0e7107de0fb800a8183145406043ef87de030212fca230181048e12f812280db097c03643db87b60302346cdaf01811a1e43a80c08ceb3064060440988120302335ccb3018115362a680c087e70fcc0604667951203022a3c547018119766df80c08c23229406042c1858203022dfcd19018116763cd80c08b37228c060407580ea03022ccc8850181036e06d80c08b2b2cdc06045939ad603022c6c9f50181154647380c08a7b235406045279142030225ecbb70181129645580c0891f2914060446f8a4e030220fc41f018111864cf80c08727287c06042c5858a03021c7c98701810da646480c086c7229c060436191060302027c04f01810b5616a80c084a7094c060425184a203021aec5950181093e12780c086af0da406042cb8596030213dc27b018109e613c80c080ab0154060405380a603021a9c59d018109de13b80c084fb09f406043518b2603021a5c59b01810c262cc80c085af0d4c06042d1869603020fbc1f701810b3e16780c0857f0b44060426f86ba0302135c351018109561b180c084670d5c060412d8b1233aa074c7e501d204b40fa41bf96f60e3c05a8c8b037d07d63fc81f50f6a1cac26986050b1205d6060835702e907d63fc802b0ec2075e2698e911c3e361c30289b3180a322c4b289110a5e0eac36186470a4a020401b82a10455069e40488f682eb0c745d4412d872600ac3b080e90e561f945bd812d0f6a2c9418e835b04122e343d18909199e0c1c54081cf0e8e02ac4178e411892089c03784d515ba20ac2d4890c825b00ac3b087e516f600ac3b0891705ce0ba431b89c8811f13a404740e98fca04b43fc839300561d844198b7b03a2069c0e781d5164a00ac3b08209062218dc060892110222e342da87a3130e02ac0ba878d057e03a20d3c02b0ec22dec41987b506b614cc2b6860d03ae130c2f081a683af20cc3da835b00561d8430f860d0ff6130c0808d5d08d23ad43fa8b6503ad077e0168b6283a3082440881f503a201bc5ca882d188d0746104831103be074431886a30632150c07383ba83eb08cc62341d7967e14f20a9c0b1132504b63f2812d0e8e054c2698d5d00561d845bd8e1f0992241c29781a79d6a1f020a9c02b0ec20b9450487a2825b1f9405e838e805704b439581a703ae))) (q (q (ReplayFast.packedGroup 6 0xab63ab8765054e078412f87e907922ec4112891304561ff41028323055a1fea191cbc103c220cc2bf8cd10a6a320c28583ab06f5097e3ab876506461cbc01387fb14b60c8c39780270ff61d5c3b2885304be0332191c0d7093e0c8c1f586cd0ff90fae06b81390f4e12f41688307039e2aec1f543238eae1d9452d87fb054e2ec43fe82ad93ca0a764a680cc84d301944ae41738af6137c25a41318f2629443bf40f5907a04a2078c37d064221a43a740cd81e2033439840f181e21cd414e874701ea0df4191831b096503360b98749053a1d1c2bd81310f5a0332098c1e7198d033607a80f1053a1d1c52d8baf02621d2c06682690e6d033607a80f10e6a0a743a381730e92033452d8baf15660c7438982ad0f4208142bd8c590bd60b945b788550bfa0fb432b8adf1c8631cc22d8716855b03d40788735053a1d1c0b9874914b62ebc559831d0e2615ec5ae8311144e18dc3ac417382621d2c30f80f4826303343a080f10e6a0a743a380f502622ebc5598423063a1cc438988f90006175c3a181010b0a1cec48c843f0aca1afc52a413181e21cd414e874701ea15fc098835b052a1d22098c29d0e8e15fc0788735084605ca078c0f113961cc2078c29d0e8e03d4191873702621c4c07889b5068a0d24247852d055a18921a4c36f0c4903c607a829d0e8e0c8c39b821b019a1d041a4861f0e9603c4306800b0ada10a411b413182620b743c24131826211ac1fa844882630a743a3846b01ea0c8c39b821b06fa03343a0836f06da1d2c03c8003020216bc3e682dd0262285451a874301ba038436b873b087e0ebc2be87ab0416206a235c29d0c6a1d1a224c0f5053a1d1c1918737068a0cf2214c29d0e8e03d41be80031856022a1fac29d0e8e03d41fa874b0c3e1d242bd89b518b210b42248119015e1c242144449853a1d1c07a861f0e9215ec10d837d1672168c433442d8baa1a721fac0f710b20a743a380f506461cdc10d837d019a1d043078003020223cc3a1849709220edc24c8c130e7610fc31a8553075e15b42bd874907ea01d21d7c6b1102a174a14ec42d08921cc42118735053a1d2c1d785e5019a1d04001874308d61264561873a88d70a743a5842d075e112439884230e6a0b7406687410bca3102224c0f508920e2c235448983aa206a224c449085a2acc4e5873488d70f1c14e874b00061d0c10d820912420edc2358325091221646e544898892102c29e873688d703d418e8a150e69112621683af194e1cd42118bb10e6110b62058737053a1d2c07a8349068a22743a4440b88160eba211caa301e9102e14e874b030e1cd42f885c3171234dc44e840b11961cc45c682e50d55102e14e874b030e17c407a85ff113a15b41698baf04ee08ec6fa418785be061a1ecc8270bd60ece4c28758875f03d43118748855b09344f8429d8c4203d2134c36f1091067628e83d882e720bc39840f58e7203d41e3804b02e61c4c0ce8b1f04d214cc0a681d9075e0a741568bd70ca6143c3188d3b02110ebe39c817315ae1c4a134c73902e61c4c0ce80f5078e012c066858b075e1c3c13443af81ea15dc2c583af0e961a6c3e6862e82e70f1c39c80f5019a012c39d86590e6a1d041d7817312961cc20b9c0d7093e0c7c4eb804102e610b21d7c423019a1d0439c80f5081622dc1e3804b0e7620a441785330a621cd439881ed07360ebc643855708d611243a18499076511ae066874102fe06744eb871288931494290840309fe25d21d9c0cd0e8211e405580d70e26067453143af878e1ce4298839b019a1d0407a804b0e761b2439c80f5078e012c39d853303da14c4417840b019a1d041d9849f0e260ebc0ce81070a4a100c042896e87671ce407a88290e6a14c41cd853303b207b420588b70e9203343a084750156035c30e83b30e25102e224842301ea0f1c39c80cd009614cc29883ad83da102c1d689750d3e1b2c63f84e2884703d42bf84230e8d112622487470e721ffc07a4449895e108c30e85ff0e91108e07a85890c3a1d22187c5330a6207b40ec8ca481eb108c066874108921d2457c800b0a5603d43068423019a1d0418780d70e261ce400581b5015611243a4856d061205341d9c3b30e8d0c3e224830f08462be4313430f88462be439c80cd0e820f1c6d38731171a1cdc1c7830f039e34b41cd8bd90e75112621180cd0e821124261846b0e26035c24481cf0285122621180cd0e821ce425e81390e6d11ae41987388893181439c8423019a1d042b6844901ae002c389819d0c020e1c2f58299037a1cda224c423078e239430085eb0e6e1a3448b873088472a5c39a440f80ea3a6423d43b3833a3024505434b98aa2ba2196c1cf1acd0a1e1a582d50892014c2ed83b30845075e41981d6838f071c40d41f5854a305c604405f85be0c4c108805f0b6e0a1c09285f50659060e2fa8a370a6d033606683c682c713fc5a140cd83061ce4066874908be3ac43a5861d03061ce441987130e8e07d4398816305ca1ffc1c0879906260a6439a81fd063e232c11841f583062cf439c41638e6e060c39c8bd707f61ef431e80cd0e9220cc38981630e6a3534648882482c70c7c1a7840e819b2e2c0b180cd13861cd2066c16303061ce4419871305de162430089b30bbe17a42f38a2b081a18ec00b86630af603343a3809d062e26ec104873b0b36) (ReplayFast.packedGroup 6 0x1eac000899d01dd0d2e1e8875b06fa0c8c67980a486470d2c19143e78c3a1f9a1a5c3d10eb63ac4013861d0fce36cc3ce88190b0e15d45948bd706950f464198725064616743e4416982d2222a146c8330519088e0e782231a350a4e24c81f90e42096c14984fd01ba148c083843707cd0ee6557811687471c443b0832e82bf057c06642a187020a843d5438b84661b421bdc31d0466199a1b4c4e90199029607480a4869f139c06643318e7e1eda175c2ed05d6006c31b411d8be212a470b861709fa25fc08e832f06620bb4298824310dd0cb6736853284830904121881a85ff14dc29881ed13cd0ab64da8780855715dc29942818c4616443f6427f8ae61e42109c2810ea5049623d830b07360cb206cc0d9019902163b187150426009c13f83270bca097c09281911852106426d8c9f13fe3a442bd8587055624440428d1a824b04042f2825f019a21343ad84d30c0635742b68589147a0b4c13b823b1a26179417283350f9a0494339852884ff09fc40942ab88821bfa13fc2ff039e009c2f285890c063acc3ad42138ec62dd43a9821304fe1d445ba8753131a03342f582ab0c061d6c2c986e88557188451e427f84be27c412786e884271d8c15580cd04fe1d6c2698b7d0ea2188437e8583138a02ac10942ab986e188437e427f8ec6036431086fd122a1d44109c2131095097e12f875306861d441ad87630bd6226c119426f899e31fc2c488b7107213840f6826992ea14c212fc831019a0d643a983670ec62f0c6ef82e5122a182c1c042358156034c49b80cc8427073c49a881283a739a432d41c589de22d4252842e837f2f1c06641a18986136c23a80d581aa0332068c26f0199009e068879305ba009c17a418f85ba0bdc0c88109002210840708ea10232076c04a8c910c6218e436982130c8a05bc2218038812b046416e82f70f0a09fc45f81db085a02543b881338a1e041204ac19b190625da036c19b19060422013c0950e5e03443c980270ff602ec066806d0ffa04cc3b78a010f4d01b60688793012a1cbc05d80cd0186009c3fd818f0fbe01b20c7c0d10f26025439780c30fd202ec06680ab06ae214422c83f28223074c10082f916ca260a04ac0d10f2602544e5876481b7036c066403b86da00ec2de40cf85ba0bcc5eb83fb0389025604a87fd01a21e4c067862881bf0b7424586e30a6e076c31f85310ade15f44308336819f03443c9821b01be1bf406787e9031e1f1c1d0854912d20094088418f81a21e4c10d80df0dfa010431a8111864203443c98a1503fa0da437540df819e1fa404a87fd01a21e4c4f289cd0199033e04a87fd01a21e4c16e883f0c520c8422f80d10f260b7416582f501560bcc0e781ef03b6033c06f83d10082045c55a822e81bf03443c9845f05ba02543fe8b2105ea0bcc0f781db019e033431182cb0f8e324c318868105ba0bcc0ed81cf0642086c51a8a1501ba07f40888231004a08444b4852f0859033e07b8135019d02560688793012a033444987e901aa037c3dc832103560ef43e38af3031d037e06f80d10f26025415680cc81bf0344653879281a31d5c3b280d10f8e037c0d087b9037e0e8411a83eb0e5e231c12cc03312d108d606887c7037e0e840d087b901be1d5c3b28ab7164106fe06f81a10f720d6c3f4838b004e1fec3ab876501a21f1c01980df12d20e6c0df84f9019906fe49681910156238c4a041a184b206fc12f8b6901be0d3c06887c713ca03344b5856d0c1a130c49b89ef046a02ac0d0425f81be1e9c134875704be1d920dfc7570eca037c0df87a704be09a64f28831081506fe3f480d70eae1d9406f80d10f8e0d3c18581cf037e2794066819712aa34b406f834f0616073c134840e837f037c3f487570eca1fec52d80c081bf1d5c3b287fd01be0e8c3dc418d89a60ee206fc7fd01a21f1c06f8d870fd1037e3ab87650ffa06fc3fe82ab0ff61cbc63682ab0eae1d9406887c700661fec2bd8b5d07360e941bd80ab01b2247c49580cd01ca03840c686990546037a1bdc57b108a11ea155c7570eca009c39781bf97620faa068c7570eca06fc0688aef037e03443dc87570eca0d6c155872f004e0fd2155c2ab0fd206fc27d87b885570dec06687570eca06fc06881e10f7210243fe86230ff615fc5de82ab193229945e08535040a0eac26a8a91016a353a204c75717621d921faca5b0ff50dee0df837a871713ec397437b8eae1d9406883c915de1d5c3b281e100da27943fd857f177a0aac11282050cee1a3c1158bc10a6a110c285801314360dea068c7b907d61cbc1c580cd0ede1e9c1fa80d10fd10fd601387fb0eae1d945bd8b6f11fe080450d819b005a0adc22189dd0ba601f43ed438b8f720e2c3d383eb0e5e009c3fd87570eca0fd43f480bd16f605dc5b78b41097224f432981d50f750fd63dc838b0f4e0fac39787570eca06445c685850fe22f1407380e31a8e21521c5c3f5046639541c5866487d708cc1f543f584661ff41fa83eb0fd21d5c3b2872f004e1d9c3fd4173816a05ca1fac7fd04661bac22f87570eca0f242c98409019a1cbc01387fb0af6136c20c819118da3164748843b178a25d21f5c31d0f950ab609c8db6837f0ab43ab8765037e097e59e87fa837f097c3f487570eca0fac3fe81390f4e1dbc06684df037d0fb629d80cc87d72794191c8310199)) (q (ReplayFast.packedGroup 6 0x3ac20beceb107c61d8c1f987c50e7e0fec41880d7093e0bec00187ef07ee0f440be43fb81ae127c153894d05f6000c4a5817d0fdd0fde57184bc87e70fcc39f43f595c60c2a1f9c3c91d62035c1f5c00305921fba1f1c3e307010f9e23d83e58836057a1f1c21b1d620e0c043873f063e035c3778da50c7a194c341868907c61e941838197033d0f8e4478df51d463424106855f1bce09221eec9b719850f465c687a4842f02f438041139022044a105c217041601da1acc9b9136e0d620bec6d702fa1c82024c58b09b201241cf84108123024422743ad89aa1b021cec28b11ea1ab21a6c34d0c190dde1bb878300960f1a1bbc0030f16139424c8473073620c4298834d11b90dd62f88335161a185a1b9c0db0f290dc608986e086d337641d841ff86ca2a9c3d48adf16f618342618d5d1d6a14dc1d383690f62114c4a484850546089411581ff01fe058c40d436986ca18342618369032202f41b7c52102060dae27e80dd07810da61b280170c190d9e027815e802f0da41508366801f005c007896886b70354219417984a60ff42df833b02f20f7217dc34f08ed0a0e14185d0852316942e6417d82fa0a42170c2a106b5032e17d82f301960b8440d436780ca2b4a1adc36915a506c61db825b18de1ec209ac13503610d6609a84f482af04d427b40cd82ae03320aec15d019905660ac80cc84ab0954066435786ae03320d1c1a3019906960d280cc809f013c066415582aa03320a4c149019906b60d680cc835306a406641ab835603321aac4ef01990d361aa80cc868f0d1c066434186ce0332191c3590199034e06980cc80ab015406642b989da0332150c4f1019904be09780cc825704ac066414b8296033214ec60f0c490a463078512804f186c013422d86ee009a10bc373004d082e1b8802683eb143401341b786de009a089c113004d060e310802682db187401341318c3e009a091c45f0245043622a834081df004c4b7400985a60022076c35b042d01ee0768062801b01ec00640eb86be3642031c0630f5d037e1448a74811f2e245eb808e819f1c3406640c589d619d2047cd3718aa0a82033c0c50166206a028c61f157a009a01fc08f00c600fc02880670a4228540db84951ca60202033c03f000e019c411408f904a00fa033c06300ce0df4232861d01be029202fcadd05ee14dc49386ae800f018c01f80071c1235345eb808e800f017c2e1834b00c600fc4e680eb0f4a033c4138d4d10ae001a075c063139a3802067c7a5104e2f5c6a6822c80bf018c1a5803f06fa029402f89cd019a364c3d282df104e197c6a688570c6e02a60db831280bf35340674051807e0d2c02f80510f4a018c4e680cd1b26018c7048d4d1cd2023e41283230701017e01f805106fa017c04780a500c6019c30782dd1cd2273406f848b01de02a430488fb08ca14bc17c40a985ba18f432986570c6e19b424a86d508ae02dc2628451024e03ac05440ef8baa07d2033c291004d017e1708c7a80a3018c4138d4d00a2324432f405180c6215c6a68bd7104e2734116800783b63244003866f0d261a1437d805e807f0d2c031837d0f2200fc3bf805100ce0294047c61d1d62009a033c2e506260c5441880670506302459a8c1680cf05b441988bb098a134428c83870572195c3d586691602390a028c34b0f2200fc3bf806310620b94189831506fa04c430e80a5165e01441528dfd117613141c1818b10ba1eac2f98b1880a30e1c1728313062a20c4597806711be014445d406790660e1c49782e506260c5459a820b0ba2173c28e856f06d611a42338017013a14bc0c185e280a3147443085d10ab2174a01fc34b0f2220cc1be8051019a37dc013803f129a0abc30e80a4807f20cc6fb802700a203340cb834b0f220df430e80a5007e24cc3a7403f807e15b40318051019a135405a887f00a7086c0da8533029a19f201fc06310661c6404780ef00ce014406684d506fa0d2c3c88df7004e0b5c30e80a5163a1e0c69081970a4a01d41fb803f158a014c14e82991afa118443f40a196f61fd44d4403f870e10dc14c8d7d0b9622a451c824f014214cc0fd81cf007e04341f140ef86961e4416b88331bee009c26683e4811f0d2c3c882d7106637dc034c0ef004d0146419834b0f220d546fb8027124601441ba808e80a320cc6fb802706961e4438c806900a2151443283551d56018c41987190a8a0d2c3c8837d09e236340558add069a15b42cb80a5055e24bc43183c6869b20cc6fb802706961e441be861d014a15fc11e87830a62111c56c406980ee13342b8405190660d2c3c8806900a2019c09588b11bee1334013406990660d540348df7004e1334047cd530675014603b8051009e018c419834b0f220d541be8df7004e0e74562841d011e1e2c05589490c3a0294157857f0dce0e1a1a5c34b00c5075e15a81d68697134c3008c55171626cc2ef85e7081a0e0c1c086c306260a0c040432399ce2ae2135c26b0199067e1a680cc80c70df40cf80a500c63ac401383c700960f9c137c5891d6e14cc45b8c5504de0eb20cfc7ff00c70df441983d1064602941a580cd00c61f9c09c8db480c736cc03140ef849a22e2031c3570eb60ad43928eb10f3a20f43c480d3171a0b944978387033e05dc18a80630dca2e3c21f843b15562d2c32b86690ca2190c1158adf006e) (q (ReplayFast.packedGroup 6 0x4f65678780811f068c178408981122a6c047808901ee0cc2047c0891066023a09ac03304ca041a04ecc590a4a3a441f18530811f022407b821318a61e045d8898d0845007626d81910a4a3a4405e8943042e388c00e8b4112210226044808f0ec61c5404e825f01ae0c2c0e7883904be035c707409d813a023c3cc874e807b035424f81a3007a0d1a047c09d0112023c39681571062035c09a81e11296117c032814f028504d609e8c87026a1e945c6806482af272c3c8408f811e027209ec25501ae11dc24f847b12a6043c02a83b0826b07dc25e409d8112084c3db871d0ea617044c687810f2a2ec406b82d10c210226044809c8227076c256409d8ea60d2c3b14089811205fc04e815712aa018c0bf8007066218ac08981350f4a0e1c41882e5171a223c0bb82b3062a07f445d81930af207e409e825b0fde2dec0d34135822605fc09a81a909aa05ea0abc09d03ae018a09ac2d107aa1c1c09a409d80c6055c15e408988d6055c031862b0b86098c03181d7031a0a9c0f08bc1044a2dec10282a716760e1c0c588df01021fd44308d35013a02220c6c18d0f4a2e341e34193874214dc10e821f033a0e1a0c6c11305aa13540cb817b8a4a10dc26a8b7b016a065c2e18193070e0a640bd87c5031a15b420385db088a07e435c8bbb122d06362988b5d074e2b220bdc9ef07420874608415780c6084c3a987b70c56137c0ab8113176222643ca86d91c46063405a8b7b1d220e843d4817b09be105a0bdc069050e08b4013817b0a790a1e162807708960a1c03281f915a6176c254856d16ba206a235c063000e0af6235878084c71d8c15e82630ea220c416ac25507aa036c16a80cd01a61bca047cc05011d11ae4e6821288cb04a43bf434386860cea230c25501b2189a22dc78b06ca0c7c66b44598742331208ec45702390d1e135834688af232c18f822984aa08a2218c4310f01115647e844f910e0c2a224ce230b12357429885331d2217f41d581d90bd2206a223c57b05de21b402982e901c20c5221cc869183d10c62bd8e8303b607bc4ca42178af6085a217c0bd13c50dce0698869060501ae436806b06e510a61ae8aec884b04e438d44238db2108619385b2883f1ec45aa87a8883b02ec4b64411819225b2207c0d90d890fce40c8e8e824b036409240619d3601821f5c3a11d6d0f5612a834780d20d1c03b42f182be01a41a382f0834706a40d1807704d601a2022c34f00890dfe0d681a500d201da066c04f02be033409784f30d22107a095c1ab01a20e64237812b0d220cfa1b4c2fb121e127c1b4402d81f600b21bbc0d3060d0d6e080800304660a542b6835b06ee02ac49680d886ef0404119847b09860c2c0e78eb5153a1bbc09d435b80660e6c20d8cf907aa09f40e7849283731eac40d80e1167d044e2d1811280ab0ae402a815e805b00b445981b8869b080440d434981ce0c5a0cfc19f060d075e0eb8380868f08b4135812b06790bd66268a15102e0e02178c04f00ed0b0610489790c6638dc351429183221482146c57f12d509c614c82af0e061fe2114c0d3060507ae3b180f703d600cc13281cf03ca07840f381d50f221e843b8822902ee234c335822303220362132c03301c203940738227092610943fa41eb81ce1fbc06e87c502d61b5a0d7c76301ee2cfc0168195035e089a0cac0e701ba082452186a3032906be3b181cf03c219aa0cac7ef0dae0efc6b087c482fb195c59f802d01c218e41008510809310e4024413784662b8c181400f8f22003c3db87bd10162f5c132400f8f221f140be87a5104e0b7417a800f192606bc0c28195026e16dc13241af887e01f440281db1922206c48e829082fb1e442e18635068a0d2416d4117868633b2038c2f901560c8402080030fde127408b80dd130607f4138829c8077027c01d882505ba1edc0f582cb039e0bd4038872d017610c406740eb81d6013c1b682da80e31f1410d87b713360c8438181fb0ff2000c045403b813e1edc0388e4f074223b4396853701560324178832103d606ac07582cb073210c401d87a480e30b741798071035e11f40f783c90fce05f43968d4103b618fc35483bf05ea154c08087f3142a0c543e6828b01f618541ea85ed10dd06be1e487e702fa1cb46ba87ee82fb208c05583ea80e31f9c1e4809f0f6e0b74411883f05e602ac0e784310f4a05f41ed872d00061fbc24d81af00e201dc160841b08f105f616e82f303b62b9c6a08c910c7205f44b087ee82fb11f416e8ae7120600bc3e68cf9073e21da060c3470731027e060809f023b1e643c8409f81823ac40be87990f060fcc146856d0612027c1bb811d0efd0a363c1828d0f16141455f877f06b60d541a6435b832e148c1ad843712aa012c4a6874f0532186410c8a02851b20c4146435b86fa06fc16b80c50986139452b85210a4a0ffc21c855700ca0dfc550428d86aa0d6c14643f386fa2bc20bec17d05190f8e2018974837f0f8c03a417d9d620fcc24f8831037d03060be80c110623ac406c834106aa11ec2b3860c881723d432086b51562381429240c18182102c75843f786aa0fda205c37d070620cc0bf89d70d4d10261aa80d913010ff606c8306818303040be43fb81b2372418540c181820a321fbc60d07c70c2457840c181823ac400183e30ad60fce418835487c729ac3ae40c18182) (ReplayFast.packedGroup 6 0x25a40ed8c910c5a247432181ca806f01ac419803680d700dc011806b10620474396406b806e008c035808700560b3c0498089011e20c422f81390ada32a40e78759130a17ac07f871a811f00ac0498831011d043e2fd83b31049023e044856d08ae1e64047408988be043c0448719119633ac09e408988be043c6758088821f317430285ff03de135c26385e704d1024e01582cf012620c4087811b02731c64465813c8237161c418856d15e6230c38d81cf01fd043e4188457012615b4015808f0236050a047c2cf02721dfc047826b05720d3c5628253021d050e67f814281ff09ac07f827c82872f5c17a4093812633ac1f9409399d6115c40c860509861e64047c0d50efe09ac047408780c6001c050856d0aea161c465802b059e2df46c3808708ae095438d827d009e0f52043c4d3032e25342928c55033101ae01b802300d6021c22f87990e32232c049413d88be2a1421240938af6273c542875e810f15ec050406b810e15ec050806b139e022622b80930f0501ae2bd89cf08ae035409c8c590a3e1dfc044818b00d502865c58062810f15ec5bf89c718da3a0c2ff84d7098e07bc2f38975087e15ec2e982a50af631646288b8901031b0c040838280d73144427403780461edc01b806b0142021c465888108be03dc23084db0322263461484191d221e541c7886d015608dc0de81090ada04f42998011013904f62028441079e0bf2043c037010e1eda08dc5fb158502863db8023006e111c3db8023006e021e3c08087014100662bd8c590a6214cc748801912ea027421d819b0312025e56d85d2810f1e046298e9a80d7008c10d806316fe01ac0c880bd09a6042432480131a9501ae03188930f020954465806b061500de10d871d006e018c04388cb0871021e3db87810b82021c3c0871d006e018c0508881005609ac04b82b9069e2b4c2528351021f09e407fc04f068d02863db83d90f29025e13580d5011d021e38e803700c61edc21887810af61c7440c879501aa024c3d489ad0112021c16e842d11b6059418a409381aa127c72e408984d62504261808e806f1edc2698b7f005600dc2cd89bb0f5100de3c088930f6d008e0448023006e025c04987df0ea5025e0118753006e1e643a7825f01ee157201bc0230ea6022401b80930e2a18d43a7825f0afe0abc4a680d314bd024e0b686fc806f008c3a98089012620c438a835706aa03543068369006d024e01187531062008c3a980890e2a00fc0698aea806f0d4c2144023811200dc0118a5b163e2c92030c1e1017a14dc1d384d5128606445a08add055626c2011c03701ee02240118b23027a046a011c03714de00dc044802300c206440498365012e1ec405084c30c1a15b451285330a62073c1cd830b08e602ac24c892b0f5102860c889410f5212646138bea812f06444028bc508be200407180970c1a15b45ae85330a62073c65285150615025e22f84c3116a25042ab881b12ea075429b4093883a1e02030c35706aa18342b68acf07f61e02011c03700c6008c0c88805017a250c71f84d515ba040c3d487b1052203745ce84fd0e7a0f02011c089006e03dc031805f0f02170c1ab809308fa3454011806105c2181c04b85570142073c185886d02aa094413d40a18312066c29b8aa70a660e9c10385c70b5a08ac3d580ff15b901861ab80610c1a15b4512853303ea073c26081490615025e3ee805f0f022dec26182e1128214946ae85210aae1ea4221809703aa088c19b852f1215025e21b85370a660e6c2e285cb0a7e08ac1db8ce48127022401b806301ee170c25187b10142008c4d780590f52025c26182a107ba24fc22680930721025e1ab85c300c219d4661809708990286031805f0f020d5c07b80a102fe01842618607129229b40ff40a180be1e041ab8b7b0fba058c050860d0ada2d7408782230a65043e22985cf0ba610fc22186950a2e141c6ae8b4c8143130c17086071aba155c24481fe80bf07944fc80c315be134402f404d81ee0c9c4ec81dd0f0100de01b804d1b560224050804d03c217e41a08a5b02860d5406c83390c1a15b41fe8535073611d424f810f07cd050e0b680a48143013401b8089023600fc22f86a0809b00dc044804d00c602844188365081d0286044804d00c600dc0508cf3023705b408d40a182860d5c1aa80c50c1a05b42b6835d0142046a0a1c7990e31028615a80d5135a02840f28ac50f06127c17d40a1946614d2026c0370112117c0b680a5056a25340268089014204f619385468143022402680d30d99013601b845f007d00de044814f02861c74044813d009a00dc031404d81120d9406b80c5179e243c5ec847915a6126c20f403782da1ed426a80b516f600dc0ea86310c6e1914026852f021a2472026c64f09aa1c145bd80b512d614c41d3804d028a18f415180a0828b13540c281450d8d00de26a816d0f6a1c145bd80b50e3a0d9401b856d0c1a14dc1cd89ef0f522b7c29381570f62127412d8065131e2b4c34b84130f2a0f8437c80251461055e1d38a4d038d00de26a8b7b016a14dc1d38adf13de1c145ae86311036191401b82270fea140c363413d8f0207940ab8063027a15b40bd82d701e905ee0f2860d164a22d4293806482af032426a8966828702240a1814f905e15fc59241438e3a02240a1835701a62eb20a1c9cb0f01))))) (q (q (q (ReplayFast.packedGroup 6 0x12c37e857f0112024c01587c5025a001c1be803e8143126c70640938056001c04480a10afe18d43c18791135a245452d812d05321dfc07881ab0125028604681e1014220e43c840a1811a07842588d2d0f89024e0db80c0811b060c37e402b812615fc417802b01121d8c096802b011a097c049857f000e0df401b4093811a001c0498131030604b43fc4093800e060c19184fb01d10236015808d0afe18d4246408d80961772015c3c9000e086c015804b0dfa02340508093126a073c09687230fcd024e2bf84d50a6607640f68531101602d41d387050c621a8c32986c70126140c1dd88ee81430a6c003408d8436012c37e8635000e00ac044812d0f21022609880068097060c003402b8642086c1be81ab03061bf42bf8131004600ac01fc323006f27cc1b9402b8c6a1e445bf8788804703541de4007804600dc003803f009600ac1e387a9087e15fc31a8533039e0764024853112d60ac42e685d3050a018c2d2826701121c740c8807d10de1eac056811f027d02263c08871183d012e01f8007006e008c01583c70792086c03f804b0e3901fe2bf81910a6607642988805056201fc18780ef1ce901fe2568ac0809718d43c08871009615fc26a8533039e076429884ad19ba11a2015c03f000e00dc015812d0f6d012e1cb8062807f20c4003402b8112008a003c037000e00fc0258781164a0d042bf802b00c60d541fd402b800e00fc592802b0e3a00dc011808d126a07640f6828d0afe0ac410d87a9036202843b8807e814307ec14f85a3087a21b2046c57f0e3a086c299896b03b207b4158880b0fc601fe0398c630c8a194c01c8b7880e70464099404b807e001c01b816d00fd00fe00380370046086c01f816d0dfa15fc025835501b23072029cb5b0a61012e10d816d0dfa0abc2bf834100c624bc1e3853310c6073c40e8adc807f00ac00380370046086c0b686fd0c6a02ca015c007004600ac01f834119b100fe01b82ad0057001c011802b0682034c466402b800e00dc011821b007e0d5406a802b0dfa18d411e8e730f0500ae0b68007806e0234003873f0b1200ac02583c90142117c137404b8096036402588b718ea3ada025c06307d61cca015c9b50ae5001e0468023006e001c0618397011a02e4011803700a600ac003831f01a6030c0cf87a50f8a0c0402583c300e60dc2061c0b9004600dc046800700c6034c06187c519920c7c138838081870c7c22c40b9804600dc046800701a60c7c2c487d6800f001c22f827f0cb20f1a046c023006e1edc6538781011a03642c4881908a902363db85890141014e01b802300a6023405c87df0e5902e631a80b30afe02843ef8cdb027902ce3ef8718811b014c01b857f0f6e1c741618781011a036440c88fd14bd023603184d30891014e01b80230ffe1edc161878119b2280447e4037804600dc029808982da00aa02cc06d01de14c2029c05310620162043c8cb061901660298833006e0d5c02985f900460f1c02c808708be0d543cc860d1a160232043c80b06ae086c031803f05de0fb438d82e5111e0c5410688bb09861314268860d0ada14cc4b5814d03e2231433c8e430c5d016601b80590046115c01f805280b30d5c1aa860d06ba15b406280d514cd014e01b8b250166016468a8191100a022403180370046086c04c878100a61e5417280870f62083c1a48d1701c6083405c867d0d6d021e1b288cb0436021c3d48499061602ac0818a6301ba130c32e81f50f65014e3c0836511960e3c4368179015622d4081860d01c215b402940b380b2345401b808900c6008c10d835706aa18342b68a250a6212a41cd890f015601b44058119102a218a043c9411836130c27e860d0ada2894043897e813302ec0c74087887e03dc42c8497076e2dbc2e9828504b90166044803700461c740618087078e023c3c0821b00c60b7440580590f2a209c64981ef03b6324434980b30a620264652843b09b2174c38282ba81330f2c4ab85a510dd0166047878108fa01642e185f906520b5c06280df0f52127c02080990ada071403a40998a6614c40e7839b07c211cc22680990b322b4a06fc2dd07961f4c4ab895f15ce0e7c2d2820d07e21fac2fb85e2816715bc2be891d0fd638d2043c71d0186008c01b808f0f02022403187b109360b741e3880b13da083406f8795104e208c0f780ab016610cc23c8c91116a0e6c34585570a6209242be891d0242021a06fc0230112018c01b82d7011e1e0416e849b10da15340fa8bfa818700dc044806306ae0d5406a860d0ada397c5124089806e008c04480c3032213545f680bd1a2e06043ee82911c661ea408187b10e7a13f40d889f681873a6c3ca82e512c2030c3c08e9b0f2a2dbc1b2821b1a2a202c06f8113015621b456e882b0e7a14ac170860d0ada051a089c78106ca03fe465830a81bf0e844b5810d12d215bc2be802f0f5503261d0843f021a25a41e9802f077e2954352891d0509030e10d809581860252044c03700461c7404780890f01024e5ce850711e1023e1b28cd881130f1c04484d5019211a4236811305f102261e3821b05ba122c0358e9b0f2a353441281db0c7e02242298e430bc621842fa8a37127d022616e848b1a9a20940ed863f0d523244369880b077614fc55280df10c21be45458451096e021e2fa833280d70e8455386e3021a) (ReplayFast.packedGroup 6 0xb400f801b000e0df4025878f0322136c4a0842f0031009e007802d003e006c003802700f900ae2bd85eb0bfa158c3d68c5916ba132466381e70056014c15189290b9e206c14482ed14f60cd2015c19b0a3a0a14029402780b615ec62c8b5d004e17ac5c682e502ee2dbc0158563135a096421f8919056e246c1d285cd14aa390c5a6847f1519009e10d80f7064a009c3bf402b8f0615ec264878918b217ac5c682e502ee2dbc2b1802b198e2cfc18b81e718e61eac3fa80a31c8501f6003801b001e007c016805b06fa01f4692405f8312017a03ec57b0bd60b945b785fd00be01f44d6843f050a17341c28c79102901f62bd8b6f0bd620843c4856305ca31643c1807d00560c5203ec80b029a14c459c85a512e9017e0cd851d012d016e0c1878e805b007c0168c53001d00b600f800f0036001c02f805b03ca209c74181830f4600b403e405b8306016c37e405f801e007c003805f18720222046c14b067d0226007801f000e006c02f805b86fa15ec5bf82dd085a1e1429981db0112016c734818916f2054460d80ef18d9022659c80890336110c6418385020d02263b8809280bf03dc046821b064900b615f82d3068e1e8a013c02d00f9007e00f800f0436006c013871913fa17044138e8e804f007c007801b000e009c26d898d08ca06dc1a28551048a21fa01ec4db02e5009e0078007003603440d5803d00961e3c2bd80890986134c02f8789009e035410581590a620e6c0d0849f09361e0c200843f13d6009a044c57b0a3617f202fc4c309a6057c06a8788807b272c00fc01f001e001c0c189cf0df9007e007801b000e007c02f81830dfa00f438a82cb00fa280438d407d81a206dc0448398807b1bf42bd8a0103561bf406880c300fa1d440db803d07321d5414c89ac80fb06ac068807c81871d6c3ce81b7091d01f624780d50046082c02a828f009e026a02fc00f000e006c00f80d100be1c9438c807d07b21c6c0db808900aa0cf419d812f04a60ffa044c0d106fd01f605588371d1d017e007801b000e0c840c18a3d1032344a016c2bf068d007e007800709a6060c4e386fc801f006c003800f0112017c03e821b003e06445e280c30fce033c05580ad035e00b40f587a5020e06dc1a1838f006608ec0e785370a6610340e08ca4819f086c54f81eb0205030e0c88bc509aa02f46ae8181153e1fd40c188ff0ff1007e11981830ff2007c05087e6805b086c0d781eb10a9007e0678b6f02ee0b945bd88ff02fa258410086d5018202c401685810fea03e400f40c1953e20ac56e87ab0ee231cc56f40a181b20fd204ccb7b02ee0e84553803303aa054c67c877110a901f600d800f0112001c039c72d063a01ca02fc00f01121d8c00d805e80e708cc60540698466030a02fc007006f08cc060401f888605ba007c01b000e022400f800f0f2203d40db834505b5003e044801f0f22001c007818301321fe2007c007003602243b182cb003e1e4439682dd006e073c0f781db03061fe400780730f8a10fc64986310d020c4c10885d50505003e02f80890f221fe4003832100360b2c00f8069001d01ce0fd899a80d3010424f822f03fa208c05583b8806f02243c880070ec6007c00d882707b611940db848f00d214b200fc0890f22006c00f81e505e60b7c067401f80be02243c880a10e5a001c0c187f905ba1e1400f8037087e01f451a80e500e501f621f80df15be28d421f80e501ce03ec07c896900fa05bc1cf8a4681bf0b743c282f9023228d4039c1db01ce038464886310da61a8c0b783bf01fa0f5a01bc7c5006e28d200fc05f01121e44050872d05ba1e1400381830ff2006c3b182cb08be202c03983c9041e00843f7801f039e076c06f80e318f203c43f98e691835037e036819b0ee204144688982803f0f2400f843f10160b743c2853705f22b7c05780df1306083443780f100f9037e06e80f91cc101ce40582dd0f0a20940ed8073015e18c432280e301e2037c083805b007103c60cd81890125038e07280f901bd01ce036819b0ee201ca06fc2dd0f0a076c03680af11b218dc3f986cf088601f4292891d1cca138a036c10301c21dc431b806d088601f448e405f80be02243f389cd0f21017e00380890f221f9c0c187f901421cb402f80948143001c00d80890f2202844e58762814306ac3c880d1091e082c50a81fd07261bd203fc0c903fa365201fc31d06460dda01bc0dd01ce1b5c3f7402b81ba039c36b878a80370f1c0038089006e0224050802b000e060c37e803f139e15fc396876300fe0c6c299843f0036073c0ec8049121217342e987a50b4a0984090832a807f001c01580a10112060c37e857f01be20e45cf81cf03b207b415886fd000e038c5bf803f010a2972071c3230e2a2e2c39280d919b6262206fc32301871d8c060c31b19d902e62a78239004a337408440a18056001c04489b50e321e442c48839039e07840ec81ed0e9e060c37e82b1007f1bf4298800710161f8c5bf809302c206245bc82c7007e00941e483cd0042326c2a140939a6a194a01fc09d020e135c077402b800e0224015803783c2296c41c81830ff100ae0448093000e0df4015876304be16240968036805702240038093063a00ac02586fd0afe00fc21f8533039e25ac2e98299046207f44af80b3025a1f9c05087ee81670df41918372807f)) (q (ReplayFast.packedGroup 6 0x1bf4009888101120f2403d80790c461cb43c8896b17da08cc465856d0dea09f413b81c9009e010c1b0407b802601ec3118791046a1652044c0130dfa022403c86230d0e1e4203cc01311021bf400387b70f021a9c1b28309119609f403c830b02aa1832044c07b0c461f142cd879080f71edc04787808033001c758801911821d8a00cc013000e3ac444086fd003225ac2b6807b0112393c04b408981ee001c55381cf0742043449c8003002601ec19080d103560e6413e827700ae013c11d8a3506da05a43d285f116b1006600c82dd13f6015c3964019800e3ac40448321012601042a78e9f00ae0062049c6230f8902260038eb100f7015c3db40618b5e206a024cc2d0c2900f62e1829c80470c840114013800e227401e8013078d011e329863d0c621a0c10883108027004c003857f185500f60098a5b000e000c04f80130077022c1e340238356008a00bc0c103121e32009c03b007a004c074845f0dfa078400387f9002e1cac0ef8047032201ec00386fd0e56000c09a87ed0b0a1f0a023c6fd01d203641aa800302021fb420480e30f85005e0098007013e1ed43fc803d02b603a2009c03b008e005c0308013009202141e3807b83c206440038c9f178a01ea042c6230ec501f631187e68093004c00b8061000e027c02380631cda1d4c0ef804880f72f0441785370b161abc4ba8b53125a080c62f4049800e064400181350f62167c14987a88027018401e8047002e004c16c831b0322001c0018c9f0c4601ec3d285f11bea090c66480b90f8a0124044407b8636045a009c007013e1edc023801700c200f41e380070322327c001807b0026113a012cb4b03d1004e0038191193e000c3d880630156040c084886d01c200940da82ff002618c403e87a910de00bc2bb85ed047e216a03ec39b0792153c24c83e9194a10dc401407b800e120c2f882e50b7637d42f18e1701c2090c22e865505fe1abc1d4863880c300f4023806100f60f1c003800300fa021438a407d83c2082429b8d2d124201f448940858ec6056c3ad407b807a011c003809f00c61edc353806581ae001c00187b1093611e41cd893b1971018601e804700f6018414d80070e5a000c18087ee80c3001c04f803d008e01ec3db86a702463362023c047002e018403c4047807601942158065002e00f404286230ec607840238bc1000e000c04e83c6810b0c7416c829b075a070a032c00708be3ac4032889d0f6d0196003845f1d62005c032808500c21d4a042c01704ea019203cc0bd10f20eac0424065807a001c22f8eb1002e0eb43d484d50d4e019466c8e6d0ea6011c5e08a110736000c04e87b103f2096c051849d06b21e541ef85d91bdd0196003845f1d62005c01e8483000e17c45d2804716320bfc1d582411be900fe06980d90e49005e01d8007007a005c07b8079064600fc31187e701b2000c3f780b301be040404981df0b0a01943e28c8701c700cc249894e81bf001c00187ef01ee14dc1cd847909320c1c3e284bb004d024e0138092807f00fc1e340b3839e07840138302807f00fc0598017007a01e419180f703a2009c183403f8166005c01e8079064603dc01f81cf03c2009c182403f8dea06d40558add000e011c080803e8167188c03cc017000e027c01e87b7068203dc21080070202000c3d8834101ee02cc03180d906aa102423d87a90736106c0ae815f02e205fc0d9807912761e545288ea3111e1f34145840a816702cc68a40c394a20dac2dd40b381660d0422740b3800e011c08080ab10da2b740da803f03da02cc06185ed0b621852061c63b103619c40938a94816717c41728b190b7609041ba403f800e0aac718863b103619c454a89df0be2049a00bc017007e025e311872c807f00f401f80168127316c1814017800e027c01e87b70d4e0d0466c87531cda000c3d882ab0126018c02380970ada02740518795002e37ba051c1771d461f34356409d954e248416083bb15ba29ca04bc34119b20cb2049c3550ad50226357863b05d6178c32a8717014e040a042c19109aa02f4324407d844e0eec15480131a6101c665d800680bb3274353403d807600f202dc295000d012e2d88560807b26d401e40478b1610d201ec78f000e1e4404f86230f0100ee44e800680570b740f187c0803f001c00187ef01562a9c5bd80b71382363c3e287cd08ce12741d3834d0b41006e01d87628033001c55380710f89003e31186fc800f001c00d800f0032007c01e802b09b606445e280470af6085c025404789b6225c119805d0f4606dc2a5402b803e00f4007800700360064023823300562d2c663402b8156036408c8a130de2036c3ce8b8d005600cc4cb864c808f007c003801b003208cc02e80e901b20c2c00d8007003e01740238018807b007c07b800700360064119800f0bf2009c66f402d81b236b2013c31b0109007e003801b003208cc007802709b600b400f88970e3606dc2a881830e5615ec01e85330e4a073c359830a803f060c00f831d046629c4663402d80360064003837d0dbe0e2a013c00f003600640038233004e15ec01689c70986134c0928724805b0c744f98228804f006c00c80070306007e0ba872a803b007438a872501b2165200ec813016500660078007003e00b401384db032200645e2801d00ba1e3c2bd804b9282027200cc00f004e) (ReplayFast.packedGroup 6 0x2e003801d000a003c1be8533020202740f781db085a01b405786310d021aea004c00506aa001c00e800f002603441be801515fa2c1c59c85ab00160364016859508f629441ca800907c9002e0038013160e2bf459c85a70b56000c52884fd0a02002c3ea82570091005600a87510efe03640764015816e2a0a008c00506aa004c06888dc80171e2c39087828013001c27e85050e421d72002c01d004e0014004879105ba1e1400581e500562cfc0ca806e8017009c00280090f22006c0034009802603440504005803a00145c480b309ae131c00380030bca005c31d86af0d3e1a9400f80230bc60b9c174863700120e9401480150a6d00260038003002e0eec38781cd0a6e00440834005803a0024005800480472c5c38b8102803f312c00340058166131c26b80070006179400b805b0aea185c35785190d3e1a941df80050e1e154c37f40058d6a19fc00385e50c2e001429b8011002b00540844005800e179400b80130a6e07c400281bb147d002e11080068013001c00e800300120824408816b144e0c445a985b10166075426384d71035002600e89cb0112004c005800901b23492005c0070202004c751888f0b7629440bb87cd040203844b184630aea28140f3853280130df400e89cb0112001c001801300121e8c3bf879f05a602cc261898106b61e5a004c01d01ee022410d801300120ae4022400981a20df4004801f034a06b4011807706da0e34125824d052e0854005401f81a2007c3628324804f007407b801301a2005c01d875b007a1e2401384a0807b005c3f38007030e00843ce403b802e1f9c00e80f7000e040400187e106fa004c044803b041205ac4088cf5079216d409d8dfd094e13f41fc403b802e1f9c044800700061f8405984c709ae00843ce82e51d46030c44780a3073a1efc100855f074a0302011c0d1034a06b4237836d00ee093404682788043005c0098da2803b0f1c0098007003a0084311872b157a3a3a010c3c7003a001c00980d106fa005c0d5804d0086000c3c489d10eb601044f083210c46123c55e808b03fa1e741e4836d0042013c1da809a803b001c009801700461cb401d801d00f61c6201dc023078e004c5c68e8e80470f1c01d80070026005c0d580d5007e0074001803d00460b743b187ef0642126c40f81148047001c2f280130356034406a805505ba178c3e880511a06008c6894051800e000c00b84c313fe3a442c383150f9a029c3a6403f878e00ec1e380d5002603441be89d1171a184404a403b8026034400b80070e4a06ac01d88f913a22e343f287890f3a0b4c01f831d025603341b6404d86aa004c06881ab01aa057c6e180d506aa39ca024c43f07ae25a41df839f14e5010e00b8013007e0d8c378403d81aa1d3c3c58023059100ee003803d0081007e06880790731005e01d84d5000e117c758801f0086005c00c80030f6201244a18191017a1ea42cf836e8093001c22f8eb1003e000c3d88043002e006401d84d50b5210443c08b7b016a004c05287b706121a9c1c48a610f2a18fc6f786a9009a1ea41dd892100910136021800708be3ac400f8017003200ec208878109aa086c11a8e6f13dd012612d81f9093a0d6201dc0130086001c22f8eb1003e1edc1ab80170032086c02686a700761e040698610803f117c02180170032007c208805108be005c024405188be005c0218019003e104406f800700061fbc0288943032202f475d859f0f8a042443c843704b607e43e740518026117c0218017003210440398790803f007c22f80170076012631180de8077117c02180171396006200fc45f0086005c00c800700061fbc00f803b0f4a0f4404c80c30f8900ee021801700261fe416980d1011d007e02180130e5a02e40d580170086001c22f801903ca0b744b689c1142e007a00bc0070b862bc401d8007002e13540c880bd0e0a25c44028167000e1f34024401780d601a400980b100fe02fc0038b07002e00ec00180510eba0324061875480ff001c583801700761d3c0018ea3111e1e2c2d185ab00fd02c60348017002602c405b85ef0ea102de08588cb0cc102c6035809580263492035c017012a00ea034c0170076010c009809500d21e4200bc00700762dec3e681010bae23fc100806b01620ba400b406b84021fd431b891d0f5900ee0718007000600ec00380b709aa1f3403580b5002610fc49b80cb13de031c2d58d9d0a81038e00380b709aa2dec38280b5149a16a42eb86bc81970e844b584ab07a500ee003800308be3ac401d40b7816e001c2f8800305ca29442dd850102d20cba05bc5c3000e2bc403580e30026020c05b886b0efe0c742e440b781b621fc18e80d3170d01ae003845f1d6202dc00182dd091601ac01d40b783ca032c17180b705ed032e00387cd15be14dc1d380ca81c7170c14e800681bf03a43c7408f81d6023c2c640c18b762c3c1ba40b98f220c74069813680c3076c0308006816726ac003409d8026001c2d5880b1671025e00983ec8127001c2d58bab0a65023e12786f481133084003407b830e3a3a03cc36706d9010637e801300f2018c3ad80070032179407b80410f12262c00e4041800e17940208ac30f7d0106031832100260b4c2a780411bd901e600c80439662001a00cc6fd00321f9c311806280331bf40038eb10032010c40387628087))) (q (q (ReplayFast.packedGroup 5 0x8600b829b00c500560088013002a1e04010821b064e0772010c007002a1a9c00880130f020d943a988cb00422c6c3c080130ea6232c00380030f620d943da888100460c24299814d0a6209dc11d81f3004a1ea41cf80270bda012a013c0050322001c64f80130d5e19ec0f881bb0151009600988cb000a06442a78ad50049008600380030f62161458d80130f6a2204184821904fa09dc0108415012100860098309000e176c2b485a30041008e00385f9002600742ab8559004322d475181bf0f2900760028191000e327c009858f084e09ca00ac01101060054009801106be00140c8801d078e08240108cf504462d4a010c007000605aa00fc7ab03720804510401d800e00140c88c9f0c46000c080878f0f16175c47c85850f061594018843f0b4e173200ac011002a1bdc38c4015802217e400380050026007408083c7002a0a6c04286fd0b56027425f8ea30ada130c03a8750803b0014003801300220f1c00a86230dfa16ac25f8ea3098611941238074802b001c001862301161bf2004c5a7001100460038005002e004c00787e70e5a1edc3c88191006e1d8c0808bc5019e02ac05681af0fea07ac18c400f80e2001600b800500c6004c003800f06ae0fda007c007000a002c14a80050016001c007810f1355003e00380050016161c2ba83c70bca003c3e68ce30101003e002801700c6004c109878101b2095407f400b800e027c3db400999060122002c0050bf2007400b80070012002c00781e512da044401588d91d6a1b3c29c87cd09c5003e00b800700061f8400e8101000a17e43c4807d01d223e42eb80210f3a294406185010b5e00c43df400b801200141aa80110016274c6188c8c80170074004800b0022003c3d68007160e17c452882e50b76140407083a2801f002c00283550c46001c00e800905021e3c52885bb0812036423d84fd01ba1f0c1cd849700660de2005c01100122b3c0088007003a0024009837d01a200141aa862300161eb4049800f0efe000c2eb810101b211dc3cf8a55093224643cb400f80260df4068800506aa188c0058011003a002403a80c501b60d74007847b0736096429a81cf071e2b143c1848709322fe2007c0d910fd002e1c680750f450026003801d000a003c00b80090eb60a6c3c48015085a0df4080809d05ba1e14299800b03b6066c0234015803a005c002829b0f12001c16e857d0ade025c3ce85f114a216ec0708a3e801300140078009002200741be85330016076c0f7819b031210b404e80468013007c003801d000a003c009801500122bf4583857d0ade184c3a287aa803f0074002800f06fa004c008800900be) (ReplayFast.packedGroup 4 0x188c47c878e8013004c0068001000e0024311874f00061e3c22d849b01e636f2006c0130002003c1f7879080130dec11980870dd1000600280170022000464e872480030044002800700ba00444e58011000e000400a801300ae1cac001835f000a00242d5808b101610fc61585d10ada0f1465a860c801300440038001002a004c02b872b00061c9c1af80050b0a1c7c21f81d3195600242b6856f123a183402486a50c8e130c1df870507a60e9401a4009887e001c00180130b9a00241d740018026004400a835f000a02ec4b680050902015c0c880bb0212040c54780170dfa2014006800100b100360028191000e201464f8013087e306c4a0802f0a12130c6168d0700e900060038005100a327c009856d0ade2474306863b0c5e191c26186710c961c142928b9d007200340008140802b001c002801519761cb200ac007000a064405d82dd05ee040c64f878501c200544028060802b001405d8191000e040c07082dd0f0a314c17b81db0c72005c64f8ea1059a18dc2f188770bda005200ec06300261e2400387e7053a0b4c00284db002e004c003898d13fe1e742b68554802b007426c853108061492008c0110bf2001c0028017002a018c3928789032201f43f28101100a327c010875b178a175c00f85a70ade17343d6843f00a5)) (q (ReplayFast.packedGroup 2 0x271c020400b802e018c0098789063a29fc00b801c801300244e580090016001c002801300060f1c006812900ae1bf42d5880b011610fc61585d10ada0f1465a8074801b001c16e801308e1002e00380051976006a004c00100121e0403280d7000a004c005898d0db21842004c001001a00241e3815b000e) (q (ReplayFast.packedGroup 1 0x1c00280130006002c00683c713a200643ad89e10b8616ac04582cb064207f4106826d185608c42b7857d039e019c17c400d8012000400284db0e16) (ReplayFast.packedGroup 0 0x1000e027c65d80048003005c00480630002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h33 h44 h48 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z919 27),Z1905,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R u7 Z1132 7),Z2183,Z3500⟩,⟨(R (R Z567 u28 28) u140 140),Z1331,(R u48 Z2385 48),Z3916⟩,⟨Z759,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2767,Z4019⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z976,(R u101 Z1941 101),(R u128 Z3299 128)⟩,⟨(R u1 Z395 1),Z1187,(R (R Z2270 u112 112) u124 124),Z3639⟩,⟨Z605,Z1437,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3949⟩,⟨Z779,(R u50 Z1726 50),(R Z2804 u114 114),Z4060⟩⟩,⟨⟨Z187,Z1028,(R u48 Z2029 48),Z3328⟩,⟨Z455,Z1209,(R (R Z2325 u105 105) u125 125),Z3701⟩,⟨(R Z674 u142 142),(R (R Z1498 u89 89) u125 125),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3971⟩,⟨(R (R Z833 u49 49) u145 145),Z1799,Z2856,Z4109⟩⟩,⟨⟨(R u7 Z315 7),Z1077,Z2124,Z3415⟩,⟨(R u27 Z496 27),(R u57 Z1244 57),Z2349,Z3822⟩,⟨Z705,Z1542,(R (R Z2722 u49 49) u181 181),Z3995⟩,⟨(R u50 Z877 50),Z1866,(R u57 Z2928 57),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z926 27),(R u37 Z1909 37),(R u128 Z3199 128)⟩,⟨(R u7 Z343 7),(R u7 Z1145 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1338 u89 89) u122 122),(R u48 Z2392 48),Z3924⟩,⟨(R u48 Z765 48),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2771 50),Z4025⟩⟩,⟨⟨Z156,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨(R Z410 u137 137),Z1194,Z2276,Z3651⟩,⟨(R Z625 u5 5),Z1447,(R u121 (R u113 Z2529 113) 121),Z3955⟩,⟨Z795,(R u50 Z1731 50),Z2810,Z4067⟩⟩,⟨⟨Z267,(R Z1046 u5 5),Z2053,Z3359⟩,⟨Z459,Z1215,(R u48 Z2333 48),Z3743⟩,⟨Z679,Z1530,Z2679,Z3978⟩,⟨(R u65 Z849 65),Z1818,Z2869,Z4114⟩⟩,⟨⟨(R u71 Z321 71),Z1089,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨(R u27 Z505 27),(R u57 (R u27 Z1251 27) 57),Z2365,Z3854⟩,⟨(R u7 Z716 7),Z1546,(R u101 Z2742 101),Z4001⟩,⟨Z881,Z1870,(R u57 Z3111 57),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z940 u3 3),(R Z1931 u166 166),Z3225⟩,⟨(R u71 Z364 71),(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3546⟩,⟨Z593,(R (R (R (R u27 Z1362 27) u28 28) u31 31) u155 155),(R Z2430 u112 112),Z3938⟩,⟨(R u48 Z771 48),(R u128 Z1647 128),Z2781,Z4032⟩⟩,⟨⟨Z160,Z1018,(R u101 (R u71 Z1997 71) 101),Z3319⟩,⟨Z444,Z1198,(R u37 Z2285 37),Z3666⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3960⟩,⟨(R Z808 u112 112),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2817,Z4071⟩⟩,⟨⟨Z288,Z1056,(R Z2061 u112 112),Z3382⟩,⟨Z465,Z1222,(R u48 Z2340 48),Z3752⟩,⟨Z685,Z1534,(R (R Z2694 u114 114) u124 124),Z3983⟩,⟨Z865,Z1831,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u71 Z330 71),Z1105,Z2161,Z3446⟩,⟨Z526,Z1296,Z2375,Z3871⟩,⟨(R u71 Z733 71),Z1588,Z2755,Z4007⟩,⟨Z885,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3118 57),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z969 u91 91),(R u101 Z1937 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1182,Z2251,Z3613⟩,⟨Z597,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u48 Z2439 48),Z3942⟩,⟨Z775,Z1653,Z2794,Z4054⟩⟩,⟨⟨(R Z164 u3 3),Z1022,(R u48 Z2022 48),Z3323⟩,⟨Z451,Z1202,(R Z2299 u173 173),Z3690⟩,⟨Z656,(R Z1494 u89 89),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3965⟩,⟨(R u1 Z817 1),Z1773,Z2830,Z4078⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1067,(R u57 Z2076 57),Z3388⟩,⟨Z485,Z1226,(R u48 Z2344 48),Z3757⟩,⟨Z701,Z1538,(R u37 Z2703 37),Z3989⟩,⟨(R u50 Z871 50),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u128 Z2899 128),Z4128⟩⟩,⟨⟨Z334,Z1126,(R (R Z2167 u105 105) u122 122),Z3488⟩,⟨Z547,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2379 u112 112),Z3902⟩,⟨(R u71 Z745 71),(R Z1600 u91 91),Z2762,Z4013⟩,⟨Z901,(R u101 Z1895 101),Z3158,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z921,(R u37 Z1906 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z340 7),(R u7 Z1135 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3501⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1335 u89 89),(R u48 Z2386 48),Z3919⟩,⟨Z761,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2768,Z4022⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z982,Z1957,(R u128 Z3305 128)⟩,⟨(R u1 Z396 1),Z1189,(R (R Z2272 u112 112) u124 124),Z3644⟩,⟨Z609,(R (R Z1442 u91 91) u124 124),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3950⟩,⟨Z785,Z1727,Z2806,Z4061⟩⟩,⟨⟨(R Z189 u66 66),Z1032,(R u48 Z2031 48),Z3351⟩,⟨Z456,Z1210,Z2329,Z3703⟩,⟨(R (R Z675 u30 30) u142 142),Z1527,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3972⟩,⟨(R u65 Z840 65),(R Z1813 u97 97),Z2859,Z4110⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1080,Z2126,Z3417⟩,⟨Z497,(R u57 Z1245 57),Z2354,Z3823⟩,⟨(R u7 Z707 7),Z1543,(R u101 Z2729 101),Z3997⟩,⟨Z878,Z1867,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4135⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u27 Z928 27),(R u37 Z1910 37),(R u128 Z3200 128)⟩,⟨(R u7 Z344 7),(R u7 Z1148 7),Z2201,Z3521⟩,⟨Z582,(R (R Z1339 u89 89) u122 122),Z2408,Z3930⟩,⟨(R u48 Z768 48),(R u128 Z1639 128),(R u50 Z2772 50),Z4026⟩⟩,⟨⟨Z157,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨Z440,Z1195,(R u37 Z2278 37),Z3661⟩,⟨Z628,(R (R (R Z1468 u30 30) u31 31) u157 157),(R u121 (R u113 Z2532 113) 121),Z3956⟩,⟨Z796,(R u50 Z1732 50),Z2811,Z4068⟩⟩,⟨⟨(R Z269 u5 5),(R Z1049 u5 5),Z2056,Z3372⟩,⟨Z460,Z1219,Z2335,Z3745⟩,⟨Z680,Z1531,Z2680,Z3979⟩,⟨(R u113 (R u65 Z853 65) 113),Z1819,Z2875,Z4115⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1098 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430⟩,⟨(R u27 Z509 27),(R u57 Z1253 57),Z2372,Z3866⟩,⟨(R u7 Z720 7),Z1581,(R u113 (R u101 Z2745 101) 113),Z4002⟩,⟨(R u50 Z882 50),(R u37 Z1875 37),(R u57 Z3112 57),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z947,(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z367 71),(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),Z3547⟩,⟨Z594,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2432 u112 112),Z3939⟩,⟨Z772,(R u128 Z1650 128),Z2783,Z4033⟩⟩,⟨⟨Z161,Z1019,(R u101 (R u71 Z1999 71) 101),Z3320⟩,⟨Z446,Z1199,(R u37 Z2287 37),Z3668⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1472 u30 30) u157 157),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3961⟩,⟨(R Z809 u112 112),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2819,Z4074⟩⟩,⟨⟨Z289,Z1058,(R u57 Z2067 57),Z3384⟩,⟨Z478,Z1223,(R u48 Z2341 48),Z3753⟩,⟨Z694,Z1535,(R (R Z2695 u114 114) u124 124),Z3984⟩,⟨Z866,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4123⟩⟩,⟨⟨(R u71 Z331 71),Z1121,(R (R Z2164 u105 105) u122 122),Z3449⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2376 u112 112),Z3896⟩,⟨(R u71 Z736 71),Z1589,Z2757,Z4008⟩,⟨Z891,(R u101 Z1889 101),(R u57 Z3123 57),Z4158⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z970,(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z386,Z1183,Z2253,Z3632⟩,⟨Z598,Z1431,(R u48 Z2444 48),Z3944⟩,⟨(R u48 Z776 48),Z1712,Z2795,Z4055⟩⟩,⟨⟨Z184,Z1023,(R u48 Z2025 48),Z3324⟩,⟨Z452,Z1203,(R u101 Z2304 101),Z3691⟩,⟨Z663,(R (R Z1495 u89 89) u125 125),Z2594,Z3968⟩,⟨(R u1 Z819 1),(R (R Z1787 u3 3) u33 33),Z2832,Z4103⟩⟩,⟨⟨(R u7 Z304 7),(R Z1072 u69 69),(R u57 Z2080 57),Z3390⟩,⟨(R (R Z490 u66 66) u73 73),Z1227,(R u48 Z2345 48),Z3816⟩,⟨Z702,Z1539,(R u37 Z2710 37),Z3990⟩,⟨(R u50 Z873 50),Z1852,Z2908,Z4129⟩⟩,⟨⟨(R u7 Z335 7),Z1127,(R (R Z2168 u105 105) u122 122),Z3491⟩,⟨Z548,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2381 u112 112),Z3904⟩,⟨(R u71 Z746 71),(R Z1604 u91 91),(R u50 Z2764 50),Z4015⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1896 101),Z3166,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u27 Z922 27),(R u37 Z1907 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z341 7),(R u7 Z1139 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1336 u89 89) u122 122),(R u48 Z2388 48),Z3920⟩,⟨(R u48 Z762 48),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2769,Z4023⟩⟩,⟨⟨Z141,(R (R (R Z992 u28 28) u52 52) u148 148),Z1958,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨(R u1 Z398 1),Z1191,(R (R Z2274 u112 112) u124 124),Z3645⟩,⟨(R Z621 u5 5),(R (R Z1444 u91 91) u124 124),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3951⟩,⟨Z787,(R u50 Z1728 50),Z2807,Z4063⟩⟩,⟨⟨Z247,Z1034,Z2034,Z3352⟩,⟨Z457,Z1212,(R u48 Z2330 48),Z3706⟩,⟨(R (R Z676 u30 30) u142 142),Z1528,(R u113 Z2636 113),Z3975⟩,⟨(R u65 Z843 65),(R Z1814 u97 97),Z2862,Z4112⟩⟩,⟨⟨(R u71 Z319 71),Z1083,Z2135,Z3424⟩,⟨(R u27 Z499 27),(R u57 (R u27 Z1248 27) 57),Z2361,Z3824⟩,⟨(R u7 Z710 7),Z1544,(R u113 (R u101 Z2732 101) 113),Z3998⟩,⟨(R u50 Z879 50),Z1868,(R u57 Z3106 57),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u27 Z932 27),(R u37 Z1911 37),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z360 u136 136),(R u71 Z1163 71),(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨Z588,(R Z1340 u122 122),Z2420,Z3932⟩,⟨Z769,(R u128 Z1641 128),Z2773,Z4029⟩⟩,⟨⟨Z158,Z1004,(R u37 (R u7 Z1974 7) 37),Z3317⟩,⟨Z441,Z1196,(R u37 Z2281 37),Z3663⟩,⟨Z629,(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3958⟩,⟨Z798,(R Z1734 u33 33),Z2813,Z4069⟩⟩,⟨⟨(R Z270 u5 5),Z1051,(R Z2058 u112 112),Z3373⟩,⟨Z461,Z1220,Z2336,Z3746⟩,⟨Z682,Z1532,Z2683,Z3980⟩,⟨(R u113 (R u65 Z856 65) 113),Z1822,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1100 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3443⟩,⟨(R u27 Z512 27),(R u57 Z1254 57),Z2373,Z3868⟩,⟨(R u7 Z723 7),Z1582,Z2753,Z4005⟩,⟨(R u50 Z883 50),(R u37 Z1876 37),(R u57 Z3116 57),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z956,(R u101 Z1935 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),(R Z2221 u123 123),Z3550⟩,⟨Z595,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R Z2433 u112 112),Z3940⟩,⟨(R u48 Z773 48),(R u128 Z1651 128),Z2788,Z4050⟩⟩,⟨⟨(R Z162 u3 3),Z1020,(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨Z447,Z1200,(R u37 Z2290 37),Z3670⟩,⟨Z652,(R (R Z1473 u31 31) u157 157),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3962⟩,⟨Z811,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2824,Z4075⟩⟩,⟨⟨Z293,Z1060,(R u57 Z2070 57),Z3385⟩,⟨Z479,Z1224,(R u48 Z2342 48),Z3754⟩,⟨Z696,Z1536,(R (R Z2699 u114 114) u124 124),Z3987⟩,⟨(R u50 Z868 50),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u128 Z2887 128),Z4124⟩⟩,⟨⟨(R u71 Z332 71),Z1123,(R Z2165 u105 105),Z3469⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2377 u112 112),Z3898⟩,⟨(R u71 Z739 71),Z1594,(R u50 Z2758 50),Z4009⟩,⟨Z892,(R u101 Z1891 101),(R u57 Z3124 57),Z4160⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z971,(R u101 Z1939 101),(R u128 Z3292 128)⟩,⟨(R u1 Z389 1),Z1184,Z2258,Z3633⟩,⟨Z599,Z1432,(R u48 Z2450 48),Z3945⟩,⟨(R u48 Z777 48),Z1723,Z2799,Z4056⟩⟩,⟨⟨Z185,Z1025,(R u48 Z2026 48),Z3325⟩,⟨Z453,Z1205,(R u101 Z2311 101),Z3694⟩,⟨Z665,(R (R Z1496 u89 89) u125 125),Z2613,Z3969⟩,⟨(R u1 Z823 1),(R (R Z1788 u3 3) u33 33),Z2837,Z4104⟩⟩,⟨⟨(R u7 Z305 7),(R Z1075 u69 69),(R Z2086 u33 33),Z3412⟩,⟨Z493,(R u57 (R u27 Z1239 27) 57),Z2346,Z3820⟩,⟨Z703,Z1540,(R u37 Z2714 37),Z3991⟩,⟨Z875,Z1858,(R u57 Z2924 57),Z4130⟩⟩,⟨⟨(R u7 Z336 7),Z1128,Z2170,Z3495⟩,⟨Z551,Z1326,Z2382,Z3908⟩,⟨(R u71 Z749 71),Z1606,(R u50 Z2765 50),Z4016⟩,⟨Z917,(R u101 Z1901 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z924,(R u37 Z1908 37),(R u128 Z3198 128)⟩,⟨(R u7 Z342 7),(R u7 Z1141 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1337 u89 89) u122 122),(R u48 Z2389 48),Z3922⟩,⟨Z764,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u50 Z2770 50),Z4024⟩⟩,⟨⟨Z155,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1962 7) 37),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨(R u1 Z402 1),Z1193,(R (R Z2275 u112 112) u124 124),Z3647⟩,⟨(R Z623 u5 5),(R (R Z1445 u91 91) u124 124),(R u121 (R u113 Z2525 113) 121),Z3952⟩,⟨Z790,(R u50 Z1729 50),Z2808,Z4064⟩⟩,⟨⟨Z264,Z1041,Z2050,Z3353⟩,⟨Z458,Z1213,(R u48 Z2332 48),Z3742⟩,⟨(R (R Z678 u30 30) u142 142),Z1529,(R Z2645 u123 123),Z3976⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1817 u97 97),Z2863,Z4113⟩⟩,⟨⟨(R u71 Z320 71),Z1088,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨(R u27 Z503 27),(R u57 (R u27 Z1250 27) 57),Z2362,Z3825⟩,⟨(R u7 Z714 7),Z1545,(R u101 Z2736 101),Z3999⟩,⟨(R u50 Z880 50),Z1869,(R u57 Z3110 57),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 Z935 27),(R u37 Z1913 37),Z3211⟩,⟨(R u71 Z362 71),(R u71 Z1167 71),(R Z2218 u105 105),Z3545⟩,⟨Z591,(R u27 Z1355 27),Z2421,Z3936⟩,⟨Z770,(R u128 Z1645 128),Z2777,Z4030⟩⟩,⟨⟨Z159,Z1017,(R u101 (R u71 Z1988 71) 101),Z3318⟩,⟨Z443,Z1197,(R u37 Z2284 37),Z3665⟩,⟨Z635,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u50 Z2560 50),Z3959⟩,⟨Z801,Z1749,Z2815,Z4070⟩⟩,⟨⟨Z287,Z1054,(R Z2059 u112 112),Z3375⟩,⟨Z462,Z1221,Z2339,Z3749⟩,⟨Z683,Z1533,Z2692,Z3981⟩,⟨Z864,Z1825,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1102 u30 30) u150 150),Z2154,Z3445⟩,⟨(R Z515 u3 3),Z1288,Z2374,Z3870⟩,⟨(R (R Z728 u31 31) u143 143),Z1583,(R u50 Z2754 50),Z4006⟩,⟨(R u50 Z884 50),(R u37 Z1885 37),(R u57 Z3117 57),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z964 u91 91),(R u101 Z1936 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1177,(R (R Z2222 u105 105) u123 123),Z3551⟩,⟨Z596,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u48 Z2437 48),Z3941⟩,⟨(R u48 Z774 48),(R u128 Z1652 128),Z2793,Z4053⟩⟩,⟨⟨(R Z163 u3 3),Z1021,Z2011,Z3322⟩,⟨Z450,Z1201,(R u37 Z2291 37),Z3689⟩,⟨Z653,Z1476,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3964⟩,⟨(R u1 Z814 1),Z1765,Z2829,Z4077⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1064,(R u57 Z2074 57),Z3386⟩,⟨Z482,Z1225,(R u48 Z2343 48),Z3756⟩,⟨Z699,Z1537,Z2700,Z3988⟩,⟨Z869,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u128 Z2896 128),Z4125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1124,(R (R Z2166 u105 105) u122 122),Z3472⟩,⟨Z546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2378 u112 112),Z3900⟩,⟨(R u71 Z742 71),Z1595,(R u50 Z2760 50),Z4012⟩,⟨Z895,(R u101 Z1892 101),Z3129,Z4161⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z973,(R u101 Z1940 101),(R u128 Z3294 128)⟩,⟨(R u1 Z392 1),Z1186,Z2264,Z3635⟩,⟨Z600,Z1434,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3948⟩,⟨(R u48 Z778 48),(R u50 Z1724 50),(R Z2802 u114 114),Z4057⟩⟩,⟨⟨Z186,Z1027,(R u48 Z2028 48),Z3327⟩,⟨Z454,Z1206,(R u101 Z2317 101),Z3696⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1497 u125 125),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3970⟩,⟨(R u1 Z828 1),(R (R Z1791 u3 3) u33 33),Z2839,Z4105⟩⟩,⟨⟨(R u7 Z314 7),Z1076,Z2117,Z3413⟩,⟨Z494,(R u57 Z1242 57),Z2348,Z3821⟩,⟨Z704,Z1541,(R u37 Z2716 37),Z3994⟩,⟨Z876,Z1865,(R u57 Z2925 57),Z4131⟩⟩,⟨⟨(R u7 Z338 7),Z1129,Z2181,Z3496⟩,⟨Z557,Z1328,(R u48 Z2383 48),Z3910⟩,⟨Z758,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R u50 Z2766 50),Z4018⟩,⟨Z918,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
