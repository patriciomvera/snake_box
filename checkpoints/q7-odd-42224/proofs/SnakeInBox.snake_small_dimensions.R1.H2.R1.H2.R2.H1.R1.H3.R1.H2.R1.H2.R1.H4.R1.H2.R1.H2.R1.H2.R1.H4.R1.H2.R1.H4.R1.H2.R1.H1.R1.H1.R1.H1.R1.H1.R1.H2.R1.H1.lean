import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2221542 : Store4 := (node (node (node (node (node (lf 286725) (lf 69823216672799) (lf 7449960547) (lf 102264782405656)) (node (lf 118209782161559) (lf 8560262142083443753096) (lf 206716307046456) (lf 118209782161559)) (node (lf 87046200935750735069642768) (lf 9076798001593970114710) (lf 3490065) (lf 87046200935750735069642768)) (node (lf 62126769446929) (lf 140202833862871) (lf 3424599) (lf 62126769446929))) (node (node (lf 253969) (lf 35738356260897) (lf 69826572574767) (lf 131953610063926)) (node (lf 972865490711134356) (lf 14832771277) (lf 16846119099) (lf 972865490711134356)) (node (lf 6644129827) (lf 136903762026649) (lf 3178785) (lf 6644129827)) (node (lf 11437260579666835947558) (lf 8302034753247350751392) (lf 3539297) (lf 11437260579666835947558))) (node (node (lf 11879587985) (lf 5167980613) (lf 13577312605488510992432) (lf 1753174)) (node (lf 121508719763613) (lf 132505178546321) (lf 17114603713) (lf 121508719763613)) (node (lf 3959775267) (lf 14967087323) (lf 3375425) (lf 3959775267)) (node (lf 94905178124558541550665770) (lf 13208364209916567371846) (lf 3342703) (lf 94905178124558541550665770))) (node (node (lf 14295441557) (lf 15436792007) (lf 2056419) (lf 14295441557)) (node (lf 12819095703) (lf 121510330671253) (lf 3350935) (lf 12819095703)) (node (lf 7449485359) (lf 121510330736797) (lf 3195211) (lf 7449485359)) (node (lf 12953559197) (lf 66527500755017) (lf 3449251) (lf 12953559197)))) (node (node (node (lf 4630585349) (lf 106115691372719) (lf 16846282987) (lf 117657945423896)) (node (lf 1253401) (lf 1794253) (lf 16712130777) (lf 1253401)) (node (lf 123705863954585) (lf 119311441764505) (lf 3227927) (lf 123705863954585)) (node (lf 16174817457) (lf 53332690051105) (lf 3178845) (lf 16174817457))) (node (node (lf 11678236816) (lf 35737953509409) (lf 13503521126143666995246) (lf 109964048269376)) (node (lf 1269787) (lf 15906611405) (lf 1720444884832075870) (lf 1269787)) (node (lf 56628540203047) (lf 136903761928345) (lf 3309863) (lf 56628540203047)) (node (lf 104465886920854) (lf 811043) (lf 3506533) (lf 104465886920854))) (node (node (lf 1269911) (lf 5704818693) (lf 16175194321) (lf 1884262)) (node (lf 2214846487) (lf 6107619411) (lf 16175079617) (lf 2214846487)) (node (lf 15704899755) (lf 53332555817045) (lf 3506497) (lf 15704899755)) (node (lf 1126004373065261226) (lf 9076870068535266394310) (lf 3457393) (lf 1126004373065261226))) (node (node (lf 14295441557) (lf 40136939708425) (lf 17114800375) (lf 14295441557)) (node (lf 35736342749209) (lf 1761367) (lf 3547567) (lf 35736342749209)) (node (lf 12819243183) (lf 53332690034775) (lf 3457357) (lf 12819243183)) (node (lf 35738356244527) (lf 66528037642313) (lf 3187075) (lf 35738356244527)))) (node (node (node (lf 1188963496839159812) (lf 105015911309471) (lf 7584194667) (lf 139648178307096)) (node (lf 18143619751945) (lf 1679437) (lf 8523833435) (lf 18143619751945)) (node (lf 123705863938193) (lf 136903762043081) (lf 3424537) (lf 123705863938193)) (node (lf 3691405347) (lf 1585320401457250336) (lf 3277151) (lf 3691405347))) (node (node (lf 3288473609) (lf 11806208975238779502624) (lf 140203907735783) (lf 117661166649416)) (node (lf 12550643867) (lf 62128917192781) (lf 17114718399) (lf 12550643867)) (node (lf 15503581351) (lf 9150593986187708924056) (lf 3522861) (lf 15503581351)) (node (lf 1107989974220062870) (lf 1603340847951921220) (lf 3457383) (lf 1107989974220062870))) (node (node (lf 1220629) (lf 14228750533) (lf 1007667) (lf 1220629)) (node (lf 4228112407) (lf 1761491) (lf 136355549806784) (lf 4228112407)) (node (lf 7315365937) (lf 53332555702301) (lf 3211591) (lf 7315365937)) (node (lf 1548349) (lf 9076870068535266164902) (lf 3359091) (lf 1548349))) (node (node (lf 47830836387863) (lf 12101532530700077023300) (lf 17114783975) (lf 47830836387863)) (node (lf 53328528777241) (lf 1540278906820018198) (lf 3326217) (lf 53328528777241)) (node (lf 16040583343) (lf 53332690001951) (lf 3375445) (lf 16040583343)) (node (lf 35738356211743) (lf 16712016103) (lf 3383707) (lf 35738356211743)))) (node (node (node (lf 13490135177) (lf 140200551833759) (lf 15906717900) (lf 1277980)) (node (lf 10330428900450345582600) (lf 6241755205) (lf 17114816747) (lf 10330428900450345582600)) (node (lf 8265006124671624773776) (lf 136904298930389) (lf 3277083) (lf 8265006124671624773776)) (node (lf 1499191) (lf 15101305049) (lf 3408225) (lf 1499191))) (node (node (lf 5436219409) (lf 12953559201) (lf 1974385) (lf 123159530176596)) (node (lf 18143888187405) (lf 62128917192721) (lf 17114800353) (lf 18143888187405)) (node (lf 1368201) (lf 6376087635) (lf 3522871) (lf 1368201)) (node (lf 66524816023577) (lf 195720318353476) (lf 3211631) (lf 66524816023577))) (node (node (lf 1243008891927830532) (lf 179227241136199) (lf 1666398938913718322) (lf 1243008891927830532)) (node (lf 10805829783) (lf 1531274456545771588) (lf 3252619) (lf 10805829783)) (node (lf 1351139265865924620) (lf 123709890978005) (lf 3408201) (lf 1351139265865924620)) (node (lf 4362575901) (lf 8121032807) (lf 3252619) (lf 4362575901))) (node (node (lf 1252047979033116695) (lf 119310502125705) (lf 16577781943) (lf 1252047979033116695)) (node (lf 35736342700049) (lf 8191327264458147414166) (lf 3244303) (lf 35736342700049)) (node (lf 62126769446959) (lf 69825364418591) (lf 3490133) (lf 62126769446959)) (node (lf 34638576148511) (lf 16175145161) (lf 3506559) (lf 34638576148511))))) (node (node (node (node (lf 17314365444) (lf 106115691405487) (lf 7181459499) (lf 105563317338136)) (node (lf 12282224791) (lf 876621) (lf 25233924152) (lf 12282224791)) (node (lf 88521357631641) (lf 123709622509781) (lf 3195157) (lf 88521357631641)) (node (lf 12953460911) (lf 1008928926708973726) (lf 3490135) (lf 12953460911))) (node (node (lf 385055) (lf 35738356228145) (lf 69826438324327) (lf 1490998)) (node (lf 972861642219094152) (lf 14832738501) (lf 2089087) (lf 972861642219094152)) (node (lf 10699552943005631823907) (lf 136904298930377) (lf 3359011) (lf 10699552943005631823907)) (node (lf 11437260579666835947542) (lf 1859683) (lf 3375461) (lf 11437260579666835947542))) (node (node (lf 14027071633) (lf 5704851525) (lf 13577312605488242360368) (lf 126458870415456)) (node (lf 8117288054694580748428) (lf 1728595) (lf 16712081633) (lf 8117288054694580748428)) (node (lf 7181131819) (lf 14832853203) (lf 3408193) (lf 7181131819)) (node (lf 94905178124558541550665754) (lf 13208364209916567371814) (lf 3375473) (lf 94905178124558541550665754))) (node (node (lf 1286293) (lf 1646665) (lf 2056403) (lf 1286293)) (node (lf 14966841503) (lf 990910679573217428) (lf 3416479) (lf 14966841503)) (node (lf 4228243495) (lf 1008927827197264028) (lf 3244363) (lf 4228243495)) (node (lf 105565801365660) (lf 8121098345) (lf 3473785) (lf 105565801365660)))) (node (node (node (lf 4630683653) (lf 106115691372703) (lf 16040943787) (lf 131951596797976)) (node (lf 18143619768341) (lf 1925325) (lf 136905708339416) (lf 18143619768341)) (node (lf 88521223381137) (lf 123709622509769) (lf 3277079) (lf 88521223381137)) (node (lf 16174686353) (lf 53332689952801) (lf 3195229) (lf 16174686353))) (node (node (lf 1187857) (lf 96716463925156082222497824) (lf 13503584177088541573166) (lf 126456722931776)) (node (lf 1270064574955225115) (lf 1712209) (lf 1720444884832075838) (lf 1270064574955225115)) (node (lf 1324087980348203042) (lf 8265118743802991411352) (lf 3326247) (lf 1324087980348203042)) (node (lf 135252682399910) (lf 15772475619) (lf 3539301) (lf 135252682399910))) (node (node (lf 1728663) (lf 11953868503918762827780) (lf 8892402629997261095088) (lf 1966192)) (node (lf 4228128799) (lf 14430150867) (lf 139654621692128) (lf 4228128799)) (node (lf 4094042155) (lf 53332555816989) (lf 3522881) (lf 4094042155)) (node (lf 1126004373065261210) (lf 9076870068535266394278) (lf 3482023) (lf 1126004373065261210))) (node (node (lf 14295474325) (lf 57729796874311) (lf 16712130791) (lf 14295474325)) (node (lf 53328528793625) (lf 1540282755446358086) (lf 3178761) (lf 53328528793625)) (node (lf 11745452199) (lf 69825498701915) (lf 3178833) (lf 11745452199)) (node (lf 35738356244511) (lf 132506789404873) (lf 3219847) (lf 35738356244511)))) (node (node (node (lf 1188989885118226436) (lf 140200551866551) (lf 893035) (lf 100066027552796)) (node (lf 10330428900450345598996) (lf 5436448837) (lf 8523833403) (lf 10330428900450345598996)) (node (lf 106113677861009) (lf 119311441666201) (lf 3490073) (lf 106113677861009)) (node (lf 3959840803) (lf 1585320401323032608) (lf 3318163) (lf 3959840803))) (node (node (lf 5435957257) (lf 11806208975238511067168) (lf 1080995317913796782) (lf 123158724870216)) (node (lf 12550660251) (lf 53331750395921) (lf 17114587327) (lf 12550660251)) (node (lf 15503646887) (lf 6376104027) (lf 3359031) (lf 15503646887)) (node (lf 35737953558553) (lf 195720318353506) (lf 3506535) (lf 35737953558553))) (node (node (lf 15944596496389) (lf 1630279) (lf 811091) (lf 15944596496389)) (node (lf 6375596055) (lf 1744981) (lf 3187075) (lf 6375596055)) (node (lf 7315267597) (lf 51132995575837) (lf 3227975) (lf 7315267597)) (node (lf 4362575931) (lf 9076870067985174806694) (lf 3391859) (lf 4362575931))) (node (node (lf 47832447000599) (lf 12101532526851584983048) (lf 17114783959) (lf 47832447000599)) (node (lf 35736342732817) (lf 1540282755446259734) (lf 3178765) (lf 35736342732817)) (node (lf 1450033) (lf 69825498701855) (lf 3391829) (lf 1450033)) (node (lf 69823350956087) (lf 15638257865) (lf 3408255) (lf 69823350956087)))) (node (node (node (lf 1946296333) (lf 9371810785588751483038) (lf 1957999) (lf 109963377180726)) (node (lf 119307817394327) (lf 7315628109) (lf 17114816731) (lf 119307817394327)) (node (lf 2886000675) (lf 123709622493337) (lf 3326235) (lf 2886000675)) (node (lf 31339772796951) (lf 15101305041) (lf 3440993) (lf 31339772796951))) (node (node (lf 82209907429036952849055752) (lf 869299194305052832) (lf 62129856946257) (lf 131955623329876)) (node (lf 85835946946058649289785356) (lf 12396716465226405969936) (lf 17114800321) (lf 85835946946058649289785356)) (node (lf 1908903) (lf 8255168603) (lf 3359035) (lf 1908903)) (node (lf 34638576115755) (lf 1892455) (lf 3244399) (lf 34638576115755))) (node (node (lf 1243039678253408260) (lf 127008023060679) (lf 2056439) (lf 1243039678253408260)) (node (lf 12819112095) (lf 1531274456545771540) (lf 3285391) (lf 12819112095)) (node (lf 1351139265865973772) (lf 121510733455517) (lf 3424585) (lf 1351139265865973772)) (node (lf 12953559227) (lf 7047274569) (lf 3375481) (lf 12953559227))) (node (node (lf 10671562903) (lf 8560226109437932765320) (lf 16577650871) (lf 10671562903)) (node (lf 53328528744465) (lf 9076798002144061571222) (lf 3260687) (lf 53328528744465)) (node (lf 4362477585) (lf 12913153249393756520478) (lf 3539285) (lf 4362477585)) (node (lf 69823216705591) (lf 16712016073) (lf 3539327) (lf 69823216705591))))) (node (node (node (node (lf 872488965) (lf 106115691405471) (lf 16040960235) (lf 109961363914776)) (node (lf 14429905047) (lf 876635) (lf 206716307046456) (lf 14429905047)) (node (lf 123705863954589) (lf 119311441764553) (lf 3227925) (lf 123705863954589)) (node (lf 16174686383) (lf 1144037465621479582) (lf 3539287) (lf 16174686383))) (node (node (lf 148437157003280) (lf 35738356162593) (lf 69826438324271) (lf 105565599039546)) (node (lf 972865490711134344) (lf 15906480325) (lf 69827243663423) (lf 972865490711134344)) (node (lf 1368103) (lf 123709622395033) (lf 3211559) (lf 1368103)) (node (lf 11437260579666835849238) (lf 843875) (lf 3391845) (lf 11437260579666835849238))) (node (node (lf 1237141) (lf 4899512325) (lf 13577312604388730732592) (lf 1835104)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 16712081601) (lf 8117414157133615939732)) (node (lf 58827831861283) (lf 14967070875) (lf 3440961) (lf 58827831861283)) (node (lf 94905178115550791936065562) (lf 13208337187768711561254) (lf 3408241) (lf 94905178115550791936065562))) (node (node (lf 1745045) (lf 44535120453701) (lf 1859795) (lf 1745045)) (node (lf 1318945) (lf 972894631594852500) (lf 3449251) (lf 1318945)) (node (lf 7449468967) (lf 995415378645057692) (lf 3260747) (lf 7449468967)) (node (lf 1564735) (lf 7584161865) (lf 3506553) (lf 1564735)))) (node (node (node (lf 1122313) (lf 140200686117047) (lf 15772442795) (lf 136349643374616)) (node (lf 31337759301653) (lf 1925339) (lf 2056315) (lf 31337759301653)) (node (lf 106113677893785) (lf 136904298930391) (lf 3375385) (lf 106113677893785)) (node (lf 1080969475564880016) (lf 1585320401457348688) (lf 3277149) (lf 1080969475564880016))) (node (node (lf 1140957193) (lf 11806208975238779568176) (lf 13503584176538450182190) (lf 1572928)) (node (lf 1270064576834289691) (lf 53331750395977) (lf 1720444884831944766) (lf 1270064576834289691)) (node (lf 1324114368627269666) (lf 9150593986187843240088) (lf 3195179) (lf 1324114368627269666)) (node (lf 135252682399894) (lf 15705358563) (lf 3359079) (lf 135252682399894))) (node (node (lf 1728667) (lf 117111747322053) (lf 1007715) (lf 2031736)) (node (lf 6375612447) (lf 14698586323) (lf 139654621561024) (lf 6375612447)) (node (lf 7315267627) (lf 53332555767885) (lf 3547567) (lf 7315267627)) (node (lf 1126003273486385306) (lf 8781695141208057757862) (lf 3506545) (lf 1126003273486385306))) (node (node (lf 1237015) (lf 44535120437257) (lf 16712130775) (lf 1237015)) (node (lf 53330676293663) (lf 12617996332616565440534) (lf 3211529) (lf 53330676293663)) (node (lf 16040452267) (lf 53332690034719) (lf 3211601) (lf 16040452267)) (node (lf 69823350956091) (lf 16175145191) (lf 3416479) (lf 69823350956091)))) (node (node (node (lf 10268844169) (lf 140200551866543) (lf 925805) (lf 102265050841116)) (node (lf 10330428896601853558792) (lf 6241787981) (lf 8255266875) (lf 10330428896601853558792)) (node (lf 123705863905425) (lf 136903762043033) (lf 3522841) (lf 123705863905425)) (node (lf 1548437) (lf 15101321437) (lf 3342687) (lf 1548437))) (node (node (lf 3288604689) (lf 11806208974138999439392) (lf 1144046262788374702) (lf 1638472)) (node (lf 981886983952629915) (lf 62128917192777) (lf 9408965512754617893054) (lf 981886983952629915)) (node (lf 126456052433063) (lf 6241869907) (lf 3424567) (lf 126456052433063)) (node (lf 66524816023607) (lf 195720049868868) (lf 3539303) (lf 66524816023607))) (node (node (lf 46731190542357) (lf 56630687899719) (lf 811059) (lf 46731190542357)) (node (lf 6375858207) (lf 46734814781461) (lf 3195139) (lf 6375858207)) (node (lf 1351112876781551628) (lf 12839366271999406604316) (lf 3342663) (lf 1351112876781551628)) (node (lf 35738222026781) (lf 1908841) (lf 3424627) (lf 35738222026781))) (node (node (lf 47832447049751) (lf 12101532530700077023240) (lf 17114783927) (lf 47832447049751)) (node (lf 53328528777233) (lf 119311441649815) (lf 3162383) (lf 53328528777233)) (node (lf 4362477615) (lf 69825364451415) (lf 3424597) (lf 4362477615)) (node (lf 69823350956079) (lf 136905372803273) (lf 3441023) (lf 69823350956079)))) (node (node (node (lf 5167620109) (lf 1581121) (lf 69826572574827) (lf 116560447045686)) (node (lf 88520954912905) (lf 100344827939109294114897932) (lf 17114816699) (lf 88520954912905)) (node (lf 3422871587) (lf 136903762026697) (lf 3391773) (lf 3422871587)) (node (lf 34638441930775) (lf 15101304993) (lf 3490145) (lf 34638441930775))) (node (node (lf 11879456909) (lf 1613893) (lf 62129856716849) (lf 1736788)) (node (lf 85837127663781805736280084) (lf 12396716473473078755344) (lf 17114734817) (lf 85837127663781805736280084)) (node (lf 15637733513) (lf 6376087579) (lf 3522875) (lf 15637733513)) (node (lf 34638576050203) (lf 61029808365639) (lf 3285391) (lf 34638576050203))) (node (node (lf 10537345173) (lf 14362935495) (lf 2023651) (lf 10537345173)) (node (lf 12819095707) (lf 1531270608053633044) (lf 3293443) (lf 12819095707)) (node (lf 3288719403) (lf 123709890928845) (lf 3490121) (lf 3288719403)) (node (lf 106115557187741) (lf 66528037642343) (lf 3408249) (lf 106115557187741))) (node (node (lf 12282175639) (lf 8560262138234951729288) (lf 2039929) (lf 12282175639)) (node (lf 53330676293657) (lf 9076770979996205891734) (lf 3293455) (lf 53330676293657)) (node (lf 7583834161) (lf 12913288357932669026334) (lf 3359063) (lf 7583834161)) (node (lf 69823216705567) (lf 7449976939) (lf 85772107743256) (lf 69823216705567))))) (node (node (node (node (lf 1409359877) (lf 140200686117051) (lf 16040943843) (lf 116558433779736)) (node (lf 118209782210711) (lf 181426532859980) (lf 206716307046456) (lf 118209782210711)) (node (lf 106113677910169) (lf 136903762043093) (lf 3211543) (lf 106113677910169)) (node (lf 12953460881) (lf 1843297) (lf 3539291) (lf 12953460881))) (node (node (lf 1433745) (lf 35738221944865) (lf 69826438291503) (lf 1523770)) (node (lf 972865490711117960) (lf 13758931085) (lf 69826438225983) (lf 972865490711117960)) (node (lf 56628540137507) (lf 136904298930329) (lf 3227943) (lf 56628540137507)) (node (lf 11437260579116744491030) (lf 876643) (lf 3457381) (lf 11437260579116744491030))) (node (node (lf 1728661) (lf 5704884293) (lf 16175194345) (lf 131956831289446)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 16711950529) (lf 8117414157133615890572)) (node (lf 10994736881380318601250) (lf 1810525) (lf 3473729) (lf 10994736881380318601250)) (node (lf 138001528627387) (lf 131407143297191) (lf 3441009) (lf 138001528627387))) (node (node (lf 10537345173) (lf 57729259987013) (lf 137455464104146) (lf 10537345173)) (node (lf 35736342749213) (lf 990909030104334484) (lf 3514795) (lf 35736342749213)) (node (lf 7449600047) (lf 1826911) (lf 3342667) (lf 7449600047)) (node (lf 35738356244535) (lf 8121032777) (lf 3539321) (lf 35738356244535)))) (node (node (node (lf 40133852274697) (lf 105015911309487) (lf 1941613) (lf 1245208)) (node (lf 31337759301641) (lf 15705260236) (lf 8523833451) (lf 31337759301641)) (node (lf 123705863938201) (lf 123709622509721) (lf 3408153) (lf 123705863938201)) (node (lf 3959873587) (lf 1585320401457348640) (lf 3211615) (lf 3959873587))) (node (node (lf 2214731785) (lf 11806208975238779568160) (lf 132507192090855) (lf 116561655005256)) (node (lf 10671595675) (lf 62127843418185) (lf 1720444884026638398) (lf 10671595675)) (node (lf 12282355879) (lf 9150593986187843141784) (lf 3391789) (lf 12282355879)) (node (lf 135252212498582) (lf 7047241797) (lf 3424615) (lf 135252212498582))) (node (node (lf 115459056910484) (lf 13691846853) (lf 1007699) (lf 2080894)) (node (lf 6375596059) (lf 1745107) (lf 139654084690112) (lf 6375596059)) (node (lf 7315365931) (lf 53332555767837) (lf 3227973) (lf 7315365931)) (node (lf 1126004372998013082) (lf 9076843046387410583718) (lf 3539313) (lf 1126004372998013082))) (node (node (lf 30238650343447) (lf 57729796874249) (lf 16712130743) (lf 30238650343447)) (node (lf 35736342732825) (lf 1540282755446358038) (lf 3227913) (lf 35736342732825)) (node (lf 12819226791) (lf 69825498701911) (lf 3342673) (lf 12819226791)) (node (lf 35738356211759) (lf 136904835915977) (lf 3359103) (lf 35738356211759)))) (node (node (node (lf 13490069641) (lf 140200551833775) (lf 893005) (lf 105563585773596)) (node (lf 10330428900450345598984) (lf 7315529805) (lf 8255135803) (lf 10330428900450345598984)) (node (lf 123708011454617) (lf 123709622493385) (lf 3195163) (lf 123708011454617)) (node (lf 1540244) (lf 15101321377) (lf 3375457) (lf 1540244))) (node (node (lf 5436088337) (lf 12953575613) (lf 1144045712696983726) (lf 117661971955796)) (node (lf 1286173) (lf 53331750363153) (lf 17114800369) (lf 1286173)) (node (lf 1450151) (lf 8255152219) (lf 3506487) (lf 1450151)) (node (lf 66524279136281) (lf 195720318304324) (lf 3162479) (lf 66524279136281))) (node (node (lf 46730922074117) (lf 179227241021511) (lf 679987) (lf 46730922074117)) (node (lf 10805829787) (lf 51132995510293) (lf 3227907) (lf 10805829787)) (node (lf 1351139265865973802) (lf 12839352759550854397980) (lf 3375433) (lf 1351139265865973802)) (node (lf 4094124061) (lf 7584161895) (lf 3539315) (lf 4094124061))) (node (node (lf 1252047977422454807) (lf 12101532530700077006856) (lf 16577781975) (lf 1252047977422454807)) (node (lf 53330676293661) (lf 9076798002144061571270) (lf 3211535) (lf 53330676293661)) (node (lf 7583703087) (lf 52232909938719) (lf 3473749) (lf 7583703087)) (node (lf 69823350956063) (lf 16712081641) (lf 3473791) (lf 69823350956063)))) (node (node (node (lf 9887797112474236461060) (lf 35738356260913) (lf 69826572574823) (lf 117659958689846)) (node (lf 720660063086346376) (lf 14027432133) (lf 16846250171) (lf 720660063086346376)) (node (lf 3422904355) (lf 119311307448473) (lf 3522845) (lf 3422904355)) (node (lf 34638307680279) (lf 15101206689) (lf 3514795) (lf 34638307680279))) (node (node (lf 10805715081) (lf 46734412161093) (lf 13577312605488510992464) (lf 123159664394326)) (node (lf 103914654638235) (lf 132506252353737) (lf 17114734785) (lf 103914654638235)) (node (lf 127555161342088) (lf 104576584825608357357961242) (lf 3350935) (lf 127555161342088)) (node (lf 67624193450027) (lf 61029808136231) (lf 3309935) (lf 67624193450027))) (node (node (lf 1253525) (lf 15436677319) (lf 2023635) (lf 1253525)) (node (lf 14966579355) (lf 1531274456545656852) (lf 3326211) (lf 14966579355)) (node (lf 3288719399) (lf 123709890928797) (lf 3162443) (lf 3288719399)) (node (lf 12685107357) (lf 62129454243913) (lf 3424633) (lf 12685107357))) (node (node (lf 14429659287) (lf 8560262142083443769480) (lf 25233924200) (lf 14429659287)) (node (lf 53330676293649) (lf 9076798002144061472918) (lf 3326223) (lf 53330676293649)) (node (lf 7583703057) (lf 12913288357382577635358) (lf 3408215) (lf 7583703057)) (node (lf 69823216672815) (lf 7315742763) (lf 100065759117336) (lf 69823216672815))))))
set_option maxRecDepth 524288 in
private def p2221542 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x176626e855304ad175e1d283c48bab0dac1b986a68ba70cf405545cb882a1c522e4c0250b7e10a22dbc2b10d4d16c623282f68b3f1904188863489ff13fc12c43ff82fa111201dc01b056e00ea059c4e10b290186030807d0166027c1ff8593802a00a22c5c2f905f611dc12f445d85520a9417340b3859e01ec059804e879b0f3422e83d08a7f11e434644df8a7e137a295c53f0a55146e29f851a89e314fc27840258b260092001c5930005149e2ec85268a13176428445058bb214122a9c5d90aa5161e2f586ea89ab17ac26a45838bd6162a281c5eb0a0513d62f484f48a9b17a42db45318a9a14c227ec5e109f9156e2f0855a89f317b427c403b8b3e00ea2b4c59f0b0515762cf855c853b172c14e45238b961722280c5cb0b61048e2f8812288b3175c22c44fd8baa116227cc5d308b10cfe2c3833e853b15a414e41238a46048a01dc5010075009627e802489eb13d401244dd89f20092001c4dd0005137e26f80028ccf0fe43a3439f87b2199a021c043073d1bd60c786f48e9305b43a4476b88ee096c1e446a5858a01cc177427d84b609f227dc4fb00490a1e1bd82870d4a163a26ac4d500051da612182728ecf0d9c25a46cf8bc6169c1dc453d8a9a14f229dc5f10a75010602086ce8ecb02140d645d18be217422b0c287085215842f585b88ec717bc2ed476186ce0bda043c47b010e06b23afc08105f11d7600c80a68eb70f7423f437586f20dd4353475985aa0b6217fc2ff004914861c6826505d50bfe27a85e90a410be617c845f05fd16f623b825b05fd13ee2de84fa86cb02dc1b2473d858a1cf424142d588a60b541da475780fe0bea3aac2c505b51d4e03e809e8d97106c255434386860d0417b469188361a42104c20b041200a20c3c1870d951d4610b821900511d3e2af85da8e9b113c16c474b858a0bc23a4c40b02911d1e0c58745802e04fa3a1c2c906d20baa2a7c5d90a9d1d061f1847e8e7f006409f45df8bbe17842e344ef8bb213ba39ec67d05b11cee23884310791159e2b382868e7311bc0d646758e6619d411743f589160fd4267416f812e19b411a40db835e06b40b780da8e6f04e40d446c38d86177a13ec01904f91cd622782da89b301bc26c471984861c62399c07303451cc612a83c48a2b03c41c945118bc21442274c4e90a291cbe0be81b90a9513de27b80248e5b0954395c3a507811ca603581968e4f0aec012856b0bd213d2392c66b04611c8e09981aa8e4303dc2a5471f88fe1974333471d808a065a2b9c2b50725138e2b984e30e37177424245a5810a06ba0eac1d50b49158e2b182868b4b03bc11745738ae6169435f4719874a0ec238bc3fb0652122a38ac24307ca0ee2389c0fd01251c461a7870c8d7f1afc1da470f848615e2386c24305bd1c2e04081ac8acb0f8424244db850e136c2b24709890e024c2f285138b3e144a115c1af035601b40f28093045619b633685108d030424340457d810206ba2afc5f10af910262048466830b061401444d389a6157c1434707883e0dbc257470583021c0e15c8444880309841f9825c87fb0ff420083b08e03037c1a283848dff0b1417746fd84e600cc13846fb874a0f0a37cc49303811bde22884ac8aeb17842ba439f81b20e7a37ac1fb03451bce1a382e68de3107c21f46ef88f606b2376c25b06011bae2b082868dd3074c31346e7836a1b52372c1e503e6072c102c49d0c9d080e10182048dc70dbc25646e187460ed236fc21303590ffe097820f0351051e0aa815b07fe051a355c063032d16b622283c50d5616b236ec185027d1b6e1d286d9876a169427185dd08fd1b5e12d847705f91b5611a84e58a8a13942ef84828a97152c11a46798cf20ed2369c46b08da09821cfc39f02311b461d283d90769081610280288d9b04bc36646cf82d2036e06d80288d9b08240d4451f89d2147a32ec65d0b491b2e0c180288d931714363c5ed0b49075e0eb86268d8b09fc13e829f04a11b0e1c984e50b3515e616282dc8a97152c2bc84808d830d3c16f45178bd6145a297c5ed0a5d1abe03286ae8d7f114c16e46bd80be065a35dc3930d3f1a7c2b946b98cfa0b7a296c5eb0a5919f633485dc8a3b19f428e46b78b4a138c2e284448d6b0f6424046b3857e09fa358c3dd09011abe167804e8d5b17bc2cb46ab8be2170a354c1fb09591a9e012828709ee1a962f585608d470d7c171459d8b3e1672350c32109151a7e2f685988d3b0b2c17e469b8bde170a34cc065032d16be2f085ae8a7313a429c4697869e03dc1c745ef8be217ba34ac5e10bbd1a4e1b7838e8d230d9c254468f8bea14d62f085348d1b04cc0d583cf07a20eac0b884348d170bbc344c5f50b0317842c042cd859a119a343c2cb05ed1a160308683859e0b8a340c115005117462e884588cff009400984f50bd213aa27fc55509c3009427084fe8af313a42f344e789ce15e233ec5ed0a8519ee29985da8cf3168c33bc5f10b5919d62a085338be214ca339c4850ce308bc337c5df0cdb17842a244d98006009426a85eb09ed135e00184d909ad169e2e585a68cd713a42a546698bda15ca333c3a507651996001828709ae17642b14663874a0f64330c4810cbf177427185a5076519762f685dc8cb70fb4099813e8cb30f0c32bc4550341195603a837103e2194e1778457034519461a58369071d) (q (ReplayFast.packedGroup 6 0xaac0d78579047a2062345c1ed0c8f189c2c0c1df0d550a5626183230f4a188213cc8070c81083e307882308de1fc43838641041e08a632584b70c9d08461c785970b32157c33486ff011a1d52107c64b07f61e94191864504f20eec279836f07f611bc3fc817304c620b431e8223045205d40bd820f027204bc10885f90ad2167437f8391071e01c414a872684230dbc34684af0c4e106c2c082c10052084404187388b03112c13d8251854a0942107c36f08de06bc0d5866700da020c37f80290b02083c2fa868d0c4d09e61b7846f0ff205cc1fd863d058a191c32481330cb61a2c13c841b0799191e41886468e0f0fec41187a5064611bc3f88173087220c424a85ae886b0b1421a45af82fa18b221ac36f086a107c092868a892b11bc25d871d0c8a193c3208649024a10d620f8435092a16bc03685f5035a0794383483187f611bc2458133027e09e4417c171079920b631684c50c9520ae124867e9047183c258c8271046183c31e831d07f6122c236846908be20a434c83470c82188c316864f098e07840ed86450c32189c1b780f1092612c2414c06505c5208e30783fb1052209c245846d1046131c31648298c1e0c8c1888823104f06cc311482385a618b425d88228d3f0b141b7834f01e21a7a411c64f0c8218f43228623058a0dbc0d986a50c5a15fc33486eb104318643e8c1e10d551f361d283d707651a3e3e8838e8b670dbc2af85ef0dfe067437145198a32122a0d3c07303f6069c34786e28a330c8c26744b183f61ab224ac36f083e10d42d985af0ad217d43e682ee834f063c0fd81a6886b0e941eb83c2881313ec28c86a7015612540e14171835605c425881af00962084204843490430eac0d584b108690bd609987f505ea06ba135c133035606bc07083f10916011404281970e3a208c410813f104e1fd4135821a904f09e412e426b87e204cc0d7807d010a1c740d58045032e208c410813f009603840e3820f08ce00a41d1801704ba1fd429f841b0986186432781ab03ca06bc036860f0c8a190431a80f106de12bc2f985f90d8e15a42ce82f3072209ac412c2650769208e10981e2904304cc0d581af01c2061404283f10a7e09741f784ce8f9f1f9c1c6478988d61e222f5c25506de1f3c22684530bd51e860da848303e61e821e8c47707e6096c1e8466185ba114c1d8445588aa19823cdc3a70f35036605380d90145207e09984790355207621783ab0ed5206e21783ab0795206609c827a805f00cc0178390902f005c13d4815860e122a409c173027d204607e8234901f0d1c3fd480d88ae0bc2356c4ad0d5a0e3a351c06b0d45202e04a880980ae1352403c46d0fe120162f785e0818b01240624803845a08d43e181ef01fe1a9a400c37106d21a9a3ffc46f0f7d1ff60fa81f70d4d1fee11e82e68ff30fec3fbc31d09151076210841d0d4d1bc615a83df0de11fd61f883d0843712c40b8821a8fe701e404b47d18fa216623f8c3110f7d1fbe2ce852105b11cae1eb841f0e551cb620f872c8fdb06d4240413d827a02923e4c7c905e51fae15a83908fd3011417e47d58546094229bc5370a6a15a42fa87d48d3f1bac34f838e8d1706ac0d781e500da1a2c25744f384c20c4412f401f89ea13cc00f478987e2122a11fc34d047e1e243f3c69f05b11f7624787dc8fcb15542a984e10eee108425747e3858a0baa3f0c6f703411f7e0fa817904651f7624886a68b6f019c0cb42b9857216da3edc0730e66115c17747d98cee0f023ebc7930a82157c2f787d585de113c37147d3882a11023e8c66905b51f3e1e085b30b5e15a42fa82eb0f9b113c3d446bb856a0154078834f0d751d1e1a782b501ee1d1a3e5c0f101251f262b485b28e8f0e4c3a384448f8f0b8c151824e8f8b01b41b3858a8f8707c43e0c0ed045d1efe1fd848a8f7b08c43ddc4450a46151a3dcc46d060e1a1a0b5c16b0291062e05881ca830b062c0c247b78926189a3d9c3fb0c6a090c1f88649074a0fdc32587b307aa131c25c862d0c9e107c20a817d0eda0ec23dac5530ac51ece02a864501e20d3c1fb83fb0c9618d415a86bb8d761c322cfc7550e1a167a3d8c2bf05011ebe22884aa8f5b158c1bb84dc8f57064426a461583c2185234dc4a90d3610fa3d4c36f09511e9e1d8845305b11e96237848a8f4707ec0c7868d0d1e1cca3d0c76309591e7e06480d3071d07e60c7806f03f11e7622983c48f37158c1d484d68f33064c0e2479780de024a212c42509551bb623b86ec8f2b03e426e41f983f2068a3c9c0fd045d1e4603681ac8f071e0c16d83558f0e0d523c7c349071d1e361b6838e8f170a5414982de8f130ac41a6838c8f0f0b6c14c82dc86ab136c2c683548b131e0c27a84fb0b1216441bd82c50af20b6c14c83548f0b0dec3c1c2c706660b6a066c0cb019a12b20fec49306e607f23c0c2dd0492135227ec4fd0be91dfe0f684ac8efb07b42f843ef86460fba38ec1ab035e08dc38e43ef87de122a3bdc41f095110f61c8843d095d1de6163834905b507f60fe84ac89a7056c0ab801f0286134c279477783ea07dc26e47758576134c2b5477384e60ed436385588ee3124c0f686e28edf19a4375476d8d9211023a3c59d0b991bae02a834f05b51a3624986e28be3124c2f045ed847a0ed22f5c4a90d120baa2f4c349069a159a2f0c41f0955) (ReplayFast.packedGroup 6 0xca43f347f58fea18f2411c3150c810406117822d006a05d408047bb8bde1eea40ec5e50b3a1a5c30c4819824a0bb23ddc55f0cee0bac2278453095a1eec1e24815802a042c04f47fb8dfe1d3e3a78482831b12ac0c684230ba91dfe249877e8feb0bfc31387710bf2192431a856904aa1fba3f8c47902661c7214bc641052e18f23e0c1f70f811fbe1b787e28e7b17942ce85db0bde157c1b786e3059a1cf41c6848f0922095c14987b48eb319043b886268e1b090c36386690eb21c323f6c0ed071d1f9e1b782c50c3218d407b834f04861f9c1c747e986de1a3434486fe8faf0b142f985f90cd215a43f7465b801a027a2d8c2730dfa00422d4c49d0315041e0898107005110b603f80a2800710b400185be872f061432d42f9870612d209ec32706c2020440387a504be0be41cb813d0b510946128844a88030fc41fd825e87970f4c20083ca879f0c2c1f9825b0b620f3a3e5c4bd0c951cee1f5873a8f8f127423347bd80a2024a3ddc12503ca06a23d8c4fd0c9d1e760be88108ef716541bf436187e21e92186c64d0c8a0c34320435b8c7a18641b0835b051d1dce1f8846b0d4114de1b785368d931284364843e8edf06d40f3822c8edb03f43974555836e1cca26fc4df0aa91d8616780468eaf0f8c3f6473184aa0baa14bc36f0dfd0a1e2478491052e0a1a396c3a902451c8e03682f28e3b01f40d7471989ca08b2385c47b0e151c0607f84e08d6f090c36845a3831e168a355c2430d9e1212348c6c709411a3e0dc868b81de1b52330c1b90459197e2c3817502f613da2f5c5dd0d8e0e7a2ebc3e5056a1ada2d7c1370fee09722d6c323061a09722cfc59f0f9916ae33b85ef0e561dec12987608b5311bc2be45a78cba1b422d2c13b0c91168e0fd81a08b43197c23f459f883e1db22bdc3d908fd15de12186608a33062411d44f3804a16fa273c2d10ead0bfe033870682030bfc08044d385961fa402344b3802a027a17ac3f105e909ae23c826a837711dc0dd44b186de1f5a0b8c47902e1069e24981a6807703d401d44a987ae1cb2250c3db0e31125623587f487df11ac1f7448988f61692180c47b060111a61f5881c88b7116c0c54459864a1ec21dac7330a72116216ec255058a0e941ed8243076a168c2d4855f0aba139c178827305ba01b40068051014511761fd80190d89010e00c80a704fe010c051443780e61f2a152c66d01250a7e234864e838f074434c41bf874a0f6c1d94177882a05dc22040878412021c014413b87be107c2f5408d898a183c0468294826f11b440a408f87b6175a046c08d0c1e130c26283f7008a00f43d2832b08de09741fb84c30c9e191432086350c5a0dbc07e80650d320b3c09b81df0d16189c09d868d092619242fc86ad04aa0f6c1d28569068e1fec047413b826606fc1e6413788de0fdc13581e3059e04ec0e382e7049e0a2c152829f026d071e0e3836282770a34250813a838f0a2c22e82a1026f0eb423381c7035604bc09b84370895023623783f7102a18f4237860f09861314022803d0c9e191431680fd05a202140d781ad0266079412f830106ce1c04027805100c618641a786ad089e0232180c2d1010a0c0217ac46f05ea122a213c2b701fe0e4a176c3db074a1cc2047c2f3011e1dca166c36f0dc6113c17540e1835e03840d5422981fa0ad43de413b875a0b32022c0450c1d011e3e382e4808b011c01e82ed04520fc425c84bb08d204ec0d781ab03ca01140cb81d1084d0bb625d8294808f12ec01e8229008e0a5631181b30c59011e234848b097212ec17681af035607940238085032e09740e88295084f16bc31686350c8a192407e8231056a0f7c20a87ba85db12e4234813309e60bb4195808505a21ce4259830085db12ec25c8133024a0c1c2d786350c8a192432082b504aa0f7c1d284150b59011e25c846900ca011c022806306561ce413584b309e60c02114c4a304510a5625b8469026620ba13cc79d05e1086e09981ae841f08f4155800d04f506fe0d581af01c2086a0ddc25b0ed61a4417b418d83ea109c255408d81ee0d3c347403d8c1e00f40c683fb096211bc04684390946146425883fb0f4a0c8c23787f9011a201c0dd81e1046e09ac0d6806d0c8a18f40ed862709261904324836f083e1bfc34484a883770fec258846f0f4a0c8c04688070d5609ac24a418d8c5a05a625d864e808307ec346403d836600f424487f90c7900f640386410366023410782790b42188c38e80fd08d21efc1628439052a065c0e8876f03be189c2bb803d0c921f341d285a30b5619ac298823102ae06ec0df85d0807b02dc07e83fb058a0874099883102e206bc0d583cd02d201040c6806d00920794129802b007a030c11883470a82150c2cf82d90abe14bc02b824705da0da426945778af615dc33585a704621f340f287230c911dbe30c826b0dd619242bb85a70f990a5603180450c321ce40ec81e505291c7620a808c8e0f077c0cb45a184f213f625c8644891311bc311429581fa0b14118876f0a8509e6046821d08720fec413846f0a3108462498771031e13f2046c82d0452183c1fd81b3011a1e94311408d87f606cc14a864504f20c74244863d041e06cc31180fd06de08441a786190d16023433582310b0b0744355408d858a03f41b783fb0af616142d086ff05d60e44036808d04a6))) (q (ReplayFast.packedGroup 6 0xd82204c5e10ec61d6a1b0c03906c218d2079c1d901e610221fac3bb04c218d41ec8325003211fc1db85db100a192a09ec3f5027910260bd823087eb0f840d4413d827a19321dbc3f90d650d86192835580321eea09ec60f007211bc193813d0f7e190416e863486230b1439842f588fe0a5e2ee86c70b9507f60be82968353090c36d419587e20d842d6853e827307cc31180390c1e1af40f2819500fa06a409c812f03f90a5e20a859e83fb1a0404f4039807219120c6c0f909ed054e2ce8572817b03f402a834f0179048e0f986228073128c10e82d300b200e41aa860f01fa054c3138493024607b40e987930a8215142a4853b0bde14442ce87590ee207f431583110c6a0a5c1a6818d031e07040e181430a350636255841b095a03f431182f50c92108c0c684db001e142c3f9429783da124c3c985410bde12ac20d80fd0a92167431584ad03fa14ec29981230726109c156818d0c920bd4311818f0b460594204415389460874169805900720d5430785810c32054c251821d05a600e402c83550c1e07940f9862308de06b403685810c320154389850d0abe021414b4355807a023431a85d70c950c46236831107e90bee34486f685070b4404282fa80730a0c01c42ff854a183a141c283054b06e4326428380b2183a01cc059007207940f981ed0c9a188c31384830bb6157c03c8641052e0dbc036881d035a077c22d407988f61d9201cc60f01fa193424187c50bb6179c2ee85e50bde19ac27486c70b3a20dc119862b02fa05d40a88039083a01e201cc2db007109b603982a5046502fe228844f05fe06843c380bf095d07561aa873482470d3c02a81ed01fa048c0ea4153869e015407e87a1024705ac2a4859d01fa054c091416b8a8a1524288859d106202620a9c373047e1ab42cc86690e6905262068148829710340b54123872618ac2a085430a8a17bc334851101320b7c39a878b02450016002801e817b076411a851d0179048e1368153084901e6091848f074e12b41d9837307ce01e2091c34d0baa10f203cc3b705ae092433f8098807300e407e82330f260e3c1b78393047e18ac24185db0bce17742748669084a0a0c149878b05b2015c22b844f08a612ac0b084dd056619fc0a5850909ae025c091812700f1109615d856d0ad6161c27a848f084900ce3608099001200ca20ec7c502a2198a1c4c163078500ce16f8393013200cc3c5826d0576004c278856e8683145c27b415389560d0425640bb82a602ea158c34d05620e4a1a0c37308390bfe227848f0f050ae63e1865f1005016632780590c890306092881280b3016431640bf82ca1f7202cc059017e01a41a082b906421dcc13080c108be010e0cb804700860b8a060c7f50d41010e00c83fb0086030405342b98c461934320836f057203dc30c82ff10690d06034830905960b9417183890546065c06083630682162a201c1b50f890e2603484cd014d084600c83fb0711016631e862d00b20ca410843ff88da1efa194c3fb00320ca41c4c7bf0da61b12108c0590d7a07441ff83890c820b141b7863503e6122c31387590926063c3f482110bf61f5c03a853d069e0d2437c81c30806146e055851b0bd1122e17f87e687ff02fc3114389862a11b43fa848a80b31af405f862d011207443268623036a07cc3e280f70c32077c3138835031e0e2402c407787ca105415a83fe80b307cc24185db0bde14cc2f2859d0bba19a42f3866b00ee08fc01c87a100b101de24185db0bde14cc0f9836f00ee1f8202cc1a100b2068a11fc3730fd901de0f984830bb617bc299855f06de0ae403b86550fde12bc07f825502ca08fc2e4443d869a12bc2f485610e0210f201cc0ff046600e41c9450787ce11fc38685dc8a070f9c23f42db87ce1c3203bc4830bb617bc2af853303e60dbc39e87ef095e1bdc1df81a080b3016416d844f107212ac285816509f5016603b85070a16140c27d805902ca002c3a645d7882a05f42eb85ca907b11b4168807f0916100417e458b80be0b4403f80a30032162a3e2c67109051e8607b81d9045d17063e284ac85730dbc0da81f309061e842ed85e508a2113c24784910a66157c2f7859d0342195417584af072205941df82b3857210a42b085c10566138241dc4af095a124420e423f895e12b4210844f047e1f7221ec43d046520e6162807682bf057c0b087af034120de07f817b046520d63db87a09067141c03b483180660e4a380c0ed0e011d363a684aa89bf137c12b4633806a18ca417c41b024a0f3239ec4830bb6157c2f787ef0dc6095c24784910e7a15441a685868b931e84257848f0b91118e058818b08c6013a411c17d0da91fd61fb84ce8f931eec266c01901af01a43b040bf8f92005426687f508be017c03e804f0142065c06b80bf02311fd63e48015099a017c03e80db01411f2626687bb80be01f4051467987c2095433c472387c21c8a31cc3f90c711c8e12a836f0cf311fc32185da8c7f11bc39c81ab00da049431f46438abe1c8c3dd463f85da09543e44639858209fa01fc47b0102028c050803f01b518ce01c83908c570dac3c744cd899a193a314c5870b7210aa266c7f1099a0c542378329064218a4321863f0c6618e403e81af024a0e941ed82430cf20bb2314c4cd06521fc441187f50c5618a409d882c8feb0c8419487f50c7a) (q (ReplayFast.packedGroup 6 0x8bc07480ef045a00d409c85db0bde1774334853b00720e1c3138493095612b40b08101054a063402b84d70a2e064c2e981c2827b04e40f68626827304e430c80630e0d04e607380430372120c2ee86c70cd2179c274866b01de0154266822f046a026403681e503e607dc0fa8623103e1bbc32486410af200c435b882a820307542c484ac81cf076403181d1032d022e0a681be80cf04f409c860f05ba09b4033808b01ce03ce30c81d10b6d039e02182dd070e120c2f3866b05ba08bc2ed85330bde0324080408b8086022c1ea83d907ce039c272804281cf076411681730c9218d419282bf00320edc09f8459078e0942045c043090217742ed85ef0d8e179c335808b03b203cc116822f02ea039c27d802509ee16442df832305f612aa191c44d0fba091c20b83b085f717bc1c384ad06ce0bec2148285074e0ff41bd8249058a1eac2e842fb8d6e18d41fa83250b1504f609e862284db128c10e80590072181a09cc1390c7909363ec85da84230f5c2294043808619320cac0730329010e10880430d3106561b782fa82470934147408d88ca20a2021c12303a20234021808907f600f43228211063a1e94311840907fe1902091c21102460234191821d03c61a8c22f87be8247077c30c81d1008603bc261864b00860234210817d046a1504136880707de048c31186410c92107c0ca4421811a010c044803c85f714dc39982fb0fb510360c78732811b023432643dd89ea15ac15e431980e614cc2af840c811b084418c808c87b717bc29984930b821bd218cc307019b0b2c0328046811b18d41088043043a19040468623052a048c03980cd0c8a071c25840cd8632130c3c4864b0c92095439584a90b6a1144245408d8c8218d41088043011208741ee8645019a02341ed86190b02189c3ac81ed0bf619ac0e3879287b7010c044821d019a02341b780b704d6192412a83db0c7e190c0f285410f410336251864b019a16921eec3dd042110364068732881307cc03984b087bf077c39443dd863201943b04211842218f21e7c0730a66065441781a48087193430783cf0642087402187f901ad010e190806908be1b4c02143d18032011a1e7c63d0422193210dc47904350ed618585bc86a710341d6432789de004a0cac5330bde1ebc399408b8872022a066c195099d032606480cd08a2068a157c5db090507060c784930382168a13ec3e70d5505ae1f9827c81f703ec0b5402d87be1b22002c02d00090656261819484fb0c4c13e42a7802e18e2143c4750f8d044e08984b2850711ec141424f88ea1b7a05fc6d30b5d0246153824e8117084432681fd00ce120c2ee86690bce13a433585db0bde157c299864b08b60ed41438623064e02fc02b808b00e6155432984510f560de4255842109ed022e0fe82110c9a120c2ed85e70cd6116c2f784e90bba19a419380bf0122022c0be8232812307f4108864d0906179c33583b5055e192432084770bb617bc27485dd0cd20c9c05f80570a6606940d1812503221eac048852502f204b2193c1fd076a00e41c380ef00aa13343ef807300de13ec2c88785095a20ec1a98734817f07f424185e70cd60ed42748039070e02fc0748796817f120c2ee86690bb617bc29980bf064d0abe24185dd0cd2176c33b8533083e0f74204865908a2113c09481270346136403780570f0e1f72143c64b00ce116c108864d03fa120c2f384e90cd610f4324813308f206bc03684cd0c3205f42c2822c8123084432681fd0906179c335823301d219241da85e30a4617942ae85dd0cd2176c2f780390c820a1c25684af10761f94227841b0f0e09641e880910c6a0f8c1578274850f1904324838706ce0f3c31a83e909e212ac2208287088513c61f4842109fe16240488768887b192c108864d03fa120c2f18523087913360778055012510f620f83dd0879019e325860f042219340fe8039099a076430c83e3082a1aac31a832500cd133622d82110c9a07f4235c4830bce19ac0be822c88b7084432681fd03ca07cc311881f090619242f183dd0a46207c2298648876b03e40c0823280cf006403341d5891e12440ea4327895612b4210858883ab113c0ea430d88f615f2108c03909860842136c3230ffd0636074818c8423192c10881fd007209b431381ed092611f40fe8039070e128c193864908d60fc40ca87890c4616b4186818f058a0ed439943278c4e107c3be83d70bee148c21e426d864e11f41c384a30b02192430c817d032a1e2407780550c4609b418643278b02116c1fd8323100e1e9432086190c4605f4077805504db07cc136421180720b4c19383230422183a193c3270f12192c324845b8c6a107c1ef845a864f0c9c307448b8a721cca1dac3b50a6a0e8c2fa86cb07910a96074879480c7018c30c41c18382046c09640af810602bc02741fd85ba0a9416e8089007a18d4251803905ba087414a8089011a0654325864907be07f216ec13d05ba122a033c10f00ce029a16ec03905ba183c193878885bb04f416e848b8c9a11760da862285bb183c16e8039064e122c236832705a6098422e863489171efc31a42dd891619043248039064e0b72254c5e10bee1404254448b80720c9c41e445b887a105434885c488a7107c21ec17d0fa504f6307813d0839109639285e6883b1fc432443618f12192209ec60f027a) (ReplayFast.packedGroup 6 0xc96192864487030e6c32242bf857e19121bfc3810c890df61ca864486bb0d74322437b897a19121afc35f0c89043e0878644822304443224353899219121a0c3990c890c6e18d8644867f131c322433d8982191218bc3170c890cb6253838e82e305c41284323889a16820d8c41b03610bf618480d6837707140dd41138d9a044c08382090e6e027a17dc1330cce082413f42a382ce10aa150c2a305420a020a1c20f02850be6337875685bb05f4212847e857705e40f78232856307a40c94235860a08d2152c7630d6109e62af867704f10a461fc82c1102d0a261dd8352850f0f3c324421b8436192213fc81f0c9109be1cb864882d705ac324426d87961922135c6ed0c9106ee0dd864882e305c4324426784d61922130c76b0c91097e234864884b7206c3244251892a192211ac6d70c9104c6098864884570f1c324420f84b619220fcc42f0c9104ce099864883eb11c432441eb88ee19220f4c3ed0c9107561f88648838b0fcc32441bf88f219220dec3eb0c9104d61dd813483630f4c3244193879a19220c6c3c90c91062e218864883030eec1d6416f875619220b6c3bb04c1055e1dd825e81d719f4281406f836e01bc075870882a70fa423f415189261aa209bc13708021ee20a6c34f0a29052e0db8482824315d4090414580be1d4a033c00500cd050e168807f05f9050619080d6827b120432e83b0827307ec1ed41218b361a4a080c1df0c2d0116236804481f7127c23340f985120a3420c40e7858a137c17540d185de0bac03a85d8817b0c843df804681670b3c17340ab8b4e120a02cc115020e0162026c151073d012e279842a808b0c1c3df81370802134a01cc0050c79003e242867b0aa9001600286e9000a160402540058072193c044804d008a003c05e804d016e09ac068804d017a02ac059800f04c20d3c00280ef00aa0b4c04487b3045e1e942a185450a920cac33485110b3a0b7c04c820f072503460598644817b001400780550156013405e80ef0c46190421b866d045d02f601c87b0815702ac02688070166003c0778005045e18d432285490c960d3c0a940b389720132055c4b7009b003c077864d037200143e2400f801e0224026400f8c32003c0558039053e02f431384b70c9605f4068864501fa1e742a185470a5e19a4363852301ce098c4038641058a10543e681570c920504059821b0266207c276806d04561d440b780570056004a073c0770c69034625c80aa801f02ac30c84b90c8a03f431180050072160425b86270c96063c11785410a8615142a485330d8e14442ad859d0e660ac432088070c6a0ad42b98349001e0eec1f282430e2a09c420887b504b1003e3f58623031e1ccc32481f903420dfc09381290b1e003c4048098817b127410980e6816720243c040ab800a1934055846b0c9502ae25e864501fa1f12002c039000a193a007c7eb001e02b2002c089000a013602282fe800b00140598005009607440f280ab0dd211d40e481cb009201340d8814b050d02ce24e86e8815b02cc1bf40ab83ca188c0f385a90c4d024e0f386228097076430c403180e61fea002c0ad058a0794002804b08ea00c424185db0bce1774068853b09d21e4426687fb012603f44114093817a0d9c30c847503ca02ac0808093096902ae01c81e9015502f607c81810da902ae33484f709c21624404859503260df424b833d09f204840e240938c4e077c0b640318c96012c23a80fb08c200c430c8055017a1334286850f0a26157c33485e50e9615e4242825304ce18d439d83d90c9100c607d849909360a3c148810103d607a4246804b08ea02dc3e5864501fa120c36a85db0bce02f429d84e90ff6024c04b836900621a9c27b8517015503ee325804b08ea11f417481e505a602243e58645065a03f424185db0bce157c27480bd0ff61d2c04b836704a6003425a8447089210c413f864904aa18d205ec1e50f21012e31181e70c4e01cc0f284830bce13a4266813c800b02b417481e50c9a02f439c806d0096123424d849902020a3c14884b70c9613f407d80fd03d607a40f2873900da0b1405b879d02fa150c2a2866b02de14bc28880050e26015c0aa8143037a0504332834906d20cfa025c64d03ca00e427e8387009502f601c862300e612dc32587b1017a03ee30c84cd0a2215143ce40bd83ce191a056c0ad03ce079432080790c4502b631381450272053408086230c8a07bc0f880fd0316077c3ce817d0c32152402a834f017a167407d838f067a0d04056418b8c8a07940e580a90b0218640be80bc829b04040f2864108e612e41c0814d096a19340b681df02fa1a2c30c416d88720724205816d103e10ca0a6c4b90c9a188c0a681df02fa186407786e6829b079408083810396012421c8473096a0724205816d08660ed425c864d0c6a07940a680ef0b5218620a6c3e90e5d04e609c81458c82079403c41398c9612dc313813900aa079409ec61903be16a209cc7cb0c4607c40f786450c9a04e4241834d048e1ae209cc0fd00721b9c24185e70bba179427486690d8e167404c8779006213ec27a86a70b2215ac209837f07220aec13785768203127431340d181a203543fd40ab901202ac0a2879880971ce414f881f0096020c23383ad051a101c17c40e98e9e1f8a073c1df031500e607380430372120c2f3866b027a)))) (q (q (ReplayFast.packedGroup 6 0x19ac0c480a50466013411741d3836a06e40d7c623002a183a052c3e708fe17942ce81af050a0e942ed867703a6149c104804b094e12940f9838f07220cd413285d1011e0474052420987ce11fc2f2859d0bb619dc1d2836d04760e3c1c88337066a09942e8811d011d074e2dd8777085506be21382b7033f0ccc1c8402f83120f9c23f85dd033a09040f782430bca167436385e70cd606bc0e9804d005e08242c384db0b72082c2c6842b04660d5c0cf423f88fe17743638200847703540f8839104ca0292105c0ed01fe13da017c1b5005d06be0c483e708fe067412082430bca16742f3866b035e082620983e70e3d00be0dc802f0c4506be2c384db035e16e42c6817b08560d5c11f86a683df0f9c23f85dd0d8e06242ed855f0bde17942ce83a50cee0674121824104aa0f043a182ed02ca07bc100c413073d07be2c384db0ace16e42c6870108560d5c19682cc835f161c26d85670b721634380842b06ae08c40cfc4270ff906761d283e70db1066e1a482d8805f0054017419582ce0e220b1c1630255064e1a583e708fe17942ce84270bb619dc2ee86c7031203dc1c9838f082e104c1d283e7104a061e1d2808f078205942ea842b009616e41b6858682730d843264111860604e2082c105022105e6367847e82df0b3c12f413182fe1c0a08ac1310e7d011e184804681cf01a408b802081bf0d1406f838281a30b2c18182e281330b141f18705036a091c1248099057607bc0bc8441088a05941c581a10322039a04cc80101a10026125800b0012026207dc0690049038e2f682e681bb0c6c06b40b5824a1bec09940af815e10aa059c3a5083e1cac1d88265087d02be0b381610cc102961e083c502ca04aa04ec23d016502060b780fa809f06fc09981c50356082c10481870e8900fe15f8396802b1904040847b002a0c4c01f8157026606ba01fc641015e1224097805f009d00563208015007e02743dd4015815e190404080a500320054186812f02660374014407b815e190423d8081061e0c340978133016a036c014807b01bb038c0ab875e816b005408a80a4815f1c2c320404f807e0c3c04082d1015e013c18080dd068a0d0c12780b483131d6c2ef8076821304cc38e40e9863e1f2203ac075063501ee00c8325014901d623f87630d19016608a8109005100de0bd817509b90086192875c800300040fd81f303ca0dbc251847d004201ec0c480310c1e18b430c810d00e900c60db8030805f181c30083df0bf9008600081fb03e6064c24185e709d2008431686270c7a076c0cb805100d210dc307402186de000424185db0abe00bc2f2859d0bba19a42f781ff04020b141a780e900b20b6401b838d00420a4c3ee84f8832700040fd81f303ca0dbc251847d033a06241a786ff0abe18b4313859703b60e3c1cd80e50a31062600081fb03e618b4313863d025b076c34c41018d4a183a03dc07b03b6040203dc6150c4901d611d81890735016601b82c505b214840684037806e0e3a017c457033e0bba010c44d077a1ea2000c001036e06d401780210dc617d434a857a804300040da81b7004200be02c862c804300bc01080010b66176c2818634805f00040da81b7004218b401780590b6500be00081b5036e00843168263058a0dbc2b885db08fe016437185f30bf215a437f87ef0336095c27c8553005e0d241a683a70ac50166249860f0c4e076c35e402f875e0b62012c019063e029a010c001036e18f43078001036a18b4032869903a20b3c25181db0c4e124c0c780410bf617d429e8695038611fc3a0850301520f543258635009e006418f807b00b10006157819506de14cc2af85ef0ca61b8c25786f700ea113c248848f0836068424182eb024a05942f28253077e15742ce819305660f541c6802109ea009406887dd09d614a414c827700220004096402186de17bc37184830bca167424885330abe12bc247865300ea1bdc0d08165089e0bac1df82b3071a0e44092841b04a6064c1ea855d004200bc07a82770532136c2c6824306ad00de01b838c804300841b784870bb617942f1855f0bde167429186e3095e0f1c2278491091e0bac1598257071a15442a985870b760a6c2228428878f0dbc31943bb86361f221dbc7d10c250c4626c880b09ed08ae115844a80b309bc02c408788f6021a138c1e7031e19d2069c255074a090c2ed85dd0bca157c33b86c70aba0c443a582ed0782128437e827101a605941fe843b00950eb602f83ac876b0fe415f828080b3029c02c802884df04c436e40e18266038413743ad80320c4c21642df83d204cc12d42d58cd21b1c16c82d505bd0eae33486c70f4d02f614f80bc8227017c03e8112815f01f402e8815015e00a2126c3e10aca09541264111822200a21d0c75b073b10542f5438583a61db212fc3b3073e0e8c12f42a5854a17821a1c3450709097e0df84668247092c2a78562810f021c104812f03550236182808d03d6083c12f8343024507060fd81c08193032c06441438626050a02cc02700b10e1e1c384ce87370e1c2654331870e0cc208cc38702310d8e1c38362865f0e1c197432b870e0caa1ccc38709a10e161c3838487070e1c1c143978742191208ac1150c8904160828644821304243224395873a19121acc3590c89045e08b864486070c0c322430f861e1912185c30b0c89) (q (ReplayFast.packedGroup 6 0x2de05b81e2823302dc08c4201816e0d8a061c0c30c31040e08186188217042c30c41e183c21862058c0b10c3107d6251839a83df128c1c341eb896a193a0f3c33d0c9d077e10a864e83bb085c32741d38432193a0dec2070c9d06ce106864e8317062c32741b18426193a0d7c4bf0c9d06a60fa864e834b11cc32741a188ea193a0afc1ff02bd00460bd8010833f06cc1384187831e061a0cdc2c7033506560f4826e823f13f408f4193837e0b7a033c0670c790416082861883131d9c327418783ce06820b1c1df0c31058632b83b282ab0dec327414786fe193a0a1c1b702960a1c2ed40c7818e186209dc085065d01ee22f8465092601ea09cc0390c5904d60f5825c82570e9c20983b280d701ac30c412984aa09e2093c4bb023d048e093872c823f0334325811f0246193a087c10f0c31048e23e80430c5a0cfc091841505a611f43208315065218d415a8139005b107c016412388fa010c31682d306520ba400681218c6a04ec320411f8c7a193c190847d008618b435e8069059e0f4411c80a68237033432540958cfe0252088c35f0c3104363078641081a189a080c303050503fe1c9838f05260da409140ed859608d2069c2f90edd033e1b4878e819b10e441684b708fa010c32740398072183a062c605000a18ba05dc135027d02be17087d4801f06dc00740ad82421d5202bc24900ae1afa052c7a30c4d023e0f5814280f714cc2f785a3095604940d84071837a098202ec483008501062228161087d003631a84c50c960ad4174836f00e2188c23e82c507ca090c3e78347069e186402e86690e1e01440f08041021a0314006404185a60cac09c400d821a205404f800d04ee155c2f780410c4e080c0ee846280bb0d3c30c857f0ab21bfc080827700da043402e865a80e31f44133807107ee0fec3258635067e12ec09d864e80e31f44133846f043a12ec19f882d0c9e04ec31a87f7086a18f202dc18f03f61be2025c47b05ed00ee1658110805f1b1c38a4011833a00bc122824102ea05f412a83a507ce140c2ed85e70bba17942af86770cd61b1c2ae83c1073e013413a84130076004402d8375015e012c2dc8377003d016e12a873105e60b2403886a68077104c12084ed09de007c3d682c90e6100be00d817d04820af42b5854d0ada05d412a83a507ce140c2ed85dd0cee17bc36383c1073e0f74209801f08560ddc24881f70959008e1f386730046140c2ed8677074a09541e0801b005e0dec3278623094e19e2017c0230a060f9c017863d0076208c325403b803606d40dc803b0c420eec305403b873a140a017c2d300ce034a011c3e70352006c1f3826308fe179c274802f0a9619cc0be80230c8205f400d826302ae00ec239837f011e0c0c343403b80b6006c131863d02ae0c0c165862308f61a1c34e837d00da1ef4171402382ae008c01d807b014a037431b40a5861e11cc1bf8687011f0dec31d407b8c46016e0f9864e807717fc30581f306f61842017c1b5037200bc011c02300f6181c1818608805f17fc30f82fd0c39008e03d8607019a182200fc413082e161a00dc3e7031211fc2ed85dd0bca19dc363859d033a090400f80f7003605d40bd8023007600bc142811d04ca061a01dc3e708fe09042f2859d0bba1b1c1c7834b005d008e00f80f707ce11fc2f2859d00460d2c3c6402387ce11fc2f3866b003e008c3d081b90036076407b819d048a090412185e50b3a1774363851f0bb619dc1d2803b078209941c880cf0402158c282805b01760e7a01dc3e708fe007c00d817501ee067412085e50b3a17743638189007609941c88373040218a201dc18907ce11fc2ee819d0482006c0ba85e70cd6007c01187a1037206d436385db0bde157c10085870b7210ac16681ae8047006c0ba801f03b203dc1f3847f0bce19ac0ce82410bca16742ee86c70bb619dc0c483a50446008c01d87c101aa0e4413283c1073e104c2c385b90545008e1f3847f0bca16742ed8677074a0474052802280770f9c23f819d003605d40bd82410bba1b1c017c2010d4d006e00f81d901ee0f9c23f85e70cd606741d285db0cee17942ce81890462065400d808f05da0f0c1328269014a0e4401d80d5094e02b200dc3e7074a11fc2ed8677003e076407b85e70cd608c40ca86e7033a09042f2859d0bba1b1c2988189073e104c0c985870a4a16e40b1811b02aa006c35387fd01aa0a8c1c8802384ca0f0200fc3e708fe179c335819d03de007c0ba83a50bb619dc0ca802f01fa008c122853303a6183c00a8623025206940d087ab106500be0e98232803f06741208243074a0f9c23f85db0cee17942ce85dd0d8e007c1e08265005e082c1c9811d06ae163410084da805f0f9c23f819d0bb619dc1d2801f0782099412085e50b3a00bc293852b047e159c08e80ed01fe137208ec19f072500be1f3847f0bca16741d285db0cee0674121824103de007c1e08265005e0f0c12285dd0d8e04742e8811f0402161a017c583005e161c247835707260e3407687010ef5047e19c83350719047608e87ab025500be19d83370719007e0c483e708fe067412081ef048a176c2f2859d0bce14c42f7802f050a074c10480ed01fe082c025801f0a5a0dac24884ad044208940f68677074a051c0aa811f02361744047833504ca0e32104c19d07ce11fc2ee86c70bce) (ReplayFast.packedGroup 6 0x1c31a801907f203cc35e81630c4e1dbc0608186800f06d424185e50aba1774334808907ce090c00d809303360ba4047801f0aa213b412c84e304e6001c2d8408f836a09f201fc00508fa012420a83e3007e18b4307803901420e1403584870c4e177436382cf0f9a020201fc049000a1054316817d00be00fc0e381f90c4e034c31181a10e821974047403f87c6105431e847f0bba1b1c01f86230342023e3e68108807f0f8c23f85e30a4601dc31a85dd0d8e179c33585db0abe14cc20a81b5007e04ac1dc808f01321902002c005014f046c32640a3840a02c423381cb039a077c0a440058c5a012420a817d000a193414f80a3027201ac3fc81c70c1e188c31a83e500ee1d8411485c3060e079433b8641040609fa002c62d00920014051864d00d601140e3819702c6189c307864101fa067a051c0050c9a01ac16780bc800b18b431e80050c1e18f431680490c9a0ca42eb8634813b1e7c1b886fe8053042c08180288137091c1d5409181220eca040c20503520b4c040809106b6038a048c3a3074a06a4233408b87c6192a024c1e7009101860ed820503910126055808b0136188c0d082cf0d32017404880b7040a06c4030846704fe0a2402481ce81230b3c088806b018e04141738317047a024431a819d0186012410d409b8c5a02ac05381b90136076407780a28137022c31680ab0222026c035841507c61d5c2ee86c7013a0ee2053c0a70c1d031e088806b05c5029e045831b00d20b3c1e882e3072a029a055c7b10c99022e316863d000a183c31e808b034a051c18784e6811718b404580ab034202bc31a832506a902be121819d021102ae06b805f012618d401080e5021e0764051c8230137055432540938c82098c1f3824304ba12140ce85dd03521b1c049864b03c607a4370818c81270f9c14b84848117047c326405d834204bc02e408582660832041c1d3005101fe0d081b100c206ac0368125025101d60d9827e80c306840d881ac80b301640a2405d83ba06aa02cc09b0216036a01fc0110c7a0f6423f85dd0d8e179c33585db0032198c055812b00be105c124803f057219940a78191024500fe2f2859d0bb6157c01f809f0146039418980cf0c8100fe036807f0c820da437f4011863e01a40b082cf0021002e31a81e508fa183c01c82ff01fa00fc311803503e60814005805880b71d240f54059859e019423380ab0512060411e81c905160a34173820102c5002e07e800508be0694320807300ca0f6435a866301561c242f28413047a002c2ce86f301fd00fe01f8009034100fe0e381ab035a04bc042808302da00a40558823047a0a44325401d855a007201ac0930c4d008e08a810680230b9411e80aa8013010c033847d043a002417f80d7015e058400a831b0c6a1c8c20e400980ba019c00486350022010c24085e30a46179c33581c70a9608b40f681350c4e006c108864b00b2183c07781fc8023002431a80430022087c0f98135044a008a008c0090c6a010c02e84810bba1b1c2ed85ef0a7614cc033803f01ca089c01a801100d20184311815f01921374293805b0c4e065c3b0816301ee0c6a02dc05b01160702030c7c9002a01d403086268023019c021805d001200fc11380e50c6a12042f3866b0bb614cc307879301de044403582cf01a20b9c32080910186031c0248163021a004410d8622807f010c0e386728013017403381c704c6010c24085e709d20b4c0c9803f027a19cc2a581f703e6188c01b854f01d2183c0558663082e002201fc043007e0c7c3e480fb0c4603940f98672807f064c02184810bce19ac2ed85ef0c1e07f431381ed0efe17c4339879306ce192c0728317022200fa0fec06b03f3058c0cb4193808604d433980e5027a03ec03581f880bb010c03383d907ce18d40b0819300d6071c02e80e501f607e630780fd062e044434141938086058409e81d900b9058623e82ff063e02ba02ec13500b904f607280ef01f6183a09ac1e503e6033613f862280b303343268067063602bc03482cf0d0a0b9411e8058815f08743e480d680b3033432680ab00b20554033807c80b30554088805903b201f202cc05900fb0d4c3164059819a19341ae8359051e07e40f481930c4607cc02c81730e31016602c83810895016620782a900fa02bc0aa81fd051e0d4c31680670222076402c860f01de198c0c9862303e60176338805c80b304d4207807d015e05541a9862d00ce0fe418b82bf00320a0411e805907b20e9409e4135855207f41478405015e055403e840f06a618d41f3862d0902176c2ee85330d8e04d409281610c460e7c0c9416183e6058209ac63507ce12042ee86c7073e07a4158813504b5016600c80fb032a016210ac6350c7a0f9c12183ab0e3507f61468214815f0334326407d80fa03340578353042d035e22e862c815f0d4c03e80af02aa0d0406b81fd0c7902be0668353042e0e541928019004202bc1da4217852a180c2ff81b50c190856154841880fb0d4c03e80cd0143193431681b90c1d01f61548341042a03e41b2805f00fa043c050421586821f220fec1fd0c59084e3618482803b105c1a8801d04820a72075c0eb0e2108360c582b084170c4c0b6420986ce01b41354171819a04cc0b841ef823e033438b81ef053d081e16285d905e1080e40c81aa83c7106c0c583a50499))) (q (q (ReplayFast.packedGroup 6 0x170c165830708da16ac09687b68027010c3168635056a049c022825d024204b430786410c4e0dbc24981a70d36049420d8250801b004431e86350006001432680430c5a004415a801306c2003432083150c1e1aec4104013800a105401680028023193400180430c5a0cfc00180430c5a0044326831d024e00f440387ff025a190430780a50c4500463268003008618b419f80030c9a0044021862d024e201c31e860f0d3e1902008c003008620843164009848605e2002c64b00060014004807c800b192c0098089000a0044053847d0016005400b863d0c460bec10d806502761d8200bc01501e218f431182cf00060f6423f85e50b3a1774363869900ca08dc03c86410da2203c3494015800606dc0a585db0a6614ec31e812d03ae189c249818f03f61bd40e1806d01521aba009c005014e18f4009800a80030b3c00080470c81004e001860f022601a431182cf0002190418483d1085900160538011002601540758017002a06dc002863505f6188a002c0a70026000c0088015036e03c41a78055015a03ac044801705a611f41ec847f0bb617742f286770cd200142ce86eb0ef205341c782c306ce006430d833102ae012c31840198c46006404386408033000c01586670eea108c05a40138c1e005c00880a70006044c3118013000218d41d68640802f000c16980670c59005602a80f1069e120c2f385dd0bca13a4334859d0065004e1a78506800f176c10780068023018c00581e1032d002e00180090c59001e2f7853303f6054437a807b041100161a684170135000e008864b002a022c00b800500360124005841500ea183c311814b0bba178c3638523000e18d415a8002800f10540a585e30a4604c407881b704c6001c31e801300da01cc07686408017005c002801b002a0124008864b01161054005863d00d2006431a82b508fe17742f186c70a46000e020843f077204ac1d98245000500660e28025020e060c011400b882a06a41a7847f0bb6179c2ee85e50abe14c433486c705b60eac2ce8635047a0924123816b0c821d540058205037a01840ed81cb01be016a005c6350032075c0054017800a006c03a8015009206bc325808b002e0edc0f0860f000e1a6431e4007836e052c2ed85e70bba17942f1853309d219a4363859d0a46001a00bc00503c21af2009c4870bba1b1c2f384e90e12025c0298013076613b41d484d4800f1054098845504fa0ee41d980570752001c0bb816502ce195a003c4d9002e001c0d180cb05ae03541c740038752000a00dc01500220e843254015800a05a43264011835e0012005c051069e02741d9800b0ca21e6a005c0e501ea02e404f815b02b201b40ae8206800b18b400280490052002c00a83e303b203dc008801b036a007430d80770b8e1a540a9401d84fe079416e401b82fa0f8c0ec8720802b002c0248029000a192c00a86350036062c23e80a1003606a41f381d901ee121c2f385dd0bca178c33586c70b3a00743d081e504fe00d4311820503d60d9c1c7834b02560ae200ac00b009200a400281d901ee00440f4818b003e00542078417082618d431180d70a061b9c2f385e502e619ac2ce844b05720aac08e401f8352038413f805d03a6164a00ac049000a00a400580150c7a035c167863507ce121c2f385dd0cd61b1c3d08035040a024200ac02901ae0014024834f05a600a400582148023006c31a400b801610e4014847d07320122005c04900520014325801f04c611f40ec80f7009a18f4005818b00ca004400a860f0c821a3c241817b0bce19ac27487a103ca09fc31181f100e610dc01b809700a60c9a00ac21700ba0052005c04d0c7a076407b83d904c60584005401f80920014014864b07f2098c0ec80f70032009c31e834f0072105c00f81a901c2035c31182130daa100c0f88058804f00641fc806901f603a418f80d90d0a0a840c28119040204fc01382c1054e03e405d822a8073006432583f901ee0d3c01c81a90316038406b803e80b305d40bd8726807f120c27285e50f4216740f280350d2e08140c4401f869e0f6423f85dd0bca16741c982d5055608f400f403987b211fc2ee85e50756167411e83930556007a014c005009200fc053864d005205f420a80390c7a076407b860f0c6a0f9403b82b50452170c2e785cd03ca19ac2ce88110722209c1b3869904fe04dc05b807f0c8100a601481410c7900a60be8415005218d201fc03f009a18f4326829f0ff101361698138807f07bc326403985a60314014c3e50e8d007e140820b04f5005e33f8310800f01bc04a40058092001423e803f0c9618b4003860f0072028407e80170c6a007c31181c700ba00541ec800b801619ca00ac1a10029007e07e814b003e179c2ee866b0d8e08bc11981d10dd201340d482cf0145005e07e83e70036121c2f385dd0cd61b1c00b822f03ca033400fc199006a058c05886e4802f01ac37482cf01010056070827f002e020a008c2cb060a01c404682e4800f0014024862d007e192c00380110c6a0bf400a801b04ba021431140118032004407d8195005100563168005036a012401f864b00be001c0fc86270c6a0bf400d850304ba176c1068533024a061a003c049000a00fc325862d0c7a001c31181a1002a0ba4057863500320fe4070816d00b21b12003c1b50906176c2f385330cd6) (ReplayFast.packedGroup 3 0x10e40458635002618f409686270926063c0fd80e70c1e06dc0078481054a001c32040138c6a002c00b8003000a003421c808b082a007430787410022176c2f181c50abe148c009864100e600c400c801a803b045c02f8020803706dc18c8253028500661bc84a70e9607fc220817f0bb1004e2ee86c70bb617bc0028003001a10e4045841507660c8c1d18012802f000c002800d087211f40fa4015800a10e4006808b05e9004e18582d10375004600683a10009003600180430c5a193419f864d000600440028415001a18d41f28013002a075405f81710c45005600180430c5a0044326800d0c6a001420a86f10242)) (q (ReplayFast.packedGroup 2 0x12b420d8367020209b2004c6270a66183c0db81fb00760432000c00704c60014006843901161054000800901ba18f2000c00b000e098c001800d002a044c31e862300d20002007c5e30a46177436385db0cee0014001800d0872022c20a80b2800f001c00586350c46004402740078016005c0028003001a) (ReplayFast.packedGroup 1 0x38263000a000c006843901161054005800108fe176c2ee800f0bde1b1c00b802f0c7a04b431384930012188c13f8133037e05bc0f284610956)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2221542 : (runProg 6 (evenMask 217) (s2221542,get4 s2221542 0) p2221542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h82 h84 h90 h92 h122 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u22 := (R (R (R Z4015 u62 62) u86 86) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z387 73)
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2221542 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1572,(R u37 Z2712 37),Z3944⟩,⟨Z529,Z1870,(R (R (R Z3074 u58 58) u59 59) u64 64),Z529⟩,⟨Z780,Z2222,Z3397,Z780⟩,⟨Z1202,Z2414,Z3719,Z1202⟩⟩,⟨⟨(R u7 Z304 7),Z1609,Z2815,Z4046⟩,⟨(R Z595 u92 92),(R u101 Z1933 101),(R u121 Z3150 121),(R Z595 u92 92)⟩,⟨(R u1 Z830 1),Z2265,Z3469,(R u1 Z830 1)⟩,⟨(R Z1363 u59 59),Z2483,Z3764,(R Z1363 u59 59)⟩⟩,⟨⟨(R u71 Z368 71),(R u50 Z1724 50),(R Z2881 u64 64),(R (R Z4145 u62 62) u126 126)⟩,⟨Z694,Z2056,(R u128 Z3300 128),Z694⟩,⟨(R u22 Z1028 22),(R u101 Z2304 101),Z3614,(R u22 Z1028 22)⟩,⟨Z1469,(R Z2615 u59 59),Z3825,Z1469⟩⟩,⟨⟨(R u73 Z470 73),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2939 121),(R u73 Z470 73)⟩,⟨(R u71 Z748 71),Z2161,Z3328,(R u71 Z748 71)⟩,⟨(R u7 Z1139 7),Z2373,Z3663,(R u7 Z1139 7)⟩,⟨(R u90 Z1538 90),Z2655,Z3861,(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1584,(R u101 Z2740 101),Z3952⟩,⟨Z546,(R u101 Z1891 101),(R u128 Z3084 128),Z546⟩,⟨Z791,Z2253,Z3425,Z791⟩,⟨(R u84 Z1226 84),Z2439,Z3742,(R u84 Z1226 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1623,(R Z2829 u39 39),Z4067⟩,⟨Z599,(R u101 Z1939 101),(R (R Z3232 u59 59) u64 64),Z599⟩,⟨Z935,Z2269,Z3505,Z935⟩,⟨(R (R Z1388 u89 89) u92 92),(R u57 (R u50 Z2497 50) 57),Z3782,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u50 Z1732 50),(R u128 Z2893 128),(R (R Z4160 u62 62) u126 126)⟩,⟨(R u7 Z710 7),(R u57 Z2076 57),(R u128 Z3310 128),(R u7 Z710 7)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2330,Z3618,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R Z1495 u89 89),Z2641,Z3829,(R Z1495 u89 89)⟩⟩,⟨⟨(R u90 Z482 90),Z1822,(R u121 Z3026 121),(R u90 Z482 90)⟩,⟨Z764,Z2170,Z3339,Z764⟩,⟨(R u71 Z1163 71),Z2383,Z3675,(R u71 Z1163 71)⟩,⟨Z1555,Z2664,Z3866,Z1555⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z1591,(R u50 Z2754 50),Z3959⟩,⟨Z557,Z1905,(R u57 Z3117 57),Z557⟩,⟨Z799,Z2257,Z3434,Z799⟩,⟨(R u57 Z1250 57),(R (R Z2460 u44 44) u64 64),Z3754,(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1630 u64 64),Z2837,Z4106⟩,⟨(R u73 Z631 73),Z2025,(R u128 Z3246 128),(R u73 Z631 73)⟩,⟨(R u84 Z950 84),Z2275,Z3534,(R u84 Z950 84)⟩,⟨(R Z1393 u89 89),(R (R u50 Z2562 50) u58 58),Z3789,(R Z1393 u89 89)⟩⟩,⟨⟨Z440,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z2925 57),Z440⟩,⟨(R u7 Z722 7),(R u121 (R u73 Z2106 73) 121),(R u128 (R Z3316 u126 126) 128),(R u7 Z722 7)⟩,⟨(R u22 Z1091 22),Z2344,Z3644,(R u22 Z1091 22)⟩,⟨Z1500,Z2645,Z3833,Z1500⟩⟩,⟨⟨Z500,(R Z1839 u44 44),(R u121 Z3036 121),Z500⟩,⟨Z771,(R (R Z2194 u44 44) u59 59),Z3359,Z771⟩,⟨(R u71 Z1175 71),Z2389,Z3707,(R u71 Z1175 71)⟩,⟨Z1559,(R u84 Z2682 84),Z3881,Z1559⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1598,(R (R (R Z2804 u86 86) u114 114) u126 126),(R (R Z3978 u62 62) u126 126)⟩,⟨(R Z572 u44 44),(R u37 Z1910 37),(R u121 Z3142 121),(R Z572 u44 44)⟩,⟨Z808,Z2261,Z3446,Z808⟩,⟨Z1341,(R u128 Z2473 128),Z3759,Z1341⟩⟩,⟨⟨(R u7 Z344 7),(R u128 Z1648 128),Z2859,Z4133⟩,⟨Z663,Z2031,(R u128 Z3296 128),Z663⟩,⟨(R u84 (R u82 Z999 82) 84),(R u37 Z2287 37),Z3579,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1413,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3820,Z1413⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z461 u9 9) u26 26)⟩,⟨(R u71 Z736 71),(R (R Z2138 u44 44) u58 58),Z3322,(R u71 Z736 71)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z2356,Z3653,(R u22 (R Z1101 u18 18) 22)⟩,⟨(R u22 Z1514 22),(R u50 Z2649 50),Z3854,(R u22 Z1514 22)⟩⟩,⟨⟨(R (R Z519 u3 3) u9 9),Z1853,(R u121 Z3040 121),(R (R Z519 u3 3) u9 9)⟩,⟨Z775,Z2218,Z3385,Z775⟩,⟨Z1191,Z2401,Z3713,Z1191⟩,⟨Z1565,(R u84 Z2692 84),Z3885,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1581,(R u37 Z2719 37),Z3945⟩,⟨(R u73 Z531 73),(R u37 Z1876 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u73 Z531 73)⟩,⟨Z785,Z2250,Z3413,Z785⟩,⟨(R u84 Z1213 84),(R Z2430 u103 103),Z3722,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1611,Z2817,(R (R Z4048 u62 62) u126 126)⟩,⟨(R Z596 u92 92),(R u101 Z1936 101),Z3211,(R Z596 u92 92)⟩,⟨(R Z833 u18 18),Z2266,Z3477,(R Z833 u18 18)⟩,⟨(R Z1364 u59 59),Z2488,Z3775,(R Z1364 u59 59)⟩⟩,⟨⟨(R u71 Z369 71),(R u50 Z1726 50),(R Z2884 u64 64),Z4148⟩,⟨Z700,Z2064,(R u128 Z3307 128),Z700⟩,⟨(R u22 Z1032 22),(R u101 Z2307 101),Z3615,(R u22 Z1032 22)⟩,⟨Z1470,(R Z2616 u59 59),Z3826,Z1470⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1818,(R u121 Z2940 121),(R u90 (R u73 Z472 73) 90)⟩,⟨(R u71 Z751 71),(R Z2166 u122 122),Z3331,(R u71 Z751 71)⟩,⟨(R u7 Z1146 7),(R Z2379 u126 126),Z3665,(R u7 Z1146 7)⟩,⟨(R (R Z1550 u86 86) u126 126),(R u50 Z2658 50),Z3862,(R (R Z1550 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1585,(R u101 Z2742 101),Z3956⟩,⟨Z547,(R u101 Z1892 101),(R (R Z3102 u92 92) u122 122),Z547⟩,⟨Z795,Z2254,Z3427,Z795⟩,⟨(R u84 Z1227 84),Z2444,Z3743,(R u84 Z1227 84)⟩⟩,⟨⟨Z334,Z1627,(R Z2830 u39 39),Z4074⟩,⟨(R (R Z621 u5 5) u9 9),Z2011,(R (R Z3233 u59 59) u64 64),(R (R Z621 u5 5) u9 9)⟩,⟨(R (R Z938 u3 3) u20 20),Z2271,Z3506,(R (R Z938 u3 3) u20 20)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u121 Z2525 121),Z3783,(R (R Z1389 u89 89) u92 92)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R Z1734 u33 33),Z2908,(R (R Z4163 u62 62) u126 126)⟩,⟨(R u7 Z713 7),(R u121 Z2093 121),(R u128 (R Z3311 u126 126) 128),(R u7 Z713 7)⟩,⟨(R u22 Z1078 22),Z2333,Z3619,(R u22 Z1078 22)⟩,⟨(R Z1496 u89 89),Z2642,Z3830,(R Z1496 u89 89)⟩⟩,⟨⟨(R u90 Z485 90),Z1824,(R u121 Z3027 121),(R u90 Z485 90)⟩,⟨Z765,(R (R Z2191 u44 44) u59 59),Z3351,Z765⟩,⟨(R u71 Z1167 71),Z2385,Z3689,(R u71 Z1167 71)⟩,⟨Z1556,Z2679,Z3868,Z1556⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1592,(R u50 (R u22 Z2760 22) 50),Z3963⟩,⟨(R Z569 u44 44),(R u37 Z1906 37),(R u57 Z3118 57),(R Z569 u44 44)⟩,⟨Z801,Z2258,Z3437,Z801⟩,⟨(R u57 Z1253 57),(R (R Z2461 u44 44) u64 64),Z3756,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1631 u64 64),(R Z2855 u103 103),Z4107⟩,⟨(R u73 Z637 73),Z2026,(R u128 Z3247 128),(R u73 Z637 73)⟩,⟨(R u84 Z952 84),(R u37 Z2278 37),Z3572,(R u84 Z952 84)⟩,⟨Z1400,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3791,Z1400⟩⟩,⟨⟨Z451,Z1765,(R u57 Z2926 57),Z451⟩,⟨(R u7 Z723 7),Z2117,Z3318,(R u7 Z723 7)⟩,⟨(R u22 Z1092 22),Z2347,Z3645,(R u22 Z1092 22)⟩,⟨(R u22 Z1502 22),Z2646,Z3835,(R u22 Z1502 22)⟩⟩,⟨⟨Z503,(R Z1842 u44 44),(R u121 Z3037 121),Z503⟩,⟨Z772,(R (R Z2195 u44 44) u59 59),Z3372,Z772⟩,⟨Z1182,Z2392,Z3708,Z1182⟩,⟨Z1560,(R u84 Z2683 84),Z3882,Z1560⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),Z1603,Z2806,Z4038⟩,⟨Z579,(R u37 Z1913 37),(R u121 Z3143 121),Z579⟩,⟨(R u1 Z823 1),Z2262,Z3449,(R u1 Z823 1)⟩,⟨Z1344,(R u128 Z2475 128),Z3760,Z1344⟩⟩,⟨⟨Z360,(R Z1653 u92 92),Z2862,Z4136⟩,⟨Z673,(R Z2034 u39 39),(R u128 Z3297 128),Z673⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u37 Z2290 37),Z3589,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1458,Z2594,Z3821,Z1458⟩⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z1799,(R u121 Z2935 121),(R (R Z464 u9 9) u26 26)⟩,⟨(R u71 Z739 71),(R (R Z2140 u44 44) u58 58),Z3324,(R u71 Z739 71)⟩,⟨(R u22 (R Z1102 u18 18) 22),Z2362,Z3654,(R u22 (R Z1102 u18 18) 22)⟩,⟨(R u90 Z1527 90),(R u50 Z2650 50),Z3858,(R u90 Z1527 90)⟩⟩,⟨⟨(R u73 Z520 73),Z1867,(R u121 Z3041 121),(R u73 Z520 73)⟩,⟨Z776,Z2219,Z3386,Z776⟩,⟨(R u22 Z1196 22),(R Z2404 u39 39),Z3715,(R u22 Z1196 22)⟩,⟨Z1566,(R u84 Z2693 84),Z3886,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1582,(R u101 Z2729 101),Z3948⟩,⟨(R u73 Z535 73),(R u37 Z1885 37),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u73 Z535 73)⟩,⟨Z788,Z2251,Z3415,Z788⟩,⟨(R u84 Z1215 84),(R Z2432 u103 103),Z3724,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1614,Z2821,Z4050⟩,⟨(R Z597 u92 92),(R u101 Z1937 101),Z3226,(R Z597 u92 92)⟩,⟨Z917,Z2267,Z3500,Z917⟩,⟨(R Z1366 u59 59),(R u57 (R u50 Z2490 50) 57),Z3776,(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u50 Z1728 50),(R Z2885 u64 64),(R (R Z4151 u62 62) u126 126)⟩,⟨Z701,(R u57 Z2067 57),(R u128 Z3308 128),Z701⟩,⟨Z1041,(R u101 Z2317 101),Z3616,Z1041⟩,⟨Z1472,(R Z2618 u59 59),Z3827,Z1472⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1819,(R u121 Z2942 121),(R u90 (R u73 Z476 73) 90)⟩,⟨Z758,(R Z2167 u122 122),Z3333,Z758⟩,⟨(R u7 Z1148 7),(R Z2380 u126 126),Z3666,(R u7 Z1148 7)⟩,⟨Z1553,(R u50 Z2659 50),Z3863,Z1553⟩⟩⟩,⟨⟨⟨Z141,Z1586,(R u101 Z2745 101),Z3957⟩,⟨Z549,(R u101 Z1901 101),Z3105,Z549⟩,⟨Z796,Z2255,Z3432,Z796⟩,⟨(R Z1232 u86 86),(R (R Z2456 u44 44) u64 64),Z3746,(R Z1232 u86 86)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1628 u64 64),(R Z2832 u39 39),(R (R Z4077 u62 62) u126 126)⟩,⟨(R (R Z625 u5 5) u9 9),Z2022,(R (R Z3234 u59 59) u64 64),(R (R Z625 u5 5) u9 9)⟩,⟨(R (R Z940 u3 3) u20 20),Z2272,Z3519,(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784,(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1749,(R u57 Z2923 57),(R (R Z4165 u62 62) u126 126)⟩,⟨(R u7 Z714 7),(R u121 Z2096 121),(R u128 (R Z3313 u126 126) 128),(R u7 Z714 7)⟩,⟨(R u22 Z1080 22),Z2340,Z3620,(R u22 Z1080 22)⟩,⟨(R Z1498 u89 89),Z2643,Z3831,(R Z1498 u89 89)⟩⟩,⟨⟨Z493,Z1831,(R u121 Z3028 121),Z493⟩,⟨Z768,(R Z2192 u44 44),Z3352,Z768⟩,⟨(R u71 Z1171 71),Z2386,Z3690,(R u71 Z1171 71)⟩,⟨Z1557,(R u84 Z2680 84),Z3875,Z1557⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1594,(R u50 (R u22 Z2766 22) 50),Z3964⟩,⟨(R Z570 u44 44),(R u37 Z1907 37),(R u57 Z3123 57),(R Z570 u44 44)⟩,⟨Z802,Z2259,Z3439,Z802⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u128 Z2464 128),Z3757,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1632 u64 64),(R Z2856 u103 103),(R (R Z4112 u62 62) u126 126)⟩,⟨(R Z649 u69 69),Z2028,Z3263,(R Z649 u69 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 Z2281 37),Z3575,(R (R Z969 u67 67) u81 81)⟩,⟨Z1401,(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3792,Z1401⟩⟩,⟨⟨Z453,Z1773,(R u57 Z2927 57),Z453⟩,⟨(R u7 Z725 7),Z2126,Z3319,(R u7 Z725 7)⟩,⟨(R u22 (R Z1097 u18 18) 22),(R Z2353 u62 62),Z3651,(R u22 (R Z1097 u18 18) 22)⟩,⟨Z1503,Z2647,Z3837,Z1503⟩⟩,⟨⟨Z512,(R Z1843 u44 44),(R u121 Z3038 121),Z512⟩,⟨Z773,Z2205,Z3382,Z773⟩,⟨(R u22 Z1184 22),Z2394,Z3710,(R u22 Z1184 22)⟩,⟨Z1562,Z2690,Z3883,Z1562⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),Z1606,Z2808,Z4041⟩,⟨Z583,Z1931,(R u121 Z3144 121),Z583⟩,⟨(R u1 Z825 1),Z2263,Z3452,(R u1 Z825 1)⟩,⟨Z1347,(R u128 Z2477 128),Z3762,Z1347⟩⟩,⟨⟨(R u71 Z363 71),Z1712,Z2869,(R (R Z4138 u62 62) u126 126)⟩,⟨Z675,(R Z2035 u39 39),(R u128 Z3298 128),Z675⟩,⟨(R u84 Z1006 84),(R u37 Z2291 37),Z3596,(R u84 Z1006 84)⟩,⟨Z1461,Z2606,Z3823,Z1461⟩⟩,⟨⟨(R u73 Z467 73),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2936 121),(R u73 Z467 73)⟩,⟨(R u71 Z745 71),(R (R Z2141 u44 44) u58 58),Z3325,(R u71 Z745 71)⟩,⟨(R u7 Z1132 7),Z2366,Z3658,(R u7 Z1132 7)⟩,⟨Z1529,Z2652,Z3859,Z1529⟩⟩,⟨⟨(R u73 Z522 73),Z1868,Z3052,(R u73 Z522 73)⟩,⟨Z777,Z2220,Z3388,Z777⟩,⟨(R u22 Z1197 22),(R Z2406 u39 39),Z3716,(R u22 Z1197 22)⟩,⟨Z1569,(R u37 Z2703 37),Z3939,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1583,(R u101 Z2738 101),Z3951⟩,⟨Z538,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3078 u44 44) u58 58) u64 64),Z538⟩,⟨Z790,Z2252,Z3424,Z790⟩,⟨(R u84 Z1225 84),Z2435,Z3741,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1620,Z2824,(R (R Z4063 u62 62) u126 126)⟩,⟨(R Z598 u92 92),(R u101 Z1938 101),Z3231,(R Z598 u92 92)⟩,⟨Z932,Z2268,Z3501,Z932⟩,⟨(R Z1367 u59 59),(R u57 (R u50 Z2493 50) 57),Z3780,(R Z1367 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R u50 Z1729 50),(R u128 Z2890 128),Z4158⟩,⟨Z704,(R u57 Z2070 57),(R u128 Z3309 128),Z704⟩,⟨(R Z1049 u5 5),Z2329,Z3617,(R Z1049 u5 5)⟩,⟨Z1477,Z2639,Z3828,Z1477⟩⟩,⟨⟨(R u90 Z478 90),Z1821,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u90 Z478 90)⟩,⟨Z761,(R Z2168 u122 122),Z3337,Z761⟩,⟨(R u7 Z1149 7),Z2382,Z3670,(R u7 Z1149 7)⟩,⟨Z1554,(R u50 Z2661 50),Z3864,Z1554⟩⟩⟩,⟨⟨⟨Z159,Z1590,Z2753,(R (R Z3958 u62 62) u126 126)⟩,⟨Z554,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3116 57),Z554⟩,⟨Z797,Z2256,Z3433,Z797⟩,⟨(R u57 Z1248 57),(R (R Z2458 u44 44) u64 64),Z3752,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1629 u64 64),Z2833,Z4105⟩,⟨(R u73 Z626 73),Z2023,(R (R Z3236 u59 59) u64 64),(R u73 Z626 73)⟩,⟨(R u84 Z948 84),Z2274,Z3528,(R u84 Z948 84)⟩,⟨(R (R Z1391 u89 89) u92 92),(R u50 Z2544 50),Z3787,(R (R Z1391 u89 89) u92 92)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z2924 57),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u7 Z720 7),(R u121 (R u73 Z2100 73) 121),(R u128 (R Z3314 u126 126) 128),(R u7 Z720 7)⟩,⟨(R u22 Z1085 22),Z2342,Z3635,(R u22 Z1085 22)⟩,⟨(R Z1499 u89 89),Z2644,Z3832,(R Z1499 u89 89)⟩⟩,⟨⟨Z499,Z1837,(R u121 Z3029 121),Z499⟩,⟨Z770,(R (R Z2193 u44 44) u59 59),Z3353,Z770⟩,⟨(R u71 Z1172 71),Z2388,Z3696,(R u71 Z1172 71)⟩,⟨Z1558,Z2681,Z3880,Z1558⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1597,(R u50 (R u22 Z2772 22) 50),Z3965⟩,⟨(R Z571 u44 44),(R u37 Z1908 37),(R u57 Z3124 57),(R Z571 u44 44)⟩,⟨Z803,Z2260,Z3443,Z803⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u128 Z2471 128),Z3758,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R u128 Z1636 128),(R Z2858 u103 103),Z4132⟩,⟨Z652,Z2029,(R u128 Z3295 128),Z652⟩,⟨(R u84 (R u82 Z997 82) 84),(R u37 Z2284 37),Z3578,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1404,(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3818,Z1404⟩⟩,⟨⟨Z455,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2928 57),Z455⟩,⟨(R u71 Z733 71),Z2135,Z3321,(R u71 Z733 71)⟩,⟨(R u22 (R Z1098 u18 18) 22),(R Z2354 u62 62),Z3652,(R u22 (R Z1098 u18 18) 22)⟩,⟨(R u22 Z1508 22),(R u50 Z2648 50),Z3841,(R u22 Z1508 22)⟩⟩,⟨⟨(R (R Z515 u3 3) u9 9),(R Z1844 u44 44),(R u121 Z3039 121),(R (R Z515 u3 3) u9 9)⟩,⟨Z774,Z2217,Z3384,Z774⟩,⟨(R u22 Z1186 22),Z2395,Z3712,(R u22 Z1186 22)⟩,⟨Z1563,(R u84 Z2691 84),Z3884,Z1563⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z1608,Z2811,Z4042⟩,⟨(R Z593 u92 92),(R u101 Z1932 101),(R u121 Z3149 121),(R Z593 u92 92)⟩,⟨(R u1 Z828 1),Z2264,Z3458,(R u1 Z828 1)⟩,⟨Z1353,(R u128 Z2481 128),Z3763,Z1353⟩⟩,⟨⟨(R u71 Z365 71),Z1723,(R Z2880 u64 64),Z4140⟩,⟨Z681,Z2054,(R u128 Z3299 128),Z681⟩,⟨(R (R u84 Z1021 84) u92 92),Z2299,Z3613,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1462,Z2613,Z3824,Z1462⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2937 121),(R u90 (R u73 Z469 73) 90)⟩,⟨(R u71 Z746 71),(R (R Z2143 u44 44) u58 58),Z3327,(R u71 Z746 71)⟩,⟨(R u7 Z1135 7),Z2368,Z3661,(R u7 Z1135 7)⟩,⟨(R u90 Z1532 90),Z2653,Z3860,(R u90 Z1532 90)⟩⟩,⟨⟨(R u73 Z523 73),Z1869,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u73 Z523 73)⟩,⟨Z778,Z2221,Z3390,Z778⟩,⟨(R u22 Z1198 22),(R Z2408 u39 39),Z3718,(R u22 Z1198 22)⟩,⟨Z1571,(R u37 Z2710 37),Z3943,Z1571⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2221542 ok2221542)
