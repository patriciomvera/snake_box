import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2401355 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3473719) (lf 141839281831940) (lf 141839281831940)) (lf 11476983971) (lf 14295801989) (lf 9076870068535266394278)) (node (node (lf 5436219409) (lf 3457381) (lf 5436219409) (lf 5436219409)) (lf 57728185999397) (lf 1728595) (lf 62129856929895)) (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 7583703087) (lf 6241869907) (lf 974935)) (node (lf 1286173) (lf 1107989974220161190) (lf 122610245099679) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (lf 3557072901) (lf 14564253833) (lf 15638257833)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 792726454291169416) (lf 51132995510293) (lf 62129856946257)) (node (lf 118208171532435) (lf 3959857203) (lf 68725987057755) (lf 1007675)) (node (lf 2080595991) (lf 855786745484361882) (lf 1013431976446263456) (lf 3522841))) (node (node (node (lf 92919001325701) (lf 3375445) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 15705260236) (lf 16040943787)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 129205167022243) (lf 1761367) (lf 132507057856689)) (node (lf 84628054252200188107210760) (lf 1482805) (lf 139103322218715) (lf 139105000063196)) (node (lf 8191210140627843104918) (lf 1564735) (lf 57731139264581) (lf 3391779))) (node (node (node (lf 112159850864772) (lf 3277149) (lf 112159850864772) (lf 112159850864772)) (lf 127005875314855) (lf 15906480269) (lf 8389501029)) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 48934106603545) (lf 811059)) (node (lf 50029859659795) (lf 34638307680279) (lf 9298167940976811344028) (lf 3227907)) (node (lf 88521223381137) (lf 12752126112) (lf 1892455) (lf 3309867)))) (node (node (node (node (lf 10872832132) (lf 3391803) (lf 10872832132) (lf 10872832132)) (lf 2751766563) (lf 1026937276964839556) (lf 9076870067985174806694)) (node (node (lf 11879456905) (lf 3408231) (lf 11879456905) (lf 11879456905)) (lf 89462576903014139050622984) (lf 6107619411) (lf 7584210991)) (node (node (lf 30238650327059) (lf 1867876) (lf 30238650327059) (lf 30238650327059)) (lf 7583703057) (lf 14967087323) (lf 7986667575)) (node (lf 86322065875085) (lf 9076653868811560468630) (lf 53332690051105) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 15638143113) (lf 16175145129)) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (lf 1044931881915957384) (lf 12544200348022960848916) (lf 62129722695761)) (node (lf 963857191877664914) (lf 3691405347) (lf 68725718605853) (lf 16980599003)) (node (lf 6375858207) (lf 1126002723126591642) (lf 7181475939) (lf 3277083))) (node (node (node (lf 10268844169) (lf 3490133) (lf 10268844169) (lf 10268844169)) (lf 56628003282983) (lf 5167947789) (lf 68727060930667)) (node (node (lf 29139004465157) (lf 3416479) (lf 29139004465157) (lf 29139004465157)) (lf 3288686629) (lf 103367511432038939215151126) (lf 8892402629997261095088)) (node (lf 119307817394327) (lf 11363446580124630417428) (lf 139103053766813) (lf 16980476124)) (node (lf 53328528793625) (lf 4228341807) (lf 13134568226422340206660) (lf 3211559))) (node (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 53331750395921) (lf 139104396091627)) (node (node (lf 99516339626117) (lf 116558702215196) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 123709622509781) (lf 2023651)) (node (lf 87421711769747) (lf 93694038668630720082395158) (lf 1826911) (lf 3326211)) (node (lf 10805780625) (lf 12752126112) (lf 56631493189671) (lf 3440941)))) (node (node (node (node (lf 4630618117) (lf 3244351) (lf 4630618117) (lf 4630618117)) (lf 6778298403) (lf 15503909063) (lf 62129454243881)) (node (node (lf 14027202705) (lf 3178857) (lf 14027202705) (lf 14027202705)) (lf 89464347826477860678582280) (lf 14295916691) (lf 132507192090855)) (node (lf 10256777044239291965458) (lf 16174686383) (lf 14967070931) (lf 135805122822326)) (node (lf 990879889489084564) (lf 31339638497305) (lf 12986944728738600517664) (lf 3162391))) (node (node (node (lf 13745036271621) (lf 3244363) (lf 13745036271621) (lf 13745036271621)) (lf 125906229469349) (lf 1044953874094915720) (lf 7449960547)) (node (node (lf 15944596496403) (lf 3539313) (lf 15944596496403) (lf 15944596496403)) (lf 3959808043) (lf 121510330785989) (lf 13577312605488510992432)) (node (lf 18143619768341) (lf 12550840499) (lf 68725987057741) (lf 1135045110511911098)) (node (lf 12819112095) (lf 68723570860085) (lf 13060772241828668530722) (lf 3490077))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (lf 56628540203047) (lf 14027432133) (lf 8389501035)) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (lf 11068532865974057386020) (lf 9076798002144061571270) (lf 1007735)) (node (lf 972865490711134356) (lf 12148162724) (lf 139103322218701) (lf 1720442135784570942)) (node (lf 53328528744465) (lf 11732412989545260630046) (lf 13134568226422339960868) (lf 3408169))) (node (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (lf 1384489) (lf 15101206733) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 14564384921) (lf 2056403)) (node (lf 120407060603027) (lf 93696104730989123407757334) (lf 53332690001951) (lf 3514795)) (node (lf 8264866511433774596240) (lf 55530505150469) (lf 108203214782563847118569510) (lf 3391797)))) (node (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (lf 6778331173) (lf 13356277897) (lf 15638257893)) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (lf 128104447402149) (lf 981902380739747986) (lf 131957436268718)) (node (lf 100615985504407) (lf 16174686353) (lf 16846119067) (lf 8389615707)) (node (lf 1302559) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3408153))) (node (node (node (lf 1188972292932182020) (lf 3178833) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 1026919682362613922) (lf 181426532859980) (lf 15906726115)) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (lf 32438747488291) (lf 990910679573217428) (lf 132507192107241)) (node (lf 84626873552489231146975240) (lf 12282388643) (lf 68725718556701) (lf 1711436586065559612)) (node (lf 14966579355) (lf 4094074909) (lf 15772475619) (lf 3178785))) (node (node (node (lf 5167620109) (lf 3342681) (lf 5167620109) (lf 5167620109)) (lf 100616656707747) (lf 15906480325) (lf 68727060930637)) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 9076798002144061472918) (lf 1007715)) (node (lf 1269787) (lf 12148048020) (lf 121510330736797) (lf 14093861976347205419070)) (node (lf 10805829789) (lf 12819292335) (lf 1062977070778040484) (lf 3522857))) (node (node (node (lf 2214731785) (lf 3342691) (lf 2214731785) (lf 2214731785)) (lf 57727649128487) (lf 15101206673) (lf 1135039063399416012)) (node (node (lf 7822230220957885309060) (lf 125356540198966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040583343) (lf 15101272217) (lf 1728691)) (node (lf 120409073901723) (lf 105015642742935) (lf 12913153249393756520478) (lf 3211529)) (node (lf 87650737709102135901454371) (lf 14295867589) (lf 135805726941383) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 12013854883) (lf 15369543813) (lf 8781695141208057757862)) (node (node (lf 9731940489) (lf 3506533) (lf 9731940489) (lf 9731940489)) (lf 57727112224777) (lf 5839167571) (lf 7584211051)) (node (node (lf 30238650343447) (lf 1736788) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 6241869851) (lf 974903)) (node (lf 15944730714125) (lf 1107989974220161174) (lf 123160269373598) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (lf 6778429477) (lf 14027366537) (lf 16175145189)) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (lf 1044931881915957412) (lf 12544200349672429731908) (lf 62129856913489)) (node (lf 118209782145171) (lf 3557187619) (lf 53332555816989) (lf 8255266875)) (node (lf 6375596059) (lf 1126004372998078634) (lf 1013430876934635680) (lf 3162395))) (node (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (lf 30239321546787) (lf 5436448837) (lf 9224444023324234498218)) (node (node (lf 29138736029701) (lf 3219847) (lf 29138736029701) (lf 29138736029701)) (lf 102266259726498) (lf 52232775721031) (lf 132507057660081)) (node (lf 84628054252200188107194376) (lf 33538930286613) (lf 123709890977949) (lf 16980590828)) (node (lf 1318945) (lf 34638576148527) (lf 59930430971973) (lf 3424547))) (node (node (node (lf 112160656195725) (lf 3211615) (lf 112160656195725) (lf 112160656195725)) (lf 100617059360931) (lf 8707854109071898083468) (lf 7315693645)) (node (node (lf 99516071190661) (lf 102264782405656) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 53332287348761) (lf 679987)) (node (lf 10404368998033204142098) (lf 34638307581975) (lf 9298167940976811278492) (lf 3252619)) (node (lf 10805813401) (lf 1556656) (lf 57731273482311) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (lf 29139809902627) (lf 1630279) (lf 1908841)) (node (node (lf 14026940553) (lf 3424615) (lf 14026940553) (lf 14026940553)) (lf 89464347826477860678582308) (lf 5839151123) (lf 7449960551)) (node (node (lf 47832446984211) (lf 1884262) (lf 47832446984211) (lf 47832446984211)) (lf 62125695639569) (lf 14832853203) (lf 16577781975)) (node (lf 121506572230805) (lf 31339772813353) (lf 53332689952801) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 1044953874766020804) (lf 1925227)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 1044931881915941000) (lf 12544200349672429617172) (lf 62129722499121)) (node (lf 963870386419859607) (lf 3691405331) (lf 53332555767885) (lf 16980598971)) (node (lf 86441664369572614550798358) (lf 9224227823600260169882) (lf 6778806307) (lf 3326235))) (node (node (node (lf 11342585993) (lf 3539285) (lf 11342585993) (lf 11342585993)) (lf 56628540153895) (lf 7315628109) (lf 7584194667)) (node (node (lf 46731190509573) (lf 3441021) (lf 46731190509573) (lf 46731190509573)) (lf 7315267627) (lf 103367511405016791359471638) (lf 1085498367919390896)) (node (lf 119307280490633) (lf 11363464594523139899412) (lf 123709890928845) (lf 8255299647)) (node (lf 18143888220177) (lf 4228341791) (lf 13134568226422340206628) (lf 3227943))) (node (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (lf 819750800968704162) (lf 62128917192721) (lf 139104127639781)) (node (node (lf 117108525670533) (lf 1277980) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 14564384981) (lf 2023635)) (node (lf 102815008792731) (lf 93696104730989123407855654) (lf 53332690034775) (lf 3350935)) (node (lf 123705863905425) (lf 1441952) (lf 108203214782563847118798918) (lf 3457325)))) (node (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 15436792007) (lf 62129454227497)) (node (node (lf 7674638256168252833928) (lf 3211625) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347826477860678565896) (lf 14698602707) (lf 132507192090799)) (node (lf 87421443301523) (lf 11879653521) (lf 16846151899) (lf 2056315)) (node (lf 990879889489084556) (lf 1531963) (lf 12986944728738600452128) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 3260747) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 1044953874766020744) (lf 7449960491)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 3959775267) (lf 121510330785941) (lf 13577312605488510795824)) (node (lf 31337759301653) (lf 12148170915) (lf 53332555702301) (lf 2072701)) (node (lf 14966595743) (lf 4094124061) (lf 15504023779) (lf 3522845))) (node (node (node (lf 1140957189) (lf 3473751) (lf 1140957189) (lf 1140957189)) (lf 10847144907794660253730) (lf 14832771277) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 11068532859376584917004) (lf 8191327264458147414166) (lf 974947)) (node (lf 972861642219094152) (lf 12148162708) (lf 123709890863261) (lf 1720442135784439870)) (node (lf 10625473221738958618640) (lf 12819325111) (lf 130307497681061) (lf 3424553))) (node (node (node (lf 1140957193) (lf 3539297) (lf 1140957193) (lf 1140957193)) (lf 31338833174565) (lf 16174948557) (lf 139104127590605)) (node (node (lf 7822122132367603810436) (lf 125356405981236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 15101272277) (lf 2056371)) (node (lf 120409073885339) (lf 93696104730988573316399126) (lf 6510338079) (lf 3522821)) (node (lf 1335331) (lf 55531042021381) (lf 108203214782563297027211302) (lf 3424565)))) (node (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 14564335815) (lf 128108608659625)) (node (node (lf 82814444134824463330082835) (lf 3539307) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318121824393) (lf 1744981) (lf 131957436235950)) (node (lf 118208171548823) (lf 1080961229026295952) (lf 9224371956933029675162) (lf 8389615675)) (node (lf 2214846487) (lf 94905178115550791936065562) (lf 1013431976714764496) (lf 3424537))) (node (node (node (lf 84122371432581) (lf 3244369) (lf 84122371432581) (lf 84122371432581)) (lf 1026913085091496068) (lf 1794253) (lf 16846266603)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 10994736881380318601250) (lf 972894631594852500) (lf 132507192107217)) (node (lf 84628054144109948558278664) (lf 12282388627) (lf 68725718491165) (lf 14020088513050138345532)) (node (lf 12819095703) (lf 8389107765) (lf 15504007331) (lf 3277089))) (node (node (node (lf 9887797112474236461060) (lf 3359067) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 13758931085) (lf 8389533805)) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 9076798001593970114710) (lf 1007699)) (node (lf 32437673631771) (lf 1499191) (lf 139103053717661) (lf 3162371)) (node (lf 10805829785) (lf 12819292319) (lf 1044961022799544484) (lf 3162411))) (node (node (node (lf 3288473609) (lf 3375461) (lf 3288473609) (lf 3288473609)) (lf 57728185999399) (lf 16174948497) (lf 1135037413930598604)) (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 1008925627905638552) (lf 1126035161941164210)) (node (lf 120409073868947) (lf 135802505322647) (lf 123710025195735) (lf 3227913)) (node (lf 11208532131) (lf 15369609413) (lf 135805726941351) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 125908377247941) (lf 9076843046387410583718)) (node (node (lf 10805715085) (lf 3539301) (lf 10805715085) (lf 10805715085)) (lf 57728186064937) (lf 6107603027) (lf 7584211047)) (node (node (lf 47830836387863) (lf 1753174) (lf 47830836387863) (lf 47830836387863)) (lf 3288670225) (lf 6107586587) (lf 7986798679)) (node (lf 85837127663781805736280084) (lf 1107986125593821334) (lf 122610177982622) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (lf 6778298373) (lf 15638143173) (lf 132506789388457)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (lf 8560081976655523119240) (lf 12544200349672429731860) (lf 62129856913457)) (node (lf 118209782210711) (lf 3557187603) (lf 68725718605909) (lf 8255135803)) (node (lf 4228112407) (lf 1126004372998078618) (lf 1859683) (lf 3195163))) (node (node (node (lf 11342520453) (lf 3424597) (lf 11342520453) (lf 11342520453)) (lf 56627600613411) (lf 6241787981) (lf 1941613)) (node (node (lf 46730922074117) (lf 3375485) (lf 46730922074117) (lf 46730922074117)) (lf 128654538793122) (lf 52232641470487) (lf 1085498367919587536)) (node (lf 88520954929301) (lf 11363464596172608782372) (lf 139103053766869) (lf 16980590812)) (node (lf 18144022470681) (lf 34638576148511) (lf 57731139018789) (lf 3457315))) (node (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (lf 127005338427555) (lf 1712209) (lf 8389501005)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 53332287332377) (lf 13651140118577370775602)) (node (lf 10404369013426501156891) (lf 65425170161703) (lf 9298154428528259072156) (lf 3260675)) (node (lf 10805813393) (lf 1556640) (lf 61029942616135) (lf 3375405)))) (node (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 21878194247) (lf 62129454243941)) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (lf 89464347790445215167578120) (lf 14430150867) (lf 7449927727)) (node (node (lf 47832447049751) (lf 1966192) (lf 47832447049751) (lf 47832447049751)) (lf 11879702697) (lf 16846135515) (lf 16577781943)) (node (lf 720662262378037388) (lf 31339772813337) (lf 53332555735073) (lf 3358995))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436579) (lf 972891882010476680) (lf 7449976939)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1400875) (lf 121510599237843) (lf 62129454063665)) (node (lf 963870386419851410) (lf 3959840803) (lf 68725987057749) (lf 16846250171)) (node (lf 10805829787) (lf 4094124085) (lf 7181492323) (lf 3375389))) (node (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (lf 30239724199971) (lf 6241755149) (lf 68726792478821)) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 7315218469) (lf 103367511432038939215052822) (lf 1085498367650955440)) (node (lf 720660063086346376) (lf 11363464596172608667668) (lf 139103322218709) (lf 7449862207)) (node (lf 53328528777241) (lf 4228309039) (lf 13134550210374361710628) (lf 3309863))) (node (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (lf 1035923583082487970) (lf 1513262256791060496) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 125355600674856) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 119311441764505) (lf 2023603)) (node (lf 120407194837147) (lf 93696104730989123407855638) (lf 6510338139) (lf 3449251)) (node (lf 15100813465) (lf 1613893) (lf 108203214782563847118798886) (lf 3522861)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 3557105701) (lf 14027382981) (lf 1621357445551800420)) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (lf 97318121824421) (lf 14430134419) (lf 132507192058031)) (node (lf 100615582834835) (lf 16174686377) (lf 14967070875) (lf 1024123)) (node (lf 990878240020267148) (lf 34638576050203) (lf 12986944728738332016672) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436549) (lf 1044953874766004360) (lf 109412288176133265261609002)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 7181000739) (lf 121510599237829) (lf 13577312605488242360368)) (node (lf 31338296188951) (lf 12148170899) (lf 68725987057693) (lf 1711436586065690716)) (node (lf 10671579287) (lf 8389107771) (lf 15772459235) (lf 3440927))) (node (node (node (lf 1946296333) (lf 3490135) (lf 1946296333) (lf 1946296333)) (lf 10847144912193109418018) (lf 15906513101) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 11068532865973654683660) (lf 9076798002144061571222) (lf 974931)) (node (lf 972865490711134344) (lf 99517749035156) (lf 139103322218653) (lf 1720442135247568958)) (node (lf 10625756950164884652048) (lf 12819325103) (lf 130307497435301) (lf 3457321))) (node (node (node (lf 2214731789) (lf 3228003) (lf 2214731789) (lf 2214731789)) (lf 22542605918217) (lf 132506252353741) (lf 1135039063399416036)) (node (node (lf 7822230220957885309074) (lf 1474612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 123709622493337) (lf 1859795)) (node (lf 102815008776339) (lf 105015642841239) (lf 6376087639) (lf 3547567)) (node (lf 2617548835) (lf 1459212463857246212) (lf 131407143526599) (lf 3473717)))) (node (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 14027382921) (lf 16175145191)) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (lf 128104984289447) (lf 51132995624981) (lf 131407344877742)) (node (lf 118209782161559) (lf 1466419) (lf 1810525) (lf 1007723)) (node (lf 4228128799) (lf 94905178124557991190806554) (lf 8302034753247350751392) (lf 3473689))) (node (node (node (lf 92918464454789) (lf 3293521) (lf 92918464454789) (lf 92918464454789)) (lf 1026919682161262724) (lf 1925325) (lf 15906726059)) (node (node (lf 15944596496389) (lf 3252619) (lf 15944596496389) (lf 15944596496389)) (lf 102816082649251) (lf 990909030104334484) (lf 132507192107185)) (node (lf 84628054252200188107210772) (lf 12550824099) (lf 105181121531399715726917660) (lf 14020088513050138345532)) (node (lf 14966579351) (lf 68723570810909) (lf 15772442787) (lf 3326241))) (node (node (node (lf 86321394720901) (lf 3490139) (lf 86321394720901) (lf 86321394720901)) (lf 100617059377319) (lf 15906611405) (lf 7584194637)) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 1777753) (lf 1007667)) (node (lf 32437539397651) (lf 34638441930791) (lf 139103053652125) (lf 3187075)) (node (lf 123705863954585) (lf 105015911309487) (lf 1062975421309026468) (lf 3195179))) (node (node (node (lf 5435957257) (lf 3391845) (lf 5435957257) (lf 5435957257)) (lf 57727112241161) (lf 132506252353681) (lf 1135039063399366860)) (node (node (lf 17044108140563) (lf 117660227125306) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 1794139) (lf 2023543)) (node (lf 981871590655615122) (lf 135801968320663) (lf 123710025195679) (lf 3178765)) (node (lf 11476967587) (lf 13758931077) (lf 131407143297191) (lf 3408183))))) (node (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 125908377182341) (lf 9076870068535266164902)) (node (node (lf 10805715081) (lf 3359079) (lf 10805715081) (lf 10805715081)) (lf 57728185999369) (lf 5704933395) (lf 62129856897071)) (node (node (lf 47832447000599) (lf 1835104) (lf 47832447000599) (lf 47832447000599)) (lf 7583703081) (lf 104576584825608357357961242) (lf 7986798647)) (node (lf 85837127663781805736230924) (lf 1107989974220062870) (lf 1843297) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3260743) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 15637979273) (lf 15638241449)) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (lf 1044928033423917192) (lf 12544182333624451366932) (lf 62129856716849)) (node (lf 819742003801809042) (lf 3959873587) (lf 51133398294557) (lf 16980599019)) (node (lf 6375596055) (lf 1126004372998013082) (lf 6913040483) (lf 3244315))) (node (node (node (lf 92919001391241) (lf 3473749) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 6241755205) (lf 62129722712165)) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (lf 128655344124075) (lf 103367511432038939215151174) (lf 1085498367919587504)) (node (lf 88520954929289) (lf 11363464596172608782356) (lf 121510733455517) (lf 139105000063196)) (node (lf 53328528793629) (lf 4228341815) (lf 59930162274341) (lf 3162407))) (node (node (node (lf 148437157003280) (lf 3318163) (lf 148437157003280) (lf 148437157003280)) (lf 127005875298467) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 1549291054346977304) (lf 2056439)) (node (lf 10404369013426501148690) (lf 65424633159703) (lf 9298167940976408625308) (lf 3285391)) (node (lf 15100813469) (lf 12752126112) (lf 61029808365639) (lf 3391789)))) (node (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (lf 3557072931) (lf 21878325319) (lf 57731273498665)) (node (node (lf 14027071633) (lf 3506535) (lf 14027071633) (lf 14027071633)) (lf 89464347826474012186542088) (lf 14698586323) (lf 13503521126143666995246)) (node (node (lf 10256777031044749778962) (lf 2064508) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030849705) (lf 14832853147) (lf 16577650871)) (node (lf 8117288054694580748428) (lf 31339772715033) (lf 12986944728738600517712) (lf 3490067))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 1044949476048404616) (lf 7315742763)) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (lf 3154468899) (lf 119311307530437) (lf 13577312605488510992464)) (node (lf 1253401) (lf 12282405043) (lf 53332555767837) (lf 16846119099)) (node (lf 10805829783) (lf 33539064504349) (lf 6913024035) (lf 3391773))) (node (node (node (lf 756688309946753156) (lf 3408215) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540137507) (lf 7315496973) (lf 7315742821)) (node (node (lf 46732801122309) (lf 3506557) (lf 46732801122309) (lf 46732801122309)) (lf 7315218445) (lf 103367511432038389123694614) (lf 1085497268139327664)) (node (lf 7969714099905612644488) (lf 99517816152213) (lf 123709890928797) (lf 1720442135784570974)) (node (lf 53328528777233) (lf 4228309023) (lf 13134568224772871192612) (lf 3375401))) (node (node (node (lf 11678236816) (lf 3490145) (lf 11678236816) (lf 11678236816)) (lf 1035927981531652258) (lf 1513271052884082704) (lf 132507057823949)) (node (node (lf 117110136283269) (lf 1376296) (lf 117110136283269) (lf 117110136283269)) (lf 11745452199) (lf 15101272279) (lf 2056419)) (node (lf 102814874558611) (lf 93696104703966975552176150) (lf 6510338135) (lf 3482023)) (node (lf 15100813457) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3375413)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766533) (lf 14564253893) (lf 132506789404901)) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (lf 92919941079177) (lf 14698569875) (lf 131407411994799)) (node (lf 118207768879251) (lf 132503030800529) (lf 14698569883) (lf 8389615723)) (node (lf 990879889489035404) (lf 94905178124558541550665770) (lf 12986944727638820388896) (lf 3375385))) (node (node (node (lf 1188963496839159812) (lf 3342667) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 810740302977712260) (lf 876621) (lf 16040960235)) (node (node (lf 29139004465171) (lf 3424627) (lf 29139004465171) (lf 29139004465171)) (lf 7181131819) (lf 990910679573217476) (lf 13577312604388730732592)) (node (lf 31338296188949) (lf 12550856883) (lf 68725718556749) (lf 1711436586065690684)) (node (lf 12819095707) (lf 68723570860061) (lf 15369789603) (lf 3522847))) (node (node (node (lf 1946263557) (lf 3539287) (lf 1946263557) (lf 1946263557)) (lf 96218610196643) (lf 14832738501) (lf 7584194661)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 11068532865974057336844) (lf 9076770979996205891734) (lf 974899)) (node (lf 972865490711117960) (lf 99517749035156) (lf 139103053717709) (lf 1720439936224313406)) (node (lf 10625756950164884619280) (lf 12819325087) (lf 1062977070778040516) (lf 3506473))) (node (node (node (lf 5435957261) (lf 3309923) (lf 5435957261) (lf 5435957261)) (lf 57727112241189) (lf 16175079633) (lf 1080994218402152652)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 14564368537) (lf 1859763)) (node (lf 120407194820755) (lf 100617327796375) (lf 6376054815) (lf 3178761)) (node (lf 6644097059) (lf 1459221259950268420) (lf 131407143526567) (lf 3506485)))) (node (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 15638143175) (lf 132506789404841)) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (lf 97318121808009) (lf 46734814781461) (lf 1974385)) (node (lf 100615985488019) (lf 3691421747) (lf 53332555817045) (lf 1007707)) (node (lf 6375612447) (lf 105015911276699) (lf 1013431976714698912) (lf 3490073))) (node (node (node (lf 9731907717) (lf 3342673) (lf 9731907717) (lf 9731907717)) (lf 1026919682362613892) (lf 1925339) (lf 16846282987)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 129205167055019) (lf 990910679573102740) (lf 132507191877809)) (node (lf 84628054252196339615170568) (lf 12550824083) (lf 123709890978005) (lf 1711436585126035516)) (node (lf 14966841503) (lf 8389107741) (lf 1876069) (lf 3359011))) (node (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (lf 127005338443943) (lf 14832738445) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 53332287348821) (lf 811091)) (node (lf 50031738724379) (lf 34638307680295) (lf 8265136760400524181660) (lf 3195139)) (node (lf 15100813471) (lf 860289795624386718) (lf 1062977070777794724) (lf 3244331))) (node (node (node (lf 5436088337) (lf 3424613) (lf 5436088337) (lf 5436088337)) (lf 31339370061861) (lf 1080987069898653840) (lf 1957999)) (node (node (lf 30238247673875) (lf 1523770) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 6376104027) (lf 974951)) (node (lf 981886983952621714) (lf 855784546461073558) (lf 123710025162911) (lf 3326221)) (node (lf 12013838499) (lf 15369674949) (lf 9076870068535266394310) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p2401355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273a56cc37f052e0d5256bc3b113dd2b561aa8ad38df212ea568c6dd0dc21cf4567c8810b952b360268430959716b42d7891e959314b42524ac78db61292562c31f14e52b0e08180ff12552b0610e8abf863e0d2249cc3b112712af61a489cb8dc612923eac9cb0fa92aee39e8ab99456129255bc73713021ada55ac25913192ace083870906d927960e6859691032794440479f93a61e7a3d0c6530e6d1e6e45f879a8eeb1dd43d047838f06019a558c7f102852abe2d385ea955b039c1a94aab924e0d2a554c3c107d12a9e0768352954b06e40bf476f8ede1f52163c2e7058d2a8e130838092631bcc3738007013a24c41c282f507051f4e45f87d2954308c41a84a9f8c2e17624adc123070920c641884389087256c42149a790fa1f42459c5a709061c1425389a71082235445945898b1204f2546c0a515192a762e686df094d2a6e08e83828c37186c2ec4a99818e129a54bc2fd07c12a5618a86ce828f051c1504a938c521b3a419c2590701085e10b82928ecf10e43b388329523091c1e1836a951f1bc41fc84eb096d2a360da817e951721c43cf4a898806176a3b6c7f30fea1db43b788cb11022a1e39e86d90b952a161d6832112952a0e2d9870b082218643024a818e0e092c1b54a7f8b961b6439b4a7d8c1e092c1454a7b87460e8439781b502f929e6507874314ef115c508482d88ce11ac21c805b105a23043be4a678a8a299a53ac0c70699213646a884c847f0cdc1e983a4847308e4002823e94e70eec1a24a7188ba18f42204a6f813e29b6287817c90271e1c450881294d708cc1534a69811a01ba533c48f097929962d983ff0c32176a531c233080e176a530c6690d89297e34885b90bfd29762bd849309a1296e08c806e92ab25544034a59927a290252bc48f096d234e46988d50fdd295649988c4861f0c3c0374a538cce29462da85d6949f039425d4a4d808610042184a4b86320c440374a49811a0bb4037475d8eba20b421c4a478d0a15bc3aa4a4591861d7a521c6210825290638a8736947f0c841d8834b147b24f439b4a3b917e232a51cc6370d320be417983a2941f1d243a286690ce2283a51bc41113ea1bd43024a35890613223abc24104c2242c2d386ff0bd91d563ab86d10ea928ce390839694631b5c36e8752945f249c1a24a2d91ea08744844a2b9196211645f884494531c0c1e3836c944f1b7439c4a25861a0f84511c2f5055128861ff85d6943f1a143574a1d8e1e0e0a50dc41109b528662db85d88f6320bc21c47718ee21ec250bc7f90695276e1ea89da942b15bc3a94a1388e2168a508c727141f1ca42204a0d92ea2312505c2a903f60aaa504c52d0b2d281e1e98382940b09740374a0392a6129a500c30f055127fe4a9834a93fb0cfc19e800893f716cc2eb47af91921eba4fcc45908ae1d024fbc795104f228441349f588221c2c26b49f38e2a198439b49f1892212ea4f7c71b0e7127b637485d893d70e0c4f4c6e70749279e16b89c90e6d279645688cc93c70fac0d883e293c30ffc2ed49df84b20a824eec9270b99276e1eb806e93b309744e6c9cd07b2275e376838693ab096419c837e93a721c446749d185d6273e0d8806e939b0f641bf49cb8ede1fd23d9c7750f65272646687eb915a1faa4e3c30d00dd2716453887d919221f24e1c2ab055207ec11e49c184520d42480c3bf076624024dfc48f09711146219843108a210224dec0d3015926ee3b6886c93471bd42db89a3097526e624184a6936f0ef429c873c936b104430249b38f261e9646187a48fcf23243f349b18fe622fc3f44985930a210a4d7c33501a60d4a4d6c4f701aa054a3eec8c30fb926ae19883a893530cc41a849a789061b9227cc4f9120d269627b890293470354004487f917e21fa4d0c4f11209267e3138231054d267618a86cc8f2323043c8499b8e9e26664ba8868932f115c3a44995866a0d4a4c9c9330f9d26461e387528ff71fec46a8796931f019c21c8783118620ba4c6c381070a06ec09444af8dea12bc2ed498b8ab61d124c4c54d097121be438886e930f1644463c8c7130b23244354983891a135a4c0c937114d25fe358874f12fb25d4452497b866a036c1a9488b917e222a402c775100925e620385dc92ef21ec4bac8d511a525ce44588bf11b125c6197838292df1cac37d496d836a0294093496b8ade16424b4c55b0e8d259e46c87ff917e1ffa4b2c4c912c723644b0c8bf10a11fe63ba87f892bf1234268495d827e1fc63f8895b91921e624acc6450e6d255e37287391166255646a88c492a724ec3fb495181aa124425c494f8a721ce23bbc8b30dc900e603380390f0223043bb478b90561dae033876b0f15253629a8590838305640e0494b842a0d124a4c3bb128f088c1a24945840209ba4a1c6450e79250610e8344927f0c8439e8347127b246c465493b8ee2212249cc321068d24de46488c6926b1c1c2d382190496172c2f6887b110f2354443493391aa1fea498c00904da02741c2492f8006001c11d492d830e061402b815d02b624ae00080670ebe230c3c1476380021d863b187609253172c493c7f5124b22b44404923863e0d1a490c8c91085247e00084390ec222f4418491d887e159248dc76d0fe5246638d8736922f23243f8491583fa0022489c2510d0e17b2299c4670a66165a488c3ff096d) (q (ReplayFast.packedGroup 6 0xf2c3a9456787f6159a5dac3fb0c32175a4bfc6110d0a25fa5d9c197004608ea5d8c70112092ebe4be86b0975b00bc0a14bab8e4e19ac3a347818b9a221444187f912760d243718a9881fb08541c88a750fea1fac3fb8b6505ae0b4402c805701f91d7616b82d100b60adc3ae877c81fb031c19082b305620adc41888370ec61dac243815d01fa1e025cbcb9709ad2ea6205867f0bfd2e9e41288ab081a0d242f5885f0fe92e962d3860f0b952e8e237875d10712e86339866b08812e7e10c85ca973b02740944b9b909a1e5a5ccc9c50d612e5e092858309a12e5627280c10a5e12925c9c72114292e46003800501e52e3e3908b7c971b100c2eb4b8b865e0d425c4c5ff0c0a2e1e17b8698970b10442d98a830bfe0bdc34c826b0c6e07ec2ec4b838e9e258c2634b818a3e14ac41b4b7f8d061ec250ac70114292df637f86850ea12dee3b28825081d2de6383824b0c1e2de22c4c107090613943f787f7109a2a2c49d858896f3169c2f74589902a16242524b77941e24325bac1b7037e146a5b9c8b906912dc62b68573131d2dbe01a81d102852db6482890b04822a0a5b5c38f028604f401a8ac296d30acc2d781f896cf00cc147409b890e03fc04d4b65860a015416b4b638e4e1ca4339844096c3121c2524b5f92ce1d42074c0e901ae00225aec0c7068d2d6e19a80d706a52d6607d8a2896af119c4c749b38132058c4d9810e96ab10442ff86f509a12d4e540899305152d461e38703064e0e3c514836b15f7091c57d4b49856224aa57dc243158528fe3428657126927a640188550995235618386b6919318dc34c48c380d20c6a460c70306d522fe0da80a5025922f637884b891770c7c44a83471173245c3fe48b78e5e146a45ac5b50df5024e024847b012522b60b9872f047d22ae19183250ec5228622e8459097921de3978877074910a621484ba913b1bb44f4489b93b601bc0b583a09133055c0a684ed0259225e37c84bc912b0c7c1b6488d863e0daa43cc33f0751180e30186e90c0d21de0bd800890cf1c6c51f48158e122bea3b4c8150ed11f8e40a87e28f7b20543de47ab902a1eaa3bfc8150efd10e6433843880cf219c033483d90ce20f2414c8671051000645080008f8322f43e04871917a22523e5c8bd0f95209645e88248f63230c3d8475f91861d7a40dc8c310351dce46087729043230444e47db91821f6a3e3c8c10f8d1e8e46087a2902f230441041ab902e06aa00bc817002d1f6640b87d88fdb205c3f6485b917e216a3c7c8bf0f1d20d646488348f1323243c44809919220223dac8710f691e06438878090ab21c442a478d915a1e3243ac8ad1155217e456888c8f8b23543e2450791aa141a0fcc8d503f1026e46a809a8dcb22e4372485d91761b9242dc8b70dc920d645a86e48c6b226431a47c5912e18d23e1c89b0c6916c643b85b08f8321d42d847bf90f216c2283c85b0a0d1ede42f85068f6b21742834439906a10e20fcc7bf03f11e3e3e181f88f1b1f140fc47898f8207e20d5c7b703551e163da81aa81371e3404d47818f1e026a033c78900cd1dce3c080668ecb1e1403340178ee6005a000c76500011da63b48000925b0ecc49649358c1e24d257dc4e1169128de3858a3693d70cdc4f549138e0e244a57cc62915f1293627b8a4c94530c9c514499f809a267a4a2c2ef128929be1798afa8317062c5374b4f8d0a169c2f64b4d958e1ce25a5c70b082217fa5a4c483020e1322522c41115990e9e1d380668f270004522879289b314e426c4b47864a0c8c10d8762968b1d4435883030e9e1ac40d4830b0f0f1e1c1e848fd820e23f23afc75f0001274601e82a0901f205c407480791aa201a046c08d13a12d0e2db820496831b842e54b3f82460e0a3bbc8d50eed2cf639683a28f4f044c24b80ac8ec3058c00087610f4d20be21c868f105e230c44f4b3b8e1e04941c149cb93960d1a59ccab90e712cde0268156966b080c37d4b3382fa0e92598c5770aea263a3dcc7b900cd074e03381d30f731e0446087b8965f01ac03483de89b30ef40668a3a89a7134c37584d8965b1c5439c4b2b8e16104426c48138eba20623c3c81300cd0e9e450878687430e9c37983a096530c7c5404b278a1a143c1d24b2583860f9a2b2c1810ac92c8e1a48b218faa0a2a58fc3c107452c7608b84d49637047426a4b198906129258bc483157528161c183810232281258ac11502992c4e12e83808fe71c543f94b118d9a1b3c22e8b0f8c6e1102586c1e303da1582585c02701ed2c261e0867f0ea12c1e285850909a1114e22b845308552c161ed83d900dd1db6568876d0689252e18f894a96070c4c4e349d3823a055248ec43d1239212642489d30e7d2c0624184ca8acf188c2eb45618ace10ec2b04a6b808a29aa51dc3470fe71fcc51d873895ff16cc2da869c95fb1c3c37d4afb8c820b1257cc31700960aa257bc32107620d2a57ac4890ad6131a579c7150ea51d6e460875b0001207645e881c95e30134154477b917a1dea577c107039a13244ddc59110a326ec4284a718de21d143a1850b14e12bb6338874095d70d1c574c95309492b9e38d8ae58a6a1ce241bc83708712b8627280c715c12b8e10e86130525269e2d3860f14fa269c2e54ae182861fc41a34adf863e0dba56ec6eb096d2b6e24684eb0971273e1c2838305ea) (ReplayFast.packedGroup 6 0x26b608a89ac99ff2b3c4f94c578e1a315a3adc75b10320fd267ec11902a933ee0ab81af02a51f2e3e5876499f302dc1a34cf78c2e27ea67ac21d0ba133b60f28cec99e71a442dc8b4a99e30c541514cef8d2216e43004ced83b201ba22fc191031a117c0304ceb8b662a0c61a8b4a80fb01ec03e86b6930710444c14ce980fa01e42ca4ce78e2e194439b4cd58c1a33524aec4e1020e0c7c063895d16b933961e083e28f3b074418581410d6e21d43ce492b848e090c4954ce384ea04fa670c1bd024d337e272852d0b213376628878293331d4c4cc8590975f2ebc3a84cdb827e336605a80c50ebd335e628836e99ab2df43428bae96bf1c0c30285ff048219fc5af888c999b25d46204af58e322bd4666873899a71bac25d4cd18a421c6439c444b8e721cdc2258521106125ce3428972999f1cd4666c937109d15ae2b8856b131d2ba65a08344944f031c51388d111961fe442289ca944f031c513873916ba1b6c5744ccb8c26087414546498c921c5c39b4cc98d121a0c4c74b47869a2d1c1a34cc78906031c5644987930e1ce2662c8c70e71330e00d8027054d330600f802b054d25360e6894c92e72df44b985f0955f183437f8685155d2d3e3068b4e99130e3c6444cbf9882258c2664cbd86721c3413383889977135c26881bd013a049a64cc8030ffe215446c8c98930b26142c8496587020e141e080fb12ca1d5265cc7730efa016a65bc157013a04b265ac985094532b638e8cac9967120c2634cb1891a12da657c68516fa1d5438e8b70995b1c7c4c74cab81be0d4a654c5450971329e38f874e994b10045274b5788d62d5a651c10709c62acc37184c899431b7c2e74c9f9332310264ec6cf0d8a0bb434e4c9b8d9e1b141768afe974b08745d24c9989921b6c50a4c978816133264ac6570d61250618f89409833248425240f98db6310207ac0f5000603e24e3cc9518322c140ec89c707c532560f28c9386260faa648c7270e851fee1b787fb027d323e2978c8d890612942638c8b9242213a644c0c70b122b0245dc0c711751e060638780990f1ddc3f74c85880e009c2ef4c83866608b41a84c8189922e6c09e4c7f8b6e08b44f04c7d839a04f253cc66d0e8629e437785d698f71be425c4c798e4e1bea63bc4eb0975260627b84ba8e771cec4c086b298eb216c465400186de0dac00081a50f2a043a639c4e5063e031c1c68ac912a60d1a55cc0c10a722ae44a745ef8daa120c24385ef0ebe31c6411840c88c711cc2314c6d85de31b2113c22706913196006800f18c931be19f816f074930c65598c31102931b610082c4861f0c5c1874c6b804e03ca634c3ed0859319e1978380940f0cdc5034781872208743c086e10dbe3196501834898c71034630c82510611e0610e878098bf17b42f582490f171e2c20640a7814e04b262ec6ed0dee17fc30486210407080c1354c5b806602f40a14c598dba1d4262bcb0507020e0c1348a5a980f193c60349838e1e04744c14c558672314e19d800898a30ca4195875e989f08644d34c4d87fe176c625c6f5097526ee27289bb102931265208c4793021ac23cdc79b10d9311661b866118872494466873698831c042b7874e987f1cdc4c086ae987b194c10e8737127a0d125d4c701109a25d42638ba90e9d30ee1c78c1a981b030429c8c0d129d305e1d88c17187324f456b4c378cc22e7a61ac2f704d5210e2538843027d30ce2e486df094518be1cc8099072e0e6431781630f5620da55bc65b060e2ada618c8551005266e4cd858e985f048c24a89f4937313844dc4c2d81ae0d5a615c4e50a5a303439a4c29865e0d52613c33506660022612c4e11631308e31887769843056c0e28184983f10442ff8605172e0bdc60ec43f0d3104c629684830e0215bc56484c90262164260dc3c7064e2e4c4b38ab298332c141f24c1787222f6a60ac4e51591304e19383c71502259c5c743c5878a0f0c3b24c11892e0cd437d4c0f82be2f2a606c8cb108a12aa605c47709de168a604c0d7032d301e2d48b9e980b009c0044c038336069c2c8489f913e1a3a4a7c71b076e253a548c32715212f1619381031789300641885ab0ec52ffe30e8bfd8e1a16ec133860097f721f449083f3043e2a725fcc3c70ea10e761e3839c97ef1a0c3a84bf583420e625f9c5370cb21cd25e8cbd107ed2fc60a184ab00660fda106c5ab04192fbe2d986190bb1286e3858a1a8d031a042f54bed909a132a5e0c3eb17820f925f5cbe90ec6085e019821697d30824121828a97cf0dac57d836c97cb16dc2ee4bc5878a0db232acbbd178a19543d846478caa191c2e388370ed2121c05a84a697c719b43a04be1860a0a4a5efc0350396050a5eec05b05a52f6e1908b5c97b30f3c1e68782841b08342e54bd7839e165a5bfc6b716fe11ac3c14bd58a3e16425e9c32f06a51116222844309552f46019801505252f3e22387b090c3119c295858e888f129422384a68a7b1d9c430853c979b12140af8527179a141a5c2c70b0c322e125e6c48509fe12925e5c4850a3e15b428347938906121c3c98110979306740cf87528f731ee40ea4bb78e4215cc5db4b7f8d6e1ac42338b7e978f1c841e486890ea12f165de85d107de1ec25e1c67f0c012f061ed8a4a977f1a1437f874e977b191c2d485ca9777121428f84a497731a0c32386b0976f))) (q (q (ReplayFast.packedGroup 6 0x1cfa355c3ff09751a9e35586a69337240c246890490ef0f541d481fd05891d5e2b78c30826f05ec19f8007000610fc09b8876883f227409bc3a907aa0b1209ac8f31aee23bc47a8757121204dc47f83d3066e04d43878833070635ac0918009046635c209ac8f311ea04dc47f833707a635dc47787571212161c34f89050e02138c2b789b51216104c342841f109e21ac46b8bbf1aba1c4c36d890f099203ec09a83a313b227542c8851d17560b1220fc627120a0f4c097892114d62ad411582330012107c6bf86e9133635ec27d8d3f0855266e119822b001235fc374862707a6288469f842f052e0dfc68e889c883f0c4c025842f011e0fa209bc8f511e635dc47787571212161c34f812f0e42107c4e889050e02138c31389b51216104c3428bbf11be235c46e87f9124224dc4378a6b045608cc0048ab5026e012c218842f09f61194248899b0b2a14740e684bd1a9703644754137875a08cc1158009040e26d42098627120a138c1908587025e2c146bf86e91af635e423f842f08560a5c27d837f1a9614742c8813706952ad61f683ff1b02240a535c627120a04bc6b78a6b1b062ad46bf80089b071ba44f085db12060fb46c0c0c7137135fe5828a1704ba348a6bcc6450ce6243c629c3ad148129ae31384031a9234fc2ef4a1794d6314c1c049d1883e1c8447a88f31aee23bc3ab89090e1e222448589d1177e097412c88df0ff2203c50b8d718e1e189c6b78d231676002437b8a889adf0c4c3e24a178e1e0c84103823300120cec0918495075a0e0c1e0839902b202b4057834a883f23d419088f31aee23bc3ab89090ad215bc68f89051112242c4e88259083e081c11980090676048c24a83ad070613541e084eb171e240c46f80c7142d107e6bb88ef11e623d43ab89091a3e15bc482888913a209742b48d6f16761bdc37c8d7106ee135420b841f0bb535be6bb88ef11e623d43ab89090626012c31382aa93a3242c19089d1067220cc11585b7078208145c782ad11be203c1d68a3293a3256c004823313a22c141bf81251ade01ba4e8c31313a135be18683d907c5351607580088f170f4c19b83808eaf04bc3c589b512161bfc342860d0eae21ec47c4757910e25d43ab874f0eaa1c4c39083c111fe0dfc19b823f070234963878d1c936b09843108889120a138c4da8cbf960a012c18982a8936b1c04386837f070203ec37b83370c0a180447f840b0cfe1c8465f48898c421c3413089b48f1715bc2b98d1f120a22243c5890b0c4226d620889b50c0a0c4c1868d6e8f171a1430688f9138a21ec43f846b110e22a45578d790f152226120826112161bfc3428d25111221f447c49b584c218846a289b498c715bc2b68c6294d7189c5354d458dee1ba413086211a8935f62ab84409af7189c2eb4d798cae0c043584a5187fe189c5284d77872223d26bac7270cd61d0a6b9c88b11b22e3a2e3c2130b8d35c637c837709b535be37b8b3a938b195c47c89c5143d35b61f6864518552cee5828b3b00dd35ae19b825d07ba0e026b4c4b7097200a404e80089acf15743a448f98446195c695403d862600f415548f391ea0e3447d48ed91da23cc1c588f89acb001400d8cc300520aac2ed82e90b6609ba506ca0d171d2bbe57788d6956b001c55a4d63892a048c26d4d618056225a6afc38503760e026aec7150e9d356e3678d290d99356626586e590aa1b926abc4830a72030455d4d55803e0a826a9c4990df52aae32b8223155634aa6a8c3bb04460d2a6a7c05d031930b619a8c2c918f073429a8597118e1cfa621c653188634ba6a6c2a3003a0aa255ac339156920ce19c88329a97124404e84bc8267138c0994d49808a100c2174d4788ca00bc2174d1d814a34726a2c3810552012c5824cd58dfe1a14329860d19aa1ac41e088a50702221c1208d249a871d342c94d41808a08cc1554d3f88aa11fa66ac7150ca63352350c4df0a5a15bc38a88cb10da236439a858f0d423102099c7010265270619989c0826715bc099488f8906223a69ec3c7172534ee3298c489093030429c8849094934de060853916712b263958cb48267120c0998137026a34dc564413389c614b42c8886910d621344908a35026630924b2c459081103e624187050ade03e4342824112c934e667683e081f31a143808d2501f2222c07d88d907060f045234d37991628d269ac4b91a67036c0044d3187a60f8a697c6531a5534b63818bd90f0615cc3a949578e6a232c43f85cf093e255a695c5a70c1a172a5a7c6ff169d348e19d8b051a4601ba3cfc79f027534a631b869c95df24dc4f9488f8a5e2bba07cc56f0d0a3494447888b10aa236407c84c89a4f0c9c1e383729a4b169c30685ec9a47047c1c14d21809a0aaa3e2c04b05551a9e5ab86a70f89347e387856f120934760da81289a37180420f86089a33038427b84be931313a44c44d178672099c1c24d1582a2006c0aa4b4196820d2a689c01f0811344629c8c2491cb033405f88e49a1f14d44c34ae58e2a2b924adc33b12b532d619883a493af32d42c7437f93ae0dfa686c6db0e9d342e0d68a689a1319c433484408c0f1c2c31084110c0d341e1d9839899c7338c1b74d05958e1cd2323c21d064a02cc1a445c78b8e191c24284a69a07148c2b68590980316a46004d018d0a17b21c3c313061a2c140378119070d) (ReplayFast.packedGroup 6 0x24a6494834482ff06340cb850f02fd2e5e593844096ef0ebc47f46d18e0623ec37f890b0da223bc38088891209284e25b8029097120966fb8c148da31c04509890509d62094368890d0e02284c48286ff12161bf452eccf30c3a10444af84530a121102412c6fd14261bfc4858701120a1c0c47d849b13361b4448684eb19e630bc208882512bd28ee200842a904b12e425b802907f2315400484410b761b5e28986fa8da328ec48483910da21b5c41283bb187920963808a130e061bfc37e890f0936266c47d8905121613ac5cb854d104a12da3f9c7f3068928ee5bb851d147623fc52e83b10dfe242c50983910dae2b5c46887f9068a081c5324b778e02284c24d899b120a2a3e275891094bb1c044828a1309361c0c37f86fd121e29742a684eb172d297638188fb0e021bfc4858a130b7e1bf45bb890d151e29744834b7799ee2f8c2028a10951f161c37f890b0c321a7c37f8a1309361c0438186fd183d28ee37f890b0b661c04509849b13361c0c47d890507221b4436b86fd066e1bec395872d0e5e243c2208a8f0a3a156447583bd017e28ea509c3910e021bfc36a86d70dfa242c4828903018e302c4878a13120e139410a83490fee1fd449d89251b6a2a6428e83ed1c2224245bb8c798da631e2708c5b3175633dc20886191711381e30985ca9427031c1c886d7042a0d24605890f0e0623ec38089050dfe242c37e87f5124a284c52ec909120a242c706841109de18641338a5d185e00245d0840313f5284e138812f0da61bf4509890d18f3195c3098b9e98170eec6054a13882213bc30e8cf308ee2974703844108660ff422b8a13010e013a605c6d5018e1b5c1c88b5d0fee24ec60a89070da2136447581e71236232c596851d14821c044828c0b0cb62432412c825005230bc20883f90012297422083390b7631e2703c61d08ee10aa5cbc90b120a23ec4cd89030822381c4af8b970a26142437d84b7097200a462a4e0f8e561d1a706c90b120a2a0c4844e0b87fe12fa60fc90b120a23ec4cd890309d6381c60f4e09920623ac2ad890e9c0f16ec37a841109d627d44af8b970a1235a2702c32f154132662b78c9897af11ac5eb4e038772248a700c7691055289e2968a269177041c45d46598cb21cfa6ffc65b0e6d21de43b83a49a4b0e04692837e9b73078c1f047cb9b720d3212ac7cb04a937f636d8bbe9bf708b411a8df9892200226fbca2b0e6937d62d581f88fe304fc3f88ac09be708041354df18ebe1a243e44def822a0e126f6c21506992a6e3878a9a9bd700dc3bd8764884b12f421284b891830c9c4604de981da2f4a635cb8b18d62f4a6f3c21d07160a3a594c38b1651025e04b836e9bcb18941188cf092970e2c4a5414b8296006c0274de3865603fc1b74de190121ff26efc21d145e2e925ccc65711f218345cc4ddd800a01bc0b5845e9bb7069409e4db19b6234aa6e1c24b16450dc6309821f07e6370a1b4c3710dae0da253fc7f5123624944658a7e9aa710446a94dd98e1a375e13383809bab0e2c47d4dd38fe204f2176c2ed0d31374639587429b9f02ec3af4dcd818e239a6e5c72b1315372638a8a149b8f15642204dc5863e2aca0c4c1890979370e32985d09b830fe42ac84b69b7f1d0c22e87449b7b06440ca808500c123061e388c09b770cc41a94d7d8a8a35f26dcc0c9115536de3f8834c8b8f031c11385c7069136d606384a497f703145fd4b61816a2d823e4c7c904a936ce1ea83a09b631a145cc4daf8a5a305a6d6ca4b07c536ae0b981929b5314b42554da78cc208644f34da58322368e6d181b707c9368e52583ea9b4308b41ab4d9f8ea60b943a74d9d83a200d40a04d9b8e5a0afe1ea82bf0745366649089371a092af64908abc9b2f0c541f54d95877619841118d909b27199c2ec4d918e362bdc49e873c9b1f1cbc0b983a4967b18f459e4d8d8cd21d0a6c5c33306a52c7624a8b1c8f2b0e9c3ca81109b13086c1058762978709045e14d878a5e033424184df15d53616396863d075522de0b988b69b071bd42eb4c4b94420ffc27b8c4a9b0315143a04ce3808e05324c4c6ed195503e626f80f88f3b00d43ce441f8dce107a447c709111d22ee1c688ba92830e2c4a0409b816a026a412c48d131119f629687150e7223144ba8c4109be213424187010ade131c46588450946233c4378a1505ca28d40d285910b1e01fc3b28825081e110c3b988390d0a11ba33ac675087a19f207ec3b901f91e76235879c99470e3c6714c1f8e1e307a2f7c6df0bdd2fae1c78bea97cf0e3c5f3413189be04c220fc6ed083d223e272888e98cb1c246514bcd819e31924bfc6ff12fd1c963928bcc97071c045c14b73871a2dca6b4c6f51ad12e5e3878b968c8f0e443234ae7876e2b9a4aec38d12b933ae30c8cea998f13946634ac187162b02607c725181d2da61968b6881370cac04d4931800624c209bc72f026d35263138d489a83189c6a04d278e06349a54fc5b3153d2f2e38f8bca976b16cc5da45678cde159a4adc70f12b5358e3878d629aef35dc4774cf38c3a33ca67bc66d19ed1a0624284870ed21a026bfc20104d91a064158837081a1a0266ec035006633725b9c31f018e2dcc1b74d7995662176402885c9a7f01e401c4ab58a121612535c7d9051504b667d812c93a3041c2718c7c9103220439e49b58c8a)) (q (ReplayFast.packedGroup 6 0x1c0c499897518b22aca77fcb5b1c8d126605584988337066c5e486dd06d93a4e4ba89330d12091c7494efd92ea24cc0d181a114620db277dc1371d013b5e47788e71d4623d2340c4830d01373e0678dce8e1b0c1c76b43878e1a0e1a52ec4eb14b93a6e3818e9a991f05246474b1989be2c62729c4df1ca52636386898c948b18845224e3b8e1e38ea340c6d50d012e9e0a48ba69af31c246bc4af58a422bd24b9c6ff12e536c63068db09daf183c76b4e4d877a393250bc70d142d29763858a5c9cf71bfc73d4e9b878e3a6a725c3bd1c95323e26f8c8e9a8b1c3c6a24dd78e1a375a6b2c2331ac9271630689c49ca71c047294e83867e3a0a4c6c339131929162788a4491771c2445d4b7382922dca6c8c3b11b213be627b8ca4930713ac4c14ecd8e560e926ecc3391bb1338e0f48ce2912b052444a488d82922232715c70f1d990f7619b83dc9be71c3471542ef85de37ca77bc6df09513bd6386890a9de702ec192c325068d3bc6092806e945728ac54c4eef91a62f6a5aec31f16b93bb60b9818e97db1fbc24184e117d93bae3228a409dd324f41a649f993f21022773c6cd0d9e19a434e4ee580360a82187c629061e1f1412e82a28f8b18a418787c500dd3b8e38788331a893b8600e815696ab1c2c5aa4edf8236055276ec04702ad10b6232842c980b149439c496f92de26a46dd80a3180934ee342860d1a752cce21f872d16653b6e32d8ed98d0a312276bc2190cae36c276acbf511dd3b4e2d3860f173d2a8e3868aa2978724cc4ba88c117861d4250cc22d14313b4607488ea9d9f258c5184ebf818a3afa766c49502461352753cea70e693b0e15682d08abb15747614ecb96022e6e5cd813e9d930cbc7234ec785e61a7275dc98f0f0e3aec5dd4e198ed62dc441f8e189d8b0b842f64ec38ce61d1a760c72b0e8933a667481409d7f00cc0a14ebd890e1dda75dc84b0ff22afa75cc3ef095520363f5880c957b245c55e4e97864a3a5a75bc8ab06893ad638f856d0ea53a1e378872f0e5a3a1a759c0e3046a0d626fdc3ff14ca37ec25d4eb181ca268a757cb011046103a756c33501a60d5270fc5b51c3d25264a4893d13e532a62478ca89d5709046934ea982a603ec6934ea79196328643f88451942128a0fac1f504a5280e06783f31406089a752c0cf07e6089c4a984aa9d2f02ec74b4227819e089a751c9c11ca23a761ac8353066a2fd25ccc68517312d5e1d18e9d075111a65ab868f105e228c234876a9d43100c2ef4e7b8d0a39ea74fc86f11b221843aa87530e3e332274ec1b702f93a6e39088c112ce1d4a74cc0df1b753a5e2438aea9d2b092c4604e9398b20daa748c451005610c2742c72111fd087e10f8e849d1f3a041ab4e5b88221c2c30c85b3170a30d472d4e8d86623a2e72883529d1303344914e87880a12f2700ce01081d395e0b98e56986b18142ff81fb186925be198896e9d0b0fcc2e64e8382de31bc37880ac9d0308d411680089cff088c1a64c6988ca31a273ec4df120539ee44389750bda1b645df4dfd9bfa132273cc04d1cef0ffc31384309ceb039400449298dba1b6449446438b6a190a739c47b086539ae0d284c899f30cbc08e8e6b1a2e394224cc51709311f2e3e5832519f139661828e589ce3169c3078c369cdf0ffc311842a9cdb19f44824e6b8e1e04740a98151010e273a734c56f0991312e3118c4a9ccf1cac72ac3371ca92f562b68bd49ccb216c4054c8f819a323a731c67d121d39863d988729cbf1a2c5b84e4b8a72392a4e5c9171242272a72ec33707460e046bfc2ef1afd396667482929cab396472a4e5b8cda188c2ec4e59871208041d14e578a92064272ac38907460bbc1364b198a5e033458c47cb9b121f2a3e6c8290f99394e2b78cb28f971f2c1a24d178e1a345a728c0d301c60022727cd9f105e1d3a726c7151a1d22de24788b69c97033438a84d90dc62ce21eec70d04d20f741c44e4992a60d325fac229045e0022317cbf50c5d391e4e08353180a0d42715c5bb1c55391600e802b085d2636003898c9c7f036c0778008949f38f413489cc880f101c527414982921bfc48546d19a121d0a32ec65d00b20b5a0a4c6d111ce1c0448284f10dfa1b44473870311f61c04482811d029238fc0aa8049160905260f48b05029238fa721c3190d9d0e1e1308387055139061de88ea959f2b3c39b414983d2076c0a4806f04d20dfa6ebcc551bae002200cc019029938fe1c1837f18aa09a468a8e3d83d2076c0374e3b823a281a71cc66f0cce110271bce2111d538d64cd84ba9c67045c0a94e31846638be11580089c5b037406880089c4f1b1404886c689db13042968903133613b47134e2b84ce181201dc03b02ad078602481e09c53012403741e183c2055a713c51d0a6a12e4712c0e111d5388e18a83e29a8b315459f8008942f09844198a1694871824521860081b303646a24e218a9215742204e1f8cd61772382c9050e0a242a6a6c2611a9a315270ec4b9082e12f270dc4050bb5370624684eb1b813866237858e880b10142204e178b6e1bea70ac5670881384e18c847b1621371e2a38dc69c231d146df8545088129fe53f8344931b099c4c64db5880212fa67bc67108e61b12670c33906763012412c52d104930f60fd826a983f09143c648f78e0e1c1447b4c0b99c21342547c48d151d) (ReplayFast.packedGroup 6 0x17fe2ff890a8bf717ec48545f98bf2242a34dc5e10d3517de2fb890a8b7316e448545b38b66242a209c5e108251a762f0869c8c2f185c48547118bc21c423f8c38f0fe1249e4a3892711f13eb633386c49e7b149479e47cd875e3a22129c40f0f9a094a674c1d119d13eae2b48af288970eec225445b813e116a7d4cf7f07ca0c4c4ed4f2f84463cba6ffc71b1bfd3e9e17c869c928714e44a14fa5809a04744e989d91c793e8e1e9833707450c2e235830b0d6d27be29689ee96371c3c58d49df8456277a73cc4f71cf13e866648f510d61274e27889d29e2b1c6478a49eb87a627aa7cfc32107620d1257bc95315ed3e367ce81e519da276c7c64f9d87ca0fac790c31913b534a61de8f208a3f11ec03586290d9a34a4549444b8896147c0618220936b02bc072834d1346246c2eb88cb13693ac61ff84f71d613e6e3118a209f331c6429087349f2f196c46a4217860e085a749c3cd1d252646390899091471a3c451856d0ae611a441785310b2e07443b54dff876a37fa734c1071cd12a464998a910eca1d8c0ae809a9f2b040c0e2813c9f271ff45594f91866236ec4d483d703163c7443b4f8f86622a827c6c31107c53e2e43e8c789f1314bc4f242e785ce0b127b9c3eb07ca0f6c5814f5b908a3dca78dc2191eb52c560698b1494630f2c51849558732255439b4cab8de632aa750ca670881376e07081969a33132426381011c012a1e0e68f1a852721f449b8a868103074401a859701020a4a192c55907f23462059c0b3064937160268621054d186e2d9861a954b189c750445b8a2a2a92012c02508b61022006c107018e0c7c0a48841109624cc3fc87751b8a0dbc1a4813f027a376c1708ca3001a34fa7c3c14906421c843bb4f85846600f27c1c61f1a9a2a8a4d8c215060e0d2c4d882d69f03125408b84d69103220473848ab941e22ac3938d7c9eff0fac1f181e913b52d2639083991466056c0ae8b4895df2bbc6e448818cc222027becdc9077a235c49b8ae49c5f3c2c3138a631c5d37f6120888c903f0fd415d87e3103d16f637a85bd1e4d09d633182d7089217420fac27503e92b3e380884d12ea37f253fca7f12521b8456746878d0e09242f84bf98e422fe27bdc21505153de629c8735119e030449d84aa9eef234c6204949877625227bac0bf13a13d8e3118a789ab7120c7b1879912422e52044c08900d611ec6ad4f7390da25aa4eec9dd069530ae04f83a493770fb461541f78a5a1c0c38a856f0906319408389bb102a0f3c1e681d110ae213c3c188051242305406281f69c9b07347264c7598ea1cf2181c30b0606263a7b8c65b077e1cfa326c7170c9a1cd27b7c81d10752d36490893716993db623d86cc9ed71cb437d4f698e16123437d833314252c8610a831f0716092c5908a7283470f2c1cc81a30ea53d9e1908223075a0d127b2c9db16793cbe33089f311a2232c3fc887f1e5e0d12513c4e5144d3d8e06089d09ec30b041d14d53800e16ec6a94f5f87920e5c16f87509ebb0d2c43f86e11c0d3d6e0e685350766198438d873d11a21ecc3f68b65125a324615882ff05a119a63348c909eb310ec21f867a9eaf000c0038113047a034c0a64f558992131c0868b7a9e770c1c79d4f53863e13627a8c74f0eaa0b74656444b99ce112a50ec32f143904b609681529e9f04540a84f4d9d0229927a5c1af025122560fd81ff0701069e0d388949e93188c7394f118dee0cec53180089ba7098455186f70c092cfe19d8b3e9b1b374c4914405880a3c42455cd8d1c21173622e86788a3f22ac1a380b3041d1286295851f09421732042c195010a0642289c5130b093d1e28885849a2303046884a9388f62a4a7a2c41b0d9d113e0c3844f0e793bfe47a88ef11d60cbc77f4f4388c2110275cc52b1d71321e025842e8fab1c6c64342898faa0a227a0c5cf07e61d8279fc32115d52c3e6df8b0f0e853cf624284a49e77184c10c828a841308241228b689e7314bc0c24ddb833a376a0fbccd918a207dc41a4f37818e2d7427081071ba53cd63f7884d102929ae3078e71043229ac4424a1d82462872216c02f08591b4e3208c6c83ef1b4c0fb836e9e6715a440a46598a6e1962602c7191809173660085cc9e630cb41598a3284af095c1024f1d8e5a3c72741c0d71d05321e1908c8712710886110834c841f1d8c455820f14e5177e1fd85de849f0dac1b68251049e2b0a797c6e10b9d25ae271896a9e5b12f42db80d894bb29744854f2b81b63a02794ca191d023a840044c65820e138c2b78c649e4f12dc792c3f90881022e1ff84310856022c027801d00363132791c6f50b76284a790cae5017e3ba2767c7150f41316662c88c494631c840ad85731462341a632cc9915663b3c6324f13865e3c4a78fc02906b13c7631e83a89e3702fc5584f19840e0d32558cab10699177e33785de9e2f19943288836916b1cb445a4f158a4a121459c4f1392f6391a788c66f0bad34d639786fa97871c0c5e14a13942634d2787c331154d13fe27f8489098d3c361ac8351066603a267fc66119fd364e2da8d929ceb035473a4f0b87fe189c758c9e11d623132131c26306fd36d60728db49e1316cc30b8a9f0bae37cc783c02b001100ee072803a90bb169c42e8a809e0b0f0433f8bae9e07038c11a83549e0302b437589ce8f2b068404c879498b3)))) (q (q (q (ReplayFast.packedGroup 6 0x146437d502783be01ba812c47903de1682811c41109de10aa810c4770855407e1188eaca03b13c42bf806f1c5211e4219501b88ee13cc2bd841119e63c94215501988ee039c0f681510b4606f429f8a4b1621405e2848511096d405612d82a6a02713cc7a650118c3216cc510500f88221342806c5510e91402e23b86ce9b6b36d42a68744a013166c2d181b303de401e0378a4b0d2a1b327fac4f903da168a7aac3b31f99093e383824e83ef1c247aa4133826607da006c38d00192176383885c92ab1c6c4aa4f2f87763cba7afc7211ebd06760ce81d283471c840d14d8d871a36320cdc19d03353f7e1de8fde9d271c0c7494405887610123eac1490fa931963848c649dfb1c0c77e4c998e02326273cc4f71cf13f6637f8fd89eeb0e347ba4ddb83c6376a343c6110d0d3cde1c68f369f0318a47fa4f2789e23e025fcc70317f12646381899096bb0e345ae4db589e63c9a45bc547116d241e0358e3c8b0f13dc6da44fb8b0e13ea0f8c58703e1158e2c385628abf161c2af447f8b0e11fa2c1c5870b0515862c385608b431684483459d8b3a241a2cfc59f120d166e2cd89068b47168c48341eb83d6241a0f7c1ef120d07760ee890683bf077c483457b8af6241a2a1c543120d15062a089068a7f14fc48341ed83da241a274c4e9120d13be277890688fb11f4483447988f2241a23bc477120d16662cc89068aff15fc483457d8afa241a23ac475120d152e2a589068aa7154c48345518aa2241a238c471120d153e2a789068aab155448344f589ea241a2a6c54d120d079e0f3890689e713cc483500580da01a444d4a618d222982801c66b144140063398bb49fff0c541f34f278de21c9c3948f269ffb1c2c2088604899b138c08384cc9ff73b0447f4ff9877628f27fbc3b9128d3fd618a8af09fe7188c4d18a209d6f0c7419086fb0e5e23fa6c4c5ff171218dc4fd4bc3878e2f0a53fc41b082a12ea4d1c3ff09ee268a329c6530c26087453f4b47968e36240678eb6828f38f412e814713b13fc6385841119753fbe17b826e9fdb18a46904def867637ba7f5cef50f153fa64ad83d904d90a465f58291006a1d927f3c62313c108a6114825b0c3e33c27f2c44307ea3dbc2364fe38cfe1822102c26704093f8612d8dc49f07189c5444edd83d23b72174c2e91879338e0f48c5695b30cbc4ec8ce31c7a2c1456c814c870f188402683869e17098418a8af9160a3e0a73cc3ff1e1639e411582330826002424680d509753f7e066853915d53f762db8008895f0ffc62684af09793f6e2d986fa9fb31c54308865b060e1a145d74fd7871e3a527eacf8d11fd37de29c8df71a213f4e2488e81095d3d367a680db1bf53f0e7e18c6b83b6292a0a2cb8b17a6009c7e9892f047631ac0a28d169fa7185c53c4f8188223e02781c32f1e053f4627589f49f9f1cac69883d3047e0f941868d0a9e4f35f47934d559e0e3552528c66b14a13f367988b489f971bac37c8e3d03d20f645024e2f89ee38ba0e5c143027e072c5614fc98b763bd419c86fa9f8f0c841d78344824f049c0dd81af07cd3f164ed83a49f872f041f183d91c7939fe1dc8e7e9ef70c1c7bd4fc182320dfa6f5c3af06952c261338bfd16120e026f3c25f00dd29f601380f094d30ef457241a587ca0ba40d78a6880f7092c1c5831f02920dbc59481a514fa379c16e807b1bd5095e19e82bd04ad39362b78e4c9f7f15bc6328107079a0f3c2668ce916f53ef677a83889f77123438586fa9f7311742204fb785d209aa5a4c3b31691345662a811d1a2937b61dc8dec9f6b096c3014bc98ae62f242c844d189d6134263ec0bf18f93ece01781389f6305641e08ac8990f18a423d8c869f5f02fc605c3bd1245135e60584d69f4f15a43ac444b8e2a112a763c539019a0ef455d834b0fee246c49d88cb158f2b1c39e4abb8dba1b8c55d45e18bc23e9a28fc5e10a3d242e2f08ec681131784044461b8c36242a7b4cf69121537166e2890a9f073e0c4854d539aa6242a7a6cf4d1215374e6e9890a97872f0c4854f239e46242a52fca5f12153b9e2f08ee696ab2d544854f099e12242a551caa3121537ee6fd890a9ccf17847334e5d8bc2397272ac5e11ca930d661a890a9cb7396c48549839306242a1eec3dd1215345e68b890a99f333e4485498d931a242a382c5e10e09285e50b890a9a9b35344854a4f949e242a6ebcdd7121537ce6f9890a948b29144854387870e242a521ca43121537666ec890a9aff17846bf4b2b9656242a444c8891215286e50d890a8c0f181c4854d1b9a36242a64ec5e119392d7e5af890a96972d2c4854b899712242a4fdc9fb121532f665e890a99d733ac4854cf399e6242a677ccef12152a7e54f890a97532ea44854c5d98ba242a62bcc57121530be617890a976b2ed44854bef97de242a5ffcbff12152ff65fe890a970b2e1448549318bc224c2532ca65121528de51b890a95072a0c48549f593ea242a132c265121509a6134890a84bf097c48545fd8bfa242a12dc25b1215099e133890a8823104448546958d2a242a348c691121517d62fa890a8d2f1a5c48545bb8b76242a130c26112151c2e385890a8c3f187c48546218c42242a30cc6191215187630e890a928b17844a2426d8bc209b2137c5e104dd1826304890a8c07180c48546018c02242a302c6051215) (ReplayFast.packedGroup 6 0x384835414792ee09c40a389ad1daa23d47188909070e169c7d289051206120c1ba8e2d03f63e0448688f910f60dec1e98f8711fd0dee1c38271028e26b476a88f51c6224244bb890306ea38b40fd8f81121a23e443d884d1f4a2414241870513aa29ec41980fb1cfa347c264437592ee078c1c38147135a38c44848fa5120a01344ec8b3702322c0c6dc80f9960a0dd41bc837b15f203e4486497784e2051c4d68ed511ea38c448483870b4e3e94482820711d627ac47f89771206120c0668deb1f0e1fba4bbc271028e26b476a88f5064238c44848387093625dc057908503f63e04555890c92ef13dc0a389ad1c6224241388ed511ea0e1c8358a5b1dba07b47e583d904ba3e044868ef918aa281468f872111f225dc5df49eb935a051c4f58f0700122b6401384f714b6334c6b54ad9828e26b41e988eb04e23b540268b0b15b227664ec8e3d02992b667d289051206120c1388147135a3b5447a83870e0a03ec53d8e7d0ade2c6464584c894f701340f684f919f927ae19b83d3028e26b40fe8a7b13a926b67d28905009a051c1038ad9135a045447a890313b238f47b9814d015e034404f88eb1632212c3fc8deb13d623fa6f5c3211bd53dce02684f902a9051e0a38f72a11315bc73d4147a0e2051a67eccfd07d1421e72890851c5a23d4720867c99fb33f45814a5b9c7a3b7452d8150a10b39d448150838a722d32555c3ad1555420662a8c56895f189c257507f8a9624420f5c7a502cd07760f581dd00dd41f60f584790b4141ee2dd825b1ff941e623b859e9b4b037c6d2507789e641d623b85a2a0e711dc611d0070b3d2cde27c8b3682f305e41d0448b88ee1b12085c48b021613223a5c3110c3e097c151463192ea1c746118c408bcf25d42f3840f1882208c38e87b08bcf1d2c3bb85e70c623186630840ea0e30c3471e506f89ee24427c1c1910042064a615c0a1185508ce1198f8280ff01fc2c84c9784820d8c64b8602a0db16cc2ec468f8c5a1a3a1b0c6e306c213222f3c975109a15bc36f84c70db2179c6204fef94163fba835c04d09ee055a834c2b70562263a03fc07f0b1d419e0f683e8a0cb3dcc82581df16060f8a173c3a507c60e8439682e680f304f403c813ea0c702bc6a8506184c23faa0e5c24303962bec0588141038a24aa0bac33f1f8a05d40374ef781960fcc77b821ea0bf38f40ab4a6d87460ea41eb8a6ca0bb0e441dd8a2695bf052456f4cdb9586336c3c1505b8df20cd426b4b3b8c4e2782589c70f160a2c4c59d50598462364a82bc16f18de21dc1d480ad07ae19045a5812aa0ab18a423b8434a0a7274c08e8907920e273a500c25f140130ce490887d18652b66069811515b1414600a8013069928de12080fb146d3ace4d78eb30011413e4ed83a2a09b0f6c08f837e95ff176436382f715fd31262d286088aa315042a884408aff077c2bf85a08a3f0c5c28f4919876a246250fc071049d25f650f897d171d31161e09048969325d440383b50e2a195c10c83070c262adc6228da718f2301c10682750ba2312437086df00ee2f1c00881a3199232e45a4815d0a521d34283504b960a07bc7b9415d82ba057c48f504987c60f940ef8b02960f1c2c2088b06a08f13bc2cd504583be07bc0374be391c22f8a821c47708653e9e07d83631f4e1352820c1e707cd24fe38d893ea07f079c2a1859ea01718a4805503b80960a9280ec3bd0a6a1fca043c08700dd099613284d389f20474541841109a609a480e50378b660ffc807856714a61102814c11d03da055468a8a9b80922c1454d42658c3a13e423b8cf30e1610448118a8319d610cc1fd8265088238a458381dd205140c628a8582a05f11dc803501b88ee18742778411200e408c2d1843308a6344a803c1ef03be401a70dcd931c35403e247853f12211346246870b0822134430e901a9f8f057405881849f5b162455f4f698392263a791c1bd0b0939261978ef50df5209e41388649af71a447d64d6783de0c641f34c1380d206bc22f4b6387fe400c75048138e16123480743f590260fd23dccf231ed10f0e0a48321068e1fbc4998bc50b122acc79b895d078601e603c87b89263175c2ec83ed040e392425548e9871e304a470ca11206e35ec8178b632062081c39586ef201a24c481d8d671f8e239447080c711d13f1e37f88ff1206239c4758321072213941d7852f1f8e07345438d87157a1fdc01a80330ffa1e6446b87710ace2d4409e8f39121a2f1c3ca4dcd9b9a240a81dc931206e35ec395903b1baa23fc47d8e95207b1ff448b8a84a07724c45b1900d206e1bfc6bd8271206240bc37386f3207603ec08e8903120a120c26f856f0992213c4908b19205524c649888f4a0770e141c1903987b209b281bcb63176a2842136c1fb04d911d623a85a29af735ec47750358006001c11b4d7b94222d8c37783fb1af540ce582838296a7120c2238b30932f07bc5824931932e182c8188231040e1cac47f8e8111de26bc30c862311ce24341838b53126223ea5a9c327078e092c1c78b52926324c45e9499796c61ca439386ef0bae265c22050318e521bbc5d08a1107f6177247eca4b07d1238e460836f11fa238a461c06d118534ce1168d32a05f2d8c50885570e9103c60c080f0a05b25d469e502b9ace23aa7e1cfc3178140a62be859c8daf144436b45178a2e)) (q (ReplayFast.packedGroup 6 0x13546b1841b08163b9c486860d12e500f607a88ff0e42005419788ef162601c413086ff0682012c12c824112ee239c01e820704623b544848095143a27fc4f985a70cc20f0446288cb12ea2da443f8bb715e61d442e7856d0d1a1a2c3b2898f07e21d8a01ec32f162601a44448087120614b459688c512ea00f477182c7061e243201ec0870a5a2cb4467886f119621144628975110e201c272872100e200f41ac860b015e3b4459c894d1f121b8c36f84451ebe397c2f640f5802a0cbc47783d3143a391a043c3b71da20d6200ac8ef04c2047c07a8014810710d42758412802b23bc4bb8261023e012c12e801501f2243c34d890d1206239c83280831a72005448188f504b2239c47580bf077206b447f808706ea1bd4248848f121200247188ba112f106b647581cd066e1cac1d283e11f4605640d68c6d16662cf400187471dc6147448281851cc225aa043c8f511d60ee447380bf026a0054481825904ba23fc161872106ea24240d988e1002a240c12c825d07d2189c04387410c8635f2043c8e11e22021a0d9c6e91a3e2efc46f87f91e322cea043c6fb0706174c0d78087055503e6698890d11ea239c47f81b311d602fc11088c511a21fe449c8135208a03e2110cdff121906ce4868ced01f223146ff40f9921a25d416383e8802b0974473801501ea03e4822904b07c103e6486890f11ea139409a8e4b138e23aa07ac0f907c5005624d88f504ba239c00a89c701ea06cc07c82128367031c7e788ff0c52271c475825d01f23b9c1f4808f00de06bc0d98221121219b457f8e3106761f12110c3af0642169c1118deb13b21fbc4828f870e1e120426d841b09a903e628f8b04802b00547e788fe802b23d4190890d11ce031c0a4825904ba1a1439080f90782084c2728135044200247718095120a120c62088df11ae1fe4490883506922eec22389b9002a2b2a110c0c71a820dd448440f981f2239a109c221204e0fa207cc8f5121a0eb411390648097047c130897711ce23bc07c88f50096240c6e683e307820f4c47f829b042624243138cbe844f04d47778b8e8427243439088f5064205242d3860d20ca139409a8b8f11be235c46d87f9124220d442f822706923ae41098680810b0eb411189dc809703e4477811f04c225dc4738429121e02141bf804b047a0cec19c8c55053a04946aa873b07d2156c0f8854c853b0cec3cf837e847b0dfc58983e91e960e04375837f013a0a741bf809d209a001c00183810dd20a8411e8a210ce62d8a150c6eb07c241940f8855b0849012e473808506fe01a402582a10552189c4ad83810e1e04a400180070479256e37c833b067231540948f07004e31da110c1ef07d10216582906515f2020e47a83d311fe243409a82c711be235c3fc880f10fa0f4c47f83210e422c1403883c109360eb447c83991212056411088eb1c1207940c980850106277c06c4221875a0c8405f82211ea910a6477811f04c225dc214479f9e960fa222ac4e31c9910a621483d3066e1e2c69286e7047d10a647f83e307822c142138af91219109e5068dfe86fb1b3436786370bc10b1e1e08b8e853b0a8c150842708510a6e57c8b0481f323bc07c8f13120503e64778b8b1daa256c48282610dfe25dc47384e101f21b9c5ad88eb17a6027404f837f047e0f0447f872120ca347c0e6852f13310a5627086611aad03e64778b8b1daa256c4828231121209841978c67070a03e483241b5839a1e7c572411f84c225dc47388ef062a2c0c1868313121a0df4163825905360a5414e8b8b11ea115448489ad036a0024691811f0dd21bac4f68b3b0ce62e84335806102ee02b407a8e2103b2064a0dac3db1ae226b44708403154a08cc209842f0ce62e8437486f508fe15f41c18541036a146a163c8ef12ee09841be8b0307b60c54486831311ce41341bf81b513aa23d422a89090c4e26b44708e311abe0a9c4f680450cd600245a18fc5058d275676a8b8a88ab0d0447c88851f9e1fe450288fe86fb243c58183db062a0c3417e88e70e2a0df44ea837f052a0a744f589091ae2115448249eb921a2e645c588f488ab0f6c4ea890d121e196c4d683830dd227b459d82330bb6240c00483ed07f613842418df70cf223ac31e9005185a23fc47a8a2b1bfd0df64878315121a1a1432d8b0307b60bf408f8125036a104c4f58259052a0ddc1be800919aa24246a48aa508ca1acc453893708aa19e46c28dff11fd27ae08f890d142e242471889ea942f2e6476488f493d7189c4d682a71abe011437489ed0012176c5a183fb0c7a19e2444ce3f185109864f588ef12ee098239dcc55112e009c7724261a0c223fc77a8261111218844828cbf18ce2a8c1bf8dd311ea1bdc18e86f918aa353407d8a43001601146618cc105fa19fc39d8a1712111cee1d681490816239c111873b1b9a240c5f6834a8e77088c1d6840b093629fc70e84350a3a1374279873b1c1202fc1a587211eed1cee1118657075a052438d8d950e7e02fc468873b15ea1fb423584670eb9281647a8f67026a41924ffc3b31dfd27ae4778f0b1219276658c80cd13fd1c163148704935b1bdc1198c54805300a40ab4977828e23ba419c37f070609b477a47c580d206b47804705809a13e4821402b990e00ac3e2438782be056c4c7437b87b63f021bac3211555051e4bb81e3028e) (ReplayFast.packedGroup 6 0xeec47a47bf943226bc4fd8f0720d916761258b6c86c70904706435f8c16243c1af8a7912190d7e4878ba10c16092c4fd83ed11c216fc03a82411c1a39f448184830ade1c0c3a3851d13ae128c35184670bce210203ac5bf04fa09e413b827b0c16092c121824704822fb44818c2d1c1a1674220807511ea0d7c6ba890e86bf0c7c0a0c715187101d630582410b7e38342ce84410c560d8c3058f29012a27ec1f682410b7e38344d788e700ea256c487407589c2041c24187030e2a196c4218cd9018a208c3b18769081e1f7c3df8b011ab2215c4278961064e0d7c3ba87ed1242236415d8af302820b4c03a870686c718ac2d987030c1609041ad8645174218dc31d890f0c02180c37686eb08160d8c475898911ce041c2708ecb160202bc42b8357100a3a0451484cfa0ae23fa1b1c71509061c0c1df85391ee2279c462805900aa21344ba8b31099e0d8c3a9459d898216cc23883fb2002243c38a8c7511ea27ec2ed864508c211747408c0911d637dc47381ed09f2034c2ce8f2302a130260f38c0898eb0c7c61cc65b1ff229ca616c5b30c16243470a84771af52fb613d824b0c16404c80888f517420c7c48783bb0ce52f9e247891097571aac705848f1f712e3e0608eca96d30ee46c34b6399063aca5adce8106b1088632d83bb04422b125abcc391f3d2d4e21d89030cf240425a4cf2b11e92d0608380c7166713847654b2b8b760022589cf75017e36da4c2c9851631171e19083af1b0d1716063856f09061c042728c65020e205418f800d0b120f3c640885312c20d2425384470b8e2eec0e8887511b217147d04b0b860e3b6a57fca0b04dd1b761df88488ae315c473541dd83ba16822f3c56f12ea2134620855d0eaa1b7436d85e7098d2bd619383c7146516be6cf807f0f0509162d782451a012bc639083c71d2a259c3ac4aed8b66362256ccb890c6e17fa555c1cd01823e243cd813c954b14b439a4aa38e060f3c5ec892b19ad29c60628a7088a333142c7408f8aae2bb2014c43308a210c404780288e0f15dc2708b5319b21e0a148c6850c22092c383865b060e3f6435883cd079e229445889330fb2378c1484a7f8ebe2f62538c0b5123d296e26f84a294af23d4475890311fe24141d789d8941b11dc30e902293170f941f58b2f03760bac037496983da0f9244bc0bf1cfd15762b68ca687f3121c242891e86eb0b94762432587661c846838f3102b90a763fc887d16810986115829c83c3240c2ad832514ae22ac48681e104c2262c6e585010e921bc450888ff12122284057837484c3239c6da855b07f2241413088e107fe29942ae8bab141a110406c848f03fe3f2447d8c1b11fe05cc43b43f98ab613ac6e08adb091a1cec5088fc901b10986484822311ce36d4455890d0292156c482826111fe296c3958969087a0fe4538889707460e9451c8c6d14fe34740578fbd11f629ec55f4a7f87f212fc45086f50dd6346a53dc4e30fde1fdc4268a8b10de3efa44bc33d01b2225a538c3c107a6319447d4a5b9b6a156c50889690cee18f47d188fb14b60f046324a5b8746279452d86f901b2100425e426189c615bc32b822302920eb41908c1b1ece23ec3f787f70fea0984403897510de1dbc49286131ebe068c79d820d1cb2095252dc9fd0745295e481855b14ad0c96481855b064a295e47a8a43954e3c3461380ed1ac10c960f08015802a09c451540158682005450e41e1920603842ad8ddb134a0c942c381e100c128ae1a08d7711cd28761a08a1791e6239a506c55b17563a82502c03d11f527fe3908bc293d72eec48f49e58e5a0cf47b049df80720f3412749dd8e561be4249849514e22d5a4eac6ef0b721d0c4e3cdbf0ced26b68388fa892f315a473d49778ad203ec595497396062bc24afc25f15e117b60e483cf0bd9256e4708742911313e40f681568f8b14d44f247c38e4e1d121b0c933109a0d841b7479f98b62daa39dc48d1fe232a412c44bb81ce012482f40ef880203bc25d454d8a9a1a06817907684b31c2c12c45038ebe140a339c5b314ca2884103864514b20d12274c4f3204112e624684e90971197e279900e8ad715ac0fb45ed82063bf42b981aa8ba706e4818451f8c9a1cd432f8836865716cc2ed85dd0c2e19e204bc32b012d0a7e581829f1ead14161958ebc8a072f645f3450191c21d12214c8e11fb510961f2842507c502460f684f920520f941f583db160a024483e8ab50b4506960d283e2835f06bc037442583be292a12cc48d09d60962187c1e70a9e41da163c4e919610b0e13385bb0c3a3ff2150c62120f50a762db8b3a853711dc2799013082639ba0e9c56d0e3e2f546cf807f1792074a12cc41113ea09644af42998b723daa12ec9a911fd09660de8582847b092c56f422f8a821d12113c54514ad088649e873e8367120c26f856f175106b61da8ecf118a234446587ed10fe2d2208fc05700aa03e61938fcc81eb23bc4bd89c11daa38fc1ac4087810e0e64281850518e9021e405880710b62314280873c80971a2c15b87c3101e28ca01ec8ef20ca0054477804b04c225dc01e84131c0a2e2c14b8299045e3c4c27d8450807b00541a088ef00960974120811f04c225dc47380f511fe1c8401e890f1dfe38145c589d5039a242414c8f13143a240c1e0852f11ce240c2728123092a1c3c37f89990ad2))) (q (q (ReplayFast.packedGroup 6 0x241406f810711cd16764998a2901f625d41da87150e062bbc5798989120a15a437a8a1a8aa31a4422041718a3a004c484827904ee05c447f83c70766154448786611086072a2a8c17111fe1c841e380131212184c48687030c16092c12088ab120615443a186ef0dce28447fe86050c024034482840b0cfe15bc729856192c61d622a8c0131212184c48688ab02e223fc1d98721078e0c9c28e870304f209dc13d824b048e191468484fd0a82142c2848551056e15845b282d700b2047c4178b711012235c3ac456192061c8419387030fca1fa44998a2901f6286c48284831cfa1ddc2e08ca08aa328cc40682d082e3042c47a80131212184c486833102e20efc487872b1ba234247c88b2682e3042c47a83310302147400989090c26243413c827702e2215c42787ed126e072c487872b1ba2191468482d1026e0ab453641cb8e2a198439e4171821623d4198851d00262424309890d04fa09e413b827b0c16092c123824102e2240c55688ab14ba239c48789050e2a198439e88d10eea1fb45b282d705a2015c15681cb09c614fc2a58e1308821cb4827417191ea0cc40c0849b02e224142a88477200e3e722a8c49b0ade158472988150816239c6e886030d7a3dfa0b8cffd0822406c37785bb0c0615845378b0f026e29b2085c0131212184c486827b0c16092c120831f02e2243c08589051ffa104467986ef0dee16ec301867f14de283c71088eb1fee1fbc4ba8bf911fe0ea42878b0e899f16ec37a84eb1fa229746b4410b84f6004c4848613121a05c4487810b05f722ac481410b80262424309890d0496182c13d8171121e0c7c13e82430936120c17d85511406133c5b488eb03c615bc08588570ff23d9c56088ff015e1cac72b86d082171c0c729810b1c01133e23b81ed09f2133a2a8c4dd1cfa11dc0f684cf94c215442d142fb8936239c6e6810709c21fc20b8c90900eb0c7c4a4401384f209dc13d860b049609041ad85bf0b66004c21d843f00ea1ccc38a82fb121a3834260865b0cf22884481859d099e23ac50c8f291da21efc0018335092e05c40568c130255167638a85391ea6227447a863111fd131618f901c85f701d4009824b04f209dc13d824104e2167426288ff0e5e1c5430586510cbe0bec28e85430a1e23ac1df873d11a21fe43f68ac505a223d415689aa85f7240c17d8865135223d2432c31f14e622dc48d81e7119626dc47542fb90ca21c477d88f5046e22dc0fe9007208a1aec36183d505f522de18f8a7307761fd448d87eb11960b5c4db80510cc921c60018e81004e008c47a831f14e6246c46589b711d6079c77648658c6223d418f8a730776246c465873d0a3a11dc3e0d0070d9e167c2be8a4a8ccb36ac47546518d3e13f432846319df641b2262c59d00ea1c5400984fd049609f413c827704f6182c1218327078e131446288d11266201c3fc87ed14523e7c07d88f5076a0e640ac8099116e0b5c3228f1713f641b43b483ed1d02005c19a8497015e02b2262c59d00ea004c125827904ee09ec3058243048e090443889331452201c1e383270d3e1c5427e85bf0e060ed43188a33073223d415b81a11f3e1fd43f584c50cca0b5c226873c898b25d4418882f0ece1f043ac88651f0e13142bc4871878e0c9c2ce869f00ea1c5400984fd049616fc13c827704f6182c12087e50fde3e7c47a83b50c6228a43fe880914660e6415b8159116e21c416b48b7878e047c45b894383ce23aa45bc3c700a2047c4758543032518c63188a83120918c607d810711ce07b431884f902a118c607380df1ca2240c47589431431167634f80750e2a004c27e824b0b6616fc13c827704f6182c121859d0c6223fc1da88b711d6256c4c488c50e7e14742968a43120526264ba8bc31a7a1c2c482495b8d3e19462df8650916f14d444e86518ca221c6332883110e2185244ec3b5078e1cfc421c8c511a2201c3f686a1823e0b5a318c1371d0226a22cec5b30c16090447a831f203a23ac2ce8a7309fa1c0c3f789750d4218c447f46a19236232c3f7880712660c7c38a83c707622b5c6298a290a6218ba318c8b702e615a45798d5d078219fc44e86008b3b23d434f84fd0b7e09044818e0d0c2a39f44498dcf0c6101d62df890f002609f413b827b0496090c1208e0d00ea240c421840312b615bc73e86a116c6309c2ce88e706ae041c40a80af17351a8673e890309fa1a824adc90f11c208ba421c24b04f6004c12085bf1c1a01d448788e104ee090c117890f0c1616cc2ed890309fa39f42ce86a191ea1a8431880af0176033c066875f11d6208c0f18e57081e23fc72989631a7918c618f84830e062afc3f787f7109a18c449d8e53088e3182350c90311ce37347d6459d96c63a044738137183623fa03ac90f087e16cc381860b0936197c2478d7d13c20ffc25e906f03c202bc4738a7b11d637b45a440138c16092c009835f00ea243c5d0901086bf16cc71c8a2080eb01d438a80130b7e09dc13d824b04822434706835f099f31d447a435fa0220ffc2d9860b13c21ccc24d835b045a08d47408df91c7e309c6fd84bd114226942e6856311ce18ec60d84ce802701d42df87030496090c120890306be14b42ce890d1c1a15bc35084831cfa21144b084a50946394c08580131c011676125807512060d7c3058e390b3a04cc33e88e70f7e) (ReplayFast.packedGroup 6 0x23aa65ecc07123d2b4e37b8b2b06a6009c1a848d58dd61bd439088d48077039401d815718ae007c5694cb18776252a655c6190e1610445764ca9800e04a465e48fd928623f2107c3bb01660d34061820e990f321c653c729045d31ee2bd904691e3030405f88f08e0b0e4463d42a98c3e11dc382804d0d9a17f4154438185660adc48f41af87020e0c13481ae994307b41f54c95862a402a643c669190d322e47d8dd51d29321e684900d088131ee01e88f2872f16a432785ca870f0e5c68382b1070d31de2a0844098eb031c270848315762baa1cfc33f067a0e7c00447ab8fda215a28fc4030bae182c30c824b1cf61f3c7bd439f83c603741f289db073e353a1cec0ed11d5058e38a8327078e0e7475a81630f56147a638c3b513dd12ee19784bb18ad31ae24684eb0d5520fe2158433107e344a210c15108420532631c52d0e7d318620883110d7a2d2c30185bb04d505160a28bc0894f1b7c2e084a6969b088c5a64c5f990e01ba54dc0cd1cfd26160348479156921b63fc8dea8d4f2a6c82942c9859215cc35346598fde231432c41c78ade137c3428b19130a073c4208845038e25d44368c41148e21841e68cac98a7092c51e8f7b0fa2245c4a540a7917e0ea41d081bb014d2ad62d18ab50b4131261dd82150fe530b628e85351c4a12fa000c8c511a224cc3fc800080fb074403e81429837004c0004c1388062912602c3ff1c5e0354248898097f71c2c5a34a3d87720784475454f8a9e23aa1a3c6e30db628f41a3445b88b6167a5fbc3210e3630e25f6c9370cb1197618382150cb90b76279884320e90b6e0828cc90bcd0b3616686b105b60b744464801900210924f8c3331c2d26ae1ff84f701ce27c44d544bb80d612ea5a3c2a11e4e002232ccef3180a19643248b4710610106071804102ad24ae4958cca97c3086479d889d1c0e090433f8c48978716cc4708b8b17a639240518e80976711dc1f5857f14951e361e98dd88527086433083bf05250936126878c97373cd45ae4b8389de15fa597ca4b20811e960b187a50f052a4618f88fa942b2a443c9495390ae213c3fc89370895217e18c81e5165e0f9a42ec0c70a720ef4255895316b90f0e063838d078520064ed81ef1f391e261df8630812f061c03b846f1ebe025a14ac3bf0529164610c87210c1e169c125838f1d2a0f1c19387fd100221745fd885f0bde0acc3c4419d8a5a1c542b7867d142a164403f8d9f077e06725b6c7fd11812cc65988f211efd2d363308ec696630f946358f7e95272bfc15449659f3e23fa015c0691526321c015896486fb0df41094ad5890e02e425248af89ca2ebc5bf868308d222bc4378f88953b3d6c61249d187e6031454e44b7839a25ac3cd89d088b3116422e84b6954724bc756478b87a61e2c0d28a0694e7248443e84a50dbe2e7a536c72b0745297601a8be094870f4c72e4a339b3a24ac50fcaa306d127e61e08a1f13b527a66b98b4e857b1cac19e82bd209d2616297856f130926b64d68f7e859b0b8c172888c834f06a40d342cb8e163c9c208862105422934004428b8e3a2fda105c3b50e360c9c1258a810ffa200440489370ede0e5c39e82cd05960a2a000c31f0002082c1a2421b82aa02740ab4001863e0d14491821b0001272623b86230d9d268e37a8ef9134526ae0738e8115a920fe1fe89f8812f1dac41f4001812e00024c4c3331b41258e2088b8892b707c41f348d5926625d4460875104823f8a372c6e5098d22de0668dea913b0c1c64a48718cae2352432c3270eed210e23b861d200d02161908084905f08d430c8a888f7713cc48846878dce1bb43748fbb12090e9e23d80490869077623b81dc83af0e9c3dd81d68ae31844342846b08ce213444389750aba16b473d87550e9e092436c86db0e3a32b42f587b10ae231c22d6c6110d0a11ac233856f0ae6317c2d68b7118c61a1a0d5cef5120a274c08e8f270086345c004417987ae05e20cdc975126615cc1e78c031dfa066c0d5480d820e336475747f199b2208a3f2c47709f2401c3dfc7310a121682328ce7300dd09ee6dd88fe82e30f1c3ac410b89061c542b784df1705017e2418107156613844f4401380262424309890d04fa09ec305824b048209c4085817100bd09de1e383b515dd017e02f88eb11ea09dc1df865111ce1a047fe89050e6219f448189a5155a039c63d473188ee3fd2340c6f70b763a2a328c3bf121219444828ffd099e240c80d80c109ca14b40e68b4d0f32050a328c3bf0e2a0a5448186810c631c540e6856f09c6343a02fc8f504ee1944399818100be18c47fe84110dee16ec3018ed10d2a0d5c6768bb28ca3078c6d24631920a1ccc48488e7020e18c432888ff078e0ed45148aef1006079c187907910aa3ccc481465186623f141d4831908f6079436781931eb218f47a1463182b23f5428cc715064e0f1c1da8a291bc20e6202fc7030dde1bcc3738cab1ffa18143008cef11ce24142058695020e33b42ce819106ae065c28c892f00461cc4220800900be37722cec0af01da2ccc4814277941e243a0b8c10b11ea004c4848613121a09e413b827b0c16092c0b888eb0b3a243c3348e208b3b16741e38fd48b3b242428e8f8d11fe0ed42ce89c90395167648486610e2a0c9c1da81cb05ae23140288933100e28a41cc81590b3a079c187901b031a)) (q (ReplayFast.packedGroup 6 0x40dc83b8ab50b4223ac48789090a3a0f6c0de83bf0e2a198439e88d10ff225c41a3c8f51aee225a101c0e10076018c279860b04e22434309890907fe29948088f4d086a40d400e8009009e2ff403588c881c300ec473806309e603b430588fb071e080c4868613121240447a68ba111ea0384487420391f613cc13884d1108640dc83b8b111212152c18886a10406110201dc06309e603b4305827103da00ec47d834708ee40dc39887e51212134455a854b08821a840368203840633ba1a3c03b11f6018c4868613121240444d5865f174223d44878dd501c30c7c689403b80c607b42798983007631544c28c5680c7018c1a381e101c224220f0ce39202103860f0890f0896018c12c890501c223d41dd834713e623443fc894104ef3f0c47d40e1935612ec073890911f609dc13d406384e203b41a3844b080e182c0f080e112121314482848f087613dc48782711eb2108c84384310802161c0778043074e151c11c8063005910c648486610e2a09c40048aa311ea0eec39b88c511a225d43fc8c41128219fc47d8e272101108e48284f7000e108c47a84bb01ce260420c812c8847198438a83bb0e6e231446889750ff231044a0867f17fe23ea203c48f09ee16cc53289ab17ce101c0b6c2370a1a07fc37d40e184e2293407089090b6629944d5860503f608da070c90f0862012452684c5120a1c542df84230cfe1a546208e3d00de235c49b858111d6151c070816d0321108e487843100921314482848f04e217fc30186f70b76315c8438fb713023d6421186c888632934262890509ee09c4218843307fe11ec48484cf0bfe180c37786f70b76002462b895111f60bbc135850f05ea09dc28dc3ab11fd133e23d848f09ee1c5433f86950d7e310471e806f11ae24dc267858111d6151c070816d117a146a2c0ca6912ca309c47a44cf837e0f9a262c4f70822204c2678b4b0b021a54714865088970d1c076860b04e21314247844b082213ac40984cf16963ff42c0869500de11ec219803f0c62001c617826a8c63104426b82c30011112e22588e6898b239c12c844b920a2ec40f0890f04e2182c0768347089624243c488eb098a1984271856f0e2a23d46bb894907763cbc4a986e306461cdc68c88d10ff24142262c4c51e1e23fa262c277076a23ec31884599bd223aa225c3ff0b66299480886451c721cfc24788f51aee0eec75b8672868f078448780ed0c1609c4486861312120ffc532901115da102c2088bb1120a112c378863b08b2239c1a3843b0cf10d1e271856f0c8a110445080af004e34cc47a8d7707760d1c4a984c688b3404424d84f716a61164220444b921a184c484860b01da0ffc5768411120a15bc808864514ca0784487871504e2112c47389ab09ee30b447a90350776290446288d1119e25d43fc886f1882252c33f86a311f62ff42c98009210e070c770444b94ca16cc38a827108c61bec240849117523a043f788c511ea35dc22544638b660c74231882f184d118e13888f51aee30e21a7c1ff01b20d3a0f0c0ed0936182c455890d0c2624241ff85b314ca40444709003174235f40f0848f14ce41bc37d834f81420d3c53e418987160622076c60b0dda13143858ef511f6219c4848613121a1a8407688ab121d06264a088b9118103b648689091dea23ec34386e70dd61bb438a80ed04ee198447f818911d614d41df84b70e6a239c46887f9129624420c4c8ad1b1e0e940b581890d220afc713806e8313110479285590312118a4b2ca6912232ab447a44b78a6a15bc271838f020e12dc632894d017a02c41e7886910e624cc3ba8a3281db191448487331dea23ec34386e70dd61bb424d8219122219ec22c88a11a0e269407688e70f1223aa488c27711fe18f448888eb077e2c7c5774911967a22b61e08aef07762a9c47a46a189e6210c23b830f0a9a41dc55a85a111d6243c28e853f0a9606e40df87151622110417e86910cc208641df86c50e7a361446288d111fe201c3f683c70d41219e77a8a652022081c32288672026197c5d08d07121d219e8088a6507fe3bd447d86870dfa1bac374849b10ce243c8018ba11afa0784533906f11d602bc473838f187629ec47f8ded1df623d2433d0110c8a29941ff8ef511f61a1c37586ed0e66219c4d5822d0e7e239c71f8e39071e30ec63284bd11fe0f0459e85cc90cf19141038d06898b1b9c37586ed0dd2182c138860f0c22242448683ff14422784322866d1c72081c48784c5135641bc27b89811df223d411b851d0a1e02bc1dd886703fa26d447f8dd507a60eaa262c65f0dd227841038a210c8a1bac13888e7115a1aac488808b0a8e104c475870f11f60e3c2628b48915b197c10384eb120a1c444bd88f51aee0eec22a8a4111d6234445687f912c925ee4bd8e80975315bc2718ba89a271c5461cc2151871343e1da88fe8e7f123c2d98235045a3bec6138e3f11fe12f41da851d0a1a1cfc37d8e49118a1a1c81688fa9a0f23ec47a83bb1baa29645624d019a0223fc198833711ea23ec6ea8ac49a030efc5b28a3119fa0a1413c88c11f3e23ec19788f499fb0b5c168805920d1256654f83bb12b1258e385896284cb11dc421841109de099421985a3009e2c1c7094cd788ee35ec2d985670fca110225dc4f7097515262a488ea99ab123c3948e48998b0cdc69a4cbf8a8e) (ReplayFast.packedGroup 6 0x2ea4545893b146a1c7c5b7844705b5022e18f80130722031c08384e116e60a0c3fd40898c22006c3058903121a02247b1890f011605d405286451c72048c74081690036240c308890d1ec6243c33e8715154a23443f687f9118a25d4403893309fa1bfc5c588fb002609745db8fd7078e0c9c74a8d2712aa0a044d98d0106a105a61da825c8247048c1da813711fd048e24b83350e2a2a94462893304e219f4482816911ce04dc47f8fd711f6048c59f8b8b20720e120b4c3351342034c08b8b1d0ba602b2055c1eb17b10296044860b1e520cd450c8611121a3d8c487801b011605d448186ff02da02940558a4b0622342c04681d903b6348c1a988eb11ce23ec05782e7077e1394009838f21062db447f40ab838614b438a86cf0d8e19fc23289af11ce13942cb886912ea33943a840a582da3ca40018a191ec6243c0e088eb1da22f4c4d788fb08be239c09985d3015605a4052890509aa136c5258f4483833d8c48787150dfe0efc33e8ae5120a231446888cb119e24cc4ba87750f6621144378203149604845e089af11f6239c2728b95018207341c78fd7129a3afc3718f3911fe15a44fc81c084071b1c33f8aa90ea105d67b1890f12060afc10183bf02e9080e23b88eb040619bc71c830f0a8640fc2be85151e8e144c7c18dbd13e23b42101cf29139205b400180d7149605a422f417592060afc23b8f63121e09c40c0853904063ca44e48c9b0bb2175c0b68c9d0d8a0cd452583110ace09b41f6891d0c7e1cc42d1859f02ea239c26e81bd037e23fc06084ab0712210447d89331fad080e29c84770e2a191471c873d1196211418789051a22080c47384f915690c3e277857b0b410afe23b8f63121e1c540e181ed03be41140f388e7149623ac06089c90d9a14e432286671216178417b83bf18ce1cf447d88c511a20e3c49987b31d2a061447f81590741022e308890d1ec6243c38a860b0dda1b9c045847702f623ec38884ef0afe292c4e486cd0c8a199c71c890b0bc215ec2d0859b207e07b428e850f11d6239c1d583bf071e23fc14dc73d14aa3a52101c53908ee191471c873d0afa232c2d0884509f23444473417b9782265c212408b8c2224340448f63121e006c481808b0e1e241433e83bf17a6320c768408b8c2224340448f63121e182c38a801b12061bfc47d87110026130410186450cce38e455284fd118a234449989750fda022c74089a911fe0c9c1da83c71d2a349c7eb8bb712aa0a0414289b316ca33f2045c007011623fc0bd841e84071ba42b386e70dda3d8c48789ed1e52022c47f8efb02ea110471386410752027c1a9408b8e2a0ed44f788c51266201c04541759df6110415f817482db11ec721408b8dd61bb419383c71a4e3f5c1cc80fb11ce05644de40898c222434305808902da1bb447a8611121a182c138808b040611dc0f684f90e6216842848e39162227b452583110afe06fc0de88330e21080e09787150036240c37f852d077619f439c8905118a2344387829a82db23d400d8611121a240c37f860b01121ccc38a808b025e05b4296820311fe0eec33e8739120a23144688e3b053724cc3fc88fb1baa306a101c52d07622b5c33e88c511a224144d089330ff2322c3538d1503c623ac10a88b682db1bfc23b81ed09f21cc42d085690a1238e47098b11193a1b145258311123a19fc320857f037e06f444d841311fe10cc021816d11f63754578416d98aa0e0a045c8f50036184448689030dfe182c13888e7145637340458413120a120c270820302da23fc19083b117b61f547ef8aeb0fde178c475851d109a131c0f3856920f1080e27087150dfe14b42b78cc7191a21042f28ccc82db1384138847702da292c18c81df042a0eec53a87f71276344461289b911d614741f6816b085e3e0c027416d88ee272436686450cce1a7410a85e100da3b1c47e408b91ea09c451588e70e2a022c47f905d09de11dc2bf80ed14960f541be40ed89de11dc2bf8b2f149623ac3678539077a191439e80d9927a37b2045c2711456239c38a83b117b6246c4658daf09de11dc2bf8a4b0d9e191471c873d0af614742cd408994f2243a031c6f7171a315201dc8e71456139463e401b8c1603b401d860f0c22242448683ff14a6018c00d890f1afa2f8a00dc3ff0106022c47a849b00362a3c20989051cde269427988e708aa23ac0448f9b1b063cb2044c0d91c71006e04582710112006c0278ff31c7205b432f401b80360074626816d09e5020e041842e82db23d41ff8a5304e2085406c8e3908823e6c2ac89a311d6239c5158d2881170ffc529827113563d8c63f88e7121e38fc6358413120a0a6c0458fd3097a1e24070cdc711d5018e01d860f1212182c1ff8611121a294c076846508ee11cc220848f00c63d8c487871518fe38fc63586ab097a241426e851d0a8e15bc47583bf08a1018e1ff8a5308e6110423b8063121e036647a848f04e208541dd80d911ce268c7588ef902da41ba06cc8f5091e0ffc6bb8d2911d6151c25e80af01b20d342db891b1442232c77540638a8a2f8a01dc60b04e2018c279803b11ce080c070847708e211e448684410c2616e44848a6520223d34801820711ea35dc4878bf70e2a118c7b288fe8407197c29f89090c260b7448640e18076239c03184f301da182c13880e104061344421830f0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x201446040a38b6620bc61384c111ce23ec481867f014601ac03682f905ee0bcc095810b021a23843a18a3911fe23044b38bf8821b243448781330e2a041c32d8df711d6079c086410b984e3a04085410d81ae3a0c22f88ff02b21462051c67f0b6620bc61388e711f6041c48184e10982243438186990c7e18dc50c8f2917de1d0c487810d0e2a04cc32d86eb0932028c8228df7186a23ac205819116021474667411b963e23fa086c8e7121a23ec48787150cb637dc4758ed120ae23fc1e38c591bfd034e2d985bf120a38345a582f7023501c6054890d001623ec009801b120602242d9827101a62d8c47a8dd5024623ac0ba900100e2155428040718e06137c2b78e9b11fe0e7c09483c113b6223464c807110061ffc0868e9e825323846378d8f14da11045d082c10a3e0022091cdd50906243447d8129200205a43fe884f10d622341e6812309be15bc2978bd703ed048e47d8dd50252048c6ba8c7682eb0c7c4868d13121d05a606689171c05053e46088b90f99048e47d8dd50252048c7fd4129921e1c547a94123a07a230208dc6990c6e09c461e906c81a72e1448240a9801602242d985bf0036182c138869f0c2a224440b840f0152034c4828e0d134210445a58cf305ee30f42ef8441092627d408d8e291e9201ba069c12f11f61c0c4818cd709be394c426896110d223647b1819d121d02a604485bf0d3e18544488817081e224c00588fb0e06004c00d89030c16239c1c780a9120a13840838b011ec6215c427890f0eea2014490813306de0da46888329079e0f3466c80788153239c2d982710e1610446758e5b186a001c00281f3121e099466c8715015223d47948d6d0bb502a682e88e6814b196c094406388f210d2005c0891dea16cc00d860b0152034c0318ad90816002a031c1691dea41b44fd80631e0e37cc5fe81750d3210fc31f8d528017034c48680a90c1602240b48ef50036240c2d98ad9014a2ff430080090016100c41785db11ea007401180270246053c31e8c6c824709a44828ef50b66222471e856f02461084647890f06ee04641bc88eb1742145c766817e829f16cc2ed82070c8a24344818905090609c44738dcd14561384094890f11c22e8427e814f00e207ac7d188fe83d70c1c19083ad1e7e2a1407e89b1089a1fd43f5875c829f19142d985db040e37341388a2b0252243c8008269160a0c6c109847f09f610d2094c3bb1dd22902052c60b011216cc77a80d315b2191448680a90036240c0b4890509062ec413885fd0c6e1a64176806b00da0f641798c6711ea053c2ed820702ea002400e8027060e07ac4738dcd145604a42708fbd07ba0c7447f8349075a3cfc3f787f5123602944d8844d109a1fac46584ff05a2290407e82b70a7907ae62b8889063a0cdc6dc8a5682eb0f64036806b000a4204654414f880631542ea810b96860022069c0a90c1602240b48ef50b6616fc00d869f0c2a224c448881b102e208420780d30bfe37cc78486bb0012391454440d38b66159c4828903029e034c285851102ea19b4487810b0bb63a0447a83bb0cfa210c83c410b8cda243c201841500122ffc33f810b184505d683689fb1e0e10545ff87c117c619fc085890e829f38e4220906d13f61a445ff8f0681a73bd448185b3198a23fc0a78c870fca243c0ba86f301a505d648188e709c2120c77a85b30b7e09c437d8e4918aa23d46bb800b1b9a0ec479f82150a6e0fdc0e0414f8d3e3bd42d981eb0df6392403188f50cda0eb473140a98c1602240b489051dea006c48185b30b7e0cec0ba840b01521a7c30a88911042053c24b86fb03d6034a0a7c5b30ace3bd471c84410d22053c7138d2283d7394c4b088d9109e24dc38988e1121e042c2968dc905ca1a3c39a40d38b66159c23b8d7b08821b5c2868c2281530cec003860b011205a44828ef50036240c2d9890d0152125c28b8cc50df623fc470850d121e048c06981eb11ce315c0f684f90092086a0f5c48304e2138455c8ed111ea35dc75b8d1281a70cec24180ad022a239c2708ab911d6079c0c840a9921a001c001860b011205a44828ef50036240c2d98271015240041fd8bb508c2117448785db0c8a1c540918237181223ac6fb88e703da13e40698f4e815324340ba80070c1602240b489051dea006c48185b30882053c05488e10e5a18ec48788ff20da27ec091820707da105c20c904503d6086c48188e7038213846068ed111e907ae44481c117a623d20e0c90311ce373457b89b88153182c04485b30882053c19d8ef504e21bec05180a917420704836414f9dea09a434b8600815302242d98ef5121a182c0b489050036240c487812306761bec05480a302ea09c482281eb17de30a42ed864511ea105c20c83bb042a053c5208dcd14563ba20f5c0890b663bd419d86fb0146001c001827117a608da0bac33b0c1602240b489051dea006c48185b304e217fc0ba8b890c6e18fc83686fb014607065e990348367064447541758c1616cc2ff867f0b7e1a7c2b38a5f0c2a110444884970dae205c37d840f11c21434487810b20e505a677a85b308222d2c6f981690012315424a8d630df61b5c31f8e1512c505a62d98b4b0822100c57689fb0bb61aec72241238a5a1c5430584df0ade06cc43488c50b1e1aa455240a58ade120c2728391018e05243f787f7109a) (q (ReplayFast.packedGroup 6 0x268c6024001829200020ebc91717d9075629d844e834b0cbc63381a5070507062d385cb0b9e182c1f684e8835f3b541ac419f84460eec5628199927a072a0cbc6450cc21d0c4874191863e375410a83071b85062606081cd030d05fe27c847703da1efa0bac1ff093642141a74169887a10120b1c4c1009a26846908b0303b63b7a0a2c58d17021ad431686b6827f197c27983ff0c46294c22084050dea41fa094c3151941048e05f8dec82373d7c3d2839881a723d447d88f3124500a648282a108221c2c3108e51009a26845228cfb00522d1c6f38cc0814708642d582b3065a08340fc827905a1025e6c788ea81271bcc1ab40718012010c0964025832e23aa00dc709064e216a00ccc831d15002e4c889771a4d001e00588e700e200644758271000e2424309890d0c1e006c481860b012e14e459888ff076e009420889050cfa210c23b84f90e621f942d082190cc2072c55a8b1111a206640de82fd0f661fb40a882d116ca02bc15882b303ae24b2012c0071212184c486800b11ce01c447a8b3111fe183c00d860b014623ec1978c5708f607a402483190126009421740a380260064475801b120609c400389090c1e184c486800b11ce01c404b8539076e0f1c10c8661039623144688933100e1fb4460811f050a0b5a04bc8f511d6240c305890f01a6321c50788fb16621a0438188ff0e420c9c04b8e7d0146102c05480b90e861bcc3738c3506a102a618880a907c502e671e83eb0d7a180c62e82e906a102a634a82f50c05028e2b784830a5e394c64686e5109e02e406589210151025e48289a108222c1c229855e80e30064475800b11ce001c4848613121a183c00d8903029203347e188fb1baa004c18f8ac1029e1fbc3fb891b11fe24cc49d88cb06de03ec0388a691632243c48289a113ba27d2038cc870e62243c720851d03950066038800b11ce078c00389090c2624347e1885f11f6004c6d188ff03c6022c47a80df1316063400c845e81170eb40c440718016239c00389090c26243474c88f51f86375454889490145002e00389090c2624340388f8d001501c6138860b0036001c484860f0c262434038800b011623ec1c78096821b073427280c11ef236641f6879910d6050c6a387c481d323d4198890f1d8237445938d08812f23ac47d88f5066204bc48188011ab62414385841101d2025c4ed847b06a2391411d40979002025c035806d0622256a074c5bb172230d41ac4097866209ac7fe86ef06a20d4c0138c2b0011022e47a89031dea05ec1e98a071fd6042c1348267011623ac0e680c1153a24142088ef11a8a11ec01f8e451e3e10ba045c39301d209ea005c07111ea09c400389090c262434307801b120623fc045810b001623ec19780d3012e23ac086811b0782048c4828dc911ae2374490885510de04c2091c2c301d22f4a08dc32f1dea319c1f0838304d20c6477883b51cd9043677a8ced03ca0f640d7409789ca1c845738ab9181a07341db80c1118a234437186d50b860fbc4c3880712ea1ecc4638573012d034e47a890f01460512005c01b1206001c4848613121a022c08584e511fe183c009838f064e0f1c46087fd10061ffc4048921126e2a2c43788d901a62dbc005410b8a5e14b405188ea801723fc25585c307e63414051800a81a724dc4908809078e0c9c38184e50e42030406280b511d602a441a849d01462bcc5db8bf90c9a058c16f88a28147028c48740a98dbe16ac2d485c10ed22e04251408b91fe1c8400389090c262434307801b1206210c80d8bb1120a120c5e088fb00260c9c1e3838f00be35e4045840f0b561fc2045c4e1090604bc4718d790ffa24842534071825e09c400389090c262434307801b120605245158dcd043a01c4643901b121e2414241808b09c223ec05488ff0faa17040e040a987a60eec3308b4d069a23ac3fa9041165e1fac17e8ec3200901c613880071212184c486801b120604bc6e6905d121e28ac05188eb1bda1fdc49d801b12062c640388904814719a405140718036240c2728007121208740978dcd04e228ac0a48613121a183c2608cf320ba243c038835b011223fc390832106921fbc3fb8a8b0ee224ec5b784a70eee028c475852f18fa07341d78ea5028606146108a1504fa1e5415c8df48147388450740898e560cdc1e98ec11b7e2e5a038c271000e2424309890d00363734515860f0c1623ec0098ac10fde24cc460888d11fe0f046e88c6107c5002e7aa88ea800f006c30580891206002c47d80130e0602a403888e701a6022c47a827111f6239c1c780d3014616cc4178c27020e240c27080071d0200241ab80af17220604085840b081e17fc301882b0dce0bbc3de810d10062a2c42a813f027a205401a819f0ade0752086c8c102360da2085c10709c20e3c3818b010b3a215c01a8033100a378c50f400791ce23ec08384e1071e1c0c2d98271000e042c13586010c061b9c2058b0110ae2014460836f06d223fc1e083cf079a31bc091410b8b6620bc61388e711f6041c27084c1071e01ac036812b021a0bd4178810a821b0b6447d810709c20e3c3818271021a0bbc301840b1602215c40288c106de0da447f83cf1d06048e66e8b8f11d5043603585b3105e309c1c7810d11c21d0c5368ba111fe30ec117410b8e06180430186e70816413c58088ff10ae) (ReplayFast.packedGroup 6 0x243c482812d0e2a2c5a12fc359031a008c030420b837e07720d2c64502f3243c47f83b7027105de48284e111cd05b648788ff041623ba0a5c06b00d20f7c6b34139921e2414473871505dd049636686c707c60bd4092412d9a1e243a093c8ff075a23d2071c44102ee1e9a05cc4eb0e75022e5d6842e811310fc03682c502f100ae09c87290e8600ac09c87290e8a142c07183eb07c606c404580891f2202e434a85f51c920f7a05cc8ab0056038c045808912060fac1f181b102721ca43a285490a3a1044205861d190e1b34225841b083a04940c08b0505ea26bc569812d0c0202bc05c408b87d60f8c0d8861d01161b3420e826d0249022e34a85fd15f201ba044cc87115604e4394802b0e8a15240718411087e022c7e188e70112052a045c02b08223d8c4558c8701163dfc24c40e382721ca43a2850b0a1e15240158411087e22ac7b1861d190e0c5418c831114961af4071812702da3bd424c416d824e05b430086f71f8a357c045416d824231b41358fa30296239a093c0f30dee1bb4197833304d61802079c35106a624bc01380f281c7292c188831502721ca43a2850b0a9214740158411081622ac6438fc3166238f41f281bb084202bc045890301c626bc0048b2b06661bec05cc6fd120a02a62b78e7d1919022e0b688ef1baa23d2015c1390e5222ac7b1861d190e00ac3858ef50e861d142a480a9024a20fc27d8b311c7a0fac18a86bd0172180c0b68241011623b2092c47b0d860ff201fc14f11fd00ae09c8729087e22ac30e87450a92142c284803f18da00ac09081271f46069450d812506f236b20d2cc871f86239c7b184fb107e11ec58281a5029735dc0b641278c3a02a413541218b762cd2015c03f11563d8c12f8121005601ba090c315073e388a01fc1390e521d14284850b0e8610ec4558f630c3a321c30186950d7a1aec41f803f1e163e0427d8a1b024e000c090840918bd00fe09c87291ec622ac30e87430c061aec41f84dd0c0a16ec34a87450a12142c2a4851d190e052c7e188e709f607346b18a1b001203ec7788e45007e2e2c2178d7711e20fb409e8799124212ac481414b82721ca430e87430c061d1428786050dee10fc2dd8695058a0ea435e814b07fb278c037439f83620faa0b6c903120a23fc2e388f4829701a41ef83e2827318740a583fd000604e4334844108e619c467b816d0e92113434a8457085e013c7e1826b0e861bbc373860482731874334844108e619c4815816d0e92113436284570bf236fc37987130e5604e20a5c6d10b763d8c30e86f30dce1c4c3958727088211cc338902b02da0e7c22686c5027237cc215842f0c0a30d40a58241012611e6484808b91de23fc47d808b11e904e633f88ab190e102c20885fd02710ff6455861d190e002423c848b0cd21104239867120560ff40b6844d0d8a19fc6df86ef0de61b9c389872b0c0a102c09cc49d160a069409c449d9206241447f88fb0e0215bc72983c70ac1126647a8909120623bc4738905191223ea09ccf63115618746438fc3160a239c7de84fb039a35dc47880fb086a00bc09c8799122e0d1c484448b891611cc3348440891718746438a61088219c41fe844d0d9e1b147db85fd1f8613ec21544799ec622ac30e8c8719e6104422084730ce240ac1fe86c5085e10ac722844d0d2a00bc02184dd08f23ff41358b8b007a239c6bb88f111ea28b40e683b9156111e63778b0e88c70f1c40389751ebe2bd47988bf9056e117e3af889e88ab0c7c55f834b075a0052228c7450e8614743228a72889f078c1f5444d8c3e2a5200ac8ff16620052225c61d1ed910c62b480fb1435109e30e848a884708745178cf4883f14fc4df42938a3a0a4c2a7436592ea21340a481070ade138c1b284c90cfe34321b2c84d1266041c2b78c6506ca2b7a20ccacf0f2d105e4dc8578880f101c37d44158906296a203c4990749101602180dd02ad10061e683cf0eea01e20f8c3c7084d06060c081f087c306042b140f3830203ca07bc18101ed05f60c0817c831b06344754193832623aa0c7c18f11d506560ca88ea87bb155447543d98aa623aa1eac54311d507660ec88ea80bb017447540dd81ba23aa075c0eb11d507960f288ea83c7078c47543b58ab623aa068c0d111d5035e06b88ea81bf037c47543af8ab223aa0b9c17311d505ae0b588ea82df05bc475439f8e8629dc3a4438787660e1a1c6cbc90b5d0e26384880c80f7087403d4001871600020cec70103390e161c685c483371c0c0cd40f9876603e2148c38f05210d9e1b38fa686730ce458443178716314a015c31700550e0e37f857086fb1bfc2d640878e32021a08fc3b3023d012e391804a86cb0d9464b437789ee40621b0c70906c10d3e3088b0a865b0e34589432989ca2aaa02fc70900bd0c6e0a48b4085e30ec449f42ef89c2355a006c4e100190bb61c68fae831314bc0c442e989a2406a173ccf319550b961dc865c85bf184c43842db8c2622720eec4f903b9091637f824485b31be474742bf8c32134a15ec6ed20b50ae62728f8882470e44091423d871608f2141c5b3105d0a0627c902884fb185c6bd42798c4a4162136c61f140109762da900283d71c9c0f5423786821c12117c06b0579080e3858f2683ff1c3c59f41f99c7e22820f5c66b0c85064630888fb120623d4066819083cf))) (q (q (ReplayFast.packedGroup 6 0x52447f81270e420f1c51483990c5e14147988bc51e8113d64818905133613ac7f84361820e0d82274c0eb0011136e5b78eb91776263c5618ca317790876297821d04e2239c515890d11f61394309831f15822af43c08ea50fee1fd43cc87d107de24ec4928f9517be2d845dd8bbd060624aa03dc0cd0c1e2b043f787f70fea24cc49d876f124a3bdc03d44d59802172a269ce370e891346272860d0b4e2afc3fb87f50b1224ec4928eb917762ef44e88ba71061133e1d7844089933b445e9401d83c6037c1a98dbb06b20ccc11d801d00460534012818d0a1e2a32259c04d0c4212cc0ab41b98c4241ac71e830d037110be07a89028277073429a80c109ca21245048d1119be12ac2408465120a15a41f68411143604ec21744c78de627047688352898b013431089a520d612ce67d8b03037112b62048902878b000c0728898849f0c9c1e2824e87eb14bc0608ad513d5061e47a83b90446169c48788e70962198429a81cd017e1fdc3fa891b0ee224ec49288cb030e12b42e7873d00ae016424d83f4896323d4502890f007a285c56244ad9b9a240c272852d158d128e47a8a05142e373455f449d8e86283c2a48d0889330eec6314495862a18a424583e8827703ec09d439b85aa060c1cd448b94462a4a01cc03919b5034606e80d1001111d61f78c3288e713c467c445b8df23be222bc9250ca9064e1ee802508b6064a1e1c8ff120a23d447d8903024e0f0a1b1c90511ea23ec1b18902853b0a7451a444d8e8636fc31b86768897271c6e843e587ca0f8c0ef8a4887eb1c6438b83f48877152c23a442b809a13e465b8f72884311dc210900a853b215c14e884e86d30da43708013186d10961f6831f0845108600f859a883b11dc30e8427003e402220dc1e307c91026712906a87fb07242b9899887e302bc0d943ab876a123456d825901d61ca47e48008873f18e431b8b4a86f325b450d437789de16121b1c0c7001a3092195cfef0d8d0c6e1ee874886331ca46c0430f8e563b047c88dd085eb078c012814d031a152454642f38b3e007c36540b18fb21dd45f48beb01621e7a170c16b11f904ee017813a85533f140b5806e85370e746dd41ef83de324a149c32f01e509de6f78b1504d238a2136c1ed0b4109ae06f835884bf007c33a4213892a08cc00441f598262fea0eec0c70906041c02f8b010636215c5e687f9100a0fdc55f836f10320b843e381f48373257c71e41b7876a0e7456d41a589d61ee45838258833306e42c2416d82de06ca092c3c701f20fc41c34121878e0e1a076c91b10fe2ba2046c9231bda281200fcc87121e0aa4322851d08ee007c47a808d1c72188c09f83bb0a121434287817f1206373447382f118ea23fc48284ef061e40942bf904513b6292c366871505e603b41d588ef0dee08cc4fe408d990e3d644848c87121e007c47a82a908ba191428e844104460eec31b876d075a23bc30782e9120a02344738c751206153c0cc8346811b14741548c87121e007c47a819f04ed007e643890f0552117400f8121009e02341d6812511de24240bd88fb049605b42b28a6b12862a5a0b6c6450a3a143428783d5196a1c5414d4125803e199c22e8645190e11dc027862312061b341889045073e1594284830f03ba20040bc408d809e240c23b801f024a188c3668a4b011a06fc2d084ef04be06da092c01f075a04840bd812511de183c48441258782200400f83ad02420aa4643851d0249013e00f812102da13cc1d684770d9a0c4452590450afe104c51d804e82db13cc23b86c102da16841f481bf0a7e0694246858482db007c1d68121055214740f7860b1002321c21283c102d9072e1978afc834b13cc077853f003e0eb40908599034a104c2c2804f00da06fc3608212834b13cc5d9416d960a04960b688fa8243048422e8c87024a0ba47ac8565036d049630e801f0242240c22e8c870cce16cc5a5880119ae11040d283d48243007c1d6861d02421c2c376826d05ea199c00f8477108613cc36685a114960ddc0df81b91b0a23bc47d8c870a9e240448788ff055214740928013118224243fe89370395049619383c70552239c484890505263e4a027c53f08ee13cc70985a1009e10ca090c26d05ea18e431d853f003e1874300847710860eb427985a1024a384c0028121096209ac027c377009d04967db812484db0bd431c863b003e0cbc13642f588ba0ff214dc8ff076e0a6a00fc17b11f6117431b84410a7e240c1ea850d0a120aa428e801f0632239a00fc80111fe1914643890f077e1c6c177873d118a24cc19386370cf616fc00f83c7118223bc54083628553106c17a845d0c6e0aa4220850d003f18dc22086b90d7a321c20482a305ee0aac34e82290bf617dc33d832b1822007c00442a988361af435c837905ea285c83382f91f02013457f82a888370eb417a4409846219ea1fec53f08810eb6314847713390e7e1ea844086f30bd41aac27100790bd617a820b83da10941f583110416292a18cc1ed08ba321c0bf856509ea11dc2d042f591ce0b16477838f02f623ea136ce4917fe12b42598df909620d5400e826b88ee187421a425f90021174643849b0aca142412f8a4b07d62c340d2425f9002240c64381a500da07720dbc42502f620040a5890308ba191428e8c8712860fac1888a4b036e082c12f8177015e) (ReplayFast.packedGroup 6 0x1394467886f11a20e3c0cd877504323a9c1f983ef1196004c2e080c482430cc4381835b08221c2c27287150dc6314460a838d015e15a41ab8c350dde1bd41bc8876818b1c0c1c7893309ca0dac1b78777079a127c5b78e1915860ad43c740878e0623fc096832708c5005e00a80e90e2a2424330810f11ce23bc50280f50e06240c08584e5154a231446888cb119e201c4ba884510de2f245b080170452014e7688995035d005e07a8903140a24242d3801700a63b5406b8dba80a70cc431484c706b233c46b78ed10402413a018c3eb07c607944ed40178e061c5448486610e6623fc0968327078e25540438f3102361d8411283f3018a00c4029801681d3043c4738015121e22ac17d84e5024207340c0827101d20a4c47d40e9921200ac30783410242030437f838f0496164447f80e90e560f040cb8451189e1ff43cc82ff06d6050c7ca8cdc8303243c09088ef007a0c541f583e3061e06c41ef806b03010486507849d0e4e38da087c90d002a24240cf810f121e1c541df85350242281447d8881065e315c0f481b90976240a0dcc67d035504860cf810f121e0efc48485350e2a1ce4465887f11a21fb446288070cc200540dc8219000e2d942e88ad1072e048448180e704f60496092890882430efc48485350e2a1ce4465887f0cc2001c10c85d1072e2b4446887ed16ca231440383ef02422cc447f41b9802a23bc087890f033e0efc18a842f0cfa24144d08629009a3fb45058ed51ca238ca087c19f002a00ac17d8b311f8623fc47d812f06823b5c12583c7064e0ecc39086ff1212169c0dc887b1266201c44385050eee0dcc1cc8b790906056c20689f7021d06e63908909025e0d0476b860f0dfe169c10c8ed3043e0e5c3318197064a1bcc40583531116216c72881f30bdd067e00a8ea30039061e3198324830714ac331847480db1234385841109d6096409b84d6802b005438a89090cc223d410783b9121a01b413881870306067c47383471236232c39e89b70371067e48688f5041e00540368183030e1c544848fc311f6375418f819f010a06e628e82dd1205060e0c3890d121219841dc822314d214d446888cb0ff221fc0918cb111ce23ec0dc8183063a1b845688c570b9e182c024847b07da269421a4183830e242453488d10ff232c447d81b91206048c47388cb10fe1fb446285350e2a19841dc822302923fdc6a880c9016e060c4c18904830725d4484856f1882367c0c18285041a301c22f418392ea0b4416b863300b2060c72784890a0d06e653488d10ff2048c473871512120ee4042867d03560c746714187921a1c5448483b91ce22204442851d0a6a1fe4091873111cd01b648680150e2a242410788f50446281401e831f010a240c0368187142e40740cf851d05b9061e03688f5041e0054502831f121a23bc09489090e2a02144818a6911a21fe46a880af037101b648488f5041e005438a8a05063e0214481803d11de24343308733044605242d3806d030e239c2588a17017e1fbc3fb87f509e60eb464a888712ea1ddc54589250cfe18dc00f8f5909020704792907715ba102c2099055038617cc1b38fb280db04a448485a711ea1c5418f808512060c5433083b904460524534853519fe231446888cb119e182c49988870ff221fc43789a5009a3e045498d510b9e270c120806d015e0fb452683c502a6020c20581c301f611942f98d4306e5021633080cd136e24f46a84015802a0bec487407b9212088c5d2807b10da221203dc0b701920c8439083b91212088c5d2887b110a201c10487ed07361d8c5b282b11eaa0f2c3b24015921e23d410783b91212088c4868c87005614bc2d383f90c1e021447f801515361fdc3fa87711276249458c8ed31dee301c482866300f6239c2728189172a0fd416786e3183d01ee0978e3b00f623ea042c9090c1e169c06682231bd602143f787f507de0fcc1048f87181e24942438cbc87f324244868c8711ea083c015852f019a0ee411188ef140a00f418f845513b21fbc3fb890512662a2c3b883f911ce23cc2728f9503123a94543805513bd0fe63148315135a26840268f8102c623fc4e18241004e3aa2107c4ff11ea0fe410784ac85ab250c27d420f877624243308271044627cc46887f90fda144c4738a2b0c8e083c4a48f2f1ece1f7c19190510eb610dc22482d705aa0bfc15d451392120eec4f988d10ff232c447d88cb10fe39c4288c9031c4a078c4d2840502ae143e024908089ff23d41fc84ad121a13fc47d850b12862f02285c3bb0e2a242433e905d0a5a239c44081e3035513fe484838b00e911e6799890487f3243c1fc82fb85f624321fcc90f121a321c23c88fb121e12b413888f5121224340158fc30c1e239c51584e50f020fbc1f984ff1212169c47a88ff024e2a141908ddf0fde193c10483f91f0d1406643890c88f3243c256835b04e22434015824b09fe11e20b5c3e7074a05ac52544fb8a9e41da256c4ad121a23bc259c9431b2d12b647a84fb121e0eec502831f11de00f44848223029225244f98a1711a2078c3fc8d51095a02bc38a89090cc214b44ab867d0b4e268425944fb91ea281448688ef062a00f44848223190e00ac22788ab0b4e239c50b89031b9a128c27287ef0fee1fd449d89251d722eec27d84ff8e56127227dc807126623d418f89090446)) (q (ReplayFast.packedGroup 6 0x17435984650b16022a018c4e5029200c403c86a308d61d3c3aa871d079a0f3c75d407989ca2eec35985950d121a0c0e88f6880bb19fc3a68dfd0c0d00e62b984e506020c243528b71007232b415a863480630c2435686a50b2a07247a8402d91ce004c03c8909013600c44778307047223d411181490cae078c4878903014e24142b78e7d00fe23ec05d80c5029a03ec08a8a35109e21f405e85d1024e0fb41e983371bae315c02e802c817b078c0a680fb146a215c3f680bd0e563b0c7d140c58086143a05ec1e3029a0bd407d8051146a1eac16b40bb91ea088c0a480af01a21e3468b812701f60a7203fc4830ade004c183890904460e2c18f8a03017a02ec03f8ae317d21d7c4118779081e00dc72988511cb101fe241856f12121f3c3e887d7109a3a4c43e886f03ee128403f40bd863e0e2c1118ac116461fbc3fb87f5048e2134437876f1cb207da053c1e300260c1c48488f504461304208870b09e2080c0d58dd511f60c7c05181270e5610145958009067a08bc154804902ae02bc5608b230fea090443a86090cfe0b6a051c31f060e088c32b894b084603b43fa83ed11521dbc16f842d15c5026e30988ee80f3239c47a8271013600c4310804f1212088c0a48013028e078c026890f120628144828e7d09060c7c2b7807901460d2c0538126814715bc48482230292004c32b80af0176033c0a680fb117e28d40d9884f109a258428e887d030621a446c81d309a900c648488f5044605240098657138a1a146958b9908d6119c43d82fd0602221c4ba8aaf0aba028c2068c410e4200c447f40a3904620ac3d8876b0e3a15cc5df409b80262424305860d009e239c48480130c1a182c13888f50446052432b814703c601344878903140a241418f856f09be120c03c809b0146049c1a180a78e56029c0a680fb117e28d40d9884f0a3a3062053c1e3144a037406889c3067a0c4c15440a389be05241a580af029a03ec45f8a350366063442b884d0a3a01443f688690b1e1ab416b409b89be23d411181490cae251c1a48127015e1cac0a680fb117e029c51a81b3031a0ab442b884d0a3a01443f688690b1e1ab4169407989be15bc0f187ef0fee21344378e53146a218420580fb0bce053433f8fb501a1013e20888e7002b13044d08163009a3a42009c90d002601e448184f3002a210c16e841d087614fc2a840158136004c03c890305aa0efc00a804f11de13cc23b80a3025e1c5448486610e662204738851d0a5214ec43d90770b36221c0ef9045149602f42c28f59083e1b2c71f8b9d0cfe0be449a826311f502f623b84f30b36130424682c70af6284c79285bd0c561a4c3d886cb104618ec20681cb16f223ea03cc01308ee028c097809b0e2a2424330873300f20efc29c81390e7a0ba4277857f118a1bfc4408a4b12ea23bc5028421075a15a4400867f02e223fa03cc01308ee028c097809b121205ec4a188fb0e0612cc47782c5017a1874174890502ee041c0628c230ad2205442b884f0eea201443e8a2911fe01e41b4836c80f3250c1e083cd079e0b841f88078818b004c04d873304be0f641ea8551084d02f64848219002611dc04d86610e6624d44d3867f05fa1b2c1f382f3003e3d640df83770b45028e009820b11cd013e0098c87002a11dc1d68c95009e13cc7ac863720ee166c79281df058e161204dc0130a02243a043c3b3010d02663908864810f0c9c1e38af5030e2fe2040c3b307022bd2036c97512660f1c4c88a2911aa10c200bc767123e1ea40b2809a8027243408788e7002a2424074871500260efc29a801711020204481806d11f6021c47f8feb1b76099c71f408792120efc4f988d10fda198410c8b65119621fc3d988c512ea201c29a81cd014628c47e38f1b017a1d7c648878280db043c47380e90026005c04089030a6a242438a83bf11021e24482835b010e01b447f408792120efc4f988d10fda198410c8b65119621fc462893301462d4405e8f1a810314d44848715077e22044f988cf10de232c43f8789120a073433084e501821b7466f84810dbe15a430e8411186e286c086828701f606d200bc015140a10bc381890901d2004c1df89f3119e21bc465884511a21ecc4628975119a14d408788e7039a1c5433084e501821b740c482b917aa2d845e48abb1d721b7c02b805508de2e8c41d88390ec61dcc10882b50499004e07489090cc2043c4738015002e0204481839d17a623ec0438013123209ea009c903073a242410c8661118a232c426887f01320cc40098c370ba2169436f83ed018a042c482899b0d0e3eec14c84bd0e5e133a085c7031cd1031648184dd09c638d2009c38f002601b448284e30ade0d846324099918a0e3c46885ed0fb225d440389330e061c5439988ff025a0c9c1e38955118228a475a80990026297408d4087871e242410c87150cc239c449a89a710f6221443f868d0d160c142f688cb0ed61cd47cc8531106d020600b801501d21c544848661021e239c55288c51196233c426884510fe21bc73881310c3a2414208808111f637cc26440819212005c07486610e2a2a94465887f1ce2211408788e7118a2134467886f02622414679861d09ca00540858b6111a21f644ba893304323a9c1f982710e660e3c38180870242031410680810a05031648486610e2a2a94462810f11ce) (ReplayFast.packedGroup 6 0x2fe45e3828b031211a43d7886b0571013e4e0872b1b7626a4198896f17ea16e404f8876806314bc0098a0511de242432b803111fe1cac6dd89a9040e2fd46d88d2b18560c04184887b11060f044ba893b1d7232ba018c909002618342d387030cae1c841e383270766012c4be89e9133211ac233825116e10076481803d140a23bc48780110026242447a822307720c7c066834b0fde1fd4499892511f2188400e8031142e07b427c804d135a2cdc7b9821b11fe03dc07d8eab198500c6477862100220ee450280130d3e013c4738031120a13bc02988ff13aa07bc5a589db07c9013e0f689ad1ee62d6447f401d91de004c48488f500220ee4502831f0446240c066834b0fea249447c862113b2241402781350039014e0a78a37145100c618f890909062e6c45d895d1e6e13845018577079a34fa00ec8f5120600c403c401180260044484801d093601b400e8011140a00f4016812f01ea009648488f5142e01d200ec0110026242403e870d035a23fc00e88fb1dea1e2a00ec0531206016c03e82710022004c48481ad003a239c309830704321c344a187150cae026c482838f00fe1a24341808b06b2009446288d1119621343ec8845102a29745f487068117041c1c787030e2a02bc76881f30116231446888cb109a1f64422881514ba1c1a04dc90300b60044009890900fa06b430983070e1a09c402987150cae13bc208801d0e161c0c1ad88ff066209ec4d48ed1197616ec0fd81fd0de2182478283a280ff004c4848613060e0b6c03f88b10fb22fa2012c1070e06004c48481ad04321c3413887150cae2fcc39a851d0a4a0094011823b03e601fc344868314e2022a03fc10709c2004c48482db00fe22944268388811713841838bf30e6a14943d8883710461dfc3f1840f05762c045998857006a00cc3f68bdc80ff1c0c00989090c260c1c32b82db175e1004458407d920600e402d405d8c4213bc2088ff11ffa0d6414b8e9080b7014c4a1801300221c54484865711ea088c1dd87a111a2232c46687f90fda21fc43a805d060e184c1b8820d180e3e5c16d81ad13ce0b4413a868900ee016c15d87db0ef9017647a82230e6623bc50284b1063e418c59b405380260044484805309360174036c70d035a23fc036829b11e901b613883bb0ca628ac2888dd480bb014c0088a05005a03d4009890911ea04d403a40538026004438a89090cae240c2968aa5118a232c46688cf12ea21fc43a886f00a608643098f9718f230dc106830b05b60e5c23386df0d122dc457983c10836239c272882519b20e32029c05d1212004c32b80110e2a240c55288cf10de232c42288c5109a23bc502806500da239c09889050542014a036c8ef03c6037c135844f053e06ba032c703119a21d4465887f118a25d444380130e2a242432b86850b4e18346978bbf12261ac4357855d0591017648480130cae004438a8903154a232c43f88d10ff21ccc47a88f9077619f448280150ca6142c6ea40158822242447a822311de12c43108014802300444a1890f07ba0c6c3a28ec1142211c42308192802f2d2c1cf8b871ff900460088017073a2f4c47d890f007206dc1388905003a239c61d827a8023242447a82230292005c24d80130cae243c7048a3d00ba09c418386130e1a08e40328a2b125203b445487e911b20b7c16d830b17720b4416b84670d120ab40288b710ea60f0400888fb00da01f4012819503b2079468e806f04d20dfa03ec0eb1a9631545958205001101b62758c2f07550046484831f079e108c0088cb880cb126c27b8e250a2212fc6ea842511f5017647a849b002624244778a05007a0c7c016812f026a249c4a386210fde0d9448284f515b500b647788e703c6102200bc909002600b402e8657121e240c01c82710e1a0c1c00e88e7002e23ec5c58bd31dea24bc7688ad3131a099c44a84111fd618241e088ff0cfe1c8416d8baf1f16229a00bc4e500260c1c48486570e060e3c00b89050ade120c632810b020e0f341e78857109e214c3ce876b0eca1f6443a8065016a2faa032c48309ca0c1c32b8c81028a29ca00bc38f00262424386865708221c2c00b87cf10f622945f04017802624243868411071e1c0c18386571d2601b447f8065002e221443f85ed11522dfa00bc38f00263a4c48482190cae2e7c10685d1072e1b641f983ef002d01964ba8bcb1f623ad200bc9751212195400b80651a590176309803991de2704029402d805a00e402e4079818e139448482230026195c03c8abe80bb004c09a812f121223d41118657121e240c6e684e500ba01f4183878107e60fbc03f88fb011629d41a48647024e0c74370832307a61cac1d28e0702b221ec43f8bcb11522ee448f408b8446195c3fb87f512761dbc492887517763dec10682db0caa0b8c3e4407f89ca1e041f98149063e2b0459187ef0fee1fd4123824312662a2c49d892509b607245b5407d9206139409788f51b9a004c09a89090446195c502803d094601e63f787f70fea24cc4ba8a8b1276249443a8bbb0b9601f416686550db234b202ec9090446004c342870d09a2281201cc02d00632424009860d0c26182c09a812f11ea088c0a4865712063734502803d094623bc1c284e50fde1fdc3fa891b120a24cc4ba8a8b127621bc492887508223ae4253806d0b9e0fb41f980310072)))) (q (q (q (ReplayFast.packedGroup 6 0x405200ec7030e2a004c48487a1118a25d42d38c431a762df42828211044a0c2453f401b863e021200aca0511de240c00587150026242400883bf0f42233c43788cb108a23443ba87f90e66195c33e8065120a188409d80150052239a005c90f003609c400e80311b6a00dc00588fb17162f4c25d892f1c7e2b4c4c68cd504b1002e01b8013121e00740188db51212006c30983070022195c381800b11fe1cac19881a5155a2414473856f09c6041c1c781cd18ca1e741e683cf0eca2dec05888570999002e1ad8037121e00c46da801b0016239c61d804a80170d6c01b801d0062006c13880e7154613dc556868100160ccc03840378026006c38689088063243c00e801b04e20044009869f0062329c01b88ff0e560cc47608dd108963d9478e8069031605f44978356806f243c01880130d3e007400d8903002209c401b88fb00a627541c98721078e0c9c02a88e7071e0304027890509de104438580590482182422686f11976135c497809280b3004c4848f3b1326230202ac1ed12d20fac46182eb07bd014e0098a3f121100de197809101e500c600e801300360c1c484821904e2004432b8db1006223fc198803711f62f4c079878d1ca100de00e803111fe0cc4487872b1212006c10c80130cae0c1c6d88903002214bc309870300a6239c01b89a91b7624140578e511cfa120c05481fd14e6129420783a311ae211c41183c11d6a115a029c52f039a0304272838f0c26195c53987990fa22dbc09e8ebf15f63cea01bc70b06621cac34089af13523a3437d81fd09260e8c1d483d702f900c6484801b0432004c32b83071b62240c008852f003a184c138803711f60cbc5c58bd3125e009c07980af1bae11cc1e089051cfa00c45c940378e42242400d82190026195c1838db11206004429786130e060f1c02a88e700a624142b78e7d1a7a00dc4cc88df0196073c40780f880ab2ebc344852f039a13944cc83fd0ada22ba029c01d00361a0400540378026242430986571cfa34f4018ca7311ad002e39080131212195c38183070c260f1c5d7867f0432104438584f10c12090400587cf10f6229414685d105be00bc634400b926625d4005401d921e00746da8011003623d400e849b006223ec1dc89090026184c1838219121e195c01b88ff0e563e8c15682d10fd21f9c43f8053114e083467a80c9016e0b7c233875a806f004c183890911ea2e64008849b00620ee40a48613043209c432b8321006e239c51580bf068e2c8c07689b10fea202c46c8055124a28c45e3820d04a900de009830712122e64008849b006223ec27b80c51306241401b80af02ae07a462b845b210100de2b783210e42004c1dc89090292184c18382190cae014c6f589b1101622a43f488d90ff2015c02c805514623d545dc82d1178e263c1ca852309121eda018c3b91212004c30983070432195c1c5894b063e00dc07684230fea032405b87e90ede0b945f4875a803b004447a83b90026006c18389090432243c32b8903019a014c3f482d1055a007402d803711f600c400880cd006e2424009865704320ee418380530fd20b5c02b82d116ca0b944058721064237ac15882b705663d543f787f70fea1fe40ae83cb12761dbc12a898f0ed6332c24285270e4a1edc42c83910aea139a01bc9090026195c10c83b9060e014c3f482d700ae0b445b282e51016184c1c5894b063e2c8c49484230fde1fd4123824312661dbc4928ae3180e049415d87df0fc21f743bd876300ce10e45ec8037021205840e281a70f09016e00983071212086432b88f50772240c06680530fd20b44156819100f600c647f872b1f450076009801b060e242410c865700220ee406680530fd20b441568613121e00c45cc88ff003a1cac7d188fa80a7246c7ae4031819a05241908deb0fde1fd44038975181e21d40d18bc716fd007606683b90c261a7c1ad838b063e08746c389a1120a1044051401b803603d400d890f1b6a004447a83b91212088c01e8a05003a00c4097832d009702e4482403191de281447a801107720074310831f1212088c24d803d11ce13dc02682cb098a241405780d501ca39d41a589c304b61fbc5818dc512ea076c48a8d3d02aa23fc45f81bb07410076009831f121227145cc88f9124e11ac233830110f6221c4ba8b4f06ba32ba00dca050e0600f4477890f0022004c34f8909120600741a08ea31dae0304018904907820c3c47f8721064e0ecc00d89d50096241424184e1020e014c4208c251372111c28e852707e61d143798e47012a3004732808080a71c0c4998807109a349c57a8f3109960ac4129404f89c2120c4848ab31862017c6bc87fd0aea103c2d48921179e208a025c621002e01743788742803700441d98a05064e1c8406088ef1d4600f448480130cae169c025804f120a120c270801b1166202c1f983ef0649013e48485a7064e0ecc00986570096183426084ef009e21ec69585c9040e08941f78351064a0af4405840b11162aba027c9090b4e1a1419387210e06201c443897501320e645578759090a056c20688270af100c60608a050e0623bc00989090a5e07342728a9d120a00c4385804f11fe1c841e383b307fa26642b680530f5a210443481891d722f5c08f8cc91012235c5fc40538e06073439084e50a5e0f1c4cc856d07fa0ecc4038975023e) (ReplayFast.packedGroup 6 0x24140ab80530136362c32280a9015e26ea05cc0b511de23ec47a838b063e011c481890f0a5a312205ac0471206243c296817104e2188409f81fd00f602e401c80a911fe02d432283ed0e360edc473873d09ca030446588451b5104fe47a813f142e243c0238903077619f40ee8904827f243c38a88f50c42011c481852d11f605c47a983bb0cfa289c596890511ce231438581e313fe3ea447f4113836e06e426940e58cb61262071c33f0385035600b80528187188405dc0bb13823a7419a80e5001102d605a819d04b6074400440b980f605da02dc1dd00a5005e0b8815d002d014e385817102ba104461a8160808f011c02d807509ee05740be8199044e1102023c047121e014c1dd80b8816f01a405b40b9807a001c38a805b0172243455b846500ea13dc0ae80c5086902e630e805b00ea13dc0f083a7091e3be484040b788fa2ad2033c145206a04fa02dc05b1dea02dc02d8053121e019c47340b380b22432033c35b140a08541dd800707221c540a48ef502e207043228a41118a234446689750ff21f6443a8a85068a02cc1a688ff0646030c0338143121a3dec6f88b44816f01d40e0815b018e123c5338175038501b60db81b91c21016e023805b008e01b403a81c102ba08040638e3f14cd01b6023849b11ea28f450b88e711f601d40e0815d02b602e40638207120a299c1b280af0fde0d3202dc1c1036a05f4058844080ab050c0c34047921e011c47d806d00a601544868053063e056c1038140808f01b402988fb00b2011c02acdd500b623ba023c053063e1a7c38a8149008e081c1dd8ac50fe61fbc48d84ed0a6214844ba88cb120a339c2b78e4e808f082446887f9196223bc18a81710c3a02dc0b48055035a02a415182ab0e96123c12d80471c7a002403780d50226038c0a886f3096a2dd47ff406d921e014c50e83bb02b6081c47d8ac51236232c77581c080a7014c03688f4841718fc34c406d80da0574100400b9fba002a0fac213001507760fa800a809f013c0ee420992b2002a00cc019001505a60b4800a840b099400541e183c2002a0f5c1eb0015080e173800a840331fc00541fd9f1e002a0fdcbc3001507e6635800a83ef294400541ef9346002a0f3cb63001507964e4800a83bf2eac00541d98f76002a0e9c6ab00150746141800a839f38c400541c985b2002a0e2c2610015070e214800a8383404400541b99aea002a0dbc8e1001506d632f800a83630afc00541af9676002a0d6ce1b0015069e13e800a834b09e4005419f895e002a0ced01f0015066e498800a8333097400541978466002a0cace790015064e529800a83233c0c00541879f36002a0c1cfe7001506067b1800a82fb4004005417b9e56002a0bbc61b001505c62d9800a82cb27ec005416197de002a0aec6190015056e532800a82af33ac005414f9c16002a0a6ca830015051654f800a828738e4005413f9e12002a09dce87001504d67c2800a82632f940054125916a002a090cf290015047e6c9800a8237381400541159d02002a087ca190015043673b800a821739bc00541099896002a07cce1f001503ce547800a81db013c70640eb9bca002a074cc830015039e6a0800a81cb359400540dd990a002a067c5670015032e0278bf08193013c5e840c79742002a05ec04f0b6102ee550800a816f298c00540b5933e002a058c66b001502a62ed800a814f08ac00540a3846a002a04dc22d00150266311800a812b100c0054093809e0fda045c5d7001502162ee800a810316dc005407f8b6a002a03ec66d001501ee118800a80f30fec005407587fe002a038c627001501b671f8bd280cf123c66240659356002a029c00b11ea014c4d588e680bb002c4d78b5a80b7079c005405380a6243a02ac00b0c2e364a029c05511ea014c02d90130015016e47d812f093612dc27a800b11f612dc635890480a7002c1ce88fb071e014c2a78943097206cc4828159020e146447f833102de3a3a029c8fb00b6014c005869f073a262419883571d0212440b7901103f23c7433c405b873a23ec486805b00a723fc61d80531209016e005861706620d5c740813706bd016609f800a80ab002c47a88ef04622992029c00b04b232fc547404f8b7e002a025c4e30ade3dd4083841880830ed43a4403787a6399a018c2c3131900a6400890c804b14540cc401d9a9613a200dc1ff1ac60f047d540159bd6234c5fc40138dd61802008c4dd025e06744d0400b80222424009865700161c541df87a111a2232c46687ed10fe21d400a849b003608641838613035a083416d8da705a2301c2e882750d12015c40f401b802a126c0058011077e007400d8715002624243d088cb10fe195c34285a70c1a310c69d8c3f0b9208941848fe4803b281400a800b0e2a004c4848011077e1e84032801b81ea002c4778a05007a005424d87150026242400883bf0f4223443fc88f5004a0c7c83184c4802b002c38a8013121200441df87a1119a21d4465887f11a21fb446286571206005410c83070c2606b455b8b6506e2083416d82d104ea0e5c34482bb0fbe1f843b1883d00ce10e40b08bcb08d90056008800b12061c540098909077e1e84462897511de28143818015003623d400e86210052239c14a890509de311438a8af30ea215a433f8b54805318840f684f9009a010410d800917ea)) (q (ReplayFast.packedGroup 6 0x6c03f851d035e081c1104021838a0074070801b80ea067c25e8491039d005e19a80d706a50016002802103f60014010802b0036243c00b81b1120a1c040274017921e1c54010800500560efc0ae801b008e240c47380290d3e196c177890509de005c6178120805300840e88029000a00ac0ae801b007a09c402389031dea05c44868477019e069c1028031088205e40048c110a1a19143e040298042001477a83d3140e00a46eb401b921e0084002802b077e0744023890315ca19f446288cb120a03b44ba884508e6104413388e700122e5436a801a80572e2c5e980d7022900860338005007a00840158c87121a0c1c47a8047120600d447f80510c8a031c27e80fd00c6239a028c005007a09c4010805102ba00ac0db8ef5008e05c40b087410116150404a8f0718aa354c6f94035836e0cdc03c402b91ea001401e82150042011c481802b00ba23fc093832100ce276402f402b800a00f4010802b121a0c1c47a8215008e09c4481835b02e2239c6e68a2b09ca019c1dc81230a5e0734543815d0fee1fd40cd803500662a2c3b8893b0fd6191401d8f39172a2c6416881a10f260abc3ca406782260086010890f00ce018e00280c509f207b40aa8119043606c40ae80690de6315c0358063012a00245fe80b7041501a627c8005018a07b410d888902ba011c0b8806901ee025401380a880d30014062888903da06c427c815d1dea011c20280d118aa42045fe8df31aa601ac05b8c1c80cf011c48188f5077619f402fc005120a017c0d5406389f238a4031806e8043243c47a8005007a09c4023890311ce28ac0108713042a0eec53a87f7123624ec46580691a2226dc48286450cb61044033890c80d323d40238005007a09c451582150de6026a011c3d302d50086487809711ea001401e82711456011c6e6815d120605c410a809d18aa01a404a851d0a7202a44a18023004e063c05280211219027648788f50776239c0238903000a00f41388a2b042a29d43fb893b012e37340ae8ef502e21bec240809d0a723444254890507da28340458203204611c433c409d91ea011c002803d04e228ac10a809b812e3734052815d000a3bd40b8890d08ee033c0d3844107aa1b5c611409791ea239c002803d008e4174481407987a605c477a815d008e3e8c2038b4b0da60532034cc55066e025447f808b0c8a0bc202fc11d149d01760db8ef5008e05c419b8e3b07a6101a028cef5067640d40e18161092e031a027c3bf0e2a0cbc62b81e900d2064477a815d04ee013c29c8739118a25d419c8008809f011c4814029813a2f4a012c46f1ede024a010c47702ba402461184ef0049003619b83d3012d00160068005003306dc65380c70e85004e06f805c800b008400281d1184e0062002c8fb002623fc1e38327005223bc473838f008e240c00280510d3e013c06a89050aea30c2002c15d11f6004c47f83c7064e00a447788e7071e243c0238903001a13f4027890d000a11dc4828c31156615a43fe8c23124234441ea404f91f6004c47f83c7064e00a447788e7071e243c38a8703008e240c34f80d5120a2acc02f87fd0ffe103c49b88d910462fcc14587b08027026c4738029121e1c54023890300a21a7c06a8905014e0574010800d02e2250c009807907b202a402781148027008404d805100521a7c06a833108821cb46cd82a900d204ac0098f1d02de04544d4401388821cb40ae833102e204840b0810f01ae05bc43c8c3d015a29bc009409b804200a4473805b121e1c54023890301361a7c06a8905014f196c6fb409b82ba0084014805b121e011c481800d121a00141df813702721914090405b8e5e10fc198817310ee26a2014c0c30043243c01088f511f623bc1c5831f1a2600a4028c90d001a05c423b81a7019e1102014c8f511f623bc1c5831f0052344c47f83b1001a243430e87e511f60f1c0238903001a239c45d8005120900a647a88fb11de0e2c18f8d13001a00a2010c90f00b61c54487800d013607b40288020813723ec47a80471206239c32d83bb0e6e24f45ae405b91ea243c4868315001a188447d8047120611dc0f281290776007c0a188e7184631ec2b48b9b1209014e1dc8e8880a3011c0b8819709f2013459b821b01ed013e06b816c800b05740ab8005040900864a184f9009a086c2028009014e3f82006c053001a030c47788fb03ce239c1c7802b008e240c0ae80d5120a15bc61d8c65111e23fc1e08ac902e605bc0638120801b23ec47a831f008e014c015890302e2057400688ff024e0f1c3908021120a1c2c208801716be016c50b40218e420f1c38184831a7a237c46b88dd101e20d442a8af51e62394c15b840f105202f2006c8f511f6003450b838b135a23ba006c05302fa057447d88f5063e011c015890d1206013c4778215060e0354482800d0906137c2b78b6911ce078c010851d1c6e18ac058816507da10544eb884108ce11ac4268e930ad500860db87c30e8e110432281730cca06cc0288021015e27f455f83a90fea0ab43f582d2809f014c04d800d135a239a006c9050ade011c48184df0906057447d88f5063e1c0c1b1800d06ca1d5c083852b15321e5c43483cd079e33a45bd804e813705c40cb870b054207d4071800880a702e405a890f03a2309c029801911cd014e0ae871511f6011c48181710266) (ReplayFast.packedGroup 6 0x3c13888f514560ef406c8738801f03cc28e81f911ea0ef40578b2d11a21fe4003c8e7007a034a000c90f000a00042098007000624140078065077e004a007c8f5077a003c009c67d1205003e27b81ef000a23d41de85350e2a2cb42b78f7d118a233c1e0897510de2efc4868187021611943618b250b250006487800703ce00140018007001e240c29a84f111ea0ef4066801311de000447d80491c761c3c08e81e911fe273c37b8c55012a010c0a98027010a02a4322860b01320bc46c8890d04fe3b62000c005077a130409780008027000c003800f120623d406683bd04e201c40b18a05040e0c7c1a5891b119629a2007c00509e204bc0ca8065091a23bc47a8ca5001e0124387811d18aa241a007c005077a130447d8001849600045344007921e001c00189050f12239a003c90f0006001c007801311ce0d6c5028903000a030427283bf0a6a0d3c572908311a2232c43587b3108a1f140c484ab088a015c03b8024802701d424680f303f213ac07780db0016072c28683e11c7e11740bd8130801f003c00988e711f623bc481800500060304272838f039a14d438a83bf21061ce469b8f15130e1ff43cc88d10dc6121c2b98e9516de1ecc540801781563ce2009c00f000e000c0fe88e711f6240c47f83b7018213944a78c0d21062314468886b11ae201c3d982b90312110c02b8086801f001c0018075091a03cc0fc84eb01de036c0058e3f022a060c098845d07c210fc2e6400980f606ba003c0030012001c47a83bd1456239c5138902800f0d540034009800e0d6c001800911ea28ac4738a05042a34a2004c00509d607e4079807500e2002407880dd008a039c09a845d01060c5423f400983fe38ac1ed90170b05001e00280030a6a285c00388f5077a239447388fb1206073463980d3063e139442e89cb15c21b6c24384850fee246c6c687fd001e1dc44658103031207540c2809300e6206440e87a3049e059a003c00303f202bc50b88f514d223443fc8c0b11f5000e0018013000e000c48788f5000a13e41dd8009069e2434398817f08ee026458882fd149615fc2098433005e0244002821511f6375412582891961002600284f9128623bc502803d005a01c402681291ee6130410d890d117e10ac0e781f103760a9c47f89450741000e004802b121e239c01c88fb0006243414880048007001c004890f11ce20040968005005623ec40088ff064e026401c80171206250c38a814b1fae0f1c3fe8803101221541cc815900360f6400f81210006035c023401b88ee168c2cf84ef08f1005e279854f073a053a004c005000e243c47388f50776002402888f511ce002410a8391077605244a1805908ee240c6e68a750fde1fdc3fa893312761dbc00d801d11fe0c8438d80230a3a007c612801703c9008e002884d0b46167c26e84ef0ad23cf44828cb3146a120c0808777088e2b2c2f185e916cd007604c800d066e00a401180330881006e002847711ea239c47d8b29047a0f0408383e9002f24145c18a4a801323d41dd88ef140a0024486865b002e240c52c8b5c802f153c00d81c50039002601e88ef1286016423b8c95003e050c2cf857b00120f0a008c005072224e448d88cb0fee24ec1d883210c22052438a8c170cb2075c2928537100e25d43e881a3177e192418188310f62207443180c9082d001e0038013000e078c48788f50776005c00880491cd9004600b88fb009e0042016c8ef009a01c448289a100a900460f1801711de0eec016890d01ca23144ba88cf10de0134038867d0022241402ac21b039e058a016c00511de013424a4017800a0eec0978903002e0144016404f800a14b4125812f0e2a0eec33e80010e710126387811d13a613c40248d152065011e030818c802f026400b403580e225ca00bc07509ee3894084819303bd001e0038035121e239c00b88ff18e223144998005005623ec7eb8038802f26a400b8114806b001c48788e711ea00d482e803c806b23d41dd88e7142e289a019c6ef019d00a61e9833713ca1cb46cd8b3d1f460aa45378e26801304dc0e7800502e604dc21f8071005202240048b03008a0a941378c6d1b6500a60b9872f087e01c40408257067a0aa4189903b18da0ea2003c903000a01d40038459073a07e447b8029097a14741d78cbf1c121104473803911f624141c7824b020e00cc47f812d0e360c9c1b787fd126e1ce2019c005073a00a422c83310e220492014c4910391001e0148033121e239c47a803d1aee011c0408215006a23fc1e9800d000e279426740359f3e246c465871b07762fdc39b890d0c8a061a003c0f3007a011c10a83bb0102001c4738075001a00d402a80af08820d3406787f5123624343b787eb10ea232c32d83071f2e085c3248cd1105a0b5a023c03d07760854027851d075e32fc220804700ab001403f803d066e0f4c59e818700a30d3c486404f807a085400e81f900ea00d425e88ff0dea123c7cf8055123624344658dfe808f2d5c47f403587a612f409d86eb000a08fc68e8e548067243c0028029142e239c47a88fb11de001c125803503e632c410a8b210fde1fd417f830512661dbc11e828f00662b0a01ac005003a07e44828107047a1ff448b8cb0806301fc220402984e200f44878a1700e201d447a80210052064c4864029838a09c4502801d0042))) (q (q (ReplayFast.packedGroup 5 0x1c3c47388f5007a240c6e682710722004c006890d003a001429781cd09ca0e44138838308ce1e5c4208869019600ec5b0881918061e44088401d800a14bc27282b9065221ac07d89cb006e2dda00bc383060e1ad2007c007142e003c47388f511f6240c6e680170025006e0028611039a221c1c18e93048a165c3cd879e802f001429781cd09ca0c7c34283b900a6272c74b8aeb1b1a1fdc43588d70db61214081877117ae2fe400b8b7c8027044c000400f921a00360c08000800f001400080070006003c1ad8011121a241447388f5007a15bc2718d77001a073405f80130b2a0e0c3f781228027001430884e30ade1a14434887312ea42245678775148e3104124810517be1c843c3400d800a00f402083070c8a031c4bf800d1d09004603a81b7091a03cc0fc870f0a8a155c01884410df6338407c400f800a000c003849b0002243447a88fb11de00263088316800701d400080990005001e03a800100e207dc001890d000e0014138890511ce23d4502804b0041001e0fb8d7d01e5000e0db807d011e022c18c80308003243c003800100ca000c008800880030014000800709f2000c37f871511ea0ef400989030a7203340048685165a231446888cb110e25d43fc8845177e003c00d8413120a120c2548b3907da130c00e88ef0c2217ac2f886e104e60d2a00ec0711599006e0f684c105023754016400f819a0ef40464009800a00044868009001e104a009c005032a016402888ee8013000427c80030e6211dc04c845304da14242b24007800e000c0048011800a0efc1a788ef140a07f40f888fe801701c405d4009800a0024003890311ce0004001890d08ee026400583bf001e241409c8d110c8a21040f281210d8a21341888a4b066a411434e843d087e047c2b29079003606f40df883311f5003e04c847709de15fc52586cf003e31ec0a1400b800a069407583ad05ee1a72003c0050012000400186ff0e2a003c00588e711ea240c47883bd165a2314468888712ea1fe45be8bbf000e0bb40d486110722004426c87cb0dc220441ba83d080171c5400480010006239c48688f5120623c423b83bd046e02343fb891b1276232c68889b7120a1914277857f0015003e00480030a72240a005ca4b03c9002600280010012002c001400981ea00040048003000a002e02c83bf00a1002600280010012104c00187150016147447a83bd0e7223bc46887f909e6071408680451bf2074c0578006801713cc0ec814f0dea1244078819711dd0026002800109e6000c24680f303f2147400780ef01b6002c00488ef01661a14308865b1ee20c1c623400f8e2a07e405780f30a3a) (ReplayFast.packedGroup 4 0x192c235838707960f244c7852302be12243da400980063f0c0034003800a23ec47a80090d0a000c4778611049637541838f7b0f9e1f4c4438e7b11520df435a4003800a23d400488fb0006240c000800f120a071c089400f800a001c026807104e2002434288fb0006240c00081b7098213c40b1802d040e073c0f18e3d03b6045c066830d006a054c00a848b128a027c050851a8013001447d80031206001c000890d001e01f447781131ba2092c6ea803e8007001400380010936065400188ef0012243200cc005028e06dc11f8a431f462b746698d7f06f6062a009c8750025005e2788b1a801f003c4864013800a1a1400b400f800a0264000807d009a0c541958f80801b38941da84be800f001c005c0190001001e00388e7000a00344818001030224340db86850016046c5e98b8b005603a40518115039a14bc04f823f11fe1c840078905193e25aa007c0051fd23512005c005000206044868685001a240c27288fb001e073429780c1001623bc308838f00360c1c3cb87cf10d2229462d813d17d2340c29986b101fe192c48f400f800a0604486803911d223fc198805b018e383c71b8d9b0d3607ac1608ed104f500360368000800f001c0068013120a239c47a89030a5e2c641b1884b007a1fe4091400d800e0004260800f06b6)) (q (ReplayFast.packedGroup 2 0x1c000800d1206085400789051cfa044c58c88410026211a007c005009238ec08e870f03c638f40f488ff139e03344e686f91bd6090400b89790fdd00360028009121a1a14001803d0c2223d4003800100ea13dc008800d0032241447f856f06421c8462088df11ba236c40787ed10ea0c1c17286b10d6a) (ReplayFast.packedGroup 0 0xb000e079c0028003007a0024486861111ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401355 : (runProg 6 (evenMask 217) (s2401355,get4 s2401355 0) p2401355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h32 h58 h60 h63 h64 h92 h94 h100 h122 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2401355 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3577,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z849 65),(R u100 Z1753 100),Z2642⟩,⟨⟨(R u7 Z344 7),Z3780,(R u7 Z344 7),(R u7 Z344 7)⟩,Z985,Z2064,Z2807⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,(R u22 Z1186 22),(R u37 Z2281 37),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z652,(R Z1389 u92 92),Z2421,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u22 Z881 22),(R u100 Z1853 100),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1017 u92 92),Z2135,Z2862⟩,⟨Z532,(R u57 Z1242 57),Z2332,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u7 Z716 7),(R Z1494 u94 94),(R Z2486 u128 128),Z3439⟩⟩,⟨⟨⟨Z181,Z3707,Z181,Z181⟩,Z917,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z453,Z3866,Z453,Z453⟩,Z1067,Z2170,Z2898⟩,⟨Z571,Z1288,Z2358,(R (R Z3205 u122 122) u128 128)⟩,⟨Z754,Z1553,Z2544,Z3479⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3746,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z952,(R u101 Z1941 101),(R u22 Z2771 22)⟩,⟨⟨Z479,Z3939,Z479,Z479⟩,(R u7 Z1146 7),Z2227,(R u57 Z2927 57)⟩,⟨Z612,Z1353,Z2378,Z3321⟩,⟨Z795,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2594,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3591,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u22 Z865 22),(R Z1763 u97 97),Z2646⟩,⟨⟨(R u71 Z366 71),Z3786,(R u71 Z366 71),(R u71 Z366 71)⟩,Z991,(R u57 Z2076 57),(R u63 Z2815 63)⟩,⟨⟨Z505,(R (R Z4155 u60 60) u124 124),Z505,Z505⟩,(R u22 Z1198 22),(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨Z683,Z1393,Z2439,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,(R u100 Z1864 100),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z428 65),Z3828,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1021 u92 92),(R Z2142 u58 58),Z2871⟩,⟨(R Z541 u67 67),(R u57 Z1250 57),Z2339,(R u121 Z3137 121)⟩,⟨(R u7 Z725 7),(R Z1498 u94 94),(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3713,(R u100 Z185 100),(R u100 Z185 100)⟩,Z924,(R u37 Z1912 37),Z2755⟩,⟨⟨Z457,Z3875,Z457,Z457⟩,(R u22 Z1077 22),Z2193,Z2908⟩,⟨Z579,(R Z1312 u58 58),Z2365,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z765,(R u63 Z1568 63),(R Z2562 u58 58),Z3500⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3758,(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,Z2026,Z2781⟩,⟨⟨Z483,Z3971,Z483,Z483⟩,(R u71 Z1161 71),Z2250,(R u121 Z2936 121)⟩,⟨Z626,Z1362,Z2382,Z3327⟩,⟨(R u96 Z801 96),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2610,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3609,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z871 22),(R u100 Z1799 100),Z2654⟩,⟨⟨(R u71 Z370 71),Z3793,(R u71 Z370 71),(R u71 Z370 71)⟩,Z995,(R u121 Z2100 121),Z2833⟩,⟨(R Z519 u3 3),(R u96 Z1217 96),(R u101 Z2313 101),(R (R Z3050 u124 124) u127 127)⟩,⟨(R Z701 u94 94),Z1408,(R Z2458 u64 64),Z3422⟩⟩,⟨⟨⟨Z152,Z3665,Z152,Z152⟩,Z905,(R u100 Z1868 100),(R u37 Z2712 37)⟩,⟨⟨Z441,Z3832,Z441,Z441⟩,(R u22 Z1025 22),Z2148,(R Z2881 u64 64)⟩,⟨Z547,(R u121 Z1268 121),Z2343,(R Z3155 u127 127)⟩,⟨(R u71 Z739 71),Z1507,(R Z2511 u33 33),Z3456⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,Z935,(R u101 Z1932 101),(R u22 Z2762 22)⟩,⟨⟨Z467,Z3879,Z467,Z467⟩,(R u22 Z1098 22),Z2217,(R u57 Z2919 57)⟩,⟨(R Z595 u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2369,(R (R u63 Z3233 63) u64 64)⟩,⟨Z776,(R Z1574 u32 32),(R Z2567 u58 58),Z3509⟩⟩,⟨⟨⟨Z334,Z3763,Z334,Z334⟩,Z970,(R u100 Z2048 100),Z2793⟩,⟨⟨Z487,Z4025,Z487,Z487⟩,(R u71 Z1169 71),(R u100 Z2258 100),(R u121 Z2940 121)⟩,⟨Z632,Z1366,Z2389,Z3337⟩,⟨Z806,Z1731,Z2619,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u22 Z877 22),(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z398 1),Z3805,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1000,(R Z2112 u97 97),(R (R Z2856 u103 103) u127 127)⟩,⟨Z525,(R u96 Z1228 96),(R u101 Z2322 101),(R u57 Z3111 57)⟩,⟨Z705,Z1470,Z2465,Z3433⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3689,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z912 u86 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z447,Z3840,Z447,Z447⟩,Z1034,(R Z2166 u122 122),Z2886⟩,⟨Z567,(R u121 Z1276 121),Z2348,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z746 71),(R u22 Z1517 22),(R u121 Z2525 121),Z3469⟩⟩,⟨⟨⟨(R u22 Z267 22),Z3732,(R u22 Z267 22),(R u22 Z267 22)⟩,Z945,(R u101 Z1937 101),Z2767⟩,⟨⟨Z473,Z3883,Z473,Z473⟩,Z1129,Z2221,(R u57 Z2923 57)⟩,⟨Z599,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2373,(R u63 Z3237 63)⟩,⟨(R u96 Z787 96),(R u96 Z1584 96),(R Z2589 u122 122),Z3515⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3774,(R u7 Z339 7),(R u7 Z339 7)⟩,Z977,(R u100 Z2055 100),(R Z2803 u86 86)⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,(R u71 Z1175 71),(R u100 Z2267 100),(R u121 Z2944 121)⟩,⟨Z641,Z1384,(R Z2404 u39 39),Z3352⟩,⟨Z833,(R u100 Z1749 100),Z2637,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z851 65),(R u100 Z1754 100),Z2643⟩,⟨⟨(R u71 Z361 71),Z3782,(R u71 Z361 71),(R u71 Z361 71)⟩,Z986,(R u57 Z2067 57),(R u63 Z2808 63)⟩,⟨⟨Z499,(R (R Z4137 u60 60) u124 124),Z499,Z499⟩,Z1189,(R u37 Z2285 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z657,(R Z1390 u92 92),(R (R Z2432 u103 103) u127 127),Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u22 Z882 22),(R u100 Z1857 100),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z422 65),Z3825,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1018 u92 92),(R Z2138 u58 58),Z2865⟩,⟨Z535,(R u57 Z1244 57),Z2333,(R u57 Z3123 57)⟩,⟨(R u7 Z720 7),(R Z1495 u94 94),(R Z2487 u128 128),Z3441⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3708,(R u100 Z182 100),(R u100 Z182 100)⟩,Z919,(R u37 Z1906 37),Z2748⟩,⟨⟨Z454,Z3868,Z454,Z454⟩,(R (R Z1070 u69 69) u86 86),Z2175,Z2901⟩,⟨Z572,Z1300,Z2359,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z758,Z1564,Z2553,Z3481⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3752,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,Z954,Z1957,(R u22 Z2772 22)⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,(R u7 Z1148 7),Z2230,(R u57 Z2928 57)⟩,⟨(R Z621 u5 5),Z1358,Z2379,Z3322⟩,⟨(R u96 Z796 96),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z2597,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3593,Z35,Z35⟩,Z866,Z1765,Z2647⟩,⟨⟨(R u71 Z367 71),Z3787,(R u71 Z367 71),(R u71 Z367 71)⟩,Z992,(R u57 Z2080 57),(R u63 Z2817 63)⟩,⟨⟨Z509,(R (R Z4159 u60 60) u124 124),Z509,Z509⟩,Z1201,(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨Z685,Z1396,Z2444,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R u100 Z1865 100),Z2700⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1022 u92 92),(R Z2143 u58 58),Z2875⟩,⟨(R Z544 u67 67),(R u57 Z1251 57),Z2340,(R u121 Z3138 121)⟩,⟨Z728,Z1499,(R u57 Z2497 57),Z3449⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3715,(R u100 Z186 100),(R u100 Z186 100)⟩,Z926,(R u37 Z1913 37),(R u22 Z2757 22)⟩,⟨⟨Z458,Z3876,Z458,Z458⟩,(R u22 Z1080 22),Z2194,(R Z2909 u128 128)⟩,⟨Z587,(R Z1313 u58 58),Z2366,(R u63 Z3226 63)⟩,⟨Z769,(R u63 Z1569 63),(R Z2563 u58 58),Z3501⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3759,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z964 u67 67),Z2031,Z2784⟩,⟨⟨Z484,(R (R Z3977 u60 60) u124 124),Z484,Z484⟩,(R u71 Z1163 71),(R u100 Z2251 100),(R u121 Z2937 121)⟩,⟨Z628,Z1363,Z2383,Z3328⟩,⟨Z802,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z2615,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2660⟩,⟨⟨Z386,Z3794,Z386,Z386⟩,Z996,(R u121 Z2102 121),Z2836⟩,⟨Z520,(R u96 Z1225 96),(R u101 Z2316 101),Z3105⟩,⟨(R Z702 u94 94),Z1447,(R Z2459 u64 64),Z3424⟩⟩,⟨⟨⟨Z155,Z3666,Z155,Z155⟩,Z906,(R u100 Z1869 100),(R u37 Z2716 37)⟩,⟨⟨Z443,Z3833,Z443,Z443⟩,(R u22 Z1028 22),Z2150,(R Z2883 u64 64)⟩,⟨Z549,(R u121 Z1270 121),Z2344,Z3158⟩,⟨(R u71 Z740 71),(R u22 Z1508 22),(R u121 Z2516 121),Z3458⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3721,(R u22 Z259 22),(R u22 Z259 22)⟩,(R Z940 u3 3),(R u101 Z1933 101),Z2764⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,(R u22 Z1099 22),Z2218,(R u57 Z2920 57)⟩,⟨(R Z596 u92 92),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,(R (R u63 Z3234 63) u64 64)⟩,⟨(R Z779 u32 32),(R u96 Z1580 96),Z2574,Z3510⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3764,(R u7 Z335 7),(R u7 Z335 7)⟩,Z972,(R u100 Z2049 100),Z2796⟩,⟨⟨Z488,Z4028,Z488,Z488⟩,(R u71 Z1171 71),(R u100 Z2260 100),(R u121 Z2941 121)⟩,⟨Z635,Z1367,(R u63 Z2392 63),Z3338⟩,⟨Z811,Z1732,Z2620,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,Z878,(R u100 Z1849 100),Z2677⟩,⟨⟨Z410,Z3809,Z410,Z410⟩,Z1002,Z2117,(R (R Z2857 u103 103) u127 127)⟩,⟨Z526,(R Z1231 u86 86),Z2325,(R u57 Z3112 57)⟩,⟨(R u7 Z710 7),Z1472,(R Z2482 u128 128),Z3434⟩⟩,⟨⟨⟨Z178,Z3691,Z178,Z178⟩,(R Z913 u86 86),(R u101 Z1891 101),(R u101 Z2734 101)⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,(R Z1049 u5 5),(R Z2167 u122 122),Z2888⟩,⟨Z568,(R u121 Z1277 121),Z2349,(R Z3182 u64 64)⟩,⟨(R u71 Z748 71),(R u22 Z1518 22),(R u121 Z2529 121),Z3472⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3733,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,(R u101 Z1938 101),(R u22 Z2768 22)⟩,⟨⟨Z476,Z3884,Z476,Z476⟩,(R u7 Z1135 7),Z2222,(R u57 Z2924 57)⟩,⟨Z602,Z1341,Z2374,Z3317⟩,⟨(R u96 Z790 96),(R u96 Z1585 96),(R Z2591 u122 122),Z3517⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3775,(R u7 Z340 7),(R u7 Z340 7)⟩,Z979,(R u100 Z2056 100),(R Z2804 u86 86)⟩,⟨⟨Z493,(R (R Z4047 u60 60) u124 124),Z493,Z493⟩,Z1177,(R Z2272 u124 124),(R (R u121 Z2945 121) u122 122)⟩,⟨Z644,Z1386,Z2409,Z3353⟩,⟨(R u65 Z840 65),(R u100 Z1750 100),Z2638,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1755,Z2644⟩,⟨⟨(R u71 Z362 71),Z3783,(R u71 Z362 71),(R u71 Z362 71)⟩,Z988,(R u57 Z2070 57),(R u63 Z2811 63)⟩,⟨⟨Z500,(R (R Z4144 u60 60) u124 124),Z500,Z500⟩,(R u22 Z1194 22),(R u37 Z2294 37),(R u57 Z3013 57)⟩,⟨Z675,(R Z1391 u92 92),(R (R Z2434 u103 103) u127 127),Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z883 22),(R u100 Z1858 100),Z2686⟩,⟨⟨(R u65 Z424 65),Z3826,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1019,(R Z2140 u58 58),Z2866⟩,⟨Z538,(R u57 Z1245 57),Z2335,(R u57 Z3124 57)⟩,⟨(R u7 Z722 7),(R Z1496 u94 94),Z2488,Z3443⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3710,(R u100 Z183 100),(R u100 Z183 100)⟩,Z921,(R u37 Z1907 37),Z2753⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,(R (R Z1072 u69 69) u86 86),Z2183,(R Z2906 u128 128)⟩,⟨Z573,(R Z1310 u58 58),Z2361,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z759,Z1565,Z2557,Z3483⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,Z956,Z2011,(R u22 Z2773 22)⟩,⟨⟨Z481,Z3951,Z481,Z481⟩,(R u7 Z1149 7),Z2236,(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z623 u5 5),Z1359,Z2380,Z3323⟩,⟨(R u96 Z798 96),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z2600,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2648⟩,⟨⟨(R u71 Z368 71),Z3789,(R u71 Z368 71),(R u71 Z368 71)⟩,Z993,(R u121 Z2093 121),(R u63 Z2824 63)⟩,⟨⟨Z512,(R (R Z4162 u60 60) u124 124),Z512,Z512⟩,(R u96 Z1213 96),(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨(R Z699 u94 94),Z1397,Z2450,Z3401⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,Z899,(R u100 Z1866 100),(R u37 Z2703 37)⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,Z1023,Z2144,Z2878⟩,⟨(R Z545 u67 67),(R u57 Z1253 57),Z2341,(R u121 Z3149 121)⟩,⟨(R u71 Z733 71),(R u22 Z1505 22),(R u57 Z2499 57),Z3451⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3716,(R u100 Z187 100),(R u100 Z187 100)⟩,Z928,(R u37 Z1914 37),Z2758⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,(R u22 Z1083 22),Z2195,(R Z2910 u128 128)⟩,⟨(R Z593 u92 92),(R Z1314 u58 58),Z2367,(R u63 Z3231 63)⟩,⟨Z771,(R u63 Z1571 63),(R Z2565 u58 58),Z3505⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3760,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z966 u67 67),(R (R Z2033 u36 36) u39 39),Z2790⟩,⟨⟨Z485,Z3993,Z485,Z485⟩,(R u71 Z1165 71),Z2253,(R u121 Z2938 121)⟩,⟨Z629,Z1364,(R u63 Z2385 63),Z3333⟩,⟨(R u96 Z803 96),Z1712,Z2616,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z875 22),(R u100 Z1845 100),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨Z387,Z3795,Z387,Z387⟩,Z997,(R u121 Z2106 121),Z2839⟩,⟨Z522,(R u96 Z1226 96),(R u101 Z2317 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z703 u94 94),Z1461,(R Z2460 u64 64),Z3427⟩⟩,⟨⟨⟨Z158,Z3668,Z158,Z158⟩,Z910,(R u100 Z1870 100),Z2722⟩,⟨⟨Z444,Z3835,Z444,Z444⟩,(R u22 Z1030 22),Z2154,(R Z2884 u64 64)⟩,⟨Z552,(R u121 Z1271 121),Z2345,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z742 71),(R u22 Z1509 22),(R u121 Z2519 121),Z3463⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3722,(R u22 Z261 22),(R u22 Z261 22)⟩,(R Z943 u3 3),(R u101 Z1934 101),Z2765⟩,⟨⟨Z470,Z3881,Z470,Z470⟩,(R u22 Z1101 22),Z2219,(R u57 Z2921 57)⟩,⟨(R Z597 u92 92),(R (R Z1338 u92 92) u122 122),Z2371,(R (R u63 Z3235 63) u64 64)⟩,⟨(R Z782 u32 32),(R u96 Z1581 96),Z2586,Z3512⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3769,(R u7 Z336 7),(R u7 Z336 7)⟩,Z973,Z2051,(R Z2801 u86 86)⟩,⟨⟨Z489,(R (R Z4031 u60 60) u124 124),Z489,Z489⟩,(R u71 Z1172 71),Z2262,(R u121 Z2942 121)⟩,⟨Z637,Z1379,(R u63 Z2394 63),Z3339⟩,⟨(R u1 Z814 1),(R (R Z1734 u33 33) u36 36),Z2632,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,Z879,(R u100 Z1851 100),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z415 65),Z3818,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1003,Z2124,(R (R Z2858 u103 103) u127 127)⟩,⟨Z529,Z1235,Z2329,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u7 Z713 7),Z1473,Z2483,Z3436⟩⟩,⟨⟨⟨Z179,Z3694,Z179,Z179⟩,(R Z915 u86 86),(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1060,(R Z2168 u122 122),Z2889⟩,⟨Z569,(R u121 Z1279 121),Z2353,(R Z3183 u58 58)⟩,⟨(R u71 Z749 71),Z1519,(R u121 Z2532 121),Z3475⟩⟩,⟨⟨⟨Z284,Z3739,Z284,Z284⟩,Z948,(R u101 Z1939 101),(R u22 Z2769 22)⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,(R u7 Z1137 7),Z2223,(R u57 Z2925 57)⟩,⟨Z605,Z1346,Z2375,Z3318⟩,⟨Z791,Z1590,(R Z2592 u122 122),Z3519⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3776,(R u7 Z341 7),(R u7 Z341 7)⟩,Z980,Z2057,(R Z2805 u86 86)⟩,⟨⟨Z494,Z4057,Z494,Z494⟩,Z1182,Z2276,Z2999⟩,⟨(R Z647 u69 69),Z1387,Z2412,Z3372⟩,⟨(R u65 Z843 65),(R u100 Z1751 100),Z2639,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1758,Z2645⟩,⟨⟨(R u71 Z365 71),Z3784,(R u71 Z365 71),(R u71 Z365 71)⟩,Z990,(R u57 Z2074 57),Z2813⟩,⟨⟨Z503,(R (R Z4150 u60 60) u124 124),Z503,Z503⟩,(R u22 Z1195 22),Z2299,(R u57 Z3014 57)⟩,⟨Z678,(R Z1392 u92 92),Z2435,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R u65 Z69 65),(R u65 Z69 65)⟩,Z884,(R u100 Z1860 100),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z427 65),Z3827,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1020 u92 92),(R Z2141 u58 58),Z2869⟩,⟨(R Z540 u67 67),(R u57 Z1248 57),Z2336,(R u121 Z3136 121)⟩,⟨(R u7 Z723 7),(R Z1497 u94 94),(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨Z184,Z3712,Z184,Z184⟩,Z922,(R u37 Z1910 37),Z2754⟩,⟨⟨Z456,Z3874,Z456,Z456⟩,(R (R Z1073 u69 69) u86 86),Z2191,(R Z2907 u128 128)⟩,⟨Z577,(R Z1311 u58 58),Z2362,(R (R Z3209 u94 94) u122 122)⟩,⟨Z762,(R u63 Z1566 63),Z2560,Z3498⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3756,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z958,Z2025,Z2780⟩,⟨⟨Z482,(R (R Z3957 u60 60) u124 124),Z482,Z482⟩,(R u71 Z1158 71),(R (R Z2248 u36 36) u60 60),(R u121 Z2935 121)⟩,⟨(R Z625 u5 5),Z1361,Z2381,Z3324⟩,⟨(R u96 Z800 96),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2606,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z869 22),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2651⟩,⟨⟨(R u71 Z369 71),Z3791,(R u71 Z369 71),(R u71 Z369 71)⟩,Z994,(R u121 Z2096 121),(R Z2829 u39 39)⟩,⟨⟨(R Z515 u3 3),(R (R Z4165 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1215,(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨Z700,Z1402,(R Z2456 u64 64),Z3408⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z904,(R u100 Z1867 100),(R u37 Z2710 37)⟩,⟨⟨Z440,Z3831,Z440,Z440⟩,(R u22 Z1024 22),Z2145,(R Z2880 u64 64)⟩,⟨Z546,(R u121 Z1265 121),Z2342,(R u121 Z3150 121)⟩,⟨(R u71 Z736 71),Z1506,(R u57 Z2503 57),Z3452⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3718,(R Z188 u67 67),(R Z188 u67 67)⟩,Z932,(R u37 Z1915 37),(R u22 Z2760 22)⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,(R u22 Z1086 22),Z2196,(R Z2911 u128 128)⟩,⟨Z594,Z1322,Z2368,(R (R u63 Z3232 63) u64 64)⟩,⟨Z773,(R u63 Z1572 63),(R Z2566 u58 58),Z3508⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3762,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z969 u67 67),(R (R Z2034 u36 36) u39 39),Z2791⟩,⟨⟨Z486,(R (R Z3996 u60 60) u124 124),Z486,Z486⟩,(R u71 Z1167 71),(R u100 Z2254 100),(R u121 Z2939 121)⟩,⟨Z631,Z1365,(R u63 Z2388 63),Z3335⟩,⟨(R u96 Z804 96),Z1729,Z2618,Z3563⟩⟩⟩,⟨⟨⟨⟨Z61,Z3620,Z61,Z61⟩,(R u22 Z876 22),(R u100 Z1846 100),Z2674⟩,⟨⟨(R u1 Z389 1),Z3801,(R u1 Z389 1),(R u1 Z389 1)⟩,Z999,(R u121 Z2109 121),Z2845⟩,⟨Z523,Z1227,(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨(R Z704 u94 94),Z1469,(R Z2461 u64 64),Z3432⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3670,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z911 u86 86),(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z446,Z3837,Z446,Z446⟩,(R u22 Z1032 22),(R Z2164 u122 122),(R Z2885 u64 64)⟩,⟨Z558,(R u121 Z1274 121),Z2346,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z745 71),Z1510,(R u121 Z2523 121),Z3467⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3724,(R u22 Z264 22),(R u22 Z264 22)⟩,Z944,(R u101 Z1936 101),(R u22 Z2766 22)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u22 Z1102 22),Z2220,(R u57 Z2922 57)⟩,⟨(R Z598 u92 92),(R (R Z1339 u94 94) u122 122),Z2372,(R (R u63 Z3236 63) u64 64)⟩,⟨(R Z783 u32 32),(R u96 Z1582 96),(R Z2588 u122 122),Z3514⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3773,(R u7 Z338 7),(R u7 Z338 7)⟩,Z974,(R u100 Z2054 100),(R Z2802 u86 86)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R u71 Z1174 71),(R u100 Z2264 100),(R u121 Z2943 121)⟩,⟨Z638,Z1381,(R u63 Z2401 63),Z3351⟩,⟨(R u1 Z827 1),(R (R Z1735 u33 33) u36 36),Z2633,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,(R u100 Z1852 100),Z2680⟩,⟨⟨(R u65 Z418 65),Z3820,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1008,Z2126,Z2859⟩,⟨Z531,(R u57 Z1239 57),Z2330,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z714 7),Z1485,(R Z2485 u128 128),Z3437⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3696,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z916 u86 86),(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨Z452,Z3861,Z452,Z452⟩,Z1064,(R Z2169 u122 122),Z2895⟩,⟨Z570,(R u121 Z1280 121),Z2356,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z751 71),(R u22 Z1520 22),Z2541,Z3477⟩⟩,⟨⟨⟨Z288,Z3741,Z288,Z288⟩,Z950,(R u101 Z1940 101),Z2770⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,(R u7 Z1145 7),Z2224,(R u57 Z2926 57)⟩,⟨Z609,Z1352,Z2377,Z3319⟩,⟨(R u96 Z794 96),(R Z1605 u127 127),(R Z2593 u122 122),Z3521⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3778,(R u7 Z343 7),(R u7 Z343 7)⟩,Z981,(R Z2061 u103 103),Z2806⟩,⟨⟨Z496,(R (R Z4062 u60 60) u124 124),Z496,Z496⟩,(R u22 Z1183 22),(R u37 Z2278 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R Z651 u69 69),(R Z1388 u92 92),Z2415,Z3380⟩,⟨(R u65 Z845 65),(R u100 Z1752 100),Z2641,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401355 ok2401355)
