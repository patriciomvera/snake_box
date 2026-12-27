import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 35738289143856) (lf 15906726117)) (node (node (lf 14026940557) (lf 138553766936676) (lf 14026940557) (lf 14026940557)) (lf 129204361715875) (lf 1062963875027648652) (lf 8523800679)) (node (lf 17593863946248) (lf 106114751766673) (lf 1008925627905638600) (lf 17249050849)) (node (lf 12819112095) (lf 105015911211163) (lf 1876069) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 109963645616186) (lf 22541666230281) (lf 22541666230281)) (lf 1324114369164197927) (lf 117111747322053) (lf 1957999)) (node (lf 46731190542357) (lf 95119232770189) (lf 14430150867) (lf 17114833147)) (node (lf 7969714099905612644488) (lf 32988906012692) (lf 1826911) (lf 3211535)) (node (lf 35736342732817) (lf 35738221977645) (lf 61029942616103) (lf 100066027552796))) (node (node (node (lf 756688309946753156) (lf 139650862661696) (lf 756688309946753156) (lf 756688309946753156)) (lf 22542605918217) (lf 15436677319) (lf 16040927441)) (node (lf 99516339626117) (lf 4228243499) (lf 119311307415701) (lf 68727664771132)) (node (lf 981886983952629915) (lf 531458844581478422) (lf 1144037465621479638) (lf 3326247)) (node (lf 123705863938201) (lf 35738356211759) (lf 57731273498697) (lf 105564391079976))) (node (node (node (lf 148437157003280) (lf 117661971955796) (lf 148437157003280) (lf 148437157003280)) (lf 6789194545579406164104) (lf 114912455598217) (lf 1007735)) (node (lf 100615582834835) (lf 35737416622125) (lf 9076798002144061571270) (lf 141304358756543)) (node (lf 87971467575436) (lf 101717107875993) (lf 141302345441489) (lf 3195229)) (node (lf 15235113123) (lf 106115691372703) (lf 15638241449) (lf 116559775957036)))) (node (node (node (node (lf 9463472261) (lf 105565330604086) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 35738154827808) (lf 130307900350637)) (node (node (lf 11879587985) (lf 139654889193596) (lf 11879587985) (lf 11879587985)) (lf 1053944579064430763) (lf 184724396580880) (lf 7986798647)) (node (lf 101715094462613) (lf 12953460905) (lf 14967070931) (lf 1157564759124213952)) (node (lf 14966579355) (lf 137451705688218) (lf 6980149284) (lf 1245208))) (node (node (node (lf 1188972293469110281) (lf 125356808634426) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 100617059377319) (lf 117111478853765) (lf 16040943847)) (node (lf 86321931657363) (lf 130303739076749) (lf 14430134419) (lf 17114816747)) (node (lf 7969822190145161560200) (lf 101716973625493) (lf 69825364418591) (lf 3326223)) (node (lf 53330676293657) (lf 68723839311917) (lf 64878568857638) (lf 109961632350236))) (node (node (node (lf 147336437301261) (lf 1835104) (lf 147336437301261) (lf 147336437301261)) (lf 216195324652584968) (lf 5369307144) (lf 17248919761)) (node (lf 6641530511650192507012) (lf 7449600047) (lf 117112082825364) (lf 140754468946156)) (node (lf 33537319477269) (lf 135802505322663) (lf 1843297) (lf 3178801)) (node (lf 106113677861009) (lf 69823350956063) (lf 57731273269289) (lf 117659019165736))) (node (node (node (lf 11678236816) (lf 138552693194836) (lf 11678236816) (lf 11678236816)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 2056439)) (node (lf 100615985488019) (lf 35737416572945) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 2214846491) (lf 106115288604825) (lf 1013431976446263456) (lf 3178861)) (node (lf 55528357437477) (lf 105015911309487) (lf 16040960235) (lf 126455380754476)))) (node (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 141300197695665) (lf 15906676909)) (node (lf 10134659219) (lf 33538393350181) (lf 15101206733) (lf 17114783927)) (node (lf 119307280507017) (lf 3691421747) (lf 16846119067) (lf 3211529)) (node (lf 8191210140627843104918) (lf 35738222026797) (lf 130307766132901) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 1572928) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 125907840311429) (lf 16040911023)) (node (lf 117108525670547) (lf 1062946280693907596) (lf 753749) (lf 16846119099)) (node (lf 102815008792731) (lf 12148048020) (lf 123710025195735) (lf 3277079)) (node (lf 88521357631641) (lf 68723570810909) (lf 9076870068535266394310) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 2080894) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277356552) (lf 114912455614661) (lf 15638077617)) (node (lf 30238650343447) (lf 16040468655) (lf 64877494984726) (lf 2089087)) (node (lf 3394471143134332141588) (lf 1107986675685179542) (lf 53332555735073) (lf 3277107)) (node (lf 7084274890716363292816) (lf 69823216705567) (lf 7047028777) (lf 138549740404776))) (node (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (lf 163831125229611) (lf 1925325) (lf 2056403)) (node (lf 963857191877664914) (lf 106114751783085) (lf 119311441764505) (lf 9445881518900173848766)) (node (lf 2080595991) (lf 864792845495894168) (lf 1153045214162190496) (lf 3309935)) (node (lf 99517145063587) (lf 140200551866527) (lf 16846282987) (lf 102266661453876)))) (node (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 1153027620231119008) (lf 139104127590605)) (node (lf 14161240211) (lf 2213825486369090469900) (lf 123709085524113) (lf 2056315)) (node (lf 101715631349897) (lf 1482805) (lf 68725987057693) (lf 3178765)) (node (lf 53328528793625) (lf 33539064504349) (lf 1044961022799544484) (lf 139648178307096))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531660455) (lf 1026937276696404100) (lf 1144045712696983726)) (node (lf 117108525703317) (lf 3288719403) (lf 6174711828) (lf 68727732019261)) (node (lf 120409073885339) (lf 279253416822489110) (lf 123710025162911) (lf 3277089)) (node (lf 123705863954585) (lf 35738356244535) (lf 9076870068535266164902) (lf 94569274638376))) (node (node (node (lf 918820095555379332) (lf 125357748158536) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 119311039013063) (lf 1071986469257216176)) (node (lf 1252030385236410391) (lf 12819226791) (lf 122610110881991) (lf 572024230805094462)) (node (lf 86322065875085) (lf 101717107974313) (lf 53332488618016) (lf 3350935)) (node (lf 11476967587) (lf 106115691405487) (lf 15638257865) (lf 102266124582956))) (node (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 15906513101) (lf 1040503)) (node (lf 13745439023113) (lf 12953460911) (lf 123709622493385) (lf 141304359002305)) (node (lf 6375858207) (lf 67624193466427) (lf 15772475619) (lf 3219847)) (node (lf 125906229436579) (lf 9371810785588483047582) (lf 1941613) (lf 116560312827956))))) (node (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 35738289143840) (lf 16980484331)) (node (node (lf 10805715081) (lf 139653278580836) (lf 10805715081) (lf 10805715081)) (lf 129205167055019) (lf 1712209) (lf 8523800663)) (node (lf 17593863929864) (lf 12953460909) (lf 977398781112287384) (lf 17249050817)) (node (lf 14966595743) (lf 138001528610971) (lf 59930430971941) (lf 100065759117336))) (node (node (node (lf 40133852274697) (lf 116560715481146) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 125907840344261) (lf 69826438291503)) (node (lf 46732801155093) (lf 130303739125925) (lf 14698586323) (lf 16980599019)) (node (lf 7969822190145161576596) (lf 29140413874196) (lf 69825498701911) (lf 3244303)) (node (lf 53330676293661) (lf 35738221977629) (lf 64878568865895) (lf 102265050841116))) (node (node (node (lf 900803498022609028) (lf 1638472) (lf 900803498022609028) (lf 900803498022609028)) (lf 26940786663433) (lf 15436792007) (lf 17248936113)) (node (lf 117108525670533) (lf 7449468971) (lf 118761551708356) (lf 68726725247036)) (node (lf 981886983952621714) (lf 105015777091751) (lf 1008928926708973726) (lf 3195179)) (node (lf 106113677893777) (lf 35738356211743) (lf 57731273498665) (lf 1376296))) (node (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 974899)) (node (lf 118207768879251) (lf 35737416622121) (lf 8191327264458147414166) (lf 140204578824415)) (node (lf 86321998758028) (lf 106115288703145) (lf 123709622460577) (lf 3277151)) (node (lf 1017906985415508131) (lf 140200686117047) (lf 128108474212521) (lf 117659287601196)))) (node (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 106115691389089) (lf 139104127639725)) (node (lf 14027071633) (lf 1053944579064422562) (lf 123709085556937) (lf 7986667575)) (node (lf 119307280507029) (lf 11879653521) (lf 16846151899) (lf 3187075)) (node (lf 12819095703) (lf 137451504222362) (lf 7248584740) (lf 109961363914776))) (node (node (node (lf 1188989885655154697) (lf 126456320278586) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 127005338443943) (lf 125907571875973) (lf 17114718443)) (node (lf 99516071190675) (lf 792728653582860428) (lf 14698569875) (lf 17114816731)) (node (lf 1269787) (lf 12349513892) (lf 1576312652513853470) (lf 3277077)) (node (lf 53330676293649) (lf 68723839311901) (lf 131407277777095) (lf 116558702215196))) (node (node (node (lf 147337511043085) (lf 1867876) (lf 147337511043085) (lf 147337511043085)) (lf 468400752277372964) (lf 6979919880) (lf 17248919729)) (node (lf 7822230218758660702340) (lf 11879702699) (lf 118761551593620) (lf 17181942010)) (node (lf 51129505521685) (lf 855785096552431766) (lf 53332690051153) (lf 3260721)) (node (lf 123705863905425) (lf 34638576148527) (lf 7047258185) (lf 123156577386536))) (node (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 2023651)) (node (lf 118209782145171) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 864792845495992488) (lf 1153045214564909216) (lf 3195245)) (node (lf 55528894308389) (lf 105015911309471) (lf 15906726115) (lf 138550008840236)))) (node (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 141300197695649) (lf 16980484301)) (node (lf 10403094675) (lf 59926672416805) (lf 123709085556881) (lf 16577781975)) (node (lf 119309428007063) (lf 3959857203) (lf 1126021967331868826) (lf 3227913)) (node (lf 1318945) (lf 35738222026781) (lf 130307497435301) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 125908377182341) (lf 17114718383)) (node (lf 117110136283283) (lf 1062944631225090188) (lf 6174711828) (lf 9372081034554964132026)) (node (lf 120407194837147) (lf 101167217803412) (lf 140202833862875) (lf 3195163)) (node (lf 106113677910173) (lf 68723570745373) (lf 9076870068535266394278) (lf 126454307012636))) (node (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 119310502125765) (lf 17248690353)) (node (lf 47830836387863) (lf 11745452199) (lf 7919558678) (lf 69827243663455)) (node (lf 3394471143134332141580) (lf 9076653869361651826838) (lf 53332622934096) (lf 3195197)) (node (lf 8265006124671624773776) (lf 69823216672799) (lf 15638257893) (lf 139649252048936))) (node (node (node (lf 3288473609) (lf 138552827412566) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 1925339) (lf 1859795)) (node (lf 963870386419851410) (lf 11879702701) (lf 123709622509769) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 864792845361676440) (lf 15504023779) (lf 3342703)) (node (lf 125905424130211) (lf 140200551833775) (lf 16040943787) (lf 105565196386356)))) (node (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 1153027620231053472) (lf 139104127590573)) (node (lf 945840594210685075) (lf 3984712917445207425036) (lf 14027399313) (lf 8523849851)) (node (lf 119309428072601) (lf 29140480991253) (lf 68725718556701) (lf 3195149)) (node (lf 53330676293663) (lf 68723570860085) (lf 1062975421309026468) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652258) (lf 1026937276964839556) (lf 17248936173)) (node (lf 99516071190661) (lf 3288719399) (lf 6174711828) (lf 68726792364093)) (node (lf 102815008776339) (lf 531458844581576742) (lf 140202833862815) (lf 3227943)) (node (lf 123708011454623) (lf 35738356244527) (lf 9076870067985174806694) (lf 98967321215016))) (node (node (node (lf 918828891648401540) (lf 126457259802696) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824393) (lf 114912455614601) (lf 1153052362329948336)) (node (lf 1252047977422454807) (lf 16040452263) (lf 122610110881943) (lf 572024230804963390)) (node (lf 720662262378037388) (lf 101717107974297) (lf 123710025179345) (lf 3178833)) (node (lf 15235063971) (lf 106115691405471) (lf 15638257833) (lf 105564659515436))) (node (node (node (lf 5436219409) (lf 138553498501216) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 15906480325) (lf 974951)) (node (lf 18143619751945) (lf 106114751766697) (lf 123709622493337) (lf 17249067233)) (node (lf 3468267126628559306774) (lf 4501284810151336230954) (lf 15504007331) (lf 85772107743256)) (node (lf 99517413531813) (lf 1581121) (lf 68726792429613) (lf 117659824472116))))) (node (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 292768064666468384) (lf 15906726061)) (node (node (lf 11879456905) (lf 138553901154406) (lf 11879456905) (lf 11879456905)) (lf 129205167022243) (lf 53331750363153) (lf 8523800631)) (node (lf 88520954929301) (lf 11879686289) (lf 1008925627905540248) (lf 141304224555201)) (node (lf 10671579287) (lf 104466155389082) (lf 7248609381) (lf 102264782405656))) (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 112713432342661) (lf 201218077802542)) (node (lf 46732801187861) (lf 130303739125901) (lf 14295916691) (lf 16980599003)) (node (lf 7969822186296669536392) (lf 270245118056103956) (lf 53332690001951) (lf 3260687)) (node (lf 35736342700049) (lf 68723839311925) (lf 531485236149411878) (lf 105563585773596))) (node (node (node (lf 900812294115631236) (lf 1736788) (lf 900812294115631236) (lf 900812294115631236)) (lf 26940786647049) (lf 1646665) (lf 16040730801)) (node (lf 117110136348821) (lf 4228243495) (lf 118761551708308) (lf 141304224768237)) (node (lf 1286173) (lf 105015777091735) (lf 1144037465621479582) (lf 3260715)) (node (lf 123705863938193) (lf 69823350956087) (lf 7047274569) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 1007667)) (node (lf 100615985504407) (lf 35737416605737) (lf 9076798002144061571222) (lf 140204578693311)) (node (lf 87971467526284) (lf 106115288703129) (lf 141302345441441) (lf 3318163)) (node (lf 1351717) (lf 140200686117039) (lf 15638012073) (lf 123156845821996)))) (node (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 141300197744817) (lf 16980484325)) (node (lf 14027202705) (lf 1417261) (lf 14027432137) (lf 17114783975)) (node (lf 88520954929289) (lf 12953460881) (lf 14967070875) (lf 3350935)) (node (lf 14966579351) (lf 1126004372998013082) (lf 125909316706469) (lf 116558433779736))) (node (node (node (lf 1188989886728896521) (lf 138550948364346) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 127005875314855) (lf 125908377247941) (lf 16040943791)) (node (lf 117108257235091) (lf 1062946280693907620) (lf 981902380739747986) (lf 17114816699)) (node (lf 155033153011739) (lf 12349513876) (lf 1576329145255452702) (lf 3211543)) (node (lf 87045020344130017658339344) (lf 33538661785629) (lf 131407277777063) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 1884262) (lf 86321394720901) (lf 86321394720901)) (lf 468396903785332744) (lf 57179973951496) (lf 17248886993)) (node (lf 7822230220957683957892) (lf 11879702695) (lf 1761367) (lf 16980590828)) (node (lf 51131384602653) (lf 1107989974287311014) (lf 53332690051105) (lf 3309873)) (node (lf 123708011454617) (lf 34638576148511) (lf 7047258153) (lf 125355600674856))) (node (node (node (lf 1140957193) (lf 123159664394326) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 8560262142083443753096) (lf 2023635)) (node (lf 118209782210711) (lf 11215908654132681342992) (lf 123709622509781) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 864792845495992472) (lf 1153045214564843680) (lf 3260783)) (node (lf 55528894341157) (lf 140200551866551) (lf 16846266603) (lf 139649520484396)))) (node (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 869299194036617376) (lf 16980484269)) (node (lf 14161191059) (lf 59927477755949) (lf 14027432081) (lf 16577781943)) (node (lf 119307280490633) (lf 3959873587) (lf 68725987057749) (lf 3293449)) (node (lf 35736342749213) (lf 68723839311931) (lf 1062977070778040516) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 116561118134336) (lf 110511187370117) (lf 110511187370117)) (lf 819750800968704162) (lf 954875284611965060) (lf 140203773485287)) (node (lf 86321931657349) (lf 1062946280693858444) (lf 6174711828) (lf 2072701)) (node (lf 102814874558611) (lf 1499191) (lf 123710025195679) (lf 3277083)) (node (lf 123705863954589) (lf 95509714816837451367415836) (lf 8781695141208057757862) (lf 138548935098396))) (node (node (node (lf 112710479093893) (lf 117661166649416) (lf 112710479093893) (lf 112710479093893)) (lf 101716168335525) (lf 128106595147973) (lf 1153052362330144976)) (node (lf 47832447000599) (lf 12819226795) (lf 64877494984726) (lf 69826438225983)) (node (lf 88521223397525) (lf 1107989974220062870) (lf 53332622934048) (lf 3277117)) (node (lf 8265006124671624741008) (lf 96114251522628260181950494) (lf 128108608659657) (lf 98967589650476))) (node (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 15705260236) (lf 137455464104146)) (node (lf 1253401) (lf 106114751783081) (lf 123709622509721) (lf 17249067261)) (node (lf 4228112407) (lf 1531963) (lf 15772459235) (lf 3252619)) (node (lf 99517413499043) (lf 140200551833759) (lf 15772442795) (lf 1474612)))) (node (node (node (node (lf 7231862348606289805445) (lf 105565599039546) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 9445602264933327044768) (lf 130307497500845)) (node (lf 1220629) (lf 3984766960640735870988) (lf 15101206673) (lf 8389615675)) (node (lf 119309428007049) (lf 33538661720085) (lf 1567320846489067548) (lf 3260685)) (node (lf 35736342732825) (lf 68723570860077) (lf 1062977070777794724) (lf 94568469331996))) (node (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 127008023060679) (lf 16040960209)) (node (lf 117108257235077) (lf 4228259887) (lf 119311307530437) (lf 68727664902236)) (node (lf 120409073868947) (lf 531458844581576726) (lf 140202699612375) (lf 3260711)) (node (lf 88521223381137) (lf 35738356244511) (lf 1908841) (lf 100066832859176))) (node (node (node (lf 918828892453707908) (lf 138551887888456) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104984289445) (lf 119310502125705) (lf 1153052362061512880)) (node (lf 1252047979033116695) (lf 16040583343) (lf 119311441649815) (lf 572024230268092478)) (node (lf 720662262378037388) (lf 106115288719529) (lf 123710025179297) (lf 3211601)) (node (lf 11476983971) (lf 140200686117051) (lf 128108608430249) (lf 1409068))) (node (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 13758931085) (lf 974935)) (node (lf 17593863946260) (lf 97318390276241) (lf 119311307448473) (lf 17249067201)) (node (lf 10805829787) (lf 4501284810151336230938) (lf 15772442787) (lf 92369177608216)) (node (lf 95119098552453) (lf 35738356260913) (lf 200118431940652) (lf 123157382692916))))) (node (node (node (node (node (lf 10872832132) (lf 102266795671606) (lf 10872832132) (lf 10872832132)) (lf 99517413499013) (lf 35738289045536) (lf 139104127639781)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 184723389874192) (lf 7986798679)) (node (lf 84122774184073) (lf 106114751733905) (lf 1008925627771322520) (lf 17248821441)) (node (lf 12819095707) (lf 137451705688234) (lf 59380608049188) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 125908377215173) (lf 201219084509230)) (node (lf 1243039680132481045) (lf 97318390243469) (lf 14698602707) (lf 16980598971)) (node (lf 7969822190145161576584) (lf 32988905898004) (lf 69825498701855) (lf 3293455)) (node (lf 53328528744465) (lf 35738221912093) (lf 64878166204454) (lf 1277980))) (node (node (node (lf 1155085) (lf 1753174) (lf 1155085) (lf 1155085)) (lf 57727649128457) (lf 6979977289) (lf 17248919785)) (node (lf 117110136283269) (lf 7449468967) (lf 972894631594852500) (lf 140754468946156)) (node (lf 18143888236565) (lf 105015642742935) (lf 1144036915530088606) (lf 3309867)) (node (lf 123708011454621) (lf 69823350956079) (lf 7047274537) (lf 116559507521576))) (node (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 8188248114)) (node (lf 118209782161559) (lf 35737416605713) (lf 9076770979996205891734) (lf 140203773386943)) (node (lf 1302559) (lf 101716973658265) (lf 1153045214564909264) (lf 3342687)) (node (lf 29140078370853) (lf 140200686117023) (lf 1049465172316979368) (lf 125355869110316)))) (node (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 106115288670369) (lf 15906676941)) (node (lf 7674638256168252833928) (lf 59926672416811) (lf 114912724066449) (lf 17114783959)) (node (lf 119307817394327) (lf 7084346957107568115856) (lf 14698569883) (lf 3178761)) (node (lf 14966841503) (lf 35738222026805) (lf 130307766132933) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 139650460008506) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360931) (lf 117111747289221) (lf 17114718439)) (node (lf 99516339626131) (lf 8707655931444491223180) (lf 1744981) (lf 16846250171)) (node (lf 87421711769747) (lf 101167217803412) (lf 1576329145188270110) (lf 3227927)) (node (lf 87046200935750735069642768) (lf 68723570810925) (lf 127008828350631) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 2064508) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372936) (lf 57179973951496) (lf 17248886961)) (node (lf 1237015) (lf 12819243183) (lf 7919616087) (lf 17181941996)) (node (lf 51131384569877) (lf 1107989974287310998) (lf 53332689952801) (lf 3195187)) (node (lf 123708011454609) (lf 69823216705591) (lf 57731139051561) (lf 126455112319016))) (node (node (node (lf 5435957261) (lf 125358687682646) (lf 5435957261) (lf 5435957261)) (lf 163830319906859) (lf 1794253) (lf 2056419)) (node (lf 819742003801809042) (lf 97318524526761) (lf 119311441764553) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 833265998702641304) (lf 9445746397715736690848) (lf 3285391)) (node (lf 95119098552483) (lf 140200551866543) (lf 15906726059) (lf 100067638165556)))) (node (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1153027620231119024) (lf 15906480301)) (node (lf 10403111059) (lf 59927477723173) (lf 15101206729) (lf 16577650871)) (node (lf 119309428007061) (lf 1378133375436881971) (lf 53332555767837) (lf 3326217)) (node (lf 35736342749209) (lf 33539064504365) (lf 1062977070778040484) (lf 138548666662936))) (node (node (node (lf 110512261111941) (lf 117660629778496) (lf 110512261111941) (lf 110512261111941)) (lf 1035923583082487970) (lf 1026932878649892996) (lf 140203773452463)) (node (lf 99516339658901) (lf 1433647) (lf 696340) (lf 68727732019293)) (node (lf 120407060603027) (lf 34638307581975) (lf 140202833862871) (lf 3178785)) (node (lf 106113677910169) (lf 1564735) (lf 9076843046387410583718) (lf 139648446742556))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 110514274869385) (lf 1153052362330144944)) (node (lf 47832447049751) (lf 16040452267) (lf 119311441748167) (lf 572024230805094494)) (node (lf 88521223397517) (lf 106115288719541) (lf 53332622835744) (lf 3277119)) (node (lf 11208532131) (lf 106115691405495) (lf 128108608659625) (lf 100067101294636))) (node (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (lf 129204361732267) (lf 14027432133) (lf 2023543)) (node (lf 18143619768341) (lf 11879702697) (lf 119311441666201) (lf 141304359002337)) (node (lf 6375596055) (lf 34638710399027) (lf 15369789603) (lf 3187075)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 9224444023324234498218) (lf 109963242962996)))) (node (node (node (node (lf 1122313) (lf 1523770) (lf 1122313) (lf 1122313)) (lf 1324087980348211239) (lf 1153027619828400288) (lf 139104127393965)) (node (lf 29139004497941) (lf 3984766962290204639244) (lf 1008921229187940496) (lf 8523833403)) (node (lf 6789122479188201341064) (lf 32988906012708) (lf 1567320846287667228) (lf 3162383)) (node (lf 53328528777241) (lf 68723570860061) (lf 1892455) (lf 98966515908636))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 14362935495) (lf 17248936169)) (node (lf 117110136316053) (lf 7449485359) (lf 119311307530389) (lf 68727664902204)) (node (lf 981871590655615122) (lf 531454995955236886) (lf 140202699579551) (lf 3309863)) (node (lf 106113677893785) (lf 69823350956091) (lf 7047274597) (lf 102265856147496))) (node (node (node (lf 385055) (lf 139651399532616) (lf 385055) (lf 385055)) (lf 128105521160357) (lf 128106595147913) (lf 1153051262549885104)) (node (lf 87421443301523) (lf 1450033) (lf 122609976533143) (lf 572022031244836926)) (node (lf 87971467575444) (lf 106115288719513) (lf 123710025113761) (lf 3293521)) (node (lf 15235080355) (lf 106115691372719) (lf 15638241481) (lf 109962706092076))) (node (node (node (lf 10805715085) (lf 126459138850916) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 15906480269) (lf 974903)) (node (lf 13745371906056) (lf 11879686313) (lf 123709622395033) (lf 141304358772929)) (node (lf 10805829783) (lf 4501284809600976371738) (lf 1053968771944571042) (lf 94568200896536)) (node (lf 125905692598437) (lf 35738356260897) (lf 200119438647340) (lf 125356405981236))))))
set_option maxRecDepth 524288 in
private def p2481207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c41c24a9d86020bc40344a9b8c42196a390c72100c12a6604e8320952f0b942044a95817e0cb2549c0c506592a460c78546951b19c45464a8f8ce2130c08b84c8951b15c423b84c295171a844284a898312050a543c48700c21d6c3bb871e950b187c5244a83891a197a540c22d069929fe0d1840894fb080c53dc363065529e6104833094ef11f42cd4a758ba6165a539c0eb06a129c61c98a6a94df19fc40d4a6d85261612535c19d080529a6338866914cf039c2734a43812e290a532c0a50975298e073834e94c30edc1a64a5f833e2976013810294b719ec4434a5981ce0d841a74a578bae165a52ac09d02c9294e02b8164821b04341304a5181c2001a527c42d0b3529361c884009497085c2d34a4980ae0ad21e5c21907960cea523c671084213bc2614a4585a607741454a43830a050a07fc02701fd290633786c6947b0e5c51e4a3f84fa0aca51ec31311a528ee50b820504ce165c2cc847b001e10d251cc205127528de0738350946b15cc349843d0baa16da519c689043a0cea518c417083e0f9c4654a2f81460c9a10ac3d7071108461088003042928b61d7831e945707241838369083928a603083d50e4a1dbc3ab4a27840a099a512c08900d1288e10581f7000d288621684c2943f128c2644a1d8ae6109c2ea859894371a9450cc42d08e9285e10284330b312856317868d114a16c43748537087d284e317868d0cba27e41f3853b0de128462118474941f23242b64a0d8c5215e42d84a0b8a62129c2704a0981ca01a2503c193080528160f2831e94070ea435f4a018946130a4ffc2f700d127f630085750b2927ee05e84c692c71a844b149f9861a0be403449f78c0627ca4fac49b00d127ce309847485a30224168806893e3039c21e84e693df0c4c1c7831e93db1a6c35f49978d9e1b2c3018613132d27ae0398071080d0906120821e93d30624286854480eb112c03a844693cf06c403446df814612da36ec6df0cc21b724f2c69f06f5278e33186650db5278631982f70cb9277e34283cf06792776177826093b71c0449b49d98cca1b024ebc9c313ab01a44e9c13107d60e224e1c2751385274613a89b6939f0b6413449cd884e16524e5c1350e8927262bb8596938f0c541dc837c938b080c19849c387d20e1a4e0c391105926fe43d83a90fc926f6348834e93770fbc1f88068937314dc34786ec936f04c403449b583de09824d9c279071526c605c89af894213124d6c13908e926ae35386ad1111255609883eb12a90f6e1ec83da9353148c36d49a787120e2c4bec18112f92696177806893470fb41a749a184520fa41a5427184e20a624cfc67309892676196832b015e226a4cdc48b0ae1266635189978d4a11d24cac1c11327125c27f857093231bdc4ab498f87420e3c3ec498d87ca0f9c034498b84d2075c135498987ae0d3a4c3c22900d126161d28796930709e4156498187420e943f5497f85fe07fc135497d85aa01a24bdc1f304cd25e62b9859492ef07d4198497583ea0caa4b9c5f90cb125c6306859692df0bfc30a865e92db07ec17f826a92d711ec36349698cf619f43ca843d0f1d259e116826692cb18cc03449638c5e1baa4b0c43d0d26139a4afc69b12bb17ec35f495b894a131a4acc69d0d81255e35086ca92ab0d3c4a9c669071125462138598929f08941a8494d86220c8a4a5c5bf0b1125261f186910dd50f6e1ed8068928308a44a04947844a0d2a4a2c2cf12870604034494187be0d2a49fc2f5045209a249ec2f500d124ee0f98006927307c419549378c2a1b2249ac4a3098924ce235846908ee10ea498c6730aee2474263492f8c220c0c24b87070cbd24b634784e48977145c25d47338ef21cca495c0ab065924a617d81fb06c60982493c2ff06121f6a492c61b0d91248e27e80ad02491cb639687438ef21d0a490c36706d21fca48fc49708d5247605680068e8b129404d47358e6a1dbc3a2491b8f8a178442c491986ca0d9c3e049178612197239ec76f0e79245630388e69227062409f4911869a0d440c580f0897b19cc25e8598921f1a84364490d8942139a485c0b3065924260598006920f145c482c1a30aa9240e479832e92031a9c33a48ff894a001a47ec5730bae16ca47dc185012e03ba47cc4e509c61a4c22048f78a46134247ac5230aa923ce0fc88f1841a001a477c0b311db031c00348eb8a421b5a474c4a109c9239e30c847491cb128427048e38bf21afa470c0ad094a131246ec59911ba165a46fc51b0d81237623d84348e1f171c42d470b803e0402016c0610e3e1c2c387802c91b7031419848d9810e0992394c04f05691c36030870d0e51235e0db81c900d1235628c855491a7079c18f48d1809e023a467c1ed063d23360ee823a9197070c03448c98376073c03448c786f61afc1478400918b18441048596918707ac18f48c186260c8245fc2b50562076414548bd8352100a45dc49d0ad922e610388b783ea001a45ac363082d22ce255867491631784185826b010e197a457c1db0afd22b625384ea91570c4419048a98d3a1afa453c49d061619723a4c06105d61c7c3bb8748914b1aa4451c6ab08e922860e281b500d1227e0e3841a913b124423a489b83e222661008006912f176c1168268912b076400348938156001a448c68b111f0354269488d884e130a445c1f1000d) (ReplayFast.packedGroup 6 0x11d25dfc6b10a252a7e2ba86748ef311ec264477796f6296a3bac13107d60e123b7c3ed0d5a0e1a09dc031011d037e25280df0276026a3b6c3db153e01a23b5c671098d1d963cd81eb0f6116e6188833c8b6b16d433585b8827b04f400347598c0a11d23a5c68b0e951d063ac87408e2f1d6438b40618eca01823afc7650ebd1c563b287148ec31dbc3b6471d8ede1c7239dc7750e751cbe3ba872e8e4f1de439347538ef21daa3a8c7790ec11d3e3bc87528e371de438d471f8eee1c7a18bc751062d1c9e3a7831680c31c9c030471f8e3e0182391c72300c12cb62ea8b2c966f0d8459b4a138dfe284a575c5e515d528fe3058a3e977b16fc2c349df862a277a4bfc5e112fd24fe1ae893e925f177c497413387da04ca466c2d311992bce16b8af297730f8c37e841c975b20ac2e28820974700e45944b6d8dfe2cf629b856a8197032c556c3b10a362db2065c0cb0f4d2746349843d0b611d2e06a84d08e4b10f455643df8e4a0182099c6910d5a1bca065c9d110620c64257874b167a032c20a835d1746106c37f83df0d36207c189839b11821afc18f809d014617e40f28b7f02ca057c52482ad009e014c09943df905e1e6405188c081970f7c1f08b29009e05840b280930196050c001801708e62eb25d1cb3d0e962e8a5d2c0a315fd2e8e40f8ab9118214540518790967b27443a58831095e0c641eb8b3c93a327443a5881f1182028c3c449d18e9620c42578319174a10541b789d1174607f40f782a1000e04d41c24bad85160aaa5d5c03104c12e965d283da8e9720c43a5835f082a2ca402783df07ae05841f08ae50152050c23988bf0bf2107c3248611161a2eb45d5474b90621d2c20d8bb90dfe202c537831110a22ed634d8666826704cc5da8068977702745554bb997662122099c133025e11d40038a23176f09ec1564bb584ee09cc23a8137000d2ece28a84b09763145435e474b90620edc3a583130d3a0e6c5d888c08e971d2c40f4bb1813a057c095837c975f120c2234bad8d3a0e6c35f4bab8f7e20a40f585cd0b0d2e3e46088268e970f6c0278ae50e9602745558bab0e0e2e3a5d5c1e5129a204a4a2c08912892ea62bb81e2974f19bc2d94b9d81d60d3a59ecb8313a22e8c02b82a108ea04e41c249d1973a2cf44e84ba5809e1d2c5d1c16502c2005c09a80ca974314dc24b8b9f89e6159a59ec057167927464e8816502c20aac09c81350bde032c23a800b08f2023a5cec2ad14920ad413c827d00a6001c23a81350d620e22322c53b0ada19143774b9b860a0bcc0344b99800e2e5e13c8386967b0a941c2838702722cf24e8c16113a20aaa5cac6af070d234601d88d0972709ec0f14b918c3a182423a4b8f809e2b9424e8571022a023a5c6c4ff092e15a23a5c16107020aaa39cc74b0ede1ce25c5c30705ea10640d9806897131a5c076834e970f0ec457c4b8581ce138a5c1c6af04fa0e1a5c0c69b0d792dfe3be81eb0f252df6051832096f708c40034b7987362dde0518af896eb18442ce4b7383be19d25b8c3b107361e8a5b7c36f083d2db60528af88e6f1cdc0304b6b8c4216ea0d6c061035a1cde38f87770e6d2da630881ff0b392c2e31a86ea89d30ec458544e389c619b42744b6787622bf25b2c693087a13a25b1c01f02412d8610b821d146a1fa25afc7e9146a1f9a392c76f0e492d7619b84d296b707942fc82b494df19e45374b5983ca09925abc1eb0fcd2d561888a3296a719f433f881091a3126c4684b5186220cea5a7c069009e056a5a6c6170cb52d2e1db841a96931764317865c968f064c20d4b458622230a5a1c01f08d52d0621e84e0967f19642d982f304692cf635784749677038c2724b3980722ca420a4b37869e0d340728986966b2ca41a64b338a46133a598c22906992cbe2f4847494b719e452d4b2d8d2610f42b985b109d223ae31088ea9657027456f812296530f841ef8068964f0edc5194b2586220c7a591c1ed03ce1f3250ac6ff0ba615cc509849114292c8618888d2963f19fc40b470f8e1e17442e287ce963b16f437f877d0ba2171c3c58795092e284a387c70f0f892c6e0f38aa6927b0c1c49e4b1987e60fd40344b1781ce049a58ac307083d2c4e31a8474962314ec0344b0f86d2107a586c039011d1bc631584748ddf1bc433486ee961702941904b09823e00e40344b07840a001a582c9d9063d2c0e1d789d911a52c062ef8594944f00dc5134aff8cc60c8257ec69b0d812bee2b98adc95f327641904af7819e14842724af58d2e19d2579c5f3050d2bc613e847495df09e40f14aed826a057a575c30b15d300f41344ae78d361b6a572c04f037a0592571c2bb06752b8601f826895bf033c26947138eea1c4a56ec68d0c5e16c24a0c35d12812b6e27384e9094e151256cc4c9099612842824ad78d3a2b5628c86c095a70e944204ad1813e040a567c5e90cb92b3610b835495970a1c1c64ac98bf21b32563c313071e0c82562c311067d2b0e33684c29583128427784c4957f1214226494386a20d3c16c894288bb139422e84ea957b0d2c12b832e95771abc10a4ab98736256255bc39511512ad633985ba95670edc1aa4ab1816a2abe0548006955b00fc2344aab8a2a12d2554c01f15452a9e1888a2c954b07ac4a648c187362302551c217049d2446112891095430354345833c953f)) (q (ReplayFast.packedGroup 6 0x1952666c6210dad332e3ee8c3b10a132f62fc85c70ba217342de8cbd1092213434685730c5e16cc32a8657093a0b341874cc98b9a17442e38c911151331e43e885f10ea125c27985708a5714ac0964cc5815e0592661c69d198314543604cbf90da215c43c843d15f52fee2e685c70b7a319c425820914f223145ba85730aee00645fd87b2997b16f442c887f17a2125c3178654997715cc4624c91872a0e7441d8833107a1f6c3088209191d31ce180872881f703ec40f46bd8a422b9a1dec371066503ee3c4884501f6328c0968c9101f703ec3c442a7876e0f3c322879882d30ef40b4840281f7211409686bd01f60a9c25b84b1013a1a7428a8c73190a1cca639c37914290a9e63384b7054e31ca659c2c7057e092a153c5fb0d3a0a9a633c69d073e237a0b4c16906f90f2e18a83ca879b0c5406883cc942b19fc33d8c6714de20544098817088a2852639c69d0d7e0e7c1ce84b7054f02743ee87a7054e1ccc61ac67f101503ee07d84b0844318ac35486e881f704b465986bb197620c464e83bb186a0b9461d8a4d08120ee425b80fb049e018439f87710442189c6394cbb8fba12dc04e8a79109632e62c48cb783ca0cc265ac515109132ce096869d0d7e0e544184cb18606032a35ec6bd103d32be17183c7080132b60038cab80a60592654c6950af608c42d946bd8d7a1e22653c2090655329607680689947315c3fa4c9187361fd23a6c39507361fca35ec12d108a1a7429586bd19461b0235ecc910d790bb6030874d05d90a9e15381648d7b1a7435e8ca38a2a328638388488a5714ac4184c9f8afa17da295c69d072a0eec3608515096e212437d88510cf20efc20180f709a614aa64ec2e9034a102264dc8770df6220a153c04f06ae2ca41534c99804e112a64bc41517122a724dec3e31379325661687ae854f0ccc153841499270d5c1bc832b041a08240fc8007015e1e72648c6bb0961319e33f8b5314de204c633880c89671aec2594c8f8ae617542cb4c8d8662322e04e84b6825b04b43e14c8987c626e2643c4a70ce932161ab8c19883e306420c4645883619144fc4c8387c60d5c20c4c81834a1c8a63acc75020131fe29b856c98fb15dc2cd4c7b832e100a63cc2e50fd504b6096884e98ef015c2404c759812093a639c67b0b4531c60298006879b0f3419e412d908a04b44cb4c6f88ea184c3674c6d8c1a1b1a635cb570b0d31a6248856c98cf13cc5b64c658cfa1342631c4970ad931861f389f898bf18343f34c5d98761f5262dca8b0d953166067834e98af0c4c5be4c5597e21f52629c67f0fdd04b6096881e98a30d5c1954c4f82ea03f2566c3b71599313601081a5020504b60968788989707941254c4986260e3c1be4c47872631160d18402988331040b24c43949211d2620c05708e930f606d89de985b02bc613c0c1000d04b661384b7013a02840968c330e0630f461d8c2c987b1c043d787e502ca185461e4c3f8fca082443b4c3b877e29321bbc705109104b61bb812d187530f63668057133130ee381883098730afc36c4c2b804e0932399c667062a202a096c67907a202841fd83bf0352300c615840705c61c841ef87330e6204b461c85c7048e0b0c080831501b930e634f83df0e6201843b886d9013a0cb41b8833501ba040412185a70c4930c630a87dc86ef0ddc61b4b5f8df221421bcc35706590dde54581a906f217341bb437986f210241728c3086f30e446184377813a2a2c0d4837705ca0cc40f286cd0bf2161c61843779516028404e8409080e0e441bb83790d9a0cc40f2824b04a2085c0138b5e98631bd46184b5f8cce07942fc867d0cf6161c61c87df16be1f8a61cc209055205943d84c338dea1c0443e4c2d8e0220e20a6c14d0969309e6138c2d151630cc56386f5100930d60cb83bd08050eee17183bb080130ce6198c34986f1c0c37a8840986b201437c87f298670c4c51e832303d630c437c87db185e20ea618c7ed110630be30d86cc985b028c3fa4c2b85d206942034c2981462b1a613c7f5184b19e434f83130ccd308e0b6816f0db50f4634f852707a1308631085b296d7085c5b54c1f840e0cca60ec3bf0db5306e11f858898330f844fc4c178aee001a3afc75f0e7d305606780fc87a30f4436d4b0188462c02609c4230baa1652608c2170b65303e35186070d9930361df8a709817107c20c83e11539302610b8c07819e0d525abc1e716ad30161e383c90e45300e34f83bf135130060d4819d0f5d2ffe16c823697fb1a7c4d4c68313512fee05780068d131a245fcc21d0b86169a5fbc5cf0b11069e01081a702052fd63518bf38d4a239a5f8c61f0c1611d239ac12d0e6a09ba161c69f0db20dfc1618bef80c21dc43124bed818205925f5c00717d302bc1964be789ca129c23a4be582ca0584057814297c719cc2704a4d85ca29325f0c6cb17bf1b3c35186a50c3e11d25eec1e90b0d2f6e2fc858697b32f643ce83910f452f661c983a70fb12f5e0f4825097ab1a1419d4bd38d1a18d42d841518a32068c0a84bd190ee17343e54bcf8ce213125e6c49d0df615c25e5c49d0df6197a295cae7080610040b7852b00ee1c343b346e18ae21b842b449a585fa26925e4c3d706be2f1c20a82f1153a03945e24bc785f60da420a4bc586960d3c3348695070e09e411b4bc384f22e5423a4bc19706) (ReplayFast.packedGroup 6 0x36a60d48a5c9b4f06140784da58a661aac3764cfd99fa001a6d1c23106a1368602281269b3f048c00581269b3b000c11b4d9b8a3612d26ccc5cf199d365e1c784029b2b098c04282669b27029404f878c9b230ec41d1883e9b1f1a6c56a4d8d813e0c826c5c679078a1b6a6c4c6b108e9361e16a82d903c5321e355868f190d29de23f8a769b0b07e41954d8386ca24aa6c0c7d703ce1ef26bfc5fb03da161a6bec21704c10d4e1b4830705ea2ca403480e506a535ee07089229af3039c34b84f1121935de28c83b1013e2be26bac1c9165135be3468d6e9ae707b42fd8a2d1ae3199435f414f8292053c2ac4c938d2a324a6b7c63707ca1baa4b3c36112cd35b605e80069ad70d8444b4d69825205fc0924d6786c208b41348129024a05fc4ff4d65857e0aec2d24d638066001a6b0c22d0d2a0d841a649638dea1a344b1496f8e0225ba6afc5d312f132ee2e98cba9abb184c3664d5b8c5215e42d94d5985fe29226abc703132d232e0d988ca9aab15cc30881ff0b2d354e1d78a7d0fe13546101832a93eb2d246a589f49a9f0f8c3488419082e34b41684afb8ba62bea647c43d191d353629b86fb0dd1352e317868d0dd2063c3754d498cfa133a588c65b0dde12745884d478a42133a6a2c21d0b4d350e17f86569a8306a42044d3f9a5e0c8269ec5150aa934de1888d37080134ee2b98577047534e633684c69a6f0cec11f831e9a6b0ba4699c1ab081134c604f83269a5f02742624d2d82fe0d3a695c2170b5134a60f283269a4f132c262842911fd3496005801704cd0a2e15585ef0515348e05880c3000d34860cf88d49a3f12844464d1d89ca0d4416c818f07ed346e29088e49a33081c0034d178ce619ac5334d1587521002689c69504620d52688c6cd0cde165a077c4e709c2063404880ee9a1f0e8c2014d0d8176001a685c5210aad34262718adb031e2e22683c71f0e320122682c0bf0989340e25084c29a0302dc1964cff8af219d267ec0bd098e003c0924cfb885227ea52fc09f14bd33e635286ca99ef2f843ec4cf58352101a679c1c3162933c605e891c99df24542cd491186b22442676c19f01f933ae2b985b699d3033c29088f898db2a2c6364a1b943613225f9c6cf181e2fcc36549718bc225c2673c4fd098d33961e18ce38336100a670c3a5072a1fc25fdc39517f5337e0938125037a033266ec2d905b61baa66dc48d0901335e1698cd697332e6466cc1350711335e0ee828693ff0c2c4ff4cd58d3e20b2669c311078a0cf2668c1fb0655333e0f585889997125c2364cc98986331e2628cc5803210da65fc09f197b0e641904ca38cca1b62649c35f16520d341a78233141132461ad8350991f1a5c073890c99070a140f14b4d9652107224ac305092a2d3263fc0bf0661318e2138c3f0b31315e29b88e4987f19cc2634bfb874a0ea41d587f10fb21e8c5bcc32b040e07d45f54b618c42168a58ec303083525a657d862f12d128ce34184ce942b0c0c20f4a138bf62f72508c2db0469282e1048b7492d3136437748c58aee2312497cc270f4123ae07584a912c11e5605783308f271bfc63f4645862a0f3c51940fb81f6207a295c60f054f180423a40fb81f604b415388450f121a742e385d10b9a16f43c98795109623ac2958c570d7e1fdc40087fd0bf2125c38386550ada284c31085210dae2012295c5bd0cf219f450a852b0b7a32fc1f186fd0c8923ae1ce839b0faa1fdc49787fc8f2b1fd428a8b788f271d34651452b90fa19dc33c867d14b6217c43a8573092e13cc21e85b11416118c3148a1085f3146c57e42a7908a04b434e80fb0b8e17442e685bd0a560be43c9878b0f2a15cc462877f073a23ac64287830cfe33043c88b1d18c60a9c35e879891d71bf438387990f22221e28a8afc85f31a742e385d10b9a16f44438b6111d62fec61f896918ce1afc2fc8c830ae615d43878879092e197c32a82f90c71320e64185950b2e08340fc8c8f0f52001c21a80af08fa0592647c59703f208345808849092e318c32f86550a420c34310805b0dae1edc6628006990719e433e8cc6987f1a742de8c83187e0e7435f85f9191e1c3c43c849718c619143738654991f15cc317868d0b2e16cc32b81f905f208d261fc7df0fd21f9424b8a1297f721645e88c85092e318c40a85710a4213cc3a5886e91d71a7428a88eb17f62ec42fc86c1073a1f7c3f485730c5e165456e84510ca92fee34e87e7073a1b025b0c5bd0606106c20f83b706ae2fec42c887f102a2d8433f8bd1092e318c509865d0a4233344414bfb8412231430882ad0aee15d416a828a96c321fc40a867f176217e432b86210c5e1b6444148878b9a17442e386fd0e0e221c42488eb8d3a145447586c112d30e741cf87df0fda324c33c87d7062a0f3c550833b16c21f8a475c7e711060e7457e48878e0e16f4146888717a2215c43c8c3f0c22323a443c3030dfa14544258209118a18445ba82b50ae615dc00a8331110e001c57e80af073e1eca295c0fb0b8e17442e685bd025a324429587930f161e543c38573118a1dfc4758bfb0c5e2b744b4843d0f1e133c5268521076e1bba475c7870d3a23ac5fdcc3b0f3123ae37d8cc10f2114ae09680fb17f614ac475869d0b9a17442e38c910d8123ae28a8cc90bf21a742e885bd197a332c41988411072125c631867911d6))) (q (q (ReplayFast.packedGroup 6 0x3b760f28edc846b075c11a4ee383ce0b94128492590d21f8435089249a7f198c69f4b2396462d5c3dc4ee1912214ba76fc6631dbe2ddc4224edf96fa21a276ec5f90b2d3b6e3318ed9863e07ac4254ebd89423af276bc4a308e93b562b9861113993b4e44283a5107900de01b84251b7138d671a88189da31fb41d788889d9f1ef440a8eb5101d3b364f484e49d97260441f83af0fb53b26061842f09953b1e10584310b393b166c887b5074a1e92569cad31111003e0fe8265001e002c2654a278bae289a761c4c300321312662c4c3098a25ac6624a278ae628e45138de89d83021c04682688a17142c33a4ebf8cc63afc2624e1d8af21abc70e4ebf813a0c8a75ec4ef11193aee33181eb06453ae62538bbe9d6f033c4c44eb583d6198c05183229d67020c0204eb18856001a757cc5f0c221faa756c42709953aae3f08c2f10c939fe2548e7e9b2f0efc6cb4ea9819e0d42753c3b908013a9634b8a589d47006c21b4ea1875a22aa74fc2fb01953a76060805302c53a6e1db8b969bdf0d9454a400982b600240224cbd862632f214dc34d1bde0d2a0a6c5f9053505260a4814c9d3302dc7414e9780a602d40b24e958d4e1b32749c1dd04693a460c9812c95a3067c5684e8f83ca2fda746c20312e13a2e28c8e8987662bf2743c35b065d3a160f383269d070d6c1964a638d2e298a740c02b0e261c8a699cc0505ce34ca5f1cbe30b7539fe09a8cd9068a026a73ec2e51a8139ee150815a9cf30a841c54e3d83fa38f273bc3b11b1d393e18a8e4e9ceb03141bc4bd586220f145ea4e7386b20caa738c18b1bce01a2737c5150d85399e3ff85cd0f75397e1668238868302dc19943398682198c19c4e45896e21123bac2790eea39125e1c6950462344c084834c810b02140204af795ee1b6a4d9c9b30eb226cc13c8bc31cbe0acc15881f503de39643e88b9b02621dd41c28e67128a02740ad4e6d894219d2735c3a50cfe34da734c56d1091399e4018881154a206271ac3a510112f0e4d980571c6a2f0a5ebc22717ad39961d289ec9cbb09e472e8385026239165cd89b31cba2f0c02b82791c89398e15882ab0bf207942c34e5d9c6a398c0b083831cb9398e4d982791c6a25147224e618d4e1b2a72fc1f717220aca72ec279070e0e2c0c38e3513662e6c7224a4f83ee18745274e5b8d3626a271ac2791366015c027847507b626ec2be8e350d5e061c4eb83f91b0e0b7415485f69cb326cc3538e5797e21b3272ac1f511b5394e21480c3098d2afe33086be804b009455f4e518b92087434585a69c9f0f3c5ea49b382721ac44d94e4d981e239c3664e4b882603ea1ecc3d90709392602b82b09c8f197423c86569c8b1d641584e4382720582720c1f9066138fe30186ce9c7b014c15a4e3b8db60b2436b4e3980c21dc2141c6af07b20a0c1c34c61883e318420c4e3783ca32ca71ac6af071538ce30085969c6309d41554e2f8d6204e41c44b958bde2e52716c1c31c5701340b24e29830e050a59dc4a91675389e05581c115d938961e2880a81bb0f7c39880dc9c47062c1a681e305aa0fda6b7c68d0b6a16c4337857b129235bc11a4e2186be0d3a39bc737035d2f5e2bd81ef15dd173e2e78bd681df128407784c49c3f170c6674cd38d0a334a66eccdd06a9308610b8c208eb3185c3ac4e1d84fa181431485f6977f04e45df4e1b987e165270cc3690072047a4f8c69713e134b63488d2c990715f46414d678bb6359a588c6fb162135563418b328edb0d743b64b8b86ba2e2a51dc5d31aa92446002891092d3174c4b44a27944e28ea4f8c4f713e137b61ae8dec95af0e7c56b4d53873a354a696c3f51a59356630b8d58997f0c4c65f4151875605425dbc609176d2eae17e8baa8b8317042c24dc58bc637126d9c6fd1b6537363488dcc9a9b1a3c6a64a678d2e299a53ac57314e9304e2b98c129603183c58047778eee29ba539c69714e5378634b8de09c2f18346af4c5f8c2a317a70ac70317c12f4e2bc8bd281bf02b406f4e138d5e36225dbc1f7176d38460b2815f00a6383e09a80069c1b13fc6654e0b83ba08da704c5c10b11381e05d8e0584020cba701cd6901e5380604180449bff09f41c54dfd810e01026fdc427098d37e61ed838696ef14541d28b769bef063c28485449beb19ac2cb4ceb845a1a546754dad860e36b26f9c3d706992eae0fe8baa9be317e42c24def8d2e2aea513c5e3144d33ce058800697172e2c6798b2899d7175c6754ded927e08a417a8ded001a098a6f6c065008624fa6f5cb29171201a26f4cd950086099a6f3c22907d20d326f2c307006209aa5c5cb8b082d378e2bd82270b65378625480eb09d5121624281ab0ab1377e09a81629bbb17042d34ddb92be1e5a0c5c35103160d326ecc7970f020e943c34dd793d213aa6eac41f082e0f944654dd3894a374644d832e9b9310cc6e44dcf833e14642ac4dcd84520fcc1a64dcb83fa09aa6e4ca17018636ee33984c89b4f08b41a84abb812e369a3b6c3d7069e0d3411482251b760bec18380690eda061455d82869b8f1a041e386230db1371601b8dc3840a09aa6e0c939000d366e0508d9a9b7f1a9c1c44dbd8752257a6ddc8cb082936e621e84689b6f24242624db58906154a6d9c3e50c661baa6d8cb2900d203a41a74daf807e09aa6d6c03d04d536ae05a805502b9) (ReplayFast.packedGroup 6 0x21cc23a83e30a6e1bbc31b88c915b21e4a589c3990f692b66249847908ee01a44bc80ed0b5a0d52568c6ff0d95252637f867d0cf619dc5a9887107c625246d28b1293231bfc33f867d1322206464488728e0b19e4444870518b524961d8832090c71b7c04280f51de22b6435086ad0d521aac492886310d211d46bb87ab10460e6c3308663147a0c7c07d86bf0fc207940d985f9153a2922492cef115b21ab4350867b0cc6249443c8ad1178a2dc46dc8d77013e2e3a6dcc765063d2f167788ad90d422494356882d197e1ed243cc87911092b467788ad90d521aac50c89250d422b443568b711e0a2f12568c67d10f621cc3da8ad1003e009c42e85d509de36e2492c67b124a3c5c787887e9e2f24947788ad91e2e1ab40428f211e4e333c79386ad0cc220a442c839b147a1bf431780270d7e1f9c2fc844f0606120c32d4f278ba2173442c4f219e4219f4331886f104a07ac791c39b063d3c5e4928ef115b21a8479149259de22b6435586a90d5a1a8433d8a19124a2214794882a924b3bc456c86a90d561ab435086710cde3c5c07a8925178b1aa43558a190d5a19bc0428f271e52208437e852b004e2f12794c671118202742644f278b7a165430784749e2f286441684750992030c0588007149e28f43f54ad99de22b64042867b10ce19fc792880e95b319ec78b8ad91e4e21e643c8d770f652b6656c8f171de219fc33d80850cee3c9c40b887f07c617346bf87e90dfa36cc4658b1c9e4f3bc433f880b1e4a0212790cd1f010937f67928b5295b33c5c778867d0cf6021433b8ad91bfa21e443687af0ae6128404f8e53197a209a6fec67f0cf635dc3d98f250f412b6678b8ef10cfe19f433d808501ea19dc6fe881710e20f8c37e89490dda18ac29e8ebd10b63c8404e8a1915b13c86331832314ba079c0c98b1d0fd137f633e867b01ea19dc2b989251cda321a492c5730cfa37f47828a1d0baa2d4c1cd83af139a209449287e29e2f3bc478b8f211e453c9637e862f12913c8e78788809e2f3bc478b80849e433c540424f1f8c6a252278ec4271c2d3c6650f84749e2f19f433d86771e2a221443985731cd93c5637c86ca9e2717e453a4ebf8aee19d26b7c5730ce91876216861d0b39347e37e843d0c5e17646b7492585461dba042c663010a1f0475f87c71a3e24925a4c62f1a9924960428ebf0f8e028c4928ef10cfa1f2433f87bd0f821f4435086f713720fb45a487be9d7f02144928ef10cfa1f2427687c113221f441d28833894234fa042c9251de2021441986df106920ce33e88370a6e19ec41e867709da239421e8c991065347e1d28b7c968313cc5a04b49871e2bfa042c6df0109255e61787d6810b249477880f512ae0e940428b490a6e1bec1d2867f0cf62e7c433880f10a618bc2e880271a9a1bbc77186a90d562c643f0849508e92d2633e867b0cc6321c5a44b9f894213b469f4085874a1bec24b80850a6e2e7a042c67d0df6198c0428b49918621ba4abc67f0cfa19ec4928ef101ea19dc37d8b4912ae21a44398881094213b475f4b498df62d24643853712ae21a440c8885094213b42b985d30c5e24b437783470b65321e21f8afb10e12d2637d808516923c4c4334b4989e6347a042c86109f2109c24b85df08da118c0428ebd0885021650e8b49001a02125e2c62f0ba61954241844c924b3bc43318c87124a218c41c80a3178a21ec76fc3a506412f1643180a30f962f1475d8876978b198c5be86a1074230bc3f24925990e3bc449288350f82028c5e28c15955620fa5e2c0a30d422f1475d883a978b028c331832303ce30bc3ed49258cfe321c77880f506320dcc33b81a9124a1f1c3de80a3178a2b1c3df4bc5982a268a492c9250352321c76f867f190e3bc407a831906e619e41d2838f130238d4434882d014626ac5e24925835219fc6438ef10cc6249478c8f1716fa219478a8f1b83d627ba78cc67b10ce3ad443f4f17871e0e8477886a10cfe321c07a831906e63c540518ebb102a1f9c4148bc587da270c60a8bc49e2b203c4118ef987da258a492c6b50352198c77c8b7d0dea2a5c4924f1390c210f457d4ef987421a842c086df1d55321e3e18c871df23c4641d8f0f83d63c062e685889df3321c78086631df221ec43b83a511853be677880f506320dcc33181a91df23b6433f8677074a0e3c71a885d105a009c1f6834f1e1b033c0804ef99de219e477c8eda95bb176456e4f078b7a2b7277cc67f0cfa3b141d2838f130238d44408873105a3aec27789ab1cba0fb466c809d000e10a42654c879e0221247788c871061394e35686749bfb128421385d509de10f423484631ca637f2643c67b03523c1c6438c9910b5321e33c81a91e0e19dc2b98ef909423c2425086770cea321c3548aff013a3c2e50c84c89933174464c4f09874a0e3c41689ab0ce93c1e33e867b1e0e3af44384f078b0217542b989cd1e0e3c1420482e51d5d3c1e1d28ebd10e53c1633085d50ae6238c4e64f03871e1efa780cefb1de13bfe37a86ca9dfb203442c83ed03d627bc4104efb8dea265a77cc43f15f53afe0f58ebe9def07ac2e68ac99592161a77ac3a1152d3bce21084749de319e44284eef96321bb4375853f12c93bb622084e09dd71f44774cee910b9353e6a789489dd336644404ee78dbe218a49bc85d126e1f7a772c2fd13ad)) (q (ReplayFast.packedGroup 6 0xc417e81390df2023a007c53709da23942508037045a23e407580ed001e1bcc1f98b19068a228417e8bab0ad2001c04389b4801f18dc2d5806911420bf42b4800f010e001c0f782648abb19f441b83a50ab91db626e80850cf21db44a4c6f718b521e65e9884187460e3c3d1476d8d6a21041d183a1071e1edc3f6882f13562f5c4eb81c505fa013c0b08139026a001c0fe813b147e1be6249847489bb021433b8ef109ba19ec33f8949192e219c40b80a315fe0d7437c888510f20e6c3b6882a8df31be43508d4e992f19fc33b80851de2252426f880a96ef21a41cd8822929313747738949174a137442249498cfe19ec26e8ef1010a19e433b8bc51292219c41e88171da62ddc1d183a1071e1ecc3f4882b13660fb45c18cd90712001c4eb813903fa0bf45428474978b0c6433786710d421ab47848c96929319fc0428bc51c6a08b44a44c97907e1d3440e4c15871e20b24a4c4dd180e028c33f8e351de219dc60a80a303522ddc1c789491059301e41a83a510d12f1633f84dd178a301a644c1e50b112f1626e8ef1178a0fb436f8c6d906a0e3c4114bc58cfe13745e28c078dbe203a5e2cef1010a137436f8bc497a720741cc87a48abb19f42ae8836978b20d41d183a1071e1eac3f088230ede2f5c66c8389000e04e44eb81fd15e20bf430f872889bb13745c7c67b10992b4633d867d10e1137633f84dd1de22b444054b418cc2198c18f8edd0d7d2b6666c800695a3021433b84de95671a8478a4aa38cee2d4c26fc22d07c60d741a644dd906219ec426867f10163bc431780850bb61c1426f83a50cc619dc11680370b6616d42b984dd10ae21dc2e58d7f0fca0bfc18f81e504ca266e00f844a89bb12841d28677035234fc20184dd156500de11684a109de23ac21e85dd09c216dc5e9853d0af6001c01b847488a7131422984c889bf20c433d8ef1010a19e407a866309be266c44286f518da243c43f8615119e1fa24cdc0f5010a3bc426f867f1336204c40c8963076e22f24cdc0851de2266c25085db0c5e03d426f8677045a356c2d985b50cde2a8c43d81a915fe027420184c5076e13643794aa38dea3bbc374830b0a7a283e72384749337176c317867d16a621cc11686a10dea258c2da8d4b07e610fc4ff89f489bf19fc33d867707460e841c7855d09421e4c4cd822d0bb618bc2d985b50cde3bfc416899109be04ca2aec67d0cf619dc5a9887110e608b42ae499b910a1ecc3f4882b0d4239641f68e53185e2e0c2bf47938942206440387a10fae1a84366861f0c161e4c23a499187da0d524a4c3ed180e03f2492cef309951576350838f104a0fb42ae838890c728642cc47938a7a2efa3bbc15f02c605fc03f81d48abb2aec1aa4411818638b2042c7c3010a218c77886ff082215741f183e50cfe2d4c29b88c90ad613b4767455d810a218c778867b0aba1ddc051892510cd1dde07a808510c61044778867b0aba1bfc3c985370dde26e43568ebb0eed249643180851de21bfc208855d0f2614dc31786ee8eef1ddc43f47938cfa21bc75a88608abb1bfc33b8da50e0a14dc4dc86ef0d52157423a47058cfa211a2aec6710a6e1bfc2768a8d124a18dc46444bf8d523c7a208c863010a104437f84bf0d521aac2ae86e507ce0f9423a80691192124c2b6455d810a218c20886ff0aba14dc37784bf0d561aa4356867f0cf61c1407a86770f26252405189910eef18dc3bb4991918220aa4a4c7930dfe14dc3778867101e11d431b8ad9141d1e4e2768a191a051576382867d082212fc356882507361aac3548671010a218c07a86630aba21840518b410f5a071c07d455d94322a6426444bf810a218c20880f5097e12bc2ae83dd07ca1dde46480fa8abb1c140428863082212fc0518b410cfa1bfc331867713721bb43d6853b038e0c841d7841b153a1f8a25fc67f097e0f8c5a98793101d12fe33e867b0dfe19dc4dc86ed0dd621c44a488610a7618dc216877709f2157442a8991013a027c26484bf0f5926464c88b528eef23243bb492589c2159c24584408f2713b437f89b907ca23245b644bf897e01a402881648eef15c4249806888231c1443180850cf203d453787930ce210443bb886b01462d043db81c7171e249442f8991804e174433b80ff019e106c1aa82df1545249633c867d10ea13cc4cd89908eef19c433c867d10ea29bc33184ed124a1edc2628bc50cf219f443a84ed0ce210440e384c5151a027456844118cf219f443a8a6f0d6a0fec331877710d6028c27483210f6e0e6c76881c7105e032c1eb8411192d1dde33c867d10ea29bc33184ed124a1edc2628777178b02741eb8321073620ba492c663013e24923bbc67d10ea13b453786771d7a131442f8ec3013a02c407f8777180d264633c867d10ea15ac298899108e92e3e1eb80fa9683198c492479390c61c143c98084932319e4331899116f92b4633c867d10ea198c2b5853108ea0c844c8c6b507363b445c1882e8f2719e453786b507f6198c3c9886b014613a419087b707363b440e3882f01960c044eb47938cf219f443a8a5b0ae619dc736470590c6021433b87050f261bfc33d867d0cfe264440c888510e60f8c29b89b90ce22d047754a8d89da2a324c8c6a115a11e4e04288630e0a19e478788828e0b19dc33d867d0cfe1c1437f89910d421aa43558819110a) (q (ReplayFast.packedGroup 6 0x30d404280371de219dc1f184111de200dc1f1808506be013433e867710e6123c35686a90d563884649834d08ea038452181c90462001c3318861085e16b2331c67d0cc613a46d587ac8b5b19f477886ad1e522092247c0371bfa3bc2208c0e71c4102160268037047a3bc433f800f0cc61e0c3cb8085091e10445bf831e8823003c3c886610822003c77886ad0f0a1aac3548a191e51123e0078ef1006e19fc7928782882333043c6408587c60fec1cd83b1075e1e143bd877f0d5a085472e8a5b138604c400389d711962a7406584110f1901367788ab3006f003c0268705006e13d43c44037906221240268037010a2c2c38284f117722112099c5d11085021604280371db502162c086b5174e00de778867f0cf219dc5e28085006e00c47658ec51c6a0fb45cc89d7016a2b9201bc705009a021427b81330cfe00dc40a8d99101900de382804d010a04cc1c78ef10cee039c5d5848f03d62d5c41489a3022e00da247c705009a021427b8133071e3bc433f896307da3bf45fb882882670e8433b86791de22f14046c58118be1b32042c38f07420e8c33b86790cfe3bc45e28705009a08f4007831906e61e0c042877b0efe1e144d183ed17062e5c1c480eb09b60d340038139026611d42d6861f1d8e2dfc59b404d8cfe2c2c026880b1de21c1429b80e7125a19c45a4404d811a3c4433f8793009a123c4098e3517a5123e02687930dca0234585823d1de219e433b80e711d62eec247897b1dd123ae5e28ba4809b1e4c372808d16163bc433f86a1009a3bdc40a404d809a3b6a247cef1087a345c56e404d9de22eac1c783a101ce3bc433f804d091e07ac5fb8efd12c5123e35086b50fce20a41f689b314b62e7c003404d871e0e840738ef1087a27c44758b651a2e3c1c253853f130a1a8435a87e710520fb44e189b300d2001c5e0804d084a187c24784808f2702345858ef10cfe1e4c76d8c071c6a3b140188ecb017200da3c9c6e5011a1e4c4ab4bbb97a2333c43b49578cc60c8404e831f135e07ac43247938d6a1b940468ef10cfe0e8c1d0838f12ae1e4c407495796163bc41d0895717573be442049579362219463687e11d76027401b46e5811a19f4787886e811b198404686e510722eac4ab8cc1107d255e372895697573bc4585867f1012255c41f80311d8a3b2c5dd803692af19e461b89968dcb0234778867f0cf219dc372881312ae2eac5e9c97b10312eae11e8ef10cfe198c350831f185e36024abcbc50742255c71a46e5811a1b944248bab177325ec4274bab8d6a16045d3c663063e234c0f28eaf14e91b96585870501ce3bc433c8677178a1b945d2c0311d8a3b2c1f68b99173f275c5a0c0b5005e20ce0de81208dcb0e841d285811d5e1b32046cb0b1de219fc33e8677011a20dc40486e5106902362c08ef10cf219dc5cf8833174a023443485730ba62d02046c6a101192e965e283a11d56301a419c5731de219e433b8ba51065023631786f50c1a0232372c4a113f615cc07384e50cea1b942628d1312392e962508bc50ce92e7e778867d0cf619e433b8861173e321c78e8f0510e52e7e5e283a5074221cc61787e2966f003c33f87830f0e3bc4331831f13de021477c8784963f18242cd4b0b801e1e22453c8a713ad2bfe1b0822d069527ee21989fa86a708b41a94acd8d522c2a551c30d0cbd29be355853d0de5296e3568cd8947f10cc105859a9313039c4c4496b8bb6350a046c5730ba6385c4e886550cae25ac046849e93c308ac03449b5884616624d5c1bd00d1261625b831d0b1125ee3308cc091a327fc44b48a7860a06f4468489f811a195a01bc6ad006d21d605a80068edb08c42db474d96322cda383c22512f51be603281d28b572a7c50c455d807601a226fc3611b4d13760198d9f024a251400b826081db10045668248810b26143c3403795ca275a007c08509ba003c33d867f01da00dc568881706ba157201bc00f09ba03b433f80850cf2198c33b84df0df216ac33f8677010a003c07684dd1546137c33c86f90cc600dc6c687a08df31bfc26f86f910320e6c1d783b1100e1f5c3d083dd05f6227a37cc6ff18b503b633c874d10d602140078a6f06ba19dc52d822d1be620bc26e87070df203b23a6c679010a003c537835d0cee296c1168df3105e13743838ba50df30e645c587b68abb37346f588c9060e2ee201bc4ed038e2db2007c663001e00dc33d855d006e137452d8ad10a6e19dc27688e508821bec24b85668abb2df44334037801e198c01b855d0cfe16ae5be880e8abb00dc007855d09b90d1631783448abb2e7c5a942fd83ca0b7c1314037801e3bc401b8085045a18bc33b808509ba0bf41a2c5db0ab90bf633e82fc806f3bc40078085045a137401b8345087e176c31785b4868b18bc2ee86770b6619bc37d83448abb2e9c6a64345892e352c45389e100d10bf63318b7d10c103b633c867d10ea00de5cf84dc801f003c01b867b163d00de33c800f14b62b4426e8677178a19ec41e8ed3071e1bdc41583ed1371003e00780370cfe38d201bc679001e29bc4a484dc801f1374042867901ea19dc3b68ad3178a157401883ed001d00c618c80310e9a0e9440e4031982a20fa007cec51d96003c603853706321bcc31a8637114200c43a683a501963b9440e40319d963b1441f838f105a2e644eb838900a6) (ReplayFast.packedGroup 6 0x358c71687d5074e1e7a716ce2916ff0e8c3ce48eb822e002427b84410e2623ac08d811702ca31c4417c4f116fe20bc3fc48eb88821c4c34b86a713a6388c1f488eb000d38a61d082e5080123ae47580689c470d541c382d3046d37f600981649b731a541168c9101c20d6c6e84009909200244284dab87562b526d1c52318c90026323800901ce0d6c4ab8d5a9b330eac17c4bd38806068c5e987aa9b03145c2584d638802100c17281a30f39356e7418d0d815634326a7cb0108e91d1e3a3829f1b7a21bc60188289a9b039c3234d43906e148c69fc22d0d2a345e75484d099fb033c6324009909200244288cfd0c8d29861b0822d0d2a00fc2ee826905be29842004cff9ac6047a67ec361045a1a5451b4009801220c2671c10f0f210026004884899c306540d08722992f0e944274009801222244284c8796661f22636c3c919c531ae599884698bb10041728d550fc5222627b86479aaa211a004c3350012191c444880510061e7c61ac51907562bf2444cec5186a1f4c42f87b71112068c46a851914fe100c0bc848505c62b5c5144c358f4e301e73b884e97ef29945e9c8870f69191e004864717a620143f88ad30f3d2f4e02a8851108a13c45ddcb571773068c6cb881e96af1eb460187a295a70efc62346478012191c3fa497b85ca29fa323c6a700aa2114278843f0d961b342fc86470c76185430685b5042e25ec59187cd0f8a172c2c3497b8fba3c9c5ab838385ca092a02aca650f4d002602a800907062db44bd8c5d100925ee428884509e21db63a38afd103e0efc6cb854d15cd1d1e4398c0310590e0e3fa800900aa1f0c1ba83350e8e217c4358ad30ba20e0c3f682e503ce2a5c200824b033606ac1628a28870702e44bd8e5d000e014c5728e1102c6046c1c1474786ea1db4657884501722ee43ee82e503ce10240c9819b03560594023827100c21d1a5dcc0b912f6397457289d70ce21abc35884c9000e10bc23a476d8d2a301c2a783a5017225ec4d9800700a62b940b2810f0ed920be4178c350fa520be5dc884509e22e3c14fc7e318061f62004c05517ee20143e9886b01722eec417838f147a0a7c0048bd297ef01545dd8bf718bb1fc43fc84f1186f300c3fd4bf7977601545fb8c358f8e1efc2788c1598061f225fbcbbb00aa275442280b9053e00245e98b8f947a207a004c6950d4a1e3c0048a4302bd0a7e05c811b02ca011c54786cd17a617e417281e7053d2a3e05c81650d461a945c78a8f143211f421b4bd38d9a17e430a860d18be3c9c6354bc587421a9c0a28caf05ca079c2048401033606ac1db838704da341c14c4bc18c2a1b325ddc6a70d2a2f043c78bc502162eea5e2c957156200225e0c6a7022e046c5ddc15f0d9a04e44fb4bb98fda28f44174b7f96fe1eec62e87f096ff2dfc40f405580aa21425bfc69f077e2dee6cb8add0db52c2e4ea8ba70f8527561c7881e930315142754055895e14040738055022e02a405a813692af1a546d141378d2a2dec1a840559616046c09b8b7f095e140407380551cba344c1db854f110e100463c87d08a9f260440183a90fa901565a48695095e275428080e70a9e1abc3588055000d232610b82df0495230e3dd83a50fa1153e2a78bb31005153e7658ae5119104de585811b095e1404073869512ae04dc2bd82311a260edc5cf86750a9e135c2dd86210db2199434f87bf174a230a5cfc0050d4a38a40af454f931e08c42bd85010d2a19d425384d717e216b42dd863f0d9104de4ab8b0b023612bc28080e70d2a153c2548663013604dc097847502ca11fc02b80510d9a01a434c823306aa0edc36d898f08062b762a684b0931f263c3f883910fa9153e4ab8b0b023612bc280869515ba1f0c5cf854e97571854158454f974a3c9c5d387f70fe21a7c1df86db0806153c2234ba79e4e3b641898ccf10512e962b98675094e393256ecab315ba2e7e0038b8f8d4a1a8c02ac47500aa05924abc6b51616046c257850101ce1a543538e7f171e15ec4d989570cea084426b85d30b592e660cd8554971f1a9c0038e2b11912dfe5a48b6d99c200c44014b49910e213a59bc02f000d2c2e257850101ce002256ecadd0fee0e3c4104add895e35744c28add071e1fd256ec7f11b3220a2559cf030f75230e3f888c31051261670b860d086a006c53a40098d2a1e3c1a8834f023e08cc118898507ee018c0c38008930b0fac034802f00fa2614003418b8d4e1b22088c361045a1a541a8818b02222342546c8870f8d0e0e098869513ae01a41c1823306991e3e087878e93ab038409a879102bd272e2518bbe930b04d40ad497b81c2272a4b1c1e713dd255e11881e31a260e040af48eb837a38aa464c9d50f271a5411983e906a91e4608d878f837a250a3b6c11b12851c4e25480eb013627a46f04705895203ac766809a8dcb0d64116857b03e2388a331c6a319fd16b62bd876c89bf2b6c27181890306056a007c00f171d12fe4918125017a123e4a78006801f003c61a4411826a026a042c36106a101363898029889601d4014400f961619dc38280e709be003a01bc0e709e233f2007c7c3010a00dc778804d0cfe003c5a9878309ea07345b64085806e3bc41f1800f0cfa013437f86771b4a02141af81cd0831021637f84bf07c608f43c784750a6e26e437786ad0c6e232454680fa809b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c0738cfd08be299c2718df706aa085c2de85a69c4727bc12687be99fb00242cf86f90d2e1c14073835b0242064c0d881bd00d233f4003822f06aa0edc4a282d507d2100c1c7898f006218542ef82ad1a9a20a267ec69715b601a422a819319fa16046a6801d00a62c8c4a54d9d952e1f0a6a6c1e5129533f634b8adb08aa33f400e80530bbe1f3477a87e699fb004c2ef82111d8e0a345cd888118be365c158827510511be607386970882299c56d84e300ce018c0d88df702420d546ce80448013002442843f783021be41fb4b5b87260e3c3cf49e78ff60e8c3d649a1806626ac17781fd04520982004c00910911e46201840100ee0b8439b471393fe371225ac74713cd042e41b852316b500260048c6b0d2e042a03ecae7109d002603e8361001212d43f987130a42148c41b869701ce13c427b894f106a11046f080070f222682389c4b50e26033c07384d1106d1c4e25a87f316b613c4389883496b7133c41b471380fa0d8434b8713076e0d3a4d5c033016a1d1c4f3811e8e27002427b844100fa1b6c34f881d0e26268653287a48e270d8434b89a11d4a0fac034894f0e8e1e4455744b58e262d6c6a6871300fa00242208647096a26aa61bcc370a46211a61bccfd0db60efc61b4cfd8d3e30de268882496b713f44224aeb93c60c841d083a30d9a18543ce49ab89e21fe43d581a30746100c1db8ea4928f30dc3f84747807206f408f44b586c21a5c4a78ab109691c4e5ad871309ee251c4c3852319fa1d1a4c3c7fb1d8e21ca4a3c78f14ca3b923c7c79f1d8e1ed23a3c07d007e13dc1b0878f128e1d1c08f81b1037a261c1a489450bca09a23a3c03f06c22ac411285e504ce1c1c0f78746928f00fc1b089a1128e2ac408f81b11355251e4d08225128e0fac57580688f1f0d844a7878e8e272d6c257807d06c2002422085010d2e039c4a787130a4237841a78007076e1e447118ef18f3e3b9640183ab0a2e2bf2711cec517a51e4605a84b48e2701f41b084af0a021a5c073894f16b60024220879116da388c38984b10a2a145c77887b48f23039c34b8ea51e0a0edc0c9879115ce3b942aa4e2381ce0d842478f03077e20b43d18e230fe13c16073869706c22684752835107d601a41db822500722b9c08f880315623b145fb4f0395ce241c3da4b5b91122d6a4c3c98706953bf628b87a68f1f1e3c558811e96b7322c5ad4ef78da616925adc07d06c212bc28080e70d2e0d3c1a882d9044a0edc00484410e263bdc0038033023e064c0c08943128a0fdc03f86a71df22d6c3fb8a650f513be64008a650f652d6e25885170f3e100c75a87b10742252c2e08b5b0f393bde257850101ce0d8477b848f815202d434b848e9def12bc280844109693bc600383610066047c0c981bd036201a4114834b1ddf0edc2014edd9056307634f8c1c896b039c34b836106a21e3c389822519fd01f676e807d06b612d454a886a896b3b7443e807d06b63a643db8517096a02741964edd90922ccc76e4eeb9d321eaa76ec84700fa002476e4ee98a9a100a4bdc0ab017602fc003897512f61f82773c32d015602ec05f80070f5625d41d387e09dcb145c3da4edd8d2e0d6c0738c91069e0b6411b81d706553b6636a85a282170d6c196832b02163b6276dc7ad000e0e9c4ba87e29db332440eb8d5a9da7184471dcb9b05692ffe1a88bff069d388e1d28d8e8aa70b4c70541ad8d4e388a03ec07d106101e671d85550aa6308c03c81ac80fb01f44244ed18802100c17487369d9f1eac73b886880fb01f43fa41598a2a056203ec8510c8e13c4422885100fa3b364278ec7874a221a03ec07d10613aee0d8815a9d6b1834366407d909221446a6807d10913abe1d082e51c52079c54b8caf07920944755c0710e6d0eee34f8313071e365c1dd81690e6e0efc03b84009c472f14711407d80fa214271ac1dd1c45358e3fd87ad14ca218260acc150f7d34ce3348bc096f71fec43088250d3e2dea5e2c6a707120e1c09c82851aba11d2324c6490ff12d3e1d08c6d01b21cc43978d33169d2e7e1738408969f31b436e84030c4606ac1ef48eb87d20d2c169838680fb01f432348ad826a2d3a324cbc50fc105661e4852318ca155406c81ab0e5e301208ac60d0bbe165a03ec8eb001213dc22084f10d2e0d441a782d9046e01f402a81150f761f1c532879a822b1a9c00288ac80fb1a5c475835100120d3c16c823703be382c27b844100fa20bc1fb818f09d619c4726407d8d2e1e3c1a8834f05b21a9c4e9838b00d201f408a81590d961b343258649011d01f608f807d02c923ae3e18117001213dc220871309e223ac5cf80550d4e22b634b81dd076e0fac6b18279115a0e2a5cfc8eb0236045c00484f7088238d45cf882e9caf0efc40f4b9f8d2e395c5cf835503be393272bc6711d55393633a84a71cad2e7e34b8165173e393475783f7030e057a757cd870ce63aae2758ea993d2057a73fc61b18f9393615486cc9c6b1a5c72e86a703b607761aa81dd070d076e35389d30d2e0d0c1f4806903b6320c0af81391c6a05920edc6a70422076c33a84a702ca303c71ac05108e923ae00484f111d638d402ace4d1cb20efc3f88055104539660d18c470806394e43c87f09c9b1e7c02a87aa9c6b1a5c71a48ad93d222b409f4e358d4e388c1db87a70346343c6c087f89ac7) (ReplayFast.packedGroup 6 0x39c2508351000e077c4804463884e177c23147658df231aa08cc7650232022445648eb98061fc2456cc8b0f8e22b474c8ee712f61eaa456c6490ff120ce3d68edb000e068c4ba8a970fc51d96004859f01120564323415d87423a120acc69701ce34245ff8351069e11040028003045e075c1f580690aba0cac66f41198012022408c86f902ba211437c833501ea3a0c3fd880302b2396a0aec84506322ccc4c341198112002408c815d065a00243f88c030df21fea0aec32d0ff21be435387fb0a46134448380cf0f3e048c0d887648233022408c831900121be4599815c8233002404481188ecb049409188eb010601a208cc6f9190e1be435383190d6a171c5998d630232048c09480e1003e1d9477187e28ecb275c4d98b368df31a5c0738455824a048c0418942811302244184109979e1b32044c08906b6042422a86490ff21fc405c83bf1cb21e7a324c09d158e207a22ac10901120d6c00484550ff21fc460189af0ff51156084808908aa00c40048845135e1db22e1ce1f10511156084808900121154073829f982a21145dd829f12c6207a22ac1090112002422a87c7135e305222ac109011200242e38455108a0a7c4d78bba853f26c414f845f979e2f02084c35b02121fd222ec3a7152d042608487c283a701ec2ab410981120d6c00481d30212084422e859f04220274353845f0b860c84193866503ce1f7411f87ab0f5a02f405689a91d36001a2e1c6a7042202744f383a10746148c3ee87ab017a02b40038b97076e2baa22fc6a7013a1a5c22f832703ce170c0d18403076e08da11fc3270b8e29fc11f85a68b871a9c3b28c2f0f39117e1d083a30f3a1eac05e80ad0942001c272827913d20e2a108c0b91089074e0e980e718d5074e0e9821108bb3b143d384579b1e213a21dcae70806068c3da421183a600242e38455011231ac353859f0d2e1f744e18237076e0fac56d84410aba04840c9840307461eac250845283a702241ad843b0b3e002422b8c6b1cba1a5c37c81d306aa084471a44578a9e115c635445585ca079c77a845504a1115e34b87dd01db0b940f38ef501da11560c98b62835b1a5c37c81d3035910ee35389d306b6002421d86491cba270c03481bd024222b459b443b9362191a211c8030a9e221a044cc8b01110d0e3f5854f1d0902260448830854f20fc0188886846f1a9c71a4211846e19c435880670a8a13920e9c3eb07d201a42ae883281132ccc044884682bb2dec1df88248233064c0de8ef51b2e1f8c41286a713ad02261ad87f501ce1a5c1ad811906860a9c04483eb14960d52044c15d0422039c34b80090e0a3b1c53287b50f36108c090819303a63bd4044807f1dca1e72211ca650b3e039c34b800915b611042e18457006a1d9400385770b3108462cf80e70d2e002456d84410e0a07942e18210854f29942e3879a82bb039c34b835b0b3e00240ae8067054e110422f81210302060c0be84e50ce20d54705838d068712bc02a42a781ce1a5c257800914ce29a427189e91bee0d54705838d00a905761ad815d0d2e002438280e70b3e2b6c220845508be04840c981d3011201fc00e80070b7a12bc532879b00aa3bd42ef879d0f6209e4731415d8d2e002438280e70b3e0a9c03383430882117c0908193030205741aa81d7000d0d0e34b870501ce138c7118183001a0482153c69700121c14073859f15b6110422f82118242064c0e98065011201fc34b815d000e07640eb8355076e3b1c53284030f6a0e845d5879c82bb1a5c2cf8003046e0d541db81e514ca100c3cd8e2d1296082c3d8411999fa0d0c004859f0df210ec01a845d0076046410886970e0a039c153815c868710ec22e811904220fac0aec59f0d2e039c00f8ec716c2019c00486f9007600d41aa8217046e077c0ae84570b32212c187c5bf0b4d05762cf86f901ce1a5c5338a6909c6129c4f4815d08462c8c72687d103d62202153c0670d2e0edc1a1818f030e13942718673094e001c22d81e302ba0a9c13d8a5317cd0a9e1878289164617cc1534b6180ce0fac1aa8217046e26cc5e287eb0fa20b940f3824888bb00242cf86f9087600d408c82110d2e1c14073855d000e08bc1aa8d870ce63aa422e443b842200242cf86f90d2e1c14073835b095e04840c981b1037a01a45b08007045e0d546c386730aee1394290854508de10ec23684830aad2d8634b80690326365c5f88355042e0b341698b610f7e3c162e385a696c3064c7828b6116463c1c784c94b0f993c1e77a894b0fcd3c16215859d08da007423c81571e07384c4d34ee58c2a0ad25f8c193076e251416a83e90806263c5b0c05305550846004859f0df21a5c38280e703ca084400f80350b86388c22d800703ae0d541db83eb031e139425381e51d8e27bc3df882d0b8e38a412887d917e20b7c5b086589c47039c34b8a6709c6001c6fb81d706a9170e01a80e70d2e002456d855d08b6001c1178355076e0b3c16e83e9054f3b1c4f787bf105a38a43ec86150cb108462cf86f90d2e1c14073835b0242064c0d881bd00d207946cb86970422001c1178355076e0fa4201898f03ee252c41442118d2e006c009846d0906155c29084e50ce619c425382a70422275c0a18162854f165423c82a6884727bc71187bf0b8620a20aec5990b2e108c5c8805b02b933f6004859f0df2)) (q (ReplayFast.packedGroup 6 0x1acc23885ed086a357a3c7c6930ae6163426b86750cc61a9423a816508fa385a2c6c6930b191c4e09a8cd90ce2026a234cb3300120dac089811b022e11a43e7883d10e2219c40b84f7078a1104387871310fe1e3c334833103ca161c25885f90a2a1b34442478f896214540af888513d213ac198867103ca2b22389c71308020b943b6ca790fd11c4e1988a79041a07e43f48007072210444154469801211a426ec4dd09ee20443e487058b8e351226ec80d0f8a1c3c6a2446980120dac0898117088a140422084dd08d220243e0821d1c9e207420883310eca07944a5883a88d300241b584690e261db22e4c80f110e2062234c00906d61f0c2e4870508d219a41db877508220e1c19881d911e111a66a2840105ca11a23bac3c5077e201a26ec4dd10611d96479833089bb00243b2866d0662079426e8f090b9235144a5881489bb29e426e820d03f217246a287d7000e0e4404d8135100d1d9622284410e0a1d943b6c7cd0b8a32e23b2c0090e2717246a288150e0f32dc4a54705866208340fc858d8b1a001a1c1c21d070516362548dd70135137653c83310f7208340fc8391000e1efc208c4a9082111a653c87d688bf07b42c4423f9c12220a085c1ed064d00260048850819b0d84066810b047d033601980bf065e07c4017c8ff098900260178009019a0d84495803306c23702187cc8b025108fe05f832f1c0e222a0efc361021611a4499836103bd0026004802f06c20334085889b065506b610185e1065e02ec46e410b8156038409240cd909203340d6883f0fe6042c3d28ec51b1d042e017800902161a5c22f41ad805e00240d684dd0b1a211a042c22d0d2a02120d6c0cd0c8e00bc1b080090d2e039c37c823f08be253c220803f061e06b477887f8835b3b145fb8ece819b00bc1b08009035a033426e8d42819b00bc066810a861f248c6b640cd907a0d8400486970df208fc22f844106c21a5c073800906a2085c066830f107516be2eb8a3912cd1636291802f06c234fa0d6c009005e06b426e822d0d2a0d8442385231a2d1376116869506c2039c5398aff129e137400344df90ca1ffc53287b088bf0d8437c80a90b5d06b60d6869718d50fde01f84270bc611a20efc7071d6106b6635802f06c2117c07384df007e0d4410b83f7129e077c18781ac88bf00bc26f803f06c2002422f85af06c200fc22f88470a463194067894f10ea049222bc1ed12950fde017800908ae137c1fb8443109600fc1b085e30e0e11ac234842b000e0384093808b12850fde01f83610012039c37c894f019a1ec40ef87ff14ca21920efc0e70942248c01b40cd86c200fc073812714b20fdc4a280cd1b8a248c0ef40cd8bc60d8401f80e7024e1a9c7528943128a022c6e2826b08da03342c680950ce9137e01783610012110411f864688af00bc004845709be212a2d7c36101ce1be44a7887489bf0d8401f845f0bc61c1c00380b51ad21c4a22fc0e10152049222bc02f06c20024220823f08ae2ccc4374457805e0d840048457026e07fc2f0897f1ab22dd4019843488af00240178361088208fc19a80f508ae251c42385231dba211c2918c030fb22d3c61b44578bc20d846f386a713a601a44ff8039037a262c1358127040a294221dce61131d08fe0738d0882b33974003402f909200bc41841378172117a076c17509a1022628784ac805f1f0c0178089001203b405580b7017602fc0ac835b026e1ecc569882a82b30d6c0ac8137826e033c07388f7106505663d9886702b2241c291887081db00bc04480ed087608465b6823f169208443d3443b847e0d0c05c80bd015a1ed4426879f000e0e9457e8bc3076e3ba421d4343847e0d0c3c787aa868702d405483430ff2001c72e8422868721140edc09d1d8e2ac44d9834281db03b463541ad9df2219a076c02f01120024266869701da02e405e80ad0942001c0d681db053f39643d341db876e0efc5e1882a835b24042bd8801035a1eca076c02f013a3912017c02f0f85015610681f911fe131a017ce83005e01540a28e571cb101563d38c6b005e002402a8b6d169226bc4224055801226c4017805501ce1a5c00480ed0fe230ec3ea829f178103b601780550d2e002438280e7011203b44ea884d0fba0a7c0ed8ba5174d0a7e33886a509ca27a42a281b102bd076e4b0843d16ca137c6fb80531a26001a017c009005e0d6c3b2402f811200bc004823f1666076a11fc23f186a200a11fc3a308ad076e0d687fb1b0226bc3fc41ad834629941d18403076e213442288470d2a039c1aa890d094216bc480402f966600bc3d340ed874203b208ccdf7071100be3fa80890012046401786f9108d046642380090d2e039c382884d0f2606b407681191d8e26bc3f0877515ca001c03480530362059208cc79302321faa0d6c7930a9e04663ba800700a62d0403481311d7500be42386a713a61ad434b80e70e0a06b43c98069037a048401780071a2626cc0ed4089909220c445681190112002414f809d017e02e43b68b5712f6261c60a823f11d5261e4128ac70ff525ee1c98e528edb1a5c07384a11a3a0d3a14fc8ad02320224004829f135e0cb45b6876d0fe90a7e4568119095e022400489af065a0a7c4a348ad823202242cf800918d61a5c07384a106a20d3c5ff84e5045e382c1f589e90a8a1ac41c541df8d2e) (ReplayFast.packedGroup 6 0x1c1c38ec915e10fe65da884e827f0e1c09f838a80fb01f4323437f83460b0e1d5840282b711d43578118826f006c003407d80fa04dc0ad84a11a0a1fd214fc7eb072a1f62121c06507f1084e2e68cb8826f00241218137058620ba09bc243190e06ac1e281370423084c3d3413782b601f40d583c51c52084409b87e716463c02108c00910160f1414f800910160f147148319042202e4438424380120c6412182c30f7a230c3e883438d360f1457e8ee91b150b0e405884f078a1372121c07d0012056c4d882430f7a1e6c1e28212853f0e8c69b424382b601f400489b110160f1418c8e290422084e0d18d0e84230f143ce8867053d04fe0c3813e83b702ec44a41b18176307a0c0c6a7015204d466c838b04ea06040af4119826a37fc23a407d80fa20c208ac2bb057e328c19d40db83ea260a03ec8451b021e9c32387c3108a06c40d5815b022a046407a8705016e0f1403e852101b6084c42640db9e4e210c29383c5099a090c19d83390cca1b6406d8731004a0cc471b83de80fb0f1403e41198e0a0f144458119089a08442908212823302dc4458119058621740ed882085870f142e8824314f20d0a108c8851056076e1ca888682330f145738cd51b15045607a81ab0e0a06c405b83c502b604540ed84450232113429085270422084e21e821316c90846382882b13be033c18a870510fe0f1419881e504220dfc254809b05d204ac161444d878a362c4f186dd0d3e0cec19e86211056085c0678693087a2ad44b04119888a0f1407a8705016e1a9c4198331042210f408c8213819e1cb2108c1e510fe0dfc172844d0fd1076e1e280b703b61a4c10888590a9a20841098a4d13be14843ef80cf12ee13942548761800e17b610383308a9b02dc07a8833066207941bf82e50fbe11364bb8d1884233c9c10887610427362c34f881e84233c9c05b86a70662079436685f90b0e212a08ac0090e0a02dc1e28211022a222c4158a4d0ed9084605b83c514f2222c10983c50ba208441a18243896215342a58407048611321a1ce4f0fb20cc41728c4a842317441e289e30676205c25841db8e0a21320d8c6470bda06c43e387bb1d8e1f420d8c5ed035600241b5815b0686211438283c502b61e4c4268693087a1cb40678b6515b614840d88ae70246200c0ed82108f273c9c3fa8ec7199e22021a1c36b078a0d0c3fc84dd10d10d0e3fa83c51d8e38a469b8cd30fd600c40678e5d10660d0c003812300a6082c0d88ed28bdb1f0c0d583c502b61c142f6884d0d2610f439680cf16ca2584290867313c61b745b5833a8e5b1a4c19c833d042e19944f186d90a4218845f1411996ca25844f481188bdb06ac2f683c50f2517b638280090bda045442645ed8e0a0f1445685d10bda1a4c2b98eb50e5a1a6435386d90fe2174c3108c111c9d22b61e287f710b61a4c3964115887a1a4c2ea857308d20452445c0b70eca20ce054883282b7212443a815a91133434196415b82b6212243dc2e90342101a3fec2e5074e10020adc83102b61ff43cd8d810f8d21b605288aa8ffb056c00487fd0f4e21b41e2881907561722436cbd310730eac42747fd82b606ac1e287a70346101c17287dd03560f14623847f90ce207a1ddc4b1108906ae004880a82b7002407a8145035613c405c888910261f2c41c886d078a0eec43d8ae70b1a137429487e50ffa0cb408d811302b6209c1ca83cb1da1056e05c8c7f1cba081c0ad43bb911220e43e581ab09fa215c2e8814501ea11fc54987fd1d5e0eec3f28867104d222643a81aa905f1ef43e487d10a4620ba43ac4f10c8d21c675a8c0f0ce2286a433c6a7178111fe05c84fd02362a3c36681651d6a11fc3018f19107b005421b41ab8356212226ec3a51a6d06ae3e188310356002471241ab8356340426e483381c61042417c69b1b151376418888909ba211240bc44b088e090c2a8840689bb137476687f4830306041fc44dd89ba1e4e3fa8e2916161e3e353872f97821f7226ec4dd0a021a4c00485730ba6385c30689850b2e11dc6ae86990d4e1b64417862103ee2cfa396c57316a2085c2e989850b66357431086990db11376004872d088a13dc59984dd10e11cb63878009101617b66a2884c835706ac424415b82b6001a2c6c2e51a29135e09c815e88d316dc2d881d7142106ae0d5883083a701dc0e941ab8f8635540d5415b826a026c0ad86711cf1016e0b286cd08fe016a0d5c0091c4a06aa109c821149a1f7a0d5c46900120dac2c6880b0426211c089811701ea13dc4228caf0b3e100c0d58c6d08020b9426b8f2706621f7410381f50ec2001c39184110e5e30f441044d797de1b72109c213108d0dfe2e68407049609440cd81ab04323a02109c80b0226046c08b80f509ee084a137c1e90b11084e422833103ca3c9c2cf8319028a17b4109828d03ea135c2938761000e12a4208809b104204ac18a869f13be0f2c1bf80db0e5a09ba3b0c4b10a96111a26bcd8b0dba2b9c34f8cb3076a1d543b086248427084c2bd81d70fba0b942038add0d26362c36e86990c4219d426b85ba8bdb37f4198458d8b1a045c53c8331041a07e462e81130236045c20082e50fc2221c3c787ea8b1b045c53c8331041a07e42c687e307220ea441288730d4e3ad22c6c1130236045c27b86930ae61e3c2c684d7000e19d4208809b0a22))) (q (q (ReplayFast.packedGroup 6 0x922508c6b102b527a63d08795125e0cc24f3ccaf080605bc76849dd819e039c269887281d303a4097809a93a734946f4491f89fe00fc48f812501ce110a4e4c1c1016e04a24b9c92b0f5d1cf6221891e8e631c044b946d3807204a206cc33501b237746e387310e7a087a294c6d3099d036619a84cf09a614a406c49b389fe00fc2f181de93630cac49588f2935f13d434b80e70df2253c68646d38da6168a4d4c96703ca252c425491f8bca247a0d6c0070aee06b24cdc99b023d261e4378985929607941a049838756237a4b9c60d148225c24b3cc8b065d251e00b800692671f4400386a703b20e1a44cc8990f35249e34a8a808033002c00c8cca8f5f226c45c87b88e5b1ebc600872c9247069439047779c9e308436c44ab83f2272208cc1350eee377c04d80570ce212ac08c404790921b441fd84af0f4a011c3fa4907984e1ed2445c81906b21f42023c04703ca323200ac01508691dc671784748ed3037408040478da20fec25780468ebb0cb46c28c2c8eab0eac3bd83a917f60cb4036877e8e9f082c76947198c22197a2c5c4a901d6139214ec62112e5011e023829c88ff009c2e88250853b2ecc4274047808e2122136c35918b1069e61687a6829b1e6c3dc806d9cba30b2030c5f5050d011e0308901120e002423f84b10a2e0f1c1e483bf076e011c1fe82e705ca341c03687750f4617fc3df406f86b20cb2036c6a7070e1b3413685f90539011e28b828d077e0edc0d484090b16011c04e81a7020601b40a6877517b230b43df83591271011e1df83c5076e06a440f806b051a1a9c0a683870d9a0cc4023806f00da2e540ec85570202335c1438523019e019c0ea81650f421eb434b83548b17145c2c545ff86b226722c5c3c9078e1c7c38c83bf076e012440f814d8d4e0e1c366826d0299152e36586a719ed11fe03083bf07a311fc3ee425f86b23342030c0611dfa12c2030c90700c2222c48081a90806101c1e8825f052a141a12fc1a9080e0b7c11e87550db61b642938621057e1d244f58103013a1cbc35286a306620cb44f981fb04be1f7c23a848d0cb10f4648081a9080e100c4838061096208f41e882951116141e2c5884a87a306a420387550db61b64293854b057e1d244f5844880c301843e143b598721d22191c2e50b9d018648081a9028a241c3d28009117a101c17282e305d20c8c1da85210a461d541e886b50db2149c03087710e3e1da42ff43d19d6a303c33786710cd21a946a785070fbe215465d8eec876b1ad42ab84870eba1d6c3a7871f07a20ed2191c0090f4a240419181a9080e0b94491854b004e174422749238db61d5634c872e864706a420382e905c60b9445e81450d6a0c8c2aa855907be1c7c3aa875b076a121c34f81a9080e120c22280270a0e248c34f82e905c601843b8871f0ed20b9435a86d90bff212c31285ff1779248e29181a9080e0b7c30688470a4206a436c86210cb2174c2208f0d09c5241e3d287f491171834101888a920300243c445a5858a169247bc6210cb123c64eb83050e5123ae00f8264912b15d42cb48758c3e1b323d2c0090b93211436f878889d319c435886af1e15137e05d820d066501562138055143900260048850897702f449844238d3616e21a1c40300ee0afc611873680fb07bc113826480130024424407981560cba004c831001201f403c821186ce02fc199890b127222620d5c80b03030c441fc407980f21fd208eccc71a0501e603c81ab0012191c4d883c5042101e643a800980fa002408e8079101e20d44348c350f560d0c1d283a90ff2230c3f04079823a01f400484df030220fc25d80788303360432381811d9a1fd41b3842283033b340c044df9012206434d84df1b561e8226fc8191d8e1fbc44a80b7066607ec3eb83a90b9112ee15387f312423a2c3ed81fb0666027425d42a7862213a203cc4df107e145434d87a501ea0a9c4438bb11d960ebc2fc8e5d00f2148c41b8833000e014c0fe89270569230e1b381fb0681108e3fa81fb0666027405b8aab0f6906060c087b50f3a1a6c1d48cc08303108c46180b70666108c10081f1109e221c1d48181053d230e1b3842282b320cc0ac48ad8bf62ec244ac3671d8e1fba08ec831023a205c03e411d823a1fd22dcc3110ccd0c8e2938b98823b191c0d583c5023a0c8c6998bc10ce21a642dc461b80f61562191c1ab06460bf43ee432386223ad434c8666823b047403e832309bf24843c987f286470c8c03e882f023a1fd2191c1ab023a0f1403e84df102e0c8a26fc7f5096b0d9c68043238faa1db43cf431d86ce35420c0c833000d047642288310c8e13dc0d5811d00fa002430d818110860f1442584b1096e172c18e84030aa2111a0c0cbd5042e334c0678a6509ee0c4418c89ef0646027426f86b50f5220844d98181000e00cc0fe8cab0236277425a44df842e1ad444a85bd0b96207c26f82ff13660604003803303fa099244ac5891095186e30d81ff11171784688411d835601f43ee8831023a0bf61d08b2503da212a08ec11d074217841e28bd508022c9410b82fc823b0e8408e85e1078a2f542008b25042e0b7c5ac487183fe37d2417c36719a10bbe1778e30902f0d9c3c9c939065a381c449476d83461cb61d3840280fb01f442445b995ee16e203ec07d1061153667486da889b397433884a3094a) (ReplayFast.packedGroup 6 0x200a3bfc5bf0b9a172c42d8d610f8910e61e28b4f18b20ea41d584390f061dee3ba8c770fad10e662c83ab075210e4775878c88730efc1db8c5d0f0a1dfc3bd8e5d0f6230b402b896f0c2e10e40b24c59878a0edc3cb886910320d6c00c80cd18c12d3e1e28c59169e1e0c407877510321f5c6cc8c778f422b6e0e080b71c4e2b6a5a7cc5918ee1e345a787e098ef1e2462ec35b003203344b9482b90562fec3df4c59878a31746ed8c5912be206262cc3b718b20d6c0668dbd18c322145fd87d098bb257c4344c5980320d6c6ed4be78a622f9a625c1fb06e130f621385e304061664631857711dd30e6339857b130d30de2f7838a98430c545504c1f8c1e167260ac2031ce52a7e3578a9e981f1c7c3ad8488951f2a3c3334b798c1e16525a0c6b10ce92bbe3588a188eef1a143bb47a5801e1e92528c3a90fad26164c284c4943738bc3b88759149126ce06181648a9b1a7c2a689de933722e43f549879d8636da4c2cec319e525be248861718ed259e2f2896e918715d471944bb884e178c4a884bb18c52206219888091270ba45a04881817a132a43fc5730ba629d42ca85ad026d1cf627f8361007e3a94493873c9073177c01a842b1c191fa61db84d3174a033c36a8d2b069514a676c8ba481b3003c29480d88fcf19c435786b11432130a3d8cb830ee11d761428c830bee0b6c11c46e587f61b440d687c302222fdc6b380330dca29423aac3fb0da206b4341879b0eba247a341c695022208b46b38341807239c20d6c695016e02ac05d879b000e176c11686e503e2365473840cd909e1e2433c80470a9236640668755194e34043d9879d0d2a0d040f28f1313d9033633c87891b321a6c0238549035a1a0c06688288d071a6c33c8dbd0d062de434d80cd0f451a0e14f8c1f0fb106b66cc8679008e15240d687b110fe02dc0e086950666079461087e706830ea4172858d152e32bc1db83c91d56286c1a641ad9b3219e40238dbd035a36f419680b7015602ec3ce80070af608c40fa8aee835b1fa43d983411cba02dc0e08c14819b0efc1ca89e6803319e402387891072220400c87d10f6a02dc0e089c910ba17144ee899a80331e2441c8679008e167c2578893003206b43e14019907219e402380cd1102167c3e188c30d06110c00c896710b317142df885892cf19e402385491b8e1e9c4c38ba51db205ba449c789107222044b387551a0227b43cd85f90bc2080c5b684ab11260cba4b3c679008e247c3d380b7066608040f88e27000d247e3cd87cd016e07046de833315da1eba066c59f0cf21a6c3e88683088621cc00c885d0b8a14a200cc91f09fe179400c80cc9103167c33c8047095e22046cc87d1035b1a0c1018b6d08860cbc4d980ab035922066cc8c0f110120e64b38839130a1d566c28755120e3a0a4c2c7551309308672e8c1595da34624b3c5c7182a304433c8caf008e15246538d010f3a1ed4172858d152e0f24755825103ca259a4c2c881130a1ed260fc3bf13cd30566088c151a021ec260acd4d1761304633c8c110cca0fe2608c983109d303e6458d4d06651d063a0877298131a54116835497ff207c34f87328bff0efc3ba85ff0f452fee1ac892697ef0d6434a8da697e317d40f0857e97df36fc1ac832b065a24e400b8093000d02860fd83308133028425b4089813202225f1c0eb082124ce2ae8464905f1ebc199405b83821ad43dd80b700b6389c0b28331002624ca154c8790f3d090e05b833082d705ac61186650679016e35380b70d9a0594198815f00260aa4098824300b505ce1c983a712f61e143df882f0fb105c60b9817113c60cf25efc8ab1015135e04e84d697ab3a645a78bd882df100c200807702dd27a64f487a0819b00fc0664bd3875e35ca461c3a911851d36348874c8e4b1774392497b87f625ea4c4c1f71cfd077e34b8988819b03340ef4bc5847a392a461c3ab118524de3808936935f1c04730468386b626ba211c68308452f0e1d882f88dcb1a543724bbb8d2a35ba01bc4a1006d03ee11e80fa97630d6c19546618cc23bda1a9c69506a50d1634783448e4b13dc3924bab8dfa31825d3c35b12552e9634384ce973313f467d4b7b8d0e37724bdc14512f52db61b38e0696d713bc647498986be26225b1c5d31da92d860e48e18949f15dc5274b51801e2d422c5c6970b152d661fd8b6c94df1a3c53749918d2226424d1c69113452b363468acc8b5b1a542d6483d88fa20f25abc2d31d252d3e1ad89751ab505260a4840692e70d6c4b94b4999b22e5c74b800683b71a9c1ad8e83070e24ac0ed832a968306842044b3f833a343a4e4c4ff13912cde3c48b0b9ac2213257fc09d06612bde0fd87dc95e31a541a648c387f60e545b6829f11861e8a4e4c03f139125ce4b9832a95d71ed472e89071481279e4f386da95bb30240804adb9cba32b2569cab1148128de34b8a36916f0d6c3aac3ab07521d547418e9912560cac05d88b70f392b265c88596956b18540c54923832e248a549c31116f924de35a893717be1f7a21cc439036a006c5cd8a4894b31e6c3dc8a59029a2a043d74a8f993a32bc393872093d31f5c72e89e9151e0ca4358813902be07144d34a8f8f421f5c72e89e9040e0ca40038a819bbe015c0ad416f82de1cda534c1971901241e3da80af120d29660a68330948339747084a1b842e)) (q (ReplayFast.packedGroup 6 0x59e1df87750f9e1fc20acc3c5077e0edc0b387890a8e006441c8149035a05bc40f83c5076e13fc34d8847035e1f5c0ac87a0835f19e40738697165a0d5410b8f05109905be3de816f0f7d06b633c87890a8e1e9c26781c10a422e320b3c5470a92017c1df8167103d05be41c85df09fe1e6c3e480e70d2e20cc1aa80070aee075c2cb860f0c022f9c23a4167878a1e242a380191072177c6cc89ed0bf2059c0b787a10fde389c255800682df36643fa80cd06b61dea0b3c69b1b32052433c83c707921e2400c85470a921e9c33387c3096e070418d82e51dea2e3475585210492094426786d7042e1684423814d946a213208ac69b1b3204520a4c84f0292151c2a48d990681017e33c8d9900be2b9a0a4c789078a0edc33c880b06c23a9459b87e9108d045633c82ea80bf05bc02f879080b70d9c2f287b080332114425801904de151c368878902ce053408a814900b60b8c38088170efe0e3c2a5405b87f60a341d083910e02016c21d816b86ce24ac49c816b016e37420b5c8990655016e3cd805b0f7d052608a81ad04de00640b385470a92052433c8401080601dc0d7816b0cca2b8c39b42e38e022f843dc4149822a06b413785470a9219e4201816b0f2104560a6826f0032059c3c48547022a0e8c1d381730d4e1c040a48817116d05264ed87b8822b06b4137801902ce04540a6826f0032059c3c4854702921c0420181931326210a0a4c1490b82100a0a6c26f0032059c3c485471822213c1a183a9072a0e9417185cb06720fa43dd87b90f7e1e6c0a681c114810fa61d283a907d23172171c2e306850fa601f85e506ce27244b6879c8687213c2a48340835f01dc36c8c23057e06ba1a0c69b0cf22b9c36c83e9080108661d18802822b19e420084030342065408a8748835b006440541678a8e15240d681670682086437287dc8433173433c81e905ca092c2038251043205ac75543418e022f843eb8c3b1cc2201a0b3c80b0d12059a0d6cc111016213c2e6854905c606b219cc7a90fee208456d87de85c712c435d8584835b19e4657840302d63b420b3c6790b9a21ec0a482e302ce199460d833a82cf19e42e686d90db618943b9870d02ee306c19c401990961e2400c826f0a8e059c78788a7035a0d041d08937092e26543cd89670f390d061a0845f126d0d06200854903da0b8418f816f13c506b62e5870117c216240f687dc82cf1c042a485290d0606b43dd879f038226545f087f70faa059c4c786cf1c7e184c23a84d7096d059e1b086790802100c3c8834302ce308c400869f0d2a08b446883410fe106b636883fb06b63a640d689a90f6506b674c879b06b606b46dc46838a521ce4380868308060e9c45b47398e021cf4200840303261ce44c987548f2717943e1475586b61e4c3e2473d874e25ca39cc9730b83172c170804d19c114a638085cd0b822abc3808e990a521ea422f8e6117a917062e087fd0efd1b9630a87010d9d1a0e25b814b096105260a484008b831ff438085c108be0e4c2a545c18ffa24dc294c35b1d1e0caa22fc7010806064c4c944398bca19721a1c5c101b30a4c4a54019909630443c4867904de151c2a483fb01b2006401884011e1e14a4416869f06861b621f4c2bf02dd00663fa835b019a00641ad86e51099036660887890cf209bc2a3854908720c6478785290f6a1f440e0836101b2153c72e8ab115da001c01989dd023d03663e8840105be03642df85cb110a298442e40d98fa2070418c80d907d20fac034849d161a013c22f87ea81b31f441b08ea50e7a249c439885d01b22212294c6790d360e944af82eb8db2100420182bf00ee308c0d7c2eb0e7206ba21cc7f518221e242a3835b003203341ad84390a521ed444280b70d0514a61ad87548873247c3e8426f908a0f1440583bf103e212c2a383b7077e10e43c4885b0a5209bc415873d13e62654780879a932b1c044ca426f876e09bc05283a30e7a0c9c4f9c70117c22c8a137c3b7077e216c39e87bb1cce09bc3bfc701116d14a61db85470a5220ac3bf85470e0216240f68e3f0d9e18544f98e2f0f3920ae415879e8a53151c45387010cf20edc3bf85290f762abe13788b68a530edc1b08ea5124e1fec2948800916f2f843ea48a7814a12da42dc1db103d20ae38086cf1c5e184c71f8474887310e42a347cf877e0edc1ad80cd003220aa3bdc0190eab1d5442645478cf21b441fd8009008e1e3221cc439109503361ad8019019910e61db83fb0f121dec21c8b5918ba153c7628b83038239743b88ab114a510e63bd84390f1221141e283b70a8e1dd440c895f0fae36643d081c11cba2d2435786b1155d151e42d884f077e207c1db86d10e7a22dc6cc8ad30b7e17343e787b90f3638740e08e2f114e2e3423a867100ae27c40b081310a8d2b4e6cc83b70e7a1f745c18ccf0f36070472e8e2f155f11d402b896f02ca109455748b78d36260c569485b92be213a3bdc78918b22d3c1d483ab116e0f143bd47b1807e25b221cc84b07f610e43d88b590a9e376462e885b1d8931762a7828d16b2200c1d58ad28f6310e41e286790f62203440787ef1032172c34d8c5c8f63211421c87b1077e1e2440f884f0cf20edc3bf869b13062b4c62ec4b70cce0c6c2c44ad38faa1e7c42dc1c11cba2b4a3d8c3c5076e376c22f85cb0efe203222fcdbd08be) (q (ReplayFast.packedGroup 6 0x90e34e83950d2212bc07a86fb05a626e437686eb1b4a14843158c670d7e17e41758409032603ec5e6850304861eb43cd826d18c9090e0c9849d1a92018c23a87c900a2090a175c49d0df60b7c32f84af05d607143d342eb81f62f343c9850285af1a4437685210a76319403480cf19b90b4e37d86ed0dd614ec4b242b78d3a1cca150c24704df0ee44054247803a207a121c9ff05d50776286891282ab03042f6401d97660072066c09d01f9007606683a907560edc023801d0d5a0a8443e87ed0f6e228472e8275070a055409a8760803b03341d483ab076e011c1c3801d10fa1fb43db8b9704fa09d47178cd9000e11d44508246803b0edc06683ab07fe0ff413787a7070e0e241d483ab1c5e336409881dd0fca204c5cb827d04ea01a43488c95000e11d40278a79040e0ccc1ac87cb17a231d400f8027003a109442b41dd99b238bc1c383a90756011c07a81dd172e09f413a824313ae013c45082d68487228415b41dd870e0e243eb8243099a2aec4c882d311420772137c0cd07561e9c1db826f01ea0cd41c4815519b20d0a137c3b704de03321a1c3fb065a0cc444d837084df3364717838707521f745cb827d04dd07761c4813119b207743eb42d797da001a15bc475125e294a066c047019a065e3568850819b03340d2819706ea0edc02382d70cfa223c51482b7008e21440ce87a7071204c466c80f5099a2aec0c9880b03bb1a440ee800700d2030471543419916059216bc0cd035206740c983b7008e21243d38851108e38bc1c4838702621a3c29b86f305ae17cc23a8069096e014452a42a18d5a1abc35887ed0f6e11d472e8057148205840498c2684df11d4003824780ae2fb20acc6ad1c5e33643758387095a2bcc0f08674819b056420480cd008e0b9c1728247096209bc1ba83b7145205d40bc8c65054109be34c86ad0d7e1f4c40d85fb04dd0a8628a81ae84df305444141af909206bc4284247876e0f0c25882e70e1a1d9c0238515109214b4428874b0d5a06be0d78846819b366c06642458a3612c2066c0cd02b30af420440cd896e0edc06683c302ea05e402380f5081231940808d3d04de02741fd8159048a091c2c4824314f221bc4418c9b10ee1ab44dc41598f3605643e581c5076909be04e824303f60ccc1ac880a84871fb43f287e30d5a06be37d89b8819b033404e8375008e0fec07a840914520cd43a4823d06e20cb2066c09d076e011c1fd80f500d603340ac82e9081105663cd87d30f721ab452d89d70f5e0ef2066c09d014302843ee404787d206b4066867902b2100c0cb8193080201dc02384af01ea1a6c36c82bf01f612dc04e87491b7a212c3e1867904060cbc1ac8bfe82b3395c023c1ad02b2213c0668679008e100c0cb819d0326100403b82df0d3627b436c85f9057e12dc3d3809d02ca057c09a81af04861f7417287c28487036c63841af835e36f44e2884a835f08f43a44047835a0f140ac82a1013208f40238819111601bc49c8906808f011c15083c51b7a212c60a880a808f02640ac82a1078a0edc066804703260d0c4f685f90fba322c0fd82ff035e0ccc39483590f41011e04c867902b20a8411e83c707920f141db80cd008e102425b82df0e920274035807304de04044f680cf0bf206bc3ce87d704860d6441741af83f60ccc15a82ad06b206bc13a89b70f410a861508341032602641f48dbd0f4e212c25b809d0662057c10681f91c1d0fa60ac884e868303346ce42a182b20dd404c83b70682064c1a180cd0d360c6425b809d05420ed63cd87b91c5e2e0c620434395d61faa1a0c0cd01320edc1a08c9d0f3638bc52c4341819a19e4023815901320edc20482df096e0274137869b078e0f243a4831906ea0a861e483c50cf22a3a137c7b50fd60d045c1826f012e0a821a0c7b50fd6090c5c182a19172286a0acc0cd0cf2011c0ac82a106820d0c61487f486871fc43728a2f0fb207940f6873110510d0606686790542056404c85ff0802011c11e840300ee065c2a4834105c21ad449187510a3a12c21a0c6e50fb21a7c1da4339980a29a45cf4159819a19e402384af05421b9435a80f5067205643df43398d6a056435a87d91d222a5a0acc3bf1d22100a066c0990cf2011c0668159109d0bae01e808e82b30564171c395103d05660ac82a18cf226bc023415982b2213a10cc6af186d05660ac83a90fb905660ac87a6835f08641c24159835e181430b8158853f01cc3a44159935a39740ac81ac84df0e1413a8331114239ea0d7ce5d035a06bc72e81598cf2011c74e8007015e0562124c16302be015c0278f02848702bc38941af826204d40d7421985420cc20d7c00700a6081c71d41ad895e03d40b7c5c90fe9059e1d5821882b329046ef81c5134e015c5084149853e04ce1d489c0802b11f400a405f80be151c066c701132d017e4278d9900be06b402f8159019904565cd87dc819b210c1e383c90a8e15242e8844700ea303a02fc05f02921e2400c85470a921e6c3dc81c1022a0edc1df87bf1cba2e0c717847512de11f421880070152059202fcd990a8e152402f87890a8e15240ac81490f8604cc0b383c500321fd406687a11c4e23cc121413383ce0f1c1e482e508123aac099825082b31e242a3815902dd06b634d86790a8e15244f3416f8cf22b9c201852103262e320accd9902b1) (ReplayFast.packedGroup 6 0x128434784cd0da2207c1ef851d0fea1ab43b182910a5e212c6b7821882b31bec0f088bd0e5a100c062819306fa056441341e18df60edc0f081a918020a8421d41e187720edc37d84a10d1e03d440f86ad0cea121c277826f082223ec26d838d0de607842fa8633050d09be34784d904de1102208c3b9103e128434784eb0a42212469087a7018a236c208889a890f128424380cf1a5e03f2243c6d1034a19fc1a282430a3a1a3c4868487109a110426a85a28a3b38e431344d5987a16fc42544878d1e12843568c390ce9011e427880b008e0772121c3c318f507764488846834b06945cf4047808e07742a7868f0fba0cec1dc85a1076e1bac37686210c5e14841de8219878619fc1a28409109a0b9c42485570e3e168c3ad85c5090d0776023849303ba1f72030c79d0cea236c0f8889b026a296c1c583ef00c107761d481dd032606a4600837d104e03140acc15911b5077633f83a909421a3c204840305be0edc1dc881f0d5a1bac37686210c5e18ac29e8475109a086407e809d0ef2168c356868f0dd618ac376853d08ea16f454181dc84331a3c35683b70dd6188412141dd8d5a1a3c375862b0dda14f423a862f094219d42de821903ba15fc10184d483bb00140f081dd071913562d58c1e84331a3c35686eb0c5618bc2508675043222bc46d4219818a12843478219098a25a45d640478926011c19bc33710150df634e83150772231a1a2c3c105c2345219bcb53111e211a150c2a111b5011e2768537094224b4347804706fa0cdc2b3817f088212744f083448927007442243b58c1e197a1c0c60911290df62768b3c868317940ff842716e90b8e29084d485a728645bc429583e6098a148c1ed1649086646d86ad11e607e42528a5b026a2a7c1f782870715011e2768c56803b011c00e885083f71f6412f87be82ab38f400340c18f36097c3ce408181022dfc3ea4081874e0e843cf401d9df6213c00e86ad0101007600e884f00a20eac3d3401d803a213c040c2e300a100760288c97003901b614882950b0d00763fa8081003a055472e83fb01ea0304036832d06e20fb456c406d80da0072060c1551cba07ec3ca8006803b014400e868f0d2203044488218803b01444df83fb01ea0d046458331065a0dc419a83ed0ede076457986f30a4206a400e84071a7a31e4169434199160cc444d813519b226ec175c16300fe057a10cca511031020604082eb00a20514348821900a21a3c0608677111d020637d808082b3057c10081f11c1d02061a082eb028a014425780f502b20fbc1f688a11376020428184990ada1484060874b04330df41d48818818321cc1d487e2810326ec1f788a10ad61b8429986e70926020423a816502c2086406080af0702327c003434193720fbc29b88a1137615b40408340843317ac10c80890ce90146023885100a206741da43fd86220c4c40343b5803a100a028c0510a8d0cee45e884880a3011c4a48050835b00f4233405180a206b219bc6fb17410bae72e8155000e02bc5768a5b07de228216bc60f0bbe1952028c051109d0b4e445899d0fa10146175852d05a621243d386fb00a20ff42908d4880a31a4400e8403032613342578da5066e0cec25784cd0d220cdc6d282d70dd6018c02886f085a714b442487a70df60b4a1a1c3590f850b4e25780f505a60fcc1da834287fb0fcc1a1c34316310ed61f683f30d2214dc45083b501f61f221dac35900de24445f48c2685a71a446d282d30dde0ff437842d38d22369425785370a760cdc19d86eb05a618ac0e2805108e90cee35483b508e90cde34886ad0ede33640ac8279066d01460288be485d70bac19d437d8fae1e844f485288677213c28e880b062a1a7400e867f079a0cec1be837b08021afc15d828f0e69147628e85a18d5a207a28ec81f0a3a1bec2a3c8490a5b007445e45299cba05545f5451d8f4e007420181a91092211c00e840303261a3c29b8eb90dd218ac6348474803b011c00e885089af0c4440544ad8dea2f8222fc373069d10ee41383b9102510961988c4b06590ffe100833087d30ee440c42eb9122202a00ec2eb00390ef60d48848866f055400342eb808e2a2c77f401d803a213a150ca5b113509be31786f2803b1b7c00e424782da313a00ec01d0fe9090e19b85a8803b0a8400e82eb048d00761378243076e1aa4355801d08ea10941ff83b518ce1e9a1dac491084a0e541da86fb0d521a64334866f095e03d41fe85210a761b8c1de8355019e31943e480fb03261afc2fc865b05be10221dec491148a0ef41f48b01087603ec45082cd11c6196a21dc7b912ba1f321dac6a90d561a6425783fb01ea0d646e686bf0bf210ec44e86fb0dde0ed42b685671a5a074416885030bca2f2a21dc53b0dc627fc58843ff8d521aac23a8d9b07fe1e9a212c6fb0d521a6433486b5095e03d44528425104a260c3d183fd0a4214ec63280cf06aa0d3c522835907d21efc0a487d901f6064c54b4425914a0ffc6cd87a284df090c00e83b704de1092218cb9b0cb5109637d8699100e22944c187a307fe20943a5852107f90ffe37d853707fb12441da43e98c2e2e6c72443bd8922140c2b888a1059a08cc723865b0c1e179a1dac6ef0ada18cc4504343914222ea121c2430543011c4284243803a0edc150824704860bae34e8395196a1b02136cbfb1099)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e434b81191dea2f4c14987c310960c9c2f0809d1b922f8c2748ebf000d04663ee8e5d02322e0c717800708ea014c71e89bf117629243e184ef0906082c793844710851e6635a8ec5001e002442487a71aee363c3cc49bf9cba0464764800693730c4c18f49b7884e13f449845ed818e17b24d9c36503611f5e37e87d6821b235c114810d12811c6e38d877a916b0bec45a42eb85d6269c0af49af81c2268a4d4c5e51b5d26761ac832e932b1a546f9499386ae0cba133c22704cd264618a84d48da7072436947d79756105c0e4898c80ab13f402a47af9b661ebc4fc87d6859b0b3411a498183921e724bcc35b12822d8446b8b29157a047a4b9c3af12bd25be6b888d292db0b2431344bb884e12ec1fb81f3040a110c00384a1015a131a4b5c3af052125a61b48ae0897b109c63184bd0991259e346862f0dd525962b9867492c3078405980548e631cc40dbc1b713f125761b28bc48e2f081c38b4957887a038a4a4c60d0f65137e1ad84de927713c437c49378c5e1ba2497c4ef0f21153627e854c925b235c09349278af6248e34a8674923f027450f44bf897e11046bc491386260e6418f490f87b60e22398c0491aea105a38dcba310f91c461f1873082170eb4085404986be3062015c02b00921c6c388440d86d2103449e890d81ca0d2a2fac3a10812079c2fa432587320c92483c0d513bd23f605f872882ff1064166817f144923b66c1800691a30c1c586413f800a09e472e813e919b07b45de48cb8a321b0a463c3ad1d0922ee2178480917313bc27048af813e33b21c1c5c70705228634b8a6701ce13d44c041ad8bca126c0d6489d813e1b7e1d888aa8b3f167c36f48998b3e2fc2426caf1109917ce2f9884c887710ec426426784ce21320f0c1e110991dde3bb884c912f35ac426489598722132447ca0d1099222e604884c8ebb167c3ae487f90fe2132442cde31099220e5fb884c90fb249c426487b99d6213202ac055109901f603e884c8223044442642378b3e08da2d7c5af109921de2cf8e3488d311a4426485b96d6213242bc9571099198e331884c86a70d4c42648398b3e2b42419c8fd109920be4b5884c90572b3442648279776213240dcd1f109916b62d6884c8e4b1c944264085810a2132409c59f1cbd154e2cf855290032d9442647ed96c621323f5ca2710991fa670e884c8fcb2f5c42647e393e221323efccbb10991f6651d884c8faf27d442647d393a221323e7c97910991f2e689884c8f6729d442647b19c2e21323d7cd4b10991e8657d884c8f3b324c426479b982621323cacca910991c3e2cf870e8f272874426479192c22132119c233109908ae115884c844f089c42642318462213221ec43d109918c6318884c8c6f18dc42646358c6a2132314c629109915ee2bd884c845b08b4426468d8d1a2132349c6931099176e2ed884c8baf175c42645dd8bba21322f3c59f0bcd1a5634a884c8bab175442645d98bb221323bfc59f119908e62cf82388477167c11d45bb8b7621322dac5b5109916ce2d9884c8b6f16dc42645b18b622132317c62f109915fe2cf857e8af315e442645738ae62132221c59f088518e62cf86388883167c220477b912e21322e9c5d310991dbe30086548ecf0c242f0865e8ec7106c20c82fb06dd1d861048575163d1d6e068819901f9024e04985ea8eaf17d4204475591c2001a3a5c35f082a0b7c54e80e5023e2aa41a5473d87ae0e1a087c8d7021e25021fbc4fd07ed1ce601f836904d5123e073848e8e6f13dc58b4735883e106418083da8e670c4c79145c186d21702398c6fd14561d32396c0331b850a56112829482af232c1ea827502ae0ac2394c4a109e21312328c6fd0606194238fc60d0e331c0c367471781760cc2389c7170ee51bce37a890e8de3177c4e6413d827a11d2328c41b119618cc32b865b0dde14842418651168e155a372c5f917011b8e48588b912ea1b8647683328dbf076c3538dbf070e2fbc2a9829a8daf107c20c83e112791a264a088d7023d1a0e06780fe8cef17ec2c2462586760dfa309c36101c21d1c3a6428b953a01a4027828b18e5017e02989b280a3014402f45ff972231f22fac401049609440b682c51d55099e01f85dd04cd17ce2b98a56897f00fc27883610d2e039c25f45eb8a1a2a22273c2051bc9038e25480e309cd170620f841703920f6a2d5cd9f1b4116860e4841e849304e4124456d87fa0c7a2a6c4bb0bc6285c49d45478a8e2dc4589454790060e7c3cf452f801e19f43fd452d884e34a42cd4529926a11d226dc3cf0a99136616a85f689ab1a7433344938d5e2bba243c49b0cb910ee3498e6c88230c4c0f683d9872e0c7a1eac8cb04ea0f621dec1a3074e10221cacdbb0b350a161428386823302c408c438d81660cc21bec5e10e310dee0d4855502f20f7c3ab87630a5e19f41be839506f50df61ef87570d821a741bdc88f07a90cee0d483ab0a322bf46a082bd15ae34842ac817900f60f7c51487631dc10a86264813706610a3e7018124834b0b9c0d242878e8e01a2137c5fb0b9a2f7210cc3591c0907864798a1c834b1a741bd816908021afc15c828f0e9105660e588d70011052633e85c50b4d01861ab834c808f202c0ee84930d1e128402381490a9e0ea41d586ad00c1011e3ee8493008e1bec0ac83bd06760f0c1e083b9034a) (ReplayFast.packedGroup 6 0x179438d47198e6a105c0e783da89c71a5438c42eb8d6204e4175414d89fe039c0a6843d09c608cc42447b181ce0d7c0e6812700762ca4531476f8a1a151239dc8c310c51a86251888c8b2318a43b7447d839e0c3420d44698d1a24da1ecc69309421cea154c0bf12ed04b644a843a80e704b42c88a8b0d4e355c154807303f207cc0fb83d9103a1f6c3f98a3d0f810f664c780510ff2208c3e389630fc10aa65458d57025a07942c886a704160834154898f00a21fe44f78822855320743ed83d90fe504be0708c9080e7355c4188a8b025a164435388c5055201cc10484690cf2014400e8bd90f123a645ff40738d461a945458475000e23143538591025a0aa4039823d0cf21a8434c86710cde1fc43fc820f077e014400e8b0116b61e2422080571562058c0b286450db604bc0e087ef0a4622ea154c2a90ff223443dd42a9840608243df87c70f720e4402840738d461a9423a8073132e04b41048a8b047a2fd43cd85910d421a9435386690ce219bc2e987b10b8611f41548469904630ec3f042a980a200745ec8789185a2fa474c816302ca046c2348a43025e10fc2a288f880e72a2c35186a51aae11d42c886a10d4e1a64334866f0fe21fe4028801d0ba61ec44bd82a90f1211f44cb8ab10b86058c0b28073180604bc3f787fb0a8a338c59d48e780a22112462ca8b063204b40f285910d4e23144f788230f7e234602881ff131d231618c823d041e00245f048bb91421fea3eac4910ae100160008005041d1c7e43d822d14e610fa38cc22d10650f6618983d88daf2ca4710464f86ee1b3a30cc1cf165104b66ab812d0d4a1a8c32784750fe6186400486ce8c9f16440968a8b0d4a1a8c353866f0c1a165c422805112f6263c4cb82a90c9e310a096c331133218642c886a70d6a0cac36786d714fa0d94209812c8daf2a2c33789990c32165c367871f0e3229dc2c886a70dae25c43e0471f8cde1c642c889710f8d1c6604e84b70e311b5e00e80510f1202dc36b8bd88e3326643378619151616442cb832b0d4e1b3c4ae8a77104620d41df8a4d0fc21b5e32782b48b231a94351866f143233bc45d86a30d4a2864353867103ca231426488d10b221efc3dd83130e3e1f04559831e8b231a8c3528a19118a19c426488d10faa1b5c2c8871891a307e448447d58d461a9450c8671099220c404e81e50d4e1f54193898f10f202c451147d58d461a9450c86710992231454586a70fe230ec3ea8989000e348c056879f181a1e02462c671002e132236bc6a30d4a286436b48bb8d461a9450c866f0bc222ea064c145019122ee48a85948daf19bc473859480931b5c024450b89321192284c5090a15143e28785110ce9050e2888142917317844624867803a1e2203cc20300f1212627b853900d2157424c846a8f4b13bc44a4799839a048a08ec4a102391dde24885668ee313e44b047518baa15cc4e6473b887a22e2398c56b0116159a38dc4970cbd1c262b385710306073c03489f90c621972380c4ff039a15c2267c681099d1bfe1fd8cb08df70fec74f42d388de0b4a0b8c68502e104361b4810c8def0da438d44bb89fa12ea36bc35f0e611b4e1d48e7c82d708f40b5415b8bca056a362c3690da5198e27b89568ca70724468448d86ba1b5a16bc48d05ad0a461d0829082b301940ac454786ea151a321c5e116d1002638180088a93152438445018a9214020eac54903a914162a48504893f152424f45458a9215122a1c5490a8515062a485408adf15bc42445698ad221222b5c56b1091159e2b388488ae315c442441cb839621220e7c1cf109106d60da8848837306e442441bb83762122298c531109107360e6884889db13b442445658aca212227ac4f5109113ce279884889ff13fc424455b8ab621222b1c5631091127624e88488abf157c42445618ac2212224cc4991091125e24b88488a7314e4424453b8a76212229ac535109114ce29988488a6f14dc424449189222122245c48b1091181e37d88488383070442441c5838a212227dc4fb1091170e38088488b831bdc42445a98dfe21220e3c1c7109113e627c88488a3f17340f5851e80131bd438080088a97181c4e6451f97b61b1a226c6190f3510be38183090b810dce184841a86731a4c21e85b682b70c244b441558f4e11cc23887dd1cba056c302815482333974226898480e70f3c3bb40099062214400481190632213c039808110ce21e2039c00910921e640d4800f18da22f420482bd078a1e9c63588af013e1334081807301b9002608c8009109d0ac606186711c2610bc264400990a221243cc81a9001e1e946cb833900120e8445e83b7078a31ac40f880b09421a5c3538d5d0cc61dc2004c3390f4a212400780090f3206a46cb83190fba219c2a58bc10cde19a435186a50d8a11d402b82b105be0bfc3278b9b0c86194c20383730b6212041db87751712108421f43398f4a212400780090f3206a46cb814502320ce43ee88670a962f0433786a30d4a1b1423a82b105fe193c3df82d30b850ac602b8a85056222fc0ec806500ce075402f8cf302c90ce60d4800f003a0e8477a8c6d117a102415e83c505ce0ce4390873b0ea2087c28f85a90daa15523ccc00f1201046600780090f121e94424800f001220c41d281a908120b7c45e83b70f3221446128c6b078a399440f84a11016)) (q (ReplayFast.packedGroup 6 0x145c074884701020564278805101ce1a5c0b584eb120a21420b5c84702b213c4254869706c2039c4a7800716da28dc11489ab006604340a083b701d2020420181930346047c3d5879f013a01444288ac713461e8a0acc84702b205040c980e902b7020477741598282211c0738361024e00fc01c8a37045208b40ad8068821b0504423869701ce0d8427a8a37045208b40ac894300d204340adc18f08822e120acc0390396049a0a0cea5108d03a6006883081830d8437c84f501ce12a4074809b1bc2061c286876f13460502040c81701021a5c073800d06c21fcc00780c1103a3a944d18de706a20fac1168069097e00e40ac88351916047a060c08106c21a5c073894f001a0dd41cb887902d61f6a040c3610d2e039c4a7808106ea0e4c1c880c116b605ac4c740c1847a12d4060408181ce0d8407a823d02b6020418e8a95003221444d181fa81030d8434b80e7129e02043f8898f108205ae0f789a1000d02061b0869701ce253c07a8ea51346379c1a883eb00d208b401c84bf010205ac1d28200810305141d18081100a25fc00c42018d2e0d840738351045a12fc75283eb1bce01a401c89a3129e05ac0078159023e08043da87ab0f6e1a9c004857a84030d84247416b8f3e2ac43a3415b86c21a5c073894f051a0e9c0b5898f0102379c4aa8ab1050d051e6cb815b028e2b1a0ebca651089043e0eb810e83df0d8451b84a9045203a20ebc361007221444d7864901c20d84348834f076e26bc309811f1082281a0adc69f077e3122087c74d10a101760198dca802700244cb401186c208940f98ba9052a0b2c4ff82ff01ca0d2c1f588c3051100361a98011002600fc00681f310b20d4c0098257019e039c008800d03e6094a006c0110026095c070800d000d004e008836100ba004c073869714e60bd44a789468027004408781ef01c209644a38259021e07bc0708011160e043c1b08129037e096400981d703de0384067805d06a600440f2815b0e22001c100823f0ff629943d64259802207cc08781ef019e01741b0825d127a09a42de835304a719ec0f284d30b1221ba11fc25311a208fa129cda310bd075e087801306c20734187410f80ba004c257815b0a0226c202ec3610022094c02e83470452235c20a405d8452235c112801305ea027402e848d021e2ac438183d7027626c40eb8b71110d075e00881e50f6a096c416413b87c62142087c011002e089455888a107ae1fc44d887030a8e330c401405d802208a446b813a80270d8402e893f11ae075c0878013000e16bc07087f905ea027405487ab064a09641a54325802207941eb825b10450966008813b84a61bda009c05d021e24fc46b801106a60d8400d801700260bd42bf80e501ce24f4034844304d204ec1a38a2b0ac206b4280410f83ae24fc46b801106c2096400b82f501ca24f4087826883af00441b081d7131624f412ec3e112190966206800680bb179402e41ef86c20c9202ec01104b209741a983610c9a1a2402e801700260bd438880e710d6218446881cd138204a4594873516190176008825904ba0d4c1b0800703de28dc430871110d623440e689c119422ca45c5849d00ba194a344c35306c2038453989bd10c221ac46889b08c9b19341a984411af2211c34484fb039a004412e83611382328459486c5893a15c2344c8d106a51936388885088df0b1c313440d81c202b417a4325928224b217ac3610d11096e189832484af00441b0825700722ca41a5405d88de0172086c03f09fe049a008c011091a0bd4086410f868e1052008c011081a08a446b8361021e049c12d8b388023043c20682290afe235c112836101c20394083893d00d2001c13580110c9a04ea2bfc8d706c21b145048122881b0d84206826100722ca40868414869300e46be410f994227841a9810f06c20c244e687d716520f8401c826104d608941a383490bc2193408f8b0d002224742bf48a18b5e001a2bfc4410a02001c04a8de1114211cc2bf850893c30d8418489a88def0d8420a435386a61bda48fc91f064d12f62f184bc93bf23fc4c241b9839606e4034497b803a12bc5458073003115ee00e84af003201442c083a118be1b2215dc2bb0e910ce62bd82270671200619c8801042e033c4bd49dd89f2276e24b857088df11bc2488a911cd10dce650837293a313ec47049cd86d21ffe184841485eb0bd446b43f78ff21e043dd87f707ee1ffa4e4c4cd0cfe31aa4e0cca1039a10724dfc009156922a61ae8377091a22a40dd893d082d26c61ae83091362328420b49b1994222a24cac35d045a265221ac49108692666308882e93130ec4582492b925606c44bec975000d25ee0078ac492f3178c4a849718d2e2ca45988dea8e6b328439a49398bf61b0a485c20311851b86485893911361b824b4cca11429258e5d284d316f6168c03a8177058e14724b0c5e5092e11b22d7c0ab01c225e2074c0e101521d1c074806880f30d9c03c4085810a03842d7495d8b8a168a4abc1c500d124de1b289b088ef165423b8654922b14cc23449058a42241429b4901874e29aa468c523099d22a659481cf09190e761ce88a8918b0ad4156807f12f922ee1d58a6a912b06ec0e78068825f1a5409748638bf62ef2235c49708d5212624e856e8fc308742e3867b0b4d1ee6032849e8e6b12742b18b4c8e37) (ReplayFast.packedGroup 6 0x1f7243cc9bf0fb921d646287dc8e2f1c5c3ee41b183621f72438c9b30fb917b62f687dc90d722e43ee413f827e1f7242fc9a50fb9216645a87dc800b0a34002407d80fa1f723f2c7e50fb9055e0ab87dc8fd31fa43ee46ff8dfe1f723efc7df0fb91fb63f687dc905f20bc3ee47638ec61f7202fc05f0fb91d2e3a587dc85170a2c3ee46518ca21f72124c2490fb90f561ea87dc8a7314e43ee437d86fa1f72023c28d008d109621287dc85df0bbc3ee438187021f72321c6430fb912b625687dc86830d043ee405b80b61f72420cac90fb920d647887dc902f21d43ee474f8e9e1f7212fc25f0fb9153e146854e900b0a34765461d8c3a1f723ecc7d90fb91fae72e87dc8fb729e43ee47598eb21f723ebce550fb91f4e5db87dc8f6f2e5c3ee47b5949e1f723d7cd590fb91eb61468cd68f57288c3ee479f963a1f723ccca0b0fb91dbe65387dc8ec32f843ee4753978e1f723a6ca9d0fb91d1e70a87dc8e872f243ee40cb81961f7239fc28d15e51ce65c187dc8e6b2b943ee471f93861f7238ac9770fb91c464bf87dc8e03275c3ee46fb92521f72027c04f0fb909de13b87dc854b0a943ee427384e61f72182c3050fb90bce17987dc85e30bc43ee427d84fa1f7213dc27b0fb9182e30587dc8c1318243ee42a385461f72029c0530fb909e613c87dc85f70bec3ee420f851a083a37cc8bf0fb90ace15987dc855f0abc3ee405780ae1f7230fc61f0fb90ab615687dc856b0ad43ee46058c0a1f7230bc6170fb907f60fe87dc83eb07d43ee4207840e1f72105c20b0fb90bfe17f87dc86030c043ee40db81b61f7236dc4f50ad514e62be8b9285031bec3ee42238afa088c14081e284eb09d43ee42ab85561f7208cc1190fb90afe65085210a720afc36d412792561f72048c127012204a237bc9690fb91bce24b85df0cbd1b763398b99136d1b563ee8759086117fe2ff87dc8d430d9405f89028d1321cc42e8ebd10d119861b28d83136625f2329c5c70cfe168a326cb29082d043e087887c85730ae43a44649840626d2311c5d308ef183c23b46158bf218545ee87dc892b12543ee46138bb21f4a104c2090fb9184627c888c8b8325d43ee45af8ec21f720c3c4a1094a23fc21f8a39030d169630887dc8adf21bc3fd8811168a1f2208ec4970add041608e817b092204142b442c58bc221c20ffc5e303fe1ce2160c68d0dfa1eba14cc30d0cb109c624b870083ef07dc3ee402b874a34d40f382e504e20b941d28d411a6a10041de82c50582079c12585d1005509c61d2840903360ef44f787210e86341c138402b80560a6226ac00f09a915fe0ff87dc810f1974723849f1d8201940438525931608ea076c52501d915ee33f8b5d0291140627f84f90a0115be0dc856e8ac3122c23a455596ea1f722a8cc0b0fb9151e38f822d0fd5149e35683dd0dd514063fc801d0f010c0e18187dc89ef348c3cf44eb8bf21b2225fc4a1097d136e2e5840914da252a202c4ed11c90bd63e4877d1af21f1a164c0331af21f2214bc5cb052e1612163c2c90b49094e12980290e2a1cfa14bc5fb0bf2172c4278589088e0a4c14b82c70aa21bcc74a84051cae2142163c5cb0b1207b43fa81e5058e12c43d388db10890b1e33d85cb090a068c1d385550b4637742c482c7052610140bc86d50a39088631582f5044112fe27684da896b01cc61744a9836a255a247c1b90ae110d624b843488db227c24f412582463804092446b8ce21a8c3528ef3099111562508af4881b07cc0c343e390c2272440743d38a4239a21e1c7ef13921fea1cbcd5710610a16264828509950e5634b8ebe86eb234c3e143538d4e01cc4144285894214120ccc6af050903460cc83d301a103ce25284a101e50d2e21480c7098d0cf628681890a8505ee25084ed098905c627c86a0829f0f0c19e407b8346101c20189eb00f6053c08140d181a205c4293817a868f02fc265415b86ce00fc0ad4339803a0062192c07b181d0c7626487791d460cc212dc69d11c6096a187c8fb11f10bd6375818f0a850b2e0048bf2857f27e45a5429b8ea61c82144c5d118550a1e039896484d7328420c826b082d02ae27f8065015505fe0bf841684d706ec4fc410f845a1774087426199421c6a12dc7331182079404e839484b30024730425785920afc20042538b46169c163821e81e303c455d8067159508fe290852309f2170c100c4970acd07ee311821b078e371c33086dc83df177419c41878aee25e20c2c6a5094633120b5c4fb0f31056e2f1826a82b311b4277844282830a6c4a9411f830a144a087c35d07c22ca449e8ae8821b15e42fb40518bca0142074c5c10d95030617f89a8817713ec4e88137099502ae034855d03962b7c093408186b61152028c03f09fe11aa019c361108e056427b8033088208b451b4033908e0564278803302820d845398229018202ac04e80e70d2e05ac2758521076e03a404080bb00a2043c4f1832080a31fe40288804817700cc423814106c229cc11480c1015607bc0ac84f101d21b440878845030e1e7a019c84701ce1a5c1b0894f000e211c073815909e20434074808106c200cc0fd89ab02b6064c0d1811f0f56027405d80510f3e1edc4d1832106261e8a0fdc84700660564278814101d20d8407a822907e60b3c1308205003221420adc0e9108e056c0a04187821a))) (q (q (ReplayFast.packedGroup 6 0x11c2318843001e0e941908327115619940f288e30b8a01d42d185a70896111c12b82410ebe122210fc05f000d055618984d4808f003c1d288bd0352102415e833b0f4e008c425801d108a011c4238c6b01da2244428880b02aa109c12d881f14521ab403582e70e0105564288847108610fc23787a10ee6171403a870c808f0e940d4840905be22f419d87a70046212c00e88450d6a0fec2508ebd1086011c42885491cca0f1461285f91016207c34b8a9f02aa16f42f0844b004e1f0a0aac65f0906155c22385210b8a2efc50c87ce808f003c1d281a908120b7c45e83b70046212c35a81550ba217143e187d90c5e138c02341558896111c01384830f8617840aa8a6f0a5619620aac6210b4618ba011c3a5001e1ad400e83fb108a055445e81a908120b7c15e8bd3043e10f442185cb004601d42c4858506360fe433386b706f5087e1db800f063203d44238c6b09a62244067880b08be003c2df85a30b4e333c4b68741043d10f600784ef020216fc4a585a30b4e161466781e50c42085c2fc87c30bca196432b82650906152422d85570d1e346a080c4ef094217641ec843d0f22148406785570202120c5a142eb801e2ed214ec29d0b0905561d280f517a617244ac866506220c4c35f880b103e17e4175832703ca07ac3e18155033a2cfc2048103048e0af414f415585fe1e9c0aa88350f5e3622175c313103e027404f831b0f4e16244a582eb0b961fa423a87b91085256600783a501ea17245e986b51dbe0c7c1fc8667013e07940f588510d3a1e9c3e1881f05fe05543d784750a66272a4abc4d3108d14de29b885092630c24650893092ab27dc364447d994211f24a7c2fb055511b62368654928f0b542624631894613ec262449b9c5e1e9a233c1650f4d0b6631882d90b69057e0af87a684d70d5c6508c850c3209aa145c49b1545055e07a8157051505660ac846690770d942e047b9884220ea304ce750f4d162e304889e898303ac250850f0a12026c260858a859b0b343dc82348bef2d5c2fb48e387a61ecc1d788e29283125c496c5711cd213cc496493f875e27b2496c52112590a6624d82989077015c66d46fb87f620ec11f8a328cc7170c42e44a78d2a10f433187e3094e14ac43f45138df60bec52282aa861f14c41878512844b08944e948fb86ba25c2445c09d02f509de13b85f68c5b197c32d85e70c61117e34a888b08bd170e2e18cf90c590ce619c884490cb23ec422462d8b8618b4637483b90760ce443249398b7e171c3e6462d8b8638fa26cc62d09b124c60e68b0e8f531ea44e0492f8b7e37c204cc0990f1124b66a4884692570ddc73049299016248e1d78b210f85247600786850fdd246640b847485df003c62941fd83fa0bba062c0c50f4d236e46d87a6922b03840924913884e05c42ff41a587720c540d28ea6921b27e44e0490588221eea481c91510a123ee19c8830915b1a6c45648f197a6213a0e0c1c10f4d239617d841e823300c408c8ec4918b1464452c4cb114702e43d342cf93be1e9a08cc7eb0232261447f80c300a6017c26584a900360b3a392c60b08e90e5e1d08396885710ac392454d884e153405684a519cd07be34981ee830f21ec2eb8573104e285c0c3488d845e09cc5d440f3884a0dc44614045808a018c07941c7838e1e9a415cc8918fd206e3cb8873184220b23ebc81f03d6244a3d4c3fb06d224643dd47a3873e256238dcca10dc722543cf46a18bca121a328c3630dc50c0663e8279092637e418082ac88df1e840a4846f12b9149e21384fd017e256c3504469875224e21eac4a311190f4e2d287b2879b02843f288ee8797128449741ff85f607fa0f7c1ef0cc6001a176c49d07a62b9a04ac57300e631441bc8923012a23ca160c2ff0e3502ae03180aa84e33284138428b87621e9a0abc3af06060e6c37f81bf02ae1e143028617135a0f520abc1bf02ae1e12110c9810e85074e19a823d10a203d437e83030fc20b040e98dd506de08841f3898d07ca102c027828b06520592110c6fd0ca1074e11e8303044218bc37e868d0a4e0fec33f8469131a1bbc2908d210f521e8c23f83cd0796074c17644698c5e19fc035849508d21ea43d1847f079a0f2c17642c18c5e1bf419a80f503ca0b041f3898d07ca125414587a708d3348429088a508d10a2e31786fd0d1a149c181823d038628c4145836f0fae03ea160c23d06060b040f286fd066a03d43cf841703260dbc57f8a5c8ca3259c41586510d561492160c23d0606210c110c68d0c5e1bf42ec881b0582391c11088a28f731ee432c45ff83ee17fa461c0c70166170400348c187522a5a1dac49107691e6e13a82ac80470af452e8103048e008c3a4446389f2125c2ef842708c605c475e89fd08ea110c307879a917f079c1d68d30829f16942aa85951c36005c49840d781ae053a292c61708e900ae015825088e71e2c00e885284d31494134422188e61aa4110427b8afa09ec2fb48b98bc2230a45ac2d50991223633885ed027e23fa16ac71505aa0cc23eec329040e07d401742d5840e23fa167c2d5059e0aaa330c2eb111911ee23d84c2858b19843ee428d858a1f720ffc1ff0fb9017602e87dc81e30a3407840c181821f7225ac4b50fb922864cc87dc886310c43ee47198e321f72371c6e30fb9227e51f87dc911b2a043ee42a98552) (ReplayFast.packedGroup 6 0xcb205cc1f10661008642785c3109e19e459986030f120ce401086710d4e1a8c35284751de6291c2648825181a0312010c021067202e406e87c90b9a185436640dd89de04b205cc0210c060ce43c481a90e0e027406280fd0e5e0ef43b682e705c20f241e280dc8043180c3c483390b860404010886f09de12841a581fb06a602e20fdc3bf0d9e0ac205cc7cd0f1220a405c8cf505ca317c74a40b990520ce41db83c5070e226405c40218f9a180c3c485c3020224e40fd81a9067208fc601855706a61b3461882e519ea0f24010410183520ce408086fb10dd180e4288841067213f405f89351d061ef461d880709963a543018ef290a3170c420833909fa02fc49a89c911fa0f143e489f7149a3a544124841867213f441ac0bf128d1fae06289468f9f1edc47747b9813a03140ce8a5c8f6320f423347af826a057a124c35f049224323d3c97310951e861d588e68f2314dc2b28648880b14dc2b284048d23153434847738d3a207a3b4c3cf15411d7e2fc89ec8ebb0ecc4f647418b86213a39ac3ab0d851ca62fc86c285bb0e9c473403985ba18e413480390e191c960e3841e8e2b02fc256470d87ce0f9403447018bca125c65089168dfb034c37ac451120611d2377c0d30a9a1922376cca1009111662a6813b0c6d11462c5857d08e9063622884591401047e0c6811e8dd71fc45fe87fa8dd3120c2ac468f8fae1fc21ecc4170836235c1b743cb87961a3c1ec46e786d206fc20f44878bb2121a036c1a9117a01b420346d180461fd2367c01d108a29c445e80c507221c52365c5cb0b09152e25084ed0aca14dc2a588f88d67013c0b046ad89f61aae45184c48d53228c39446a18162030c003469187da18d21c5c279027e04e41c5468f831a1512044c67501120e2201ac035016a04a2047c3ed161500f601e8499009e023a1f5c3eb02620642346c56b0e6206d4034443993fe10e2345c6050861156e311863483a313e42ad865b03a2197a343c62109aa182a342c49713ba17942b38183011a27fc5678ef283a3179c3054145828a074202cc14500b105860b087a682c7058c3d341b5836a1e9a0e2c1c50f4d06ce0d987a6809f013c3d3405380a61e9a05ac0b50f4d030e06187a68387070c3d341bd837a1e9a0dfc1bf0f4d02a605487a6816302c43d340af815e1e9a05bc0b70f4d015e02b87a6827304e43d3413182621e9a09ac1350f4d152636885488cc31b4435945458da215122a0c6d10a8118e636886388c931ba442846378dda214231ac6eb10a118ce37788508a7714ec42845a98b522142317c63510a10fbe1f7885087e30fc442843e787ce21421f2c3e510a10fce1f9885087eb0fd4428453d8a7a214229fc53f10a118ae31b885087bb0f7442846238c66214230fc62b10a1182e31788508c0f1b9c42843ed87da21422fac6fd10a1175637a88508b231a34428458b8d5621422bec6a910a1159634788508a9b1a44428454b89de23a2082c4fb020912fe34284be8a8f1a1c4b1425180460942299c57d0eb903a600080e88233201408c44e38212151a26ac68712b912b66e984c481af1a2c06b430183ee0c02254c5cd0f8512262b98622823b13fc08e447183ee21020a6c5d5029911be34d86d888bf0064201445b8d6222ca07cc6af01f1115657b894e86170c2c350444983ee2232087c35d021d00462f0801082b7080c0ad4261861209821e8c4ff0f610e8e2e9859087431784485438f928a21d21bec5750a950d1e17f837c8597006459242b191fe36da14fc00d1bd90a362ba858a84bb1694146424986be097210cc0c70431091e34b8b9c843f178c32441fd8cda156c664416589f60d1a0a1c66d1a09043636e854c821300cc43d84cd087d03a60568914808f12a43d34023808e213c1658022811b14cc428405f8bf235c2011c05f1096008c208884f04b2207a02fc84b00be12b4046405f81d21e9c00e88450032212c011814300be0c4c046872f08b61a9423a861f00ae043454c81650aca042202fc0e90f4e0074422884b0046050c00c83d1105a1fac6918661000e014c02f82b109521c7c0fe8819168a1f420a1c8510352365c427810b8f1e002467b40e99096067400c8409033a027c00c8b3f057a0c9c0858103048e07ac14f40b990de115440a408d8046213a00cc3a107461e9c64b801900c627543538e95011a205c392408d8fd6348c124406390ce211200ccc9707461e9c1d08319043e006422483a30f4e087c0de83a1009e325c18c80191c861a9c48c4019837a013c03180f50e6a058405480b902860e94046801901d2214210fc38f043e207a22dc6a30c161b3210fcc970742087c224c60b1d29087e1d187a7192e1a9c1d0821f0272246210fc3a30f4e325c35383a10fd603d46df838b134e26ec13a8851096a01a400c80df043d05fe1ab806102fe0d3a169c47105a510f62e985750c5216ca192c325109d0e96192884f06f71fd4004884512f61b2a19dc67918390c965d9884486371dfc15742578f1a35dc3fc425185ca17d2015c1e70055090617f85db00b9043630f86ce81f309f4086402180420794198809d1b523134543402188fe09440108a8681ef009c3b440d38c0e2142023c023074a003c00e88451096011c23188430482222c42384d301a603dc07c84090806112415e83248483007442280231096)) (q (ReplayFast.packedGroup 6 0x20c4433884501e2034c0da42a380461e220dac0c5128e161c1a682d50ac606d40e282a28b6b0fcc31941fd81a61f542b8856b093a14ec0fe83ef00d1161e06989dd092e13e40da81c50ace01a404684a98c461b5218ec5250861028e0518a2f0966161a151c31d054500b63a0884b01ea20c401684a90f860ea40f482e50ead00b62da88450382034c4ee802c8a5f14bc22f82ee8b6b1f0c41881c101a616d427f89da8b6b070430180b70c320794199835b0b6a17e42f3880b09621aec35b815f0256271c40f46199e02212a2f3c0d30c3216842f3849d060a197a30cc60b01a6065c3f485a11206185624a84748c07212c2eecf0f0fe9173e0cb86908b6b16d442545bb832e0e2a2dac5cd0b091686088825500d108de12a8111046e119a2adc0d313b90fbe0cb83ef0ab5167e2fa85d9090e391c09e451f82760d742a68b31112913be1f6884c88ff0b0401f868512c105761af89c082970b941d8840902ba052c4c442f385e60454235c53b0239118624b84ff0a9a065c1f686910c6e188c30f853b011a3bcc499445f81ce152a194c3090bb60ca21b9c1c707ba0dca194c5a90651114e0e385a907ba1062215c2fb06ba105204bc4fb1146229401681290246057c23080970bd615a2200c15f08ce04d4029402d89f6228c01643ff99f22552152cc3318b5058609c86b302c20f6c152838487e313cc29b880087d70f7431a43e987ba18da1e3c08d08b10bc62a8861905e10efe4fc85a08723181c73443718836157c32d43538c42194c305434d818a1fac45a84f90f610cf60cb86330c6a159419e434b80ae119a029c053000d0cfe487813100d10cee33f80d5067d0ca6305865d1c8e127409e417f827615340bf43238aa206cc0e1874d0c990c560e1806885e3105c20c82f111290ba60e78b1485770fcc1a642b9876e0f1403d4113826a1d1408984c4854701a408a862c84fb0f5435f85f901b6261a12ac19707e20952088c19707de044212cc5d5132d09560988388847f00647358b510576100211bc04f00d1006e4188009109639942fc86291b7a03e4787801b103d081e1db870d07ba04ec24e87f10fde39a42b883150a6e13ec3fd8aa10f0107ee33c83b715ce14842b58e6909da13ec24e87fb0f022ca41ed87ef120e1fc20f7c0e507d5076e09d854d0c6904f62c8870d08a204f20ecc0b7066501ee0cb807a83ab177c2138798830b1dcc360417d87d220b20b9c60b0c6905a62c8862f0afa17dc2dd41638b621e4421f4147804e173a0a0c30d0bea107209ec60b0bea18d2096c13b0b52107205ac053016a119a088c275070d040e006835d0f2e32fc4578eb7105901de21581ee804308a40a08de680130024427401b86261a7c1df80191b2e10040b488cf13ca01dc15c40098036008400487f4805b1ec44524009909609642e18bb90672040c0f6800900461e2400c88a3005a147c36385f913ee23340c2856d022224143df402d80461e2400c8339179e15b44a5811113de00b2081c0090ec1008601085c281ef051c40f402180360084078c6d10f11008619c801b00421fd427e80f10346355432384a1020603dc4054103878a117a07bc01900661f8c34b80e708060edc11b40f18d4e228c49a80bb93ee1b32010c01b10960ce401080bb077e13f407886eb188e128435540f1877e051c4518bfd1e362b043e440bb8fe200b678787be8043008401985230676207a010c80b139200844518ac1108d00863ba823d01ea05cc622401b909e008401680bb0672031400d8e9501e20c7200dc01b0b850346338831c80370ce4062881f01a21e2400d86cd0ce22f3c19684c902361ec200dc339003603c625189f68037031426484c50ef220f421b84670036046c19940d1835203d419c80c507f622f4203839105be22d441e846702c605f40ea806518621b3435186f8817700b442780bb0b86311c40f40bb909e00b43c780b98eda170a016c021109e0ce41fd83b7078a00b405c80f1101a1ef43ba86a71b7e0e1c068832d06620dc40ec80bb03461174103881704fa04f2078c0b9076e0ce472b86a703b61e240ce80f1013a23bc3db83a7152e1f143e684db01fa033c3e540f181720edc72b81db0f120cc4078819d08ba1f0a078c6a7070e07646df82070e72205c09e40d1817e1ee43c440b9877e0f141e483c7076e0ce406280b91d060cb4198878903ca034441087bf1052009c2e1832308fe06a43ee82e90a0a133407b40d1818a0cc474186a71b7e0e1c74a8135054607645ca831d0f5a19b425080f106a902e61db87751b7e3a5409c89f6805b0f14427802d101501ee3e780a0805b0efc1db835910fa167c40f402186720084016806d86b21b82016c84f004202e42e18445067219e409685bf0dc20d9c3c481a91c4a101c0368d65005a0314235872e805b028437083670f1201ec62381a9080e0b7c11e809d11de040c0fd80d1005907ee11f8806825b170c19c8815139221bc27784a1069604b41088815078a0ce41fd8789035207ec45e840710520b7c1d3842511de08fe61880da825b031456041018352101c1d3807b0e9102e62e18339020202e41088788817338940d485dd080e0b7c37080b9013a23bc1948103044e23aa05cc6e10bba0ffc05c88ff066209542358453132e1b3431d85b48203170c19c825f06b221f41db876d018a) (q (ReplayFast.packedGroup 6 0x12c053851907560612053c84b04de01ae05f894709fa0b542648a950e2e046c1a584368097065c05f8319095e00b41ea8a950222081c08980df0a32068c1d5806900d60dfc1db8389025605440a980a700961c743954207855217b400341bd837a1682049c325005b00b404985a918b5024e049884e825b0bec22f409388f200b4049835d0a3e0c240964093812611e401685a90612081c20b437188f63322103c84b005a11e404982070bf60d8c1948bbd03da1fd2103c02d061216a410388950c460dc2103c02d06c60da42d487628127024c016870d039e16a423f4093805a1c342d4847905d200b409d85370c0e1c340e7847907ba212c2d4836306d20fa4049881f073e127438085710a06081c1fe8d8c8127212c016847906d20d8c09d85370c0e1c340e783dd0b52024c405849d0e0225ac2b882070a05024e02786b30126119a1f4c36906c604ec303870d039e1e0c3c0896b07d111e642787c308f2120224ac3dd103d120601685a90902125431986230dc512562d4853b011a1d3420d88950abe12a2122c2451089120601685a907ce1c340e7831d893a39a424e808d0c0e0c7223fc49d1cd111e6137884a84871ef43be854d02760d7c0e6824288bf071c20d43718c660dc4046875887d30c0c2d4841b07ce0fa43864425839a16a4362870c882307ac1d88b2487e7319c3f843e9893a12543458e69011a11d208bc79f038e16a41ee83e70e1a0f943a6841f009e119c35980a9022e17ac3464323832e0e1a160c5a9039a0d7c09d8418854b02fc27d8bce848704b43a681fd81ca38820a3c19707d103ce1818b6e81af0d7c191402d854a051c418802d01ae008c0fe80f3100605d6036881881e707f441880d71096051c01680f3075610442fd8abf01e6035c07a8147109600b441881fd0822034c08f86d102ea13e4121886303ca0fca0bac0d30bf606741d5843f08120e7416f82e105ce22ec35f8a290d3205e40ba82c109a2136c42a441181ea1b44069811f01ea2bdc1f9c1d1101503ce0fe8147005a212c1f9841108be034c06284f913ba186407984cb179e267c023861f0cda109426c863488bf034c2fd839d0cee16fc2e5860b101a173c410441190621b4406b43f39062035c01180f5028e00b415cc7f50447097c10041fd83fa213a0bec335057205f20fec83101ae03d44258147005a07f42fd822301a6047c0d784f904860ee62df85848487125c069860b087214ec2b341af81a606741d4843f08120b7c17082e71176090c35f83b70a3a1a6442181af09aa0b02111c1471062008c01687f5018a0ee427c861901e6132c252889b0852001c11180470ab50ee60a38831109600b424081fd83fa22ec1dc86d10572207a0fec335004603d410087f481e7031426240d78f12051c016884b0932035c3fa80f301a607f440c803308be173c208881e83fb034c0f68d7f10c6172c0fe40f38932035c0a3852f028e00b442580d308fe034c17f823d0a8e03cc1f984790c0a1bd22a3c5bf04a6210a24cc14709f600b417ec3670e29035e41880d705fa1fd206bc84f01a61fd4418814709f600b4425847f01ae14dc202846b0eee110437a447f89f611fa06bc2ff087e211c06b80f307e611e422882c081af0c442df80d7108615ec03a823e884b13e434242c19206164430585db111e283a066c0d5019a0282100c0c50849051e152883100c60b043a0814709ea14dc42582bb01a608044214147909e212c01680d3028e120615d884283fb182c421849703f9051e24b814700a210e4221860a87e7182c2ed865c85830b04171c06310610b06425802d109e0b040698845048a14dc27a81c10ad5072e0e588488583034c16085bf01e6181430b86f4858316142fc82c101e6211c2a3884283b32bdc1b381d884ab070412a811110be01a40278499161905162a681448577172c33b41fd828e10e20e8c219133a15344888908828b08a415d4115801e0c4455080d5076e0b8c31940f38c1620ba016c7c3005a212c0f48f00805b034c0fe81450b0e00b462d811f10e603cc34383f30b6903ce079854d022903ce016883103fa161c07881d101e50516069802d106207f40a281d188ba06743c44145909620c42c381fd090215340a2867b0c1604560e88114828b20c42c381fd109600b41d585cd09021e240ce854d08060edc08a86210b46182a08ac1fd0b0e00b431a863308a214ec08a87d5092a0512240c5cd01e2284c07943f389f2125c240856683a30fcc1fa8069093a0c7404681d08c3313e449a89248c2b18842e744618c2a20620fec1fd0e81117e06985c30c461a1c0dc89dd10b907f62c3884b03fa173441542b7856e207a0fec8310b0e00b4069884b0c5213ec30c880b0a9a117c2e783ef0c1606e4221846103f918a63eb87f48c330eac5a287f48c2b02fc74145878b0e1d022f3c08d0acd16d662d885c8b0f2114122802c8a97188c2da448193ba125c0c18145011a01fc18e861f08ea3bcc30b8480823f14dc2a584a109da1ddc23584750b16047c2b58731028911ae2be861f0f210c76345861483a31bbc319858b0afa0fd418e41158a76023408a875903a106d63388790828f019c235402d8f8600b442581b510620b9413787890046007442285c301a6200c062817b10e619f40a3885d09f2125c6a3856682d310fc0b441b5805a) (ReplayFast.packedGroup 6 0x22e48384bf106d0076425808b0bf6003c3ae81f101160074051818f02fe212c2fd81fd03d2141a0fec2bb0f8907c6425808b001e07c41d9895e83e3007424b818f1942071c49641a79942071c4ee417f99420d8c184872481171d0400ec17f01160074425418d801e19e45ff417f9096028c04585fb031a063c0d3817f0a0d069e05180c51089063e045884b001e36f4418418d801e212c456808a82ff07940f48115066504c601081a881471fd404587a7001d022e045807f801e0024418406785be117a025c0b1000d00b620d8389026227e2007c02d001e012c0c78067014601fc0e985f502fd054e386840b014f013c233407f801e012c033818f005a029c08a85f5060601fc20b83dd15ae1efa053c00f014e019a08ac3630f85029e2fa81a68147003c033878906ca037a033c7f500ce028c0c78d770059028e025800f024e212c016818f00ce003c02580f5022a08f40f585cd06de1ccc0518303031a064c0d981c3082601a409d854d02a6188c411863303b6162c2be80a70a8611d45238820831b0c0c09d85f5083504562fa8155031a064c0d981c3081601a431186330a42155c241811506ba173c3df4115838606cc0348623060617d432d86170d16102c31980f5101607c423a853d022a20920c6c3030bea125420d4067831e012c007802d109607f403387f503d6049c28c8988824f17d4088c3030319019e033878881730f7411e85f5060604441ec40678fea212c0fe85cd001e0d7c17784d70b0a212c0c781fd03d60c7c35c8666809b013405c806703b6049c31941fd83fa1e2406f800e840f188c32b41fd83fa1e220f8c3dd0bea07c43b141fd801e0da43e141f1838616820f6c1bf0606032a041c70d083101fe57b82fb06c6216420f83dd0e1a0e3c03f808308aa17bc28941dd90e223b20dec5910af218bc2d941b785f61b9a025c18f109609bc025417f82fe202a0c7c00f0117355c427404b8f86063c0078363009617d430585db0612391c32e813d0116107a0d4c1b30629063e3fa818f11e2212a0c7cd57001d05d63e3800d101d037e2fa80de824f162c53185428097212c0c78127005a212c0078175031e17d402581a78f860d8c0c68307127a1c340d98418831b105c0c6841e831f2a2c0078b5f0d9224bc425418d83861c320c2c1a70659060e184817d8bea0f740cb81530836254c0e18387067a0cfc13f873e82eb212c22b87f482e7065c1ee83eb0c6e106420b818305a1054e2fa819707ba0fbc20d863703060c5209bc09f1d41049e0f48863109d037e06f8417036e106206fc3e7077e1c3206cc5f5009102e6311804d86be04ec2a688d7028207f4034404b909e00762fd83b31195003e41880df005a0134007884b003a012c05c81530d9502e642e86250f15012e016884b009a003c1d381a300960ee406c840880971754545804d001e049c1db80b8803b00b4425804b001e007406f8367026e16442ed860b110a222209bc2971085037e016884b003a0134007804b01be04dc0a9c5fb109d04de1d388cb109d037e54585d5026e219c42280df09d60ee206fc5d5151617942c8860b024e1924185818f00d2037c21c82d9031a150a09bc3671b02211405f84fd0959040629f863681db273c134401d801e012c42580ed003a03c2076c84b009a003c3fa85d5151602e41db8457024d013612c800f009600b44258831009a213c2fd80f1020204dc03180ed0b7e19da076c60b01be0ea43c48abf03520ea445e839d08120edc17082e704da20440768a28826f04dc06282bb101a0d6410c899d095a07940f8850510c6001c0758882826f0aec2394101875217ec7378845018a0aec4218ac103ba1e2206fc7a50c25023e3c180230fdd0136427804b109600b40078831003a0d9c0268a951089013628a8468803b1fd40f68bd308ae007440c8361045a27bc277882c803b0a443fa400f84b2012c016884b1062003c07a8023003a21140268803044605d4011880315ee06a411e867f02fa29c44168403080e0f3419885bf013a35943ad8100809b20c4016800f003a211401180f50096189415c400f909e20c4025802d10960c9400787890b7e16f402681a30a32182c17f81510bf21ba432c404d83b21fd42e582ff003201342c182cb063e27bc4ec808f06c204dc421408f81be201a026cab70099003e1928789001e08f4047817302a61fd457b80bf00b63a1c40641538756068c204837f057a14640a94173875614644ec831f03ca06144218173101506161d58519034610241bf82bd047a054e672861b0e91023e2c282ff03b21fd40a986b7011e210c4058361026d05ce1b080c082a707643fa8ab9009b037c40f400f8f1208f402681d9001d013628c81a3075629fc1bf88d5090a0af40bc8748801f161417f823d0fea003c02681531016112c1298361003e1dea0a9c6b7011f003c2dc404d890a08f40078ab9009a202c40f8253011d014e2dd80530569013600c8ce5047e0f04026872282a3146439a40df9146037a09bc4fd007e17944d48d7b118a04ae4c581368097096402541278b2205ca08dc0b71d05044e1ad812681f318bc07c40df837a08da025c7c30096213a053c02715ba0a22025c04b1062029c312802c814f012c418801d108a212c2e686d10127031465c404b8f86213c3c486031062024c016884b04de))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc3fa806d0036003c6bb884f184a042a03ec05b00122114418801b001e19e4425801d1016272442380c10f1213c403e87f506223c3c3e18bff085e0fe2060c00f101619e400e8bff01821fd4188887907f10306007801b109600244e4884700b621144188679003a037442180d117f203043e140dd801220c442585cb0896162401381e514f61f0a004c01b001e01b461a8008806f00341af84f110b6039c0748857006d034600d800f01ba1ac41e5406d80b6006c007884b01a2211433c8831001201b445180ef0fea3c3c17587c30622202c1b0893b18d503be02d80d1108a01b4451800f1062002434d801d1d06076407f87c280db0344418884b00b6211400e878900461fd4062820100da0cc43e181e51e01034600e874700b62114425884f01de18243fa80f101a2387c3e140d1803a016c42280ef0c121fd400680d1020b055440f40f180b6211442780ef0c121fd4425800f184a207c4ca8f0f0f8503be007869b109603fc3e180f10b7e1614007869b0cf217e45ff80ff0f8603c400e82fb1016003c33c884b00b621144a581e50cce0ab4188827901dd03fe405800f0cf2212c02d88450b9a199c18885890fea079446d40f19016003c33c805b108a00743338bff06221f94077c7f50142031427b40d186ba0f5c098842a80b7003c25783391062016c00e8747109d030657b8a7a80d707244a1405b9766006e00d8845001e006c19c883100b61d04007806b038e19e400e83031942106c05183b705d9016e3a0806b038e007437f801d00d6071c02d87f506ca1bda02dc05b00d6071c00d80fa81570d7c1e887fb01561e7202dc05b01a201ac0e380c10f86007414087f480af015c23a40c1803a030407787d081830304454884e818301ac0e3801d01e20da4060884e81e303440c6806b003600742e481c71006193c0b08c5481a3016c035809982fe1f0a049c0ef109d01ae00d88450132016c00e82c500d5023e310843080ff170c401406b80d61fd4425805b039a007405287d7154a1d0c405406b812601ac3fa8b67001d01ae02d800f00360ce400e807f003a016c047806b014a0734455894d0732079440f87c306d20bec3a983b707b60d245a8409380b6003c00d8339003a146c453807e811f0734006835f0fa20ddc2a8407f839a1eec4018921018101ae0e687bd10320da4060405b801e219400dc01b003a212c03f805b00d6177202dc05b05461fd400d884b0b9a024c03fc07f0036212c04784fb0f123c3c02d800f0cf21ad41d58c0d1176327465783c507921c8439383f8811f006c047884b0bba007441a40978562031c693408f803601fc007878910963c3c3fa801d01a2016c1d58c0d033a27b420485f905be036c40f405b80b620c203fc07f00b7003c00e808f00b6073427d88a301e2025c1af807d123a2ffa051c3db0f3d023e04786ed00b5023e3a0801b1096202c2088ca1003a016c27d807d039a003c0fd879e80fb21c441d82b080b704140b5805b011e007403e408f820a1fd202dc105003a016c09f87f480b71e2440581a70036016c04e82131095016e05184ed034e006c007808f047a211c48380d501fe016c41040a3834e003c33c8bff003a251c06382b103ea0f5413c80a2834f006c425800f011e041411e801d06de1fbc1818ca10e321a3c1cf8907097e15ba0b5c16b0fe904fe1bc83571185028e00e84c306e220f4159408f820a0074047812b00fa028a095c377132d028e00e8105011e04ac007813f014505ae00e81c7069904fe1bc835718a202cc1788377133504ae495884e820f013c594410590963c3c00d40fd815a03840b540f1979e0e2c20040ef86ee1d82068c5ed056103061bb88e48147028c40c408f90060ddc45b408b800e04d44d3401b80361f0a03ec4f90bda069c650830313ba0ac444a81cf03ea09cc15582ad0c2e016202dc01d0606328438c800f0cf2016c1db840b05da0f6a02dc01d19420c0c20d871b08fa064c2b182751bf203f4316809d01a1006e00e800f10960bfc11b8679011613ec04785e5007e25842108429018201f400380ad00b6006c294405b8116023c00e805b0fe903062df894b03ca292c132408f811e022c27d874101de0bf4060800f0fea202c21188468183003c33c80c10a42389457340c1894213ec08288f8811f022c27d801d05fe0d8404785e5007e03046bd812b12c1023e0458033099a0d8400e84fb05fe10fc04785db0d2a225c11682410b5a0d44083802e811f0cd407a800f0cf2151c425408b8e82003c11b801d05fe1e24045849709f2179412f8831011e03c41e6826d0fd5023e007869b003a023c3f5819d075609f43ba8402811f003c42585bf0cf2023c1e2829d08dd03be11b8830811708dc3a0801d05fe097c077800f0f12007413780230fea2bdc111808b075617b41c689ed0432001a077c00f0f12007427680ef04d21fac1e6808a81df1284276800f0f120074220826915ee1fac077808b0cd217b41c68007061e04fa13fc5ed071a001a137c83711222022045c08b04db1dd445d408b9012022c40e4269848e1e2212fc2370f12007412f82478fea08fe0118830846f08dc00e86510fe908de11b89b1101508de00786790b86060210cc5f901b507f61238de1076e1af20f8c62108dd07a66d688fa831f01a413a8384814720b41e784bf1035) (ReplayFast.packedGroup 6 0x8e0988259026201b43c4884f01821fd4011883101e21f0c13783cf0bf2080c3c4806d026203043fa8023106203c43e1826f079e061c30b8605021611d2101c3af12dd01f621e807c830f04c40c386170c0a04c41018ed7089601b212dc39b04b5080e2c58474830f0f3c101416b894623fc155823103ee14e423a413180da1e240b580730262061c3e1825f0fea09fc137425f82d6097c036416b80da1e240b58023106203c43e182cb04df3264421416b909e1e2403687f506f205ac41883a913da17e41e78341068609ba0b5c06d0fea05ac427425f80e6112c25282d9070d04c60398131055608c40fb85391dae249a098c37f1862105c34a825e8163128405880eb1bc204c404d40c38426030c14240b1800e02c42608284859703441e782878bf224fc427406d80da213c12c806d109e170c405806d109e01cc1bf89c90876211a13fc397031a17641bb838906fa079448f847484bf23fc143423f89460a1a113cb5f07fd080e2c8837f0bea182c1a8841308a211b432485b1057614f421f41118bea182c1e5801a80db1e244058227022209fc11f82270f120ddc4218c990f86080c194806d06d9044611f822710160f4c0f28209084604443fa423f844e1e24405823f04be09fe0f2826f154e1fd2137c399034e09bc421425f8d36202c33f86b506ee210c1fc83110fea097c137cc990f85097e1c082730bf2280c418423f8d36202c33f83d3041216e43fa4227901619fc3c4837f1322224440f88470d26128411381970ce9089e448884709421a4c33f8991103e1ad41bf83f9062219d43fa86b10666089c74580c50991089e104834904fd01f61bf82d301a601f437e846b087d044618c836f06220444165823f0f0d04462d4811107620c7a101c3770b220dfc2ed826f1bd2097c113822311fe114433a41bd88460dfc3ac8203059a15f431785f7037909060fd860508e905a61bf84cb098a0b3412084a102d10c1e12f83070599115e2fc893e87d31ac41f444558ebe07ea1f5c2cd08ea185c0fd43438f120d0c369883086870d0c1f587c2801334ec004444d982e00220eac1d5001101de03b80088897209c00442d385a60022224ca2100110a361468008887b118c0044395872a002221cc43d001110de253800882130424004430186020022219c767001110be45c800887a70f4c004442d9c8200220c3c187001104360868008812b0254004414f829e00221dac3b5001110ae29380088853244c004442788920022105c20b0011108e2bf800883ff07fc00444218dba002220fc7ab00110826104800884bb097400444198de6002220bc89f0011104e244800888231874004421f843e0022206c471001107de0fb8008881716bc00444078d120022201c6110011100625a800887ef1dbc00443ef9bf600221f5c4e300110fa675f80088023004400443d58eca00221e8c40d0011056e0ad8008850f0a1c00443cf8ea2002212dc25b001101ce0398008879b11dc00443cb914200221e4ceb5001105c60b88008829b053400443c78e7600221d1c3a300110e861d08008878312f4004407980f20022007c00f07ed0216042800886fb0df400443bf90d600221dcc72d00110e7625d800887331dc4004438f89be00221c6c6f100110e262268008870f25240044385906600221c0c5f300110dfe2b9800886f31f7c00443778f2600221b8cead00110a5614a800886a3174c004434d975200221a4c5ff00110d1e3ec800886831ecc004433d90fe002219cc4e900110cce2498008865b0d1c00443158a5a0022187c4e700110b5e16b8008861731f400443078702002217ec64300110bc61a0800885db220400442eb8fce0022173c74f00110b86255800885b323cc00442d591ba0022168c9fb00110b3650c8008858b3af400442bd8fb6002215dc52b00110ae63e9800885571ed400442a99bea0022151c95100110a766c28008852f371400442919d1a0022144cd53001109f6580800884eb1554004427394fa0022137ca17001109b6388800884d7003c48d42698c02002212fc599001109062c7800883e707cc0044205840a0022106c20d001107e60fc8008846f177c0044235801e17f2116c60f0011088e21680088433164c004421388660022101c595001108062cb800883f7166c00441f58b3a00220f5c577001107862ba800883b3169400441cf8bc200220e4c60d0011069e1018008831b109c00441898bc600220bfc8b1001105ae00483570ede1824745826a82ab002427e8eac826306242a2410f80121a542b985d305a61fb42d2843f10fe223c05680e10e8a143c23a410b8b52162c1e340ff89462d02078c009021e0d742714055801202fc02a40ef926e0022074c0090fb60f5433a88ef09261ac42ff40dd801216442b985d30b4a182c1e982d3059a16ca068c7ed0011030600485910ae6174c30582d308a216c421d8675087e12940f0406d801215cc2eb820300da16643c9843f085a114421d407d801216442b985d305a6223c37e406d801216442b985d70c1616c202dc9c50011007600480c50fb5006e00485730ba60b4c2c8860b0bea04f422885b30b621924032830d090e08d421f853d0e75003e2c0800980da016c00e884b001220c4422807d027e1fd40078789001a1f0c0f587d712960882007c009003a20c402d884500fa)) (q (ReplayFast.packedGroup 6 0x1b60368005008e0216009837b0fe501b6023801900da021404480b50fea2e3c3e140b58802011a044c0730d2a00141bf81df07ae0222023c019008e02d4079c38f06b62e9c08840b5909e02d400288451b361e2206cc3571d160fda05ac019008e046c0238019000a018c41880ab86ae03da023c0b5000a02ac08c8046816b02ac00280b502c2030640187a10fe502d600c806d015600140b080b4810b042401f8084816b001440187f3021600f408781c106a202d406c80c1000e02a43d740d98a02053424b87fb0ad2148451940ab80da006406c80ab00da0064006800501e604f443487d1014a231c1108cbd105904f6079869b0762001446f884481e700143fc88030a363a2400287f904420fca055c06d003206fc055813b06be05043ce40ab80da0064376884f0fea02ac03680f3075e221c1d78019066a00140ba88d302c60c4c0ef882281e706fc00c800504421bfc079882316ee07944dc40ab827a213c0368271015601b40df801902d21454006800502ae1bfc5818a8c82d3006421b816380321a5400288611cb60edc6d180cf1c4102ae33c806d003202ac0368019086e04fe6aa87fa82632994090c25710d104361eb849a8033006409885c281f702dc15e40f9838202d207bc29d030900660988047109e001400c80f901ee0ecc17c884481ef03dc28d869b17021b04259809d057903e607c80190262001407d810d1062043e1d488e6821b0de400c40fb838e03dc00287c301f63232057c0af0f5d03ee0fc820d000e360c05787af01f503e6427801904e60de407c85f9021e27b2023c60b06a2034c023849705ae0e8c37e40198fea0064427880b076221b407b40f3800a0d44181802383b2008a00dcd930dbe203a00cc131003600c43fa810d06d603cc177880b0bb200141bf83f10b92070427f8831062200641908b2b108d04360188131027a03ce1a88046818300141bf813e8123328407940779942125c18181d90cbd006e09885db003600c4023c04706fe182c06983cd08a1011e2c8837f0c16034c0b1403d96b2239a018c2ef03561fd200dc2ef0262006c0608047007a1fd4090810d09fe00fc03b803107fa0242090c7f5018201b427f803f00ee095440282ef1016011c18880918642027409080cf12ad00f6098801b0182011c048884f06e600f414487f507fa03dc5be8788807b16a417d812d007a1c3200dc00500361fd40b0c83102ab0064473401b800a04c40e3809100361fd41fe8155101e20643c18281075e2df2048c1c706d213fc01f8091006a001c0f9826682ab0c442ed8ca1092e098419685f90e1213cc49f88730f121da4416401b8036055414387f482ab04c4130401b803602ec3ac413f83ee0b5209ec60b0bea167c16b830d027903062c8862b018104e656b88228263042c097c073079104661d2883082230a74003410f875220c2086c00505c5042e002832481ff0ecc14e81dc81f3069c1c040f7800a211206ec3af110d02ee09c8161038606cc1ed818e80db00140b7402384ea005415a401b88460e02002c0050036008c34a823e8037001400d802380e602ea00dc01b000a164411f401b804601b427d82ed003602fc21682b080370014039801b0175011617684c5051e0114092401b800a01b401184fb003624d404e87f5072e2f7a036c647000a01cc1bf843a806f135c469401b88020016002801b01ba01b418c803681e31f4451e882c806f042c2c8802306fe182c1a887950b6203c421f8377006e0552078c02309e204c206ec84f000a006c01180f10fea04142c8837f01fe065c33a816b01a30a34292841680fb2b5c40f401b800a006c03e40c184560e12041c1cd0b520da4174808280fb0d4403e406d800a030201bc017041d006e01b80050036213c060880501a216441bf860b06a20b4c2d8845100d9030606087f48037001400d40d18046063427e83cf118a1ca200dc023003601561b480de806f00dc002802306fe044406884fb02320d1c02a80dd07fa15b419081e5013a18c40b4830681bb008c27d859106fe03743ac837f0046164427d80dd082e03e4166834911fe112423a40dd8946116c1f482d1000d0346002834701a20372074c08d0ad501b621d843e80ab008c27e85d906ee06f40fb820b0946001c05683ee806f00142c8837f0fea202c42780e90cfe0ada002c06d006e03dc42780550632043401184fb02161a541bf8351087a04c421f85b70b620014119863d0c76123a086c05502160c64086812f021e04c61a8837f05a6042c34a802301ce128427282d10a120f1c23a820f046210e2097c10b0632008c278810f927e10fc2fc8004821b008c0c684fd079e2314372410b80460434084405580461fd44188055042202fc3e1838f05ca210c74385d103ca07e4003824b042e04ba07bc84f004601b407887f5006e1a541bf810b09f620c473285f9082e05ac33a82eb01ee1ab2085c02300da03c43fa86791cee03f63548c6a81e302fc1048e86806f213c03680f101fa115c18c8023006e00341e7843f000b0d04002833c81fb01b40118037021d03c6011835f0fea213c05f8609027e0e3c34d8993076607e456a80fd000d01b6405884f0cf201b441883c501e21f0c08584dd0fe9042e40583c5004602fc2c682bc81e3008c10881810fe901b633c802310160fe41888def0fe9) (ReplayFast.packedGroup 6 0x9e1af81bf11460c0c20a80a7165100863fa804100423a2c4274021800a1a04635800500621a5c250802100161c3c4218043072a012c3cb87d1147a009c0f3882d049a0f5c19c821706aa0274341404b875e1f0c0f38a3d064e207c04e8338808300843fa800b009639dc020404b8062191c02586970942076418181eb06020152025c00b0087030c025804280ab07dc1ca82b9084e0ad433081a9009e14442848b2900d232940c84043800a1a5c250844101860a140038223016203ac6f080b50a1a026a010c0310086301c018800d008600840028681103e0c4c1fc4043800a073c1ae8309052a1a040058441100623443fd81fd000e0c3c47d40318062001434087030392062c5ff404190ba1e5c52f87d08047108c0e780228033001426b868107f1003e00283090016076417e8423056a084c156804f0efe010c132400b9aae213c005800f04e1002e00582450031005e0028ca10d02159c2b88521037627e4666865c8017001400782c50886002c02085a9002e13e40b8818d08062b0c1b880970ce619c425282d9018e0c2c02a856108ca3acc2b84055800a17bc2f481e303b618d41f282388083003c27c800b0032100c1b8867300a9005e1b180908017001416284430082003c2d484f902e2063400c840315860dc43398671094a032400580170a1611940fd870d09162cbc31a4041800a0b14221800f003213e40b8818d08060dc433984a50192002c00b8465091611d4020828c80ab02cc0c688ef05b210a4020c3b308a9003e007884e807713f40c68060801f0064020800f085614641dd400f80820064007803b03ae1fd201dc18d09fa108401d83b107660e7c3f8874311ae109c38f8cf10ed500ee28c80f30d85003e002803b1072003c40587050009003e01d80410032003c036880b0032010401d805507860a9c1f1400f800a110c07a8445095e06341ce8421001e1ef41d88311119617e450281fa807700ec4274061846e053a01dc0410032018400c8519007601ac57e809480d70d9407f403b803201ac01d806d000a19ec2e380990fde299440740999a8a001204ac5f5046e159436186c10bf21a64145870d020203da036c7bb14ca1f1a035c01900aa3a2c0ff40618856018401dc35f00761a5c073806a80c30014560809d073a14645c380888083213c02080190a320184258878c80c300646cd88448083025403680610f1200640cf85190ab2120c42388f5000a06340ea82370bea0ecc0ac88cb0bf20a2c0fa820d00810256139806c8123069c1e888ef065d01b6036884e80fb00142a6819710ed01b6030801900da2b5c03e87891aee34843fd87f10a42148c0cb85f508b101f604480779aee1e22036c019006a00141e8818d03120064030844300ee0d740368309035a0a5c0038e8b0a9a05146d84077831a146403b87830f020c441d8831f0d8607942fc81f480ef00140c6819f1aee373c3fd87ef09060354385815880c3213c00c809100ee0b1403e8789000a1a5c06c813b00c2154c1918d9b027101f61ab8189034e07a203bc09100321e2403e8d210a4201dc2b285f5028d01de74583f7022a01dc4054091803202543fa8d930121025600c8ac1013a1fd4048c3b10a322be201ac1310fe9006601a8271003101de3f08004803300d400c80ab013200140e38497194208dc40586530c42195432e89f91cd214d415d404789f203141b84019909e00d402380770fea079c1d78019145e1e2200ccca1087a02440e38109046e0062048c3af006d00660868095003202ec23a4047806a1fd402389b10f8501de11b8076808f011c1d780d101221df454987bc81a30ebc04887c70f7a063427c84cb013a22aa048c1c704c2125c65085f904d208b47348475127e0232023c1c7012207641304035808e03bc01a403b86be1a5c073873700761b5a01fc0d101bd00d6023884f176600d40768868806b041c01f803501ca03b4084c7f9147a208a072c35f01be06fc0ef83d7021a150420a81ef13f100fe01a880b163603b43fc4035837e00fc19a835f02ea063427e88a319ce34e401a8123025223fc072803b0aba08bc59a403f837e00fc3e380ed89fa228c1b8403f800a08dc1b4803f139a0c240764107800a06fc0ff81090ff21f1c2e3810b0e86208c5bb83130642027423381070e95042e00281ff037e04243e387e1101d04260c684fd114610841f7834b126a129420f824081ef27e4103806881a305f42fa83dd032e00b6207802c817719bc13e409587ae06643578283172a1cf419f873f053100861eb835d004206a43ff4047909e2ecc4228047031a0314264805f894a0f52023c047012a213c06881eb0fea03dc1d7818d04b60b1440f80bb013a0c5402f832081ef06341a4810d04b6207a079c5f9071903460c687f504b60b1440f86a101770f5c26483390cda001410a8abb10ed02560028047088a02543cb880310321f44188821d0676101a04ac047012a0b1404483370f062c6c3be4095808e0634044825b012a07dc1a4830b0176207a04ac6a1012902d60f08474812b063426486730946034447f4089800a1fbc3f087ba80db0d741e8818905f6108c14b8263054636b400382290cd636c2023c3d10d420f440c683c10992081447f401987ae00b2002c01900da03cc00c806d008e001404a82e281033a1c04080e105b1))) (q (q (ReplayFast.packedGroup 6 0x27b42fc82e10035008e00483bf11de028200fc06f044a23ba00bc017025e213a00dc8ef0661005e3c48009001e189400b801d0da61f0a00bc0c500b5005600281cf03b20cb417e842305fe0bc4111842f0cae127c0328638801f000c41840098f12091c001c00901de000a004c0150011002e06280af085a017c1504009800609cc3e140038012000c00b82c10012005c0e680030b52003c00d801f001614dc36d401f8012000c2d4800f132e2062005c00b0256001442e87d11ca221ca00dc0090006020c00b4019800a087432986210032006c29b856509ea06d4270401b8b8621ca007c009002e000c007808300360ebc00f80370f79007e00780831246006e0e685a900360f9c18e870c8037001400d83b1039a16a400f80210046148429b8ba51021008e556880f09f615aa010c0050ca61884319808d0a761d64218849d092201a4228847503c209da00fc083039a03d42d4824303b221b43e384fb01d21f5423a861f0afa0a3413d8754803707342d48116801f00143f7800b0fee16a400787bb043a0d4c00c87fb0a6e13d4212863280330524002400f839a08f40e78309001e1ea200bc009002e04ac42740178012000c2d480170032147c24640198016003600687c2802f1fd400b87f500060414004837306de114a00bc80b113a1e22007c3090b521c3424e83910cb9000e0048003002e003c03f8093000a32842e181e70b8e08f4078801910320f5c0ae88c90491006600285c703ce08745aa8b2104960edc1d68066801f005c0018009001e1fd40f38a2d1942012426b400f801e1fd41d889ed0bf2073408280050606328433d879f01460edc24e8a9b08dd003e002869b0cf600640028ca10606003c22f84d7164e202a00cc23d1942035c044401780060056005800c801f3284181845f03b232841db83e116521b6424e808e801b09bc3c440038012000c00a85c3001a24c43e8400d800a1fd4650800d039a002c007870f0f8a133c2908baf1cd1003e65081cf06120da44e083b7000a19ec49f85f903e2195a006c7c3000a0c0c0ec8ca1039e0cb4007800d06d2108c02e83b5093a098c02c831a802b000c3e180091362170c00c878111221fba001c7f50012000c00a884709ea073465085c3001624c43e889290ae20d7c073849d0b55005642380030fea00543e18009039e26c41d680090b86005c3cb8819013e22aa00bcbc30036002427680050d36002c42185c5175e005a00ac0090fea1f0c0e38ca1039e008c2e44003800a002465087f503b20c0c00181cd002a1f240e78423001a0da432b80210839005600281cd01ea0c0c65085c30cf6002c22083fb09ea00543e8869b01960bd45ff80a3057e072a00ac005060607640058441039e0974211800d06d2195c1dc80e3002a10741318039000e12842f88b72800700143fa80270012002c00f88550f921714001401f800a009c004802d0b8a1f0c001c0050606076465081cf065a108c32b83b509061274227801f04da09941ae877f05b608ec157800300b100b665085c3001621743c587c5013e0cb436f849d11f62032013c009001e1f0a011c4ed09423b0c2b582cf0a6207ac0f983c6804310bc01c400f99420cb424e81cf036e04b4594800e801300240398021044d00260108009004604ec1af85f50099008e0048021004e1fd4011802d075a00c401ac81916421f42018c3ad0a3227641ba402d804200243fa80270bea008c0ec8303109e00841d8851913b20c7c0f2810507ba1e6c1ec4023800a17d40058369039e0c2401180870c46235a013c027005a06fc011803f020a03c2016c1bf0bea0764181812708360f9c386804f056a0b9c0fb80070152054a013c1bf0112008e00285f500160da40e78309083a021c30f80388013008400480230a9a009c025802d0f2e22fc0818042805b0eb42fa851915aa2c0c3618699008617e422c84330a4236d2013c021004604ec00487f5006217d4016802701e100c60108105005b17d42a6813b032e05f40168172804f002c1ae81cf0612107414f81a8804700240108023004e01dc3cb81371031009e002800b10061fdc3c087ef00960ecc2b28ad50ff619942bd8aa080471fd40048021109e135c1d788d3020a060c3e140098016008400484af0062153401180270096010c556806114be1e5a018c009095e00d40204009801600c401080090a9a012c03081210bea01540218a5f0f11018642e8d770f1501560ec800b06ba073c211832d02fe104424f404b90061e042fa8ad71a421fc42908146806300840048027827617d40ec83030836064c0d486230cb618cc2418d0a8013002c01080310082048401385f5060600240218a5f0f2e2b5c05c878480871f446bb877c801307640e78423065a104432b8201093e188c00488d8804f200c3c087ef1b9e17d40e981d9004d0106010812706de073c007c00f004500c600588530fee21743c5880d1aee074c3e2826b001d00866ab8020804f120c21987ba8043008401387f501ba213a013c021004e1fd442783fb1cee07b200ac00500160da40e7830908460bf40ec8263002a0c6a013c021095e05ba011c00b0612008a010cd57108a00c40108027000a002c2208d79027e23440208e7710e50106002800b088235e446882c9147a03944124027800a002c2208d79027e009c73b88d110e5) (ReplayFast.packedGroup 6 0x3408740139766004a02ccbb10011015e08980088017002c3ab4055801a0b72029c0b7001101460e08008809f06c4004404d823a0022025c15b001101266868008808f2db4004404580f20022002c6450009010e27f800880830e3c004403f8706001201ec00d11cd00ee4c180128073003416a40379026001201acaab002500ce3878004806312c4009402f8a2e004a015c67b000900a61b38008804f12e4009402588820012010c51b0025000e001881c803f000c3e0401b8006202200bc35b001100562e380048023000c41f4001801a000c042800d000a0024008800f074a005c07080010a9e1fd4473854d002a007c3e885c705ca079c469824b0626085c010882c802b004c004854d002a0d8404e80a5028a0d3c0e083f5161100060068017001e0e9400880250fea213c004800101a6009c070810507da01f200bc00d001e0e9400b854f00361fd200bc00d0022003c1d280250002034c01387c3002e202a013c00d05fa10d41964025800600340048155007a030409a81c10152057a008c011013a005625b8012802300340018085001a001400a867b004a003c1d2854f11ce034c00887f5003e1f442e388d30626168c30a882c802300340028009074a153c47380d30cf600cc1b08011174a14842a584d30372033c67f4025801a000c00a87f5100a003c1d2801b803600d400fc0250f85006e00681550036213c0068005047a055433d8843101617142d18345004e1c4c313401b80120014069849709fe01442b38537088500560068003010a0764007801503ee006c00f40238012034c0ec82f30831006e001800d03ee055401e80c104f20e2c35886af00ae0aca00ac00f002a001c105801b003f1fd44278013155a007c082402187da0d5200fc1d900a60c142d0401b800600340048155018203e200bc00501a600841db8b550fe90056001800d0231004e422800d801a170c0028009002a004c006800f0036005c00f843d01a61104331801908c1007e00a82e507522a5c68a8009076e064c0068013054a02fc31884fb01a61f5423a861f028618d200ec00505ca171c68a816d0ca608741a2824f00e2147200dc015001e003400b87410012001461d82e5047a003400980bf0c6213ec68a83a902ca050c47082ed179e001c1e289ed059a020416c88070bf214ca00bc009002e004a00ac009002a004e004801b0026228c04e87f5118e0024006800f0026027445180bd015a006c2e181670fea00142e3867b064e079442781050b4e0074003401b801a170c3fa87c3109e00240e780131146003c0b380ad017a113404e83210cca1afc19385f903ca0802009c00d0b860024006843d002608f4318800f09f623841768bcf0996267c00382cd003e006c011884f004b00140f385c702960942011c00904d2003427d8427081a09ec0dc863f0c8215c200dc00306d6006a00fc0050006002400684fb11c20bb4003817b087a004c2e3823d001e19ec03f87f70ff62e9429084d3088e033c24181250ad20dac0c981b91182109a009c7c30012003427d801303e60814017401d84f2085c1a6401b8012003427d88e102f60112009c1cf0012003431884fb085e0f1c1668c3e801b006c200800d001e068c1d38a9700120054009400d801a213c00f80138036004c3fa401b801a213a00bc0bf05790036004800d017e005c007801b0346117415e401b800a19ec2e383190d6a00741d4858d118234d40cd85a30b4e0b1c10e851d07be30ec18b83f8802f00240068015817e016c3e1400d8012000c00688a30a32027435a80150fe6364457c40158a320eac57c87f4801b003400a8003000a171c41887f505ca00aa00ac0050cf600342e3800f002a068c1d582c31126054446a82c702f20a6c11a4015800a003400b867b0b8e00540128b330b46169c2698ba5043605dc28e401580360054423401b800a002433d80fc801b003c00d800d0fea0ea456a83bd0cca28b41498150801b003c00d800d0012002c002867b01da210c2e2802304a5009e0058028804700142e2867b075233941a285a300ea147200dc00d002a211c00b87c3000a17140ec81cf05fe111c24188f709a9005e004803b108500560028009007611040ec8565094213c416880e3126a131c00382cd0c3e15f413d400d800a000c00486b50d0215240068e8b01f9003600a87c2801703d4004c00f00c61e2400480170e810026007800b001a0e9c0ce8a970f86000c00280170016003c0ce800d074e10f400d80d3023e210c45d83b708120b7c00481a703a2073c1d083b508a211d404686370c660aa431085f9035e1354408400d802e00240118401001a21740138c990fa1009e00280090802005c011800d0036110420288730412003c005819d03a2033440c400d802e0024011800d000a003c005867b002e006c004802311760edc22084050412074403d82b68017002400f884f0012005c023800d0012007c013801700160314037880b047a003c09981a5103d00b6002869d058e28a2013c01d0011008e104818d02e213e4214840b11de30fc1f5401f80e6031419886cd00be0864264401b80060b8c00b843d00360032005c0c511b60ce400581f9041a0714045401b801e005c21e85c30012069c0e7801b0046009c1ac801e804f1e2440c83c51202236a00dc009039e069c00780230752)) (q (ReplayFast.packedGroup 3 0x3c00280030752003400980d3000e1f0c172800a800f01444a08032800b000402281a7039e10bc023805b089a027414880390402213c025821f0c9600d417b89ff08ea14d402640038802000c0ec80070032000410480050fa20044014882d072600f40698023004a198c00480591031004600c8001005e0af404e8026800b00640108030800707640038001003e00a400180370022096402b8005003500de000800703b200a4001805d003100a610482bd0656012400b80db04f200dc1a640078002011401485c1009e001a02ec0210f45006602e80008013006400440618236002202fcba70011017607d8008801b) (q (ReplayFast.packedGroup 2 0xc003800f00aa001400587d1074e0b9453f80d306a6003401280090cc500360698237092e010c32a85e70575002e005800f000e000c1d380550056005454b8195034200743fe802d0075001e0008061000d002e00287c2800f003c0008053000a000c19881e5000e1f4401f8818800f0004029833103ca) (ReplayFast.packedGroup 0 0x12f0002002c0018819002e010402f81108007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481207 : (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) p2481207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h89 h94 h110 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u56 := (R u120 Z2859 120)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z364 71),Z4156,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1062,(R Z1957 u110 110),(R u57 Z3010 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1222,(R Z2270 u124 124),(R u120 Z3304 120)⟩,⟨(R u71 Z739 71),Z1487,Z2541,Z3942⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,(R (R Z943 u3 3) u17 17),Z1749,Z2806⟩,⟨Z453,Z1108,(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨Z594,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3384⟩,⟨Z772,Z1511,Z2601,Z3963⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4078,(R Z188 u67 67),(R Z188 u67 67)⟩,Z973,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2891 120)⟩,⟨Z483,(R u7 Z1143 7),Z2158,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z649 u69 69),(R (R Z1366 u28 28) u155 155),(R Z2429 u103 103),Z3506⟩,⟨Z797,Z1558,Z2650,Z3984⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4132,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1017,Z1857,(R u57 Z2919 57)⟩,⟨Z522,Z1184,Z2217,Z3247⟩,⟨(R (R Z702 u94 94) u110 110),Z1428,Z2478,Z3743⟩,⟨(R u65 Z856 65),Z1585,(R u120 Z2686 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4035,(R u65 Z62 65),(R u65 Z62 65)⟩,Z908,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2786⟩,⟨⟨(R u71 Z368 71),Z4167,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1073 u69 69),(R (R (R Z2035 u38 38) u39 39) u56 56),(R u57 Z3014 57)⟩,⟨Z575,(R u120 Z1226 120),(R u101 Z2313 101),(R Z3313 u124 124)⟩,⟨(R u71 Z746 71),(R (R Z1496 u89 89) u94 94),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u33 Z3946 33)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4059,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z948,Z1753,(R u120 Z2833 120)⟩,⟨Z467,Z1121,(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨Z598,Z1328,Z2401,Z3390⟩,⟨Z777,Z1515,(R (R (R Z2620 u35 35) u49 49) u179 179),Z3968⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),(R u33 Z4089 33),(R (R (R Z269 u2 2) u5 5) u38 38),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,(R (R Z991 u28 28) u148 148),(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),(R u120 Z2899 120)⟩,⟨Z487,(R u7 Z1149 7),(R (R Z2168 u110 110) u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨Z664,Z1385,Z2435,Z3545⟩,⟨Z801,Z1563,Z2657,Z3991⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4138,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1021,Z1868,(R u121 Z2935 121)⟩,⟨Z531,Z1199,Z2221,Z3258⟩,⟨(R u7 Z707 7),Z1437,(R Z2483 u110 110),Z3810⟩,⟨Z877,Z1590,(R u101 Z2729 101),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z912,Z1650,(R u120 Z2792 120)⟩,⟨(R u65 Z415 65),Z1087,(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨Z581,(R u57 Z1239 57),(R u101 Z2322 101),Z3352⟩,⟨Z754,Z1502,Z2580,Z3953⟩⟩,⟨⟨⟨Z179,(R u33 Z4065 33),Z179,Z179⟩,Z958,Z1757,(R u120 Z2839 120)⟩,⟨Z473,(R Z1126 u94 94),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z628,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2409,Z3427⟩,⟨Z785,Z1519,Z2641,Z3974⟩⟩,⟨⟨⟨Z288,(R u33 Z4101 33),Z288,Z288⟩,(R (R Z996 u28 28) u148 148),Z1845,(R u120 Z2904 120)⟩,⟨Z499,(R u71 Z1165 71),(R (R (R Z2193 u41 41) u44 44) u171 171),Z3211⟩,⟨(R Z675 u142 142),(R Z1391 u89 89),Z2450,Z3559⟩,⟨Z805,Z1569,(R u60 Z2667 60),Z3997⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4142,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1049 u5 5) u17 17) u53 53),(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨(R Z541 u67 67),Z1210,Z2253,Z3262⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),(R Z2487 u110 110),Z3824⟩,⟨Z892,Z1595,(R u101 Z2740 101),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R Z1655 u94 94),Z2796⟩,⟨(R u65 Z431 65),(R Z1097 u150 150),Z2055,Z3105⟩,⟨Z589,Z1288,Z2345,Z3372⟩,⟨Z765,Z1506,(R Z2591 u122 122),Z3959⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R Z968 u67 67),(R Z1762 u97 97),(R Z2858 u103 103)⟩,⟨Z479,(R u7 Z1132 7),(R (R (R (R Z2142 u34 34) u41 41) u58 58) u170 170),Z3167⟩,⟨Z635,(R (R Z1362 u28 28) u155 155),Z2415,Z3472⟩,⟨Z791,Z1554,Z2645,Z3980⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4108,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1000,Z1849,(R u120 Z2908 120)⟩,⟨(R (R Z514 u3 3) u9 9),(R u71 Z1172 71),Z2201,(R (R Z3233 u64 64) u191 191)⟩,⟨Z683,Z1422,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u65 Z843 65),Z1581,(R u120 Z2679 120),Z4001⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z548,(R u120 Z1217 120),Z2260,Z3294⟩,⟨(R u7 Z725 7),Z1451,(R u121 Z2525 121),Z3868⟩,⟨Z899,Z1604,Z2753,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z365 71),Z4157,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1064,Z2011,(R u57 Z3011 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u120 Z1223 120),(R Z2273 u124 124),(R u120 Z3305 120)⟩,⟨(R u71 Z740 71),Z1489,Z2554,Z3943⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,Z944,Z1750,Z2824⟩,⟨Z456,Z1109,(R u121 Z2096 121),(R u121 Z3136 121)⟩,⟨Z595,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z3385⟩,⟨Z774,Z1512,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3964⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u33 Z4079 33),(R Z189 u67 67),(R Z189 u67 67)⟩,Z976,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2894 120)⟩,⟨Z484,(R u7 Z1145 7),(R (R Z2164 u110 110) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z651 u69 69),Z1372,(R Z2430 u103 103),Z3519⟩,⟨Z798,Z1559,Z2651,(R u33 Z3985 33)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4133,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1018,Z1865,(R u57 Z2922 57)⟩,⟨Z523,Z1187,Z2218,Z3251⟩,⟨(R (R Z703 u94 94) u110 110),Z1431,Z2479,Z3754⟩,⟨(R Z859 u89 89),Z1586,Z2689,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u33 Z4036 33),(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z1638,Z2788⟩,⟨(R u71 Z369 71),(R Z1075 u69 69),Z2048,(R u57 Z3015 57)⟩,⟨Z576,(R u120 Z1227 120),(R u101 Z2316 101),Z3318⟩,⟨(R u71 Z748 71),(R (R Z1498 u89 89) u94 94),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4060,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z950,Z1754,(R u120 Z2834 120)⟩,⟨Z469,(R Z1123 u94 94),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨Z599,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2404 u39 39) u45 45),Z3417⟩,⟨Z778,Z1516,Z2626,Z3971⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R u33 Z4091 33),(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,(R (R Z992 u28 28) u148 148),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R u120 Z2900 120)⟩,⟨Z490,(R u71 Z1158 71),(R (R Z2169 u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z665,(R Z1388 u89 89),Z2437,Z3548⟩,⟨Z802,Z1564,(R u60 Z2661 60),Z3992⟩⟩,⟨⟨⟨Z334,Z4139,Z334,Z334⟩,Z1022,Z1869,(R u121 Z2936 121)⟩,⟨Z535,(R Z1205 u56 56),Z2222,Z3259⟩,⟨(R u7 Z710 7),(R Z1442 u124 124),(R Z2484 u110 110),Z3811⟩,⟨Z879,Z1591,(R u101 Z2732 101),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,Z1651,(R u120 Z2793 120)⟩,⟨(R u65 Z418 65),Z1089,Z2052,(R u121 Z3039 121)⟩,⟨Z582,(R u57 Z1242 57),(R Z2325 u110 110),Z3353⟩,⟨Z758,Z1503,Z2586,Z3954⟩⟩,⟨⟨⟨Z181,Z4067,Z181,Z181⟩,Z961,Z1758,(R u120 Z2841 120)⟩,⟨Z476,(R Z1127 u94 94),(R (R (R (R Z2139 u34 34) u41 41) u44 44) u170 170),Z3155⟩,⟨Z629,(R (R Z1340 u94 94) u122 122),Z2411,Z3443⟩,⟨Z787,Z1520,Z2642,Z3975⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,Z997,Z1846,(R u120 Z2905 120)⟩,⟨Z500,(R u71 Z1167 71),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z3225⟩,⟨(R Z676 u142 142),Z1392,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨Z808,Z1572,(R u120 Z2674 120),Z3998⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4145,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨(R Z545 u67 67),(R u120 Z1212 120),Z2254,Z3263⟩,⟨(R u7 Z720 7),(R Z1446 u124 124),(R u121 Z2516 121),Z3825⟩,⟨Z894,Z1597,(R u101 Z2742 101),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R Z1656 u94 94),Z2797⟩,⟨(R Z436 u89 89),(R Z1099 u150 150),(R u120 Z2056 120),(R u57 Z3106 57)⟩,⟨Z591,Z1296,Z2348,Z3373⟩,⟨Z768,Z1507,(R Z2592 u122 122),Z3960⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,(R Z969 u67 67),(R Z1763 u97 97),(R u120 Z2887 120)⟩,⟨Z480,(R u7 Z1135 7),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3178⟩,⟨Z637,(R (R Z1363 u28 28) u155 155),Z2418,Z3501⟩,⟨Z794,Z1555,Z2646,Z3981⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1002,Z1851,(R u120 Z2909 120)⟩,⟨(R (R Z515 u3 3) u9 9),(R u71 Z1174 71),Z2203,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z699 u94 94),Z1423,Z2466,Z3689⟩,⟨(R u65 Z847 65),Z1582,(R u120 Z2680 120),Z4002⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4151,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z557,Z1219,Z2262,(R u120 Z3298 120)⟩,⟨(R Z728 u143 143),(R Z1469 u157 157),(R u121 Z2529 121),Z3939⟩,⟨Z901,Z1606,Z2771,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R (R Z1630 u64 64) u160 160),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z366 71),Z4160,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1067,Z2029,(R u57 Z3012 57)⟩,⟨Z573,(R u120 Z1224 120),(R Z2274 u124 124),Z3306⟩,⟨(R u71 Z742 71),(R (R Z1494 u89 89) u94 94),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,Z945,Z1751,(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,⟨Z459,Z1112,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨Z596,(R (R Z1313 u58 58) u154 154),Z2389,Z3386⟩,⟨Z775,Z1513,(R (R Z2616 u49 49) u179 179),Z3965⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u33 Z4085 33),(R Z190 u67 67),(R Z190 u67 67)⟩,Z982,Z1818,(R u120 Z2895 120)⟩,⟨Z485,(R u7 Z1146 7),(R (R Z2166 u110 110) u122 122),Z3186⟩,⟨Z652,Z1373,(R Z2432 u103 103),Z3522⟩,⟨Z799,Z1560,(R u60 Z2655 60),Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4134,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1019,Z1866,(R u57 Z2925 57)⟩,⟨Z525,Z1193,Z2219,Z3253⟩,⟨(R (R Z704 u94 94) u110 110),Z1432,Z2480,Z3756⟩,⟨Z864,Z1588,(R u120 Z2692 120),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,Z1641,(R u120 Z2790 120)⟩,⟨(R u71 Z370 71),Z1076,(R u120 Z2049 120),(R u121 Z3036 121)⟩,⟨Z577,(R u120 Z1228 120),(R u101 Z2317 101),Z3328⟩,⟨(R u71 Z749 71),(R Z1499 u89 89),Z2577,Z3951⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4063,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z952,Z1755,(R u120 Z2836 120)⟩,⟨Z470,(R Z1124 u94 94),(R Z2112 u97 97),(R u121 Z3144 121)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2406 u39 39) u45 45),Z3424⟩,⟨Z779,Z1517,Z2627,Z3972⟩⟩,⟨⟨⟨Z284,(R u33 Z4093 33),Z284,Z284⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z1843 u35 35) u44 44) u164 164),(R u120 Z2902 120)⟩,⟨Z491,(R u71 Z1161 71),Z2170,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z668,(R Z1389 u89 89),Z2439,Z3550⟩,⟨Z803,Z1565,(R u60 Z2662 60),Z3993⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4140,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,Z1870,(R u121 Z2937 121)⟩,⟨Z538,(R Z1206 u56 56),Z2250,Z3260⟩,⟨(R u7 Z713 7),(R Z1443 u124 124),(R Z2485 u110 110),Z3822⟩,⟨Z882,Z1592,(R u101 Z2734 101),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,(R Z1653 u94 94),(R u120 Z2794 120)⟩,⟨(R u65 Z422 65),Z1091,(R u120 Z2053 120),(R u121 Z3040 121)⟩,⟨Z587,(R u57 Z1248 57),Z2341,Z3357⟩,⟨Z761,Z1504,(R Z2588 u122 122),Z3955⟩⟩,⟨⟨⟨Z182,Z4070,Z182,Z182⟩,(R Z964 u67 67),(R Z1760 u97 97),Z2843⟩,⟨Z477,(R Z1128 u94 94),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3158⟩,⟨Z631,Z1341,Z2412,Z3446⟩,⟨Z788,Z1525,Z2643,Z3978⟩⟩,⟨⟨⟨Z291,Z4106,Z291,Z291⟩,Z998,Z1847,(R u120 Z2906 120)⟩,⟨Z503,(R u71 Z1169 71),(R (R (R Z2195 u35 35) u44 44) u171 171),Z3231⟩,⟨Z679,(R Z1393 u89 89),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z809,Z1579,Z2676,Z3999⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨Z546,Z1213,Z2256,(R u120 Z3292 120)⟩,⟨(R u7 Z722 7),Z1447,(R u121 Z2519 121),Z3854⟩,⟨Z895,Z1598,(R u101 Z2745 101),(R u33 Z4020 33)⟩⟩⟩,⟨⟨⟨⟨Z87,Z4050,Z87,Z87⟩,Z926,Z1657,Z2798⟩,⟨Z440,(R Z1101 u150 150),(R u120 Z2057 120),(R u57 Z3112 57)⟩,⟨Z592,Z1305,(R (R Z2353 u38 38) u45 45),Z3376⟩,⟨Z770,Z1509,(R Z2593 u122 122),Z3961⟩⟩,⟨⟨⟨Z186,Z4074,Z186,Z186⟩,Z970,Z1799,(R u120 Z2888 120)⟩,⟨Z481,(R u7 Z1137 7),Z2145,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z644,(R (R Z1364 u28 28) u155 155),Z2420,Z3503⟩,⟨Z795,Z1556,Z2647,Z3982⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4112,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1009,Z1853,(R u120 Z2910 120)⟩,⟨(R (R Z519 u3 3) u9 9),(R u71 Z1175 71),Z2205,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z700 u110 110),Z1425,Z2468,Z3690⟩,⟨(R u65 Z849 65),Z1583,Z2683,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4152,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,(R u101 Z1938 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1220,Z2264,(R u120 Z3299 120)⟩,⟨(R u71 Z733 71),(R Z1470 u157 157),(R u121 Z2532 121),Z3940⟩,⟨Z902,Z1608,(R (R (R Z2776 u38 38) u53 53) u56 56),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4034,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z907,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2784⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),(R (R (R Z2034 u38 38) u39 39) u56 56),(R u57 Z3013 57)⟩,⟨Z574,Z1225,(R Z2275 u124 124),(R u120 Z3310 120)⟩,⟨(R u71 Z745 71),(R (R Z1495 u89 89) u94 94),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,Z947,Z1752,(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,⟨(R (R Z464 u2 2) u9 9),Z1114,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨Z597,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2392,Z3388⟩,⟨Z776,Z1514,(R (R (R Z2618 u35 35) u49 49) u179 179),(R u33 Z3966 33)⟩⟩,⟨⟨⟨Z247,(R u33 Z4087 33),Z247,Z247⟩,Z989,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R u120 Z2896 120)⟩,⟨Z486,(R u7 Z1148 7),(R Z2167 u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨Z653,Z1384,(R Z2434 u103 103),Z3524⟩,⟨Z800,Z1562,(R u60 Z2656 60),Z3990⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4135,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1020,Z1867,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨Z529,Z1196,Z2220,Z3257⟩,⟨Z705,Z1434,(R Z2482 u110 110),Z3757⟩,⟨Z875,Z1589,(R Z2697 u124 124),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,Z1649,(R u120 Z2791 120)⟩,⟨Z386,Z1080,Z2050,(R u121 Z3037 121)⟩,⟨Z579,Z1229,(R u101 Z2320 101),Z3351⟩,⟨(R u71 Z751 71),Z1501,Z2579,Z3952⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,Z954,Z1756,(R u120 Z2837 120)⟩,⟨Z472,Z1125,Z2117,(R u121 Z3149 121)⟩,⟨Z626,(R (R Z1338 u89 89) u122 122),(R (R Z2408 u39 39) u45 45),Z3425⟩,⟨Z780,Z1518,Z2636,Z3973⟩⟩,⟨⟨⟨Z287,(R u33 Z4099 33),Z287,Z287⟩,(R (R Z995 u28 28) u148 148),(R (R (R Z1844 u34 34) u44 44) u164 164),(R u120 Z2903 120)⟩,⟨Z493,(R u71 Z1163 71),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z671,(R Z1390 u89 89),Z2444,Z3555⟩,⟨Z804,Z1566,Z2663,Z3994⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4141,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1046 u5 5) u17 17) u53 53),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨(R Z540 u67 67),Z1209,Z2251,Z3261⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),Z2486,Z3823⟩,⟨Z891,Z1594,(R u101 Z2736 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R Z1654 u94 94),(R u120 Z2795 120)⟩,⟨(R u65 Z424 65),Z1094,(R u120 Z2054 120),(R u121 Z3041 121)⟩,⟨Z588,(R (R Z1256 u9 9) u17 17),Z2342,Z3359⟩,⟨Z764,Z1505,(R Z2589 u122 122),Z3958⟩⟩,⟨⟨⟨Z183,Z4071,Z183,Z183⟩,(R Z966 u67 67),(R Z1761 u97 97),Z2850⟩,⟨Z478,Z1129,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3166⟩,⟨Z632,Z1358,Z2414,Z3469⟩,⟨Z790,Z1553,Z2644,Z3979⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,Z999,Z1848,(R u120 Z2907 120)⟩,⟨Z512,(R u71 Z1171 71),Z2198,(R (R Z3232 u64 64) u191 191)⟩,⟨Z680,Z1421,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u65 Z840 65),Z1580,Z2677,Z4000⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4147,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1053,(R u101 Z1932 101),Z2999⟩,⟨Z547,(R u120 Z1215 120),Z2258,Z3293⟩,⟨(R u7 Z723 7),Z1448,(R u121 Z2523 121),Z3866⟩,⟨Z897,Z1603,Z2748,Z4022⟩⟩⟩,⟨⟨⟨⟨Z141,(R u33 Z4051 33),Z141,Z141⟩,(R (R Z938 u3 3) u17 17),(R Z1658 u94 94),Z2799⟩,⟨Z452,(R Z1102 u150 150),(R Z2059 u103 103),(R u57 Z3118 57)⟩,⟨Z593,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2354 u38 38) u45 45),Z3382⟩,⟨Z771,Z1510,Z2594,Z3962⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,Z971,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2890 120)⟩,⟨Z482,(R u7 Z1139 7),Z2147,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),(R (R Z1365 u28 28) u155 155),Z2427,Z3505⟩,⟨Z796,Z1557,(R u60 Z2649 60),Z3983⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4113,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1011,Z1854,(R u120 Z2911 120)⟩,⟨Z520,Z1182,Z2214,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z701 u94 94) u110 110),Z1426,Z2470,Z3694⟩,⟨(R u65 Z853 65),Z1584,(R u120 Z2685 120),Z4005⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4153,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,(R u101 Z1941 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u120 Z1221 120),Z2267,Z3300⟩,⟨(R u71 Z736 71),(R Z1473 u157 157),(R Z2537 u97 97),Z3941⟩,⟨Z903,Z1609,(R (R (R Z2777 u38 38) u53 53) u56 56),Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481207 ok2481207)
