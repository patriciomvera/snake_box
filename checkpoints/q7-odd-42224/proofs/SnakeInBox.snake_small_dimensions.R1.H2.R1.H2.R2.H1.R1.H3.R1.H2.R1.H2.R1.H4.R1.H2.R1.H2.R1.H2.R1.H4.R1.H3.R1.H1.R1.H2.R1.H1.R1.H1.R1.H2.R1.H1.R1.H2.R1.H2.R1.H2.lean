import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2364248 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (lf 3984712917445207425036) (lf 941365585509941392) (lf 8389501021)) (node (lf 14027202705) (lf 828761849185206420) (lf 53332555817045) (lf 3309861)) (node (lf 10404369013426501148690) (lf 11658630516849915559964) (lf 141302345490653) (lf 117657945423896)) (node (lf 123708011454623) (lf 13758963909) (lf 1144045712428351662) (lf 105565599039546))) (node (node (lf 1122313) (lf 3154468903) (lf 119311307530437) (lf 141304358953151)) (node (lf 99516339658901) (lf 9076653869361651925142) (lf 123709890977949) (lf 3211591)) (node (lf 121506840682637) (lf 69823216672799) (lf 129757741858980) (lf 117658213859356)) (node (lf 6644097059) (lf 110514274869385) (lf 811059) (lf 116561118134336))) (node (node (lf 95118293082253) (lf 4362477615) (lf 118211661586583) (lf 1157564759124213952)) (node (lf 84022336846697872777953286) (lf 8254873627) (lf 9298154428528259072156) (lf 3342687)) (node (lf 3468267126628559306774) (lf 140200551833775) (lf 4501501009324950700074) (lf 123156845821996)) (node (lf 1368103) (lf 1925327) (lf 974935) (lf 1695944))) (node (node (lf 113261375897744) (lf 3557187603) (lf 123709622395033) (lf 3162383)) (node (lf 17593863929864) (lf 3959857197) (lf 123710025162911) (lf 15033171975)) (node (lf 53330676293663) (lf 141300197695649) (lf 130307497500845) (lf 15436513332)) (node (lf 101166211170440) (lf 8707854109071898083468) (lf 8389615675) (lf 1884239)))) (node (node (node (node (lf 1613961) (lf 139653010145376) (lf 1613961) (lf 1613961)) (lf 95119232770189) (lf 6107603027) (lf 1153060609606910172)) (node (lf 3025491222364862709779) (lf 34638307680279) (lf 53332555767885) (lf 3326247)) (node (lf 119857371906203) (lf 35738356244535) (lf 141302345441441) (lf 138548666662936)) (node (lf 106113677893777) (lf 125908377247941) (lf 909361) (lf 13893058618))) (node (node (lf 13490069641) (lf 11879702699) (lf 990909030104334484) (lf 9445881521099734106334)) (node (lf 117110136316053) (lf 106115288719541) (lf 139103322218709) (lf 3195211)) (node (lf 990879889489084556) (lf 106115691405471) (lf 129757741613220) (lf 138548935098396)) (node (lf 1315079681447600162) (lf 936859236700815496) (lf 2023651) (lf 15436611648))) (node (node (lf 112711552966797) (lf 11215908654132681342992) (lf 9076770979996205891734) (lf 3187075)) (node (lf 118208171548823) (lf 138001528610987) (lf 69825498701915) (lf 3187075)) (node (lf 14966595743) (lf 9371810785588751548574) (lf 16040943787) (lf 139649520484396)) (node (lf 15503581351) (lf 6241787981) (lf 7986667575) (lf 1867976))) (node (node (lf 5435957261) (lf 3959840787) (lf 1794139) (lf 3326223)) (node (lf 119309428007061) (lf 8389091373) (lf 140202699579551) (lf 17046683655)) (node (lf 53328528777233) (lf 1153027620231119008) (lf 1135037413930401964) (lf 105565330604086)) (node (lf 58826892337187) (lf 909391) (lf 17114833147) (lf 17046683727)))) (node (node (node (node (lf 1351829) (lf 16913318012) (lf 1351829) (lf 1351829)) (lf 792728653582860428) (lf 14698586323) (lf 140754468831452)) (node (lf 46732801122323) (lf 531458844581576726) (lf 53332555702301) (lf 3244349)) (node (lf 6241394717) (lf 69823350956087) (lf 9445746397715736690848) (lf 100066027552796)) (node (lf 123708011454617) (lf 1026937276964864197) (lf 60480387940400) (lf 15302344762))) (node (node (lf 10268844169) (lf 11745452199) (lf 47834326425623) (lf 9445881518900173848766)) (node (lf 14295670933) (lf 106115288719513) (lf 139103322218653) (lf 3178845)) (node (lf 2214846487) (lf 140200686117047) (lf 1071983720075411622) (lf 102266124582956)) (node (lf 15369347237) (lf 647245) (lf 2056403) (lf 14227767363))) (node (node (lf 647199) (lf 12953460909) (lf 119311441764553) (lf 3260675)) (node (lf 117658348617879) (lf 1126004372998078634) (lf 69825364451415) (lf 11543085063)) (node (lf 12819095703) (lf 1581121) (lf 8389501035) (lf 12080144436)) (node (lf 12416508069) (lf 14027432133) (lf 16577781975) (lf 14227767375))) (node (node (lf 3288604689) (lf 1482805) (lf 14967087323) (lf 3227927)) (node (lf 7969714099905612644488) (lf 8389140533) (lf 53332690051105) (lf 100065759117336)) (node (lf 53330676293657) (lf 565315) (lf 8523735087) (lf 13893025846)) (node (lf 129205167055019) (lf 1958095) (lf 17114816747) (lf 15302557780)))) (node (node (node (lf 73735) (lf 1062946280693858444) (lf 50583239802948) (lf 572024230805094462)) (node (lf 46732801187861) (lf 105015642841255) (lf 68725718556701) (lf 3350935)) (node (lf 121506840682651) (lf 69823216705591) (lf 15772459235) (lf 13423050780)) (node (lf 8265006124671624741008) (lf 117661570236615) (lf 974899) (lf 12885450816))) (node (node (lf 1155085) (lf 16040452263) (lf 531476438915268630) (lf 141304358772929)) (node (lf 30238650343447) (lf 12416622745) (lf 139103053652125) (lf 3244383)) (node (lf 6375596059) (lf 105015911309471) (lf 1925227) (lf 11543371820)) (node (lf 12148121765) (lf 1695949) (lf 1728691) (lf 1884227))) (node (node (lf 1433745) (lf 1466419) (lf 119311441666201) (lf 3350935)) (node (lf 18143619768341) (lf 4362559541) (lf 105785658223678075989245982) (lf 12885426183)) (node (lf 1318945) (lf 106115691389105) (lf 130307900350637) (lf 116560312827956)) (node (lf 12416508041) (lf 15906480325) (lf 2056315) (lf 15033172047))) (node (node (lf 10805715081) (lf 101716973740181) (lf 14967070875) (lf 3326235)) (node (lf 7969822190145161560200) (lf 3557138461) (lf 53332622934048) (lf 13423018008)) (node (lf 88521357631641) (lf 1613893) (lf 140203773485231) (lf 15302311990)) (node (lf 1417261) (lf 6510223377) (lf 16846119099) (lf 123159664394326))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15302656096) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 97318390292645) (lf 1008921229322190992) (lf 68727664902236)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 68725987057755) (lf 3211559)) (node (lf 102815008792731) (lf 11658900736126495326236) (lf 141302345490649) (lf 123155503644696)) (node (lf 88521223381137) (lf 125908377215173) (lf 909421) (lf 12482797626))) (node (node (lf 145136608681990) (lf 4228243495) (lf 990910679573217476) (lf 141304358887647)) (node (lf 117108525703317) (lf 9076626847213796245654) (lf 139103053766869) (lf 3227975)) (node (lf 121506572181645) (lf 96114251527134608856825886) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 3615787041520735256611) (lf 114912455614601) (lf 679987) (lf 117660629778496))) (node (node (lf 11611119757) (lf 35737416605713) (lf 9076798002144061571270) (lf 141304291655872)) (node (lf 84023517438318590189256710) (lf 4501284809600976371738) (lf 9298167940976408625308) (lf 3228003)) (node (lf 10805829787) (lf 140200551833759) (lf 16040960235) (lf 15302230060)) (node (lf 30239724199971) (lf 1925339) (lf 974903) (lf 14228717652))) (node (node (lf 1187857) (lf 3959873587) (lf 1008925627905638600) (lf 3211535)) (node (lf 119307817394327) (lf 3959857181) (lf 140202833862815) (lf 1867783)) (node (lf 18143888220177) (lf 141300197630113) (lf 139104127393965) (lf 138550545711156)) (node (lf 101166882275464) (lf 663631) (lf 8523833451) (lf 1884367)))) (node (node (node (node (lf 1220749) (lf 1884388) (lf 1220749) (lf 1220749)) (lf 130303739125925) (lf 5704933395) (lf 140754468946156)) (node (lf 1220629) (lf 34638307581975) (lf 68725987057749) (lf 3244331)) (node (lf 119859250970779) (lf 69823350956091) (lf 8302034753247350751392) (lf 139648178307096)) (node (lf 123705863938193) (lf 14295867589) (lf 7449747505) (lf 116560715481146))) (node (node (lf 1253513) (lf 11879702695) (lf 990910679573102740) (lf 9445881521099734106302)) (node (lf 12147990677) (lf 12416639157) (lf 123709890928797) (lf 3244363)) (node (lf 990878240020267148) (lf 140200686117051) (lf 131407143297191) (lf 139648446742556)) (node (lf 160531650748450) (lf 972888033719779464) (lf 2023635) (lf 138551351017536))) (node (node (lf 253969) (lf 11879702701) (lf 9076798002144061472918) (lf 3195139)) (node (lf 118209782161559) (lf 102816351084699) (lf 69825498701911) (lf 3219847)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 15772442795) (lf 100067638165556)) (node (lf 15503646887) (lf 6241755205) (lf 17114783975) (lf 1884360))) (node (node (lf 2214731785) (lf 12282405043) (lf 6376104027) (lf 3178773)) (node (lf 119309428072601) (lf 8389091357) (lf 8265145767599913156766) (lf 85772107743256)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 1957999) (lf 12214362166)) (node (lf 10994736874783114616866) (lf 1712335) (lf 16980599019) (lf 17047347326)))) (node (node (node (node (lf 1613973) (lf 17047535742) (lf 1613973) (lf 1613973)) (lf 1062946280693907620) (lf 14698602707) (lf 2089087)) (node (lf 29139004497941) (lf 531454995955236886) (lf 68725987057693) (lf 3277117)) (node (lf 3394345040695296950284) (lf 69823350956079) (lf 1859683) (lf 102265050841116)) (node (lf 123708011454609) (lf 1630279) (lf 1007735) (lf 15436562490))) (node (node (lf 110511187435657) (lf 12819226795) (lf 531476438915366982) (lf 9408965512754617893054)) (node (lf 954862087519273109) (lf 12416639129) (lf 139103053717709) (lf 3277149)) (node (lf 4228128799) (lf 140200686117039) (lf 1108012517094375590) (lf 105564659515436)) (node (lf 1482917) (lf 745551) (lf 2056371) (lf 14362001475))) (node (node (lf 647215) (lf 11879686289) (lf 119311441764505) (lf 3285391)) (node (lf 117659959230615) (lf 1126004372998078618) (lf 69825364418591) (lf 12080021511)) (node (lf 14966579351) (lf 4362592305) (lf 8389501005) (lf 13423247412)) (node (lf 11208532105) (lf 14832771277) (lf 16577781943) (lf 14228774996))) (node (node (lf 5436088337) (lf 3557187621) (lf 14832853203) (lf 3277079)) (node (lf 7969822190145161576596) (lf 4362444829) (lf 53332689952801) (lf 102264782405656)) (node (lf 53330676293649) (lf 581699) (lf 69826438324271) (lf 116560447045686)) (node (lf 102266259734699) (lf 1712209) (lf 17114816731) (lf 15436775508)))) (node (node (node (lf 188423) (lf 1433647) (lf 50583239802900) (lf 572024230804963390)) (node (lf 10182836931263069331474) (lf 135802505322663) (lf 105181121531399715726917660) (lf 3178821)) (node (lf 86322065875085) (lf 69823216705583) (lf 15772475619) (lf 10469629980)) (node (lf 2617548835) (lf 126457663258823) (lf 1007699) (lf 13423345728))) (node (node (lf 1207006483456327693) (lf 16040583343) (lf 122610110882003) (lf 141304224555201)) (node (lf 47832447000599) (lf 12953526425) (lf 9298167940976811344076) (lf 3277151)) (node (lf 4228112407) (lf 140200551866551) (lf 7449976939) (lf 13892943916)) (node (lf 125906229502117) (lf 1794253) (lf 1126035161941164210) (lf 16912449603))) (node (node (lf 1433759) (lf 3691421747) (lf 123709622493385) (lf 3178761)) (node (lf 17593863946260) (lf 4362559533) (lf 123710025195735) (lf 1695751)) (node (lf 18144022470681) (lf 141300197744825) (lf 139104127639725) (lf 117659824472116)) (node (lf 828759099600830600) (lf 15906611405) (lf 8523849851) (lf 15034081376))) (node (node (lf 11879456905) (lf 99517816152213) (lf 16846119067) (lf 3178785)) (node (lf 1269787) (lf 8389042221) (lf 53332622835744) (lf 10201194520)) (node (lf 106113677910173) (lf 178125984538690) (lf 140203773452463) (lf 15436529718)) (node (lf 3020251173) (lf 123709085556881) (lf 2072701) (lf 15302574166))))) (node (node (node (node (node (lf 1220745) (lf 15436873824) (lf 1220745) (lf 1220745)) (lf 97318390292621) (lf 1728595) (lf 141304224768221)) (node (lf 1543675923) (lf 101167217803412) (lf 53332555816989) (lf 3227943)) (node (lf 120409073885339) (lf 11658900732827557789724) (lf 141302345474265) (lf 15302066200)) (node (lf 106113677893785) (lf 14295834821) (lf 7449976913) (lf 13423296570))) (node (node (lf 10268844169) (lf 7449468967) (lf 990910679573217428) (lf 141304358887615)) (node (lf 12147957909) (lf 9076653869361651826838) (lf 121510733455517) (lf 3342663)) (node (lf 720662262378037388) (lf 106115691405495) (lf 125909249589412) (lf 15302098972)) (node (lf 1351717) (lf 119310502125705) (lf 549504032302579762) (lf 123158187999296))) (node (node (lf 13758603405) (lf 4362477613) (lf 8191327264458147414166) (lf 141304157438144)) (node (lf 84023517546408279781031942) (lf 105015911276699) (lf 1826911) (lf 3285391)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 15906726115) (lf 15436447788)) (node (lf 1324083581831888902) (lf 128657491869900) (lf 8523800663) (lf 14362935382))) (node (node (lf 1140957193) (lf 3691405347) (lf 1008925627905540248) (lf 3244303)) (node (lf 119307280507017) (lf 8389091381) (lf 140202699612375) (lf 1884167)) (node (lf 35736342732825) (lf 869299194036617376) (lf 1135037413930598604) (lf 139650057355316)) (node (lf 101166882259080) (lf 647239) (lf 8523833435) (lf 16912449615)))) (node (node (node (node (lf 1351821) (lf 16913301628) (lf 1351821) (lf 1351821)) (lf 130303739125901) (lf 6107619411) (lf 140754468946140)) (node (lf 29138736029715) (lf 279253416822489110) (lf 53332555767837) (lf 3178801)) (node (lf 1286173) (lf 35738356211759) (lf 9445746397716005191840) (lf 94568469331996)) (node (lf 123708011454621) (lf 15369609413) (lf 7315529777) (lf 117660227125306))) (node (node (lf 13490135177) (lf 12819243183) (lf 1761367) (lf 9445881521099733975230)) (node (lf 14295474325) (lf 101717107974297) (lf 139103322218701) (lf 3260747)) (node (lf 990879889489035404) (lf 106115691372719) (lf 1108016365720846534) (lf 98967589650476)) (node (lf 12148121765) (lf 972891882211819656) (lf 2023603) (lf 139650862661696))) (node (node (lf 647185) (lf 106114751783085) (lf 9076798001593970114710) (lf 3227907)) (node (lf 118209782210711) (lf 138001260044443) (lf 53332690001951) (lf 10200743943)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 9224444023324234498218) (lf 102266661453876)) (node (lf 126456052433063) (lf 7315497029) (lf 17114783959) (lf 16913072252))) (node (node (lf 3288473609) (lf 12550840499) (lf 6376087579) (lf 3195157)) (node (lf 119309428007049) (lf 4362510381) (lf 9371954918371161129118) (lf 94568200896536)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 8523735147) (lf 13423263798)) (node (lf 102816082665643) (lf 1695943) (lf 16980599003) (lf 117661971955796)))) (node (node (node (node (lf 1613989) (lf 139654889193596) (lf 1613989) (lf 1613989)) (lf 1062946280693907596) (lf 119861130461395) (lf 69827243663423)) (node (lf 46731190542357) (lf 531458844581478422) (lf 68725718556749) (lf 3326269)) (node (lf 88521223397525) (lf 69823350956063) (lf 1594332548849745954) (lf 105563585773596)) (node (lf 8264866511433774596240) (lf 1468216364241534982) (lf 974947) (lf 138550948364346))) (node (node (lf 13490069641) (lf 16040452267) (lf 531476438915366934) (lf 141304359002337)) (node (lf 1237015) (lf 12953526453) (lf 121510330736797) (lf 3162463)) (node (lf 6375612447) (lf 140200686117023) (lf 1108016365720617126) (lf 11543273516)) (node (lf 15369412773) (lf 876623) (lf 1859795) (lf 15033172035))) (node (node (lf 9961593105864873607174) (lf 106114751766673) (lf 123709622509769) (lf 3293443)) (node (lf 117659959279767) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 12214255623)) (node (lf 14966841503) (lf 4362592289) (lf 8389500973) (lf 12080242740)) (node (lf 12416589991) (lf 15906513101) (lf 16577650871) (lf 14362001487))) (node (node (lf 5436219409) (lf 3557072917) (lf 16846135515) (lf 3326231)) (node (lf 7969822186296669536392) (lf 8389140525) (lf 53332555735073) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 680003) (lf 140203773485287) (lf 117659958689846)) (node (lf 128654538801323) (lf 6510223437) (lf 17114816699) (lf 138552693194836)))) (node (node (node (lf 319495) (lf 3288719399) (lf 46734747664404) (lf 572024230268092478)) (node (lf 10182981046451145187346) (lf 7010591510958326464662) (lf 123709890978005) (lf 3195205)) (node (lf 121506572230805) (lf 69823216705567) (lf 128658297356515) (lf 13892812828)) (node (lf 6644080675) (lf 126458200178887) (lf 1007667) (lf 12885549120))) (node (node (lf 10537279629) (lf 8781505959783715651750) (lf 122610110881943) (lf 141304291885280)) (node (lf 47832446984211) (lf 864792845495992472) (lf 8265136760400524181660) (lf 3293535)) (node (lf 6375596055) (lf 140200551866543) (lf 7449960547) (lf 116559775957036)) (node (lf 15369347237) (lf 1925325) (lf 2023543) (lf 17046683715))) (node (node (lf 1695903) (lf 3959857203) (lf 123709622493337) (lf 3227913)) (node (lf 13745371906056) (lf 4362559517) (lf 140202833862875) (lf 14227767303)) (node (lf 35736342749209) (lf 141300197744801) (lf 139104127590605) (lf 123157382692916)) (node (lf 101166882275492) (lf 14832738445) (lf 8389615723) (lf 1867855))) (node (node (lf 11879587985) (lf 101167217918116) (lf 9224371956933029675162) (lf 3178789)) (node (lf 10404368998033204142098) (lf 8389042205) (lf 53332488618016) (lf 13892780056)) (node (lf 123705863954589) (lf 117111747322053) (lf 1076488969238724782) (lf 138550679928886)) (node (lf 3288703013) (lf 123709085524113) (lf 8389615725) (lf 15436791894))))) (node (node (node (node (node (lf 1351817) (lf 138553498501216) (lf 1351817) (lf 1351817)) (lf 130304007577771) (lf 5839167571) (lf 141304224653533)) (node (lf 1812127763) (lf 1499191) (lf 68725718605909) (lf 3309863)) (node (lf 120409073901723) (lf 1564735) (lf 141302345474209) (lf 15436283928)) (node (lf 123705863938201) (lf 15369576645) (lf 909393) (lf 12482895930))) (node (node (lf 1187977) (lf 7449600047) (lf 972894631594852500) (lf 140203773386943)) (node (lf 14295441557) (lf 9076653868811560468630) (lf 139103053766813) (lf 3162443)) (node (lf 990879889489084564) (lf 106115691405487) (lf 1062975421309026468) (lf 15436316700)) (node (lf 29140078338083) (lf 972891882211819716) (lf 2056439) (lf 15302393920))) (node (node (lf 13758734477) (lf 4362477585) (lf 9076798002144061571222) (lf 3162371)) (node (lf 100615985504407) (lf 105015911211163) (lf 53332690034775) (lf 3252619)) (node (lf 12819112095) (lf 9371810785588751548590) (lf 15906726059) (lf 138550008840236)) (node (lf 12282355879) (lf 5436448837) (lf 8523800631) (lf 15034024032))) (node (node (lf 2214731789) (lf 3691405331) (lf 1008925627771322520) (lf 3260687)) (node (lf 119307280490633) (lf 3959791645) (lf 122610245099679) (lf 16912449543)) (node (lf 53328528777241) (lf 1153027620231119024) (lf 1067481769849749676) (lf 102266795671606)) (node (lf 1400875) (lf 778319) (lf 8523833403) (lf 16913129596)))) (node (node (node (node (lf 1613965) (lf 17047519358) (lf 1613965) (lf 1613965)) (lf 130303739076749) (lf 14430150867) (lf 139105000063196)) (node (lf 46730922074131) (lf 531458844581576742) (lf 68725987057741) (lf 3195197)) (node (lf 2214830101) (lf 35738356211743) (lf 9445746397716005126304) (lf 98966515908636)) (node (lf 106113677861009) (lf 15369674949) (lf 663601) (lf 123157785346106))) (node (node (lf 1646729) (lf 16040468655) (lf 52232641470487) (lf 9445881521099197104318)) (node (lf 117110136348821) (lf 12953526455) (lf 123709890863261) (lf 3342667)) (node (lf 2214846491) (lf 106115691372703) (lf 1108016365720846502) (lf 100067101294636)) (node (lf 1417381) (lf 972891882211803272) (lf 2056419) (lf 1695811))) (node (node (lf 385055) (lf 12953460911) (lf 123709622509781) (lf 3252619)) (node (lf 100066162573463) (lf 855786745484361882) (lf 69825498701855) (lf 10469212167)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 1941613) (lf 105565196386356)) (node (lf 11879637157) (lf 7315628109) (lf 17114783927) (lf 17047289982))) (node (node (lf 5435957257) (lf 12550856883) (lf 6107586587) (lf 3211543)) (node (lf 6789122479188201341064) (lf 4362510365) (lf 1843297) (lf 98966247473176)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 7449960495) (lf 12214460470)) (node (lf 129205167038635) (lf 1827023) (lf 16980598971) (lf 123159530176596)))) (node (node (node (lf 882795696851353736) (lf 1062944631225090188) (lf 1744981) (lf 572024230805094494)) (node (lf 46732801155093) (lf 105015777091735) (lf 51132995575837) (lf 3277119)) (node (lf 88521223397517) (lf 34638576148511) (lf 15504023779) (lf 10469531676)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 974931) (lf 139650460008506))) (node (node (lf 13490135177) (lf 12819226791) (lf 531472590289027094) (lf 141304359002305)) (node (lf 30238247673875) (lf 106115288703129) (lf 139103053717661) (lf 3211615)) (node (lf 2080595991) (lf 105015911309487) (lf 9076870067985174806694) (lf 13423181868)) (node (lf 1876133) (lf 12175328519692063703106) (lf 1859763) (lf 1867843))) (node (node (lf 1302673) (lf 12953460881) (lf 123709622509721) (lf 3326211)) (node (lf 1253401) (lf 1126002723126591642) (lf 105785658228184424664121374) (lf 12482723847)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 139104127639781) (lf 13893009460)) (node (lf 11879637129) (lf 14832738501) (lf 1144050110474928310) (lf 14362992726))) (node (node (lf 10805715085) (lf 29140413874196) (lf 14832853147) (lf 3195163)) (node (lf 7969822190145161576584) (lf 8389140509) (lf 53332622934096) (lf 10201096216)) (node (lf 87046201075363972919820304) (lf 811075) (lf 131407411994799) (lf 123157516910646)) (node (lf 128655344124075) (lf 53331750395921) (lf 16846250171) (lf 139652204838996)))) (node (node (node (lf 581639) (lf 7449485359) (lf 50583239688212) (lf 572022031244836926)) (node (lf 10537345173) (lf 9076653869361651925158) (lf 139103322218715) (lf 3342661)) (node (lf 121506572230797) (lf 69823216672815) (lf 129757741859012) (lf 116558702215196)) (node (lf 2886000675) (lf 119310502125765) (lf 811091) (lf 13893107776))) (node (node (lf 11611021453) (lf 1450033) (lf 122609976631447) (lf 141304291885248)) (node (lf 47832447049751) (lf 1531963) (lf 9298167940976811344028) (lf 3318163)) (node (lf 6375858207) (lf 140200551866527) (lf 7449960491) (lf 117659287601196)) (node (lf 15369412773) (lf 1794255) (lf 1040503) (lf 1638479))) (node (node (lf 1695919) (lf 3557187619) (lf 119311307448473) (lf 3178765)) (node (lf 17593863946248) (lf 8389140539) (lf 140202833862871) (lf 14362001415)) (node (lf 53328528793625) (lf 141300197695665) (lf 139104127590573) (lf 15302295604)) (node (lf 96768164659336) (lf 15906480269) (lf 8389615707) (lf 1867983))) (node (node (lf 14027071633) (lf 101167217918100) (lf 1810525) (lf 3227941)) (node (lf 10404369013426501156891) (lf 8388976669) (lf 123710025212113) (lf 116558433779736)) (node (lf 106113677910169) (lf 125907840344261) (lf 1144045712696787118) (lf 139650191573046)) (node (lf 7315234853) (lf 1008921229322191048) (lf 8389615709) (lf 138552827412566))))))
set_option maxRecDepth 524288 in
private def p2364248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ae1dc83bf097526a62e085c30ee9269e43e8712934b0c1c4b8887d0f2d268e04183dd008213024d0c0970dd5267e195836a90471154411499d80d6196a4cdc0b5052526662038418932f0de429449958b36180a27fc76908fe13fc37a80971102106c20f81a50b360de43d386031327153c29444ff8f5200dc17d87330f3e11fc20b85fb09fe1e8c203841906f21e9c4a3c1b11121148e0d885170a4513fe27f89469323101c20d48a185420a7c06388a0931b06140c884be928f11642e88397132212ec2398471088523ee2df881289ff11842e8839711f626441d68947078a13fc1fe8577131a112a4c8c3d707a60e9a420c5d1072e145c296844b0ad621024c5c32f065a0182411c6390b9a137c28883d307fa208c4c5498f8b861dea439c25710e50d0e1a0834300c1263606480609317229c31646318062020a317c6310b4e18ba4c4c2bb06dd261e13782d2930b166c20c4983806e07824c0c407086d25fe0e4857b0a5d25f628b852c8987095c1b744bf89860eec25f497b816a111a4bcc0b5098a111a4bbc54903e925d60208027035e020c10883fb12e707bc1e244c7806a078a206c40d098e10ca4b8c5db0c3525be0208183025925b601b81e28cbb1b1c32e4875855e21d24b5c4490896104c276496984a20d9a4b3c2b50509259617887ac8d5f1abc1db496384da0a0a4b0c25b0525257e25b842492bb103c228842490ef0a8c150823710ed256e2fb890a92b316d429b4957812e03824aac0e104ee00840d281da92a7244c43a4951806e06144a7c09f01f125362d6827c929700dc1d549498916106a4a3c39711f614b428d83c4928b166c20d4943817202dc327494184ee168c20d493f81761724148468d84aa0934030424984921a3402a493d82ce13f2331c66300a924ee054827e927302bc13f4937829e042a49ac563123124ce0e5829e926306d415a827c925f06ec141492d8b861dfa355c6ab076d24ae1ee821889e313c406d492982e2036a493c379083d24962d785209247032c15982a092430124096491f812e107248ec37f0a3d246e1ef812c915717a43f588ab12361574407491b8bd2203c2f487eb1156246c1bf87ce923716bc28f46ad8aba1482329c3b70ca61ab248cc0490431245e11881f6905716bc28c882b0c1124561c38524922702d406d491183de085a487c1b703c2002429248d98a2e2362486c01b003a0a4a480c4a31201242e137832505a524261ed85470789241e23b810886db063c12b82bb06d92416136827c8d2f199c362869692070524335c07d00c10276001809d0c8e1b243354901882210a247fc1b711fb0e3c29241f38bd2145c2ba85570a5e18ac2a6852103920cac0d881f291f7136c47cc413088523de28c851e91eb029c21348f3805a0e141d5422f80fa08bc03046a786f61a9c364869a8c93192435383b691e3032c1cb844891df0b4c23c863291db150c2bf823b046a0b4230fc397111216d4299406d80da01ac1ab461d880e10d22c9c61f0b261872475c5990b3a186a474c185030e1e92473c5c706320a42472c24b03b522ee23088ba91c7235c03088e182060ce416948d783da235a461c1ed1185237e1278365046e078a46ec5d50541213631b884c91b70e5c22646a98d520eda46cc3970ba214ca46bc33705a1235616d879491a7201c17a874091a306d414048cf8206055a466c76705c21cba465c33d067e0182464c5ef0bea18f2463c635118b137c2e6862c9187040c03048c18c86183245fc307062222e416948bd814612dc20784249177061c07848b98bde17d440a48b7869a0b4a443c26f02060ce4443487d864e21f245ac4cb0c3522ce0a1889985a60b5c0a388989163092c03048af86760a82456c5b5084922ae2f585ed0789214639187290e561c3431a885091530bb416c8730914f0ccc19a8060914b122c27e48a3864a0a82450c1c700c1227e1788708913b0bb41788746913711840c380f6913308cc03048978a2e147a44ac55f0a41224e1c188918a2e1492447c1cb03c1223623e83c4911717a43044889872e174422448518bd22142443c2a1110b169c169488387061492440c25b04ed21fe19885cf0c5521f6194806090eb071c43a832d10f716b41524879845a21de0a3806090eb0cb414e4873849e0182438c407083921be1cb853290db19bc33bc6cb0ced21ae12881ad056a076a434c55f0c15219e246841e90cb06c40ef4863835a1d0a430c2b905761d3a42fc3830755217631a87a490b711840c880f690b317343144857829e042242ac3190c35214e02a83b70cc61b2c35444218b6a108429248518c1618342ad882e909f12dc306484d8bd2182a425c48d02d613e2424c5ef0b75211e28b852e908b052c0674843899613e2420c4c50c2d20fe25b860e907b09ac0e5829f0a6614d428d823b0afd20ee25784a10789196e02a80230cc21b2432d483982060b4a41bc0af050519a602082188cb3015432c8668906b0de420e483383ee0852418c2b506cd193e00180550c961b2c331464d8006193c326482f894612cc1e2482d816a0a42415c49f095a0f12414c05700b20d12413c003076e193436386aa8d1b1984364868c904b0b1c10a48238be217cc1e24821831605f4030481f831a0daa40ec5c9017610da40dc0bf099a0c3c40cc4350b460a4240bc3830845) (q (ReplayFast.packedGroup 6 0x1ec4938016930f26ec4a983b705ca1cc439d8257049e23240308103130d12fe4dd895306c61cec04f84be92a70edc39d898d0dda025c157836502b206240bd895300c126361db84170bf62634158836493770edc39d89bb055e270612b824f06d226fe0bd806093770edc4dcc2af06cd12fe1588257049e01840638510876f0c941728730806703cc01983b704a212fa4dac5d5019a0a82484c5b30c59141e1ed83dd042912fe48485fb082e12fc1578506936716cc14f450786ca141c1b34909864a22ea1dbc03302430bf438a403381e604841db8251031a268c1728325094211fc3c4898b008200cc37980971282069410c8909042100ce19287891316105c2fd80330f090ede07981210f3e20ec4d983b7045a094c3cf80f300c20ce43cc49b385ca1e044d5c26f134b17dc419c1ef05a10ede090879f10760edc2ac87a6876f1e7c4d2879882430edc12883b70bf6105c4d580f310660abc1b28367024206240bd863d00c2173c0e3829f0b6606bc10c8211121208d42388632906717ec20b89ab1066262a4d3c0971281268e1578364876f0edc3ccc2e50f01144601580ee876f17ec20b80f30a221eb42df85db04de1e943ce87990db226ac23f86030a9e154c2a887a7076e268c23a84bb07ae269c08c82cf05a6080c2d78526934f176c30187a70a9e092c12981b1124a26ca4d1c5db060e0cdc19c89710c32018426784c90ae2018c42943b788fe17ec20b80f30a221eb42ed86030f4e153c13789ab134611d425d83dd076d268e2a783370672018402083b68a2309bc4d585f506760b4416988e308ea242408c811d023e12ec1eb83d30a22080c03d80168a23086400389a281e70bec07985110e6d19ee2fb85430a8e19ec31548bb85fa0b94389467b8b5a0b42288c9a701e619ec28888bb05fa1c6245dc8bb135f0b943c248bb88fe1f0437c8097117620ec0f78043137e08424d3c5fb082e14444c6867b01e611fc17e82e50f821e1438c883b0bee269c126825510fa26ca4d3c7c1107626942ac87c889a3134c2688852934b20ec0f78043042919ee07982fb0cf61cda4c4c1c103c519ee07982e50cf61e1227fc4ff00a919ee28882510cf51a9e2e686328cf714442fd8417097e26e433d89af031226b425d83db035e246233dc5fb082e26ac419887c8a2303cc3cd417580aa05d427fc6610d9219ea260c5d1108d0ede0de821881e70bec23f84ff0d4e03cc28884c10e6a1ce439d86ed012e254441d85390836107c2cd8409076e180a288c5c30a220bf40c68710898311fc260895185fa1bac04b89410836107c0d2859b06f2180c2a788238a521c92260c47f09821dc4378883b012e0b943b389411176208a260c251098122ee12a824d00c221f408182d503de20ea411c1ef08360694109859b1369207e4da82148983063423f84170bf6208c26088bb12a2207c31c82e50de61e5c04b85db1282107c30181a506f226ea4a8c30704b60a4417280b50de6025c49f841b0f1a101444487929177096c22a850506d60c1c17286f3127e1e32411c3eb07da1bf404b841b083e101c1bc87d708aa0e9a260c4a1031a130443e883b03de0b5408f81af042113061fe8035134503ce07984c10daf0bf438644c188c21302079c5fb082e263407985118b8626a44968771104503ce12880f289c303242708444889706bc0f240f38bf6105c4c680f30d2d111622285ab0895130615d8950874717441cb844a81e717ec20b803305ca0bf407989a707720efc26040f385ca17ec20b8033060e11844c689b90dae229c43e89a50ece1e5c262825b051e0a442ed8619038202d42b588bb01e61e4c1ad87910a2e14441d185308daf0c1c1f783eb0ee2144412d829106b602d40794033931a0ff4019803f01051a9e17d84ff08fe262436b87350e721bb404b841b083e166c20486030aa20ede2a986a7076d1b5e23f86d70b2e170c37889bd812e106a36bc2510dad26ce030810305aa0b4c1018207040a16dc09280130116149c20d841f0b360dd42048603079a1f741bd85510c921a6a36bc6d7137a17ec20b84bf03120954020803513720494041847707a612ea36bc5fb082e26ac23f883310fa0c1c17286f30ece1e3c3c186d70f0e229c04b825b051e0a443cb89410bb618640cd86030b0a15c4452816f128520ce2fd8417097e01640c48255008226e4092847709760ef41ed8825106526262fd8417135612fc17d84ff131a262439787410b86096c17287311366270412b824f057600dc0308369020618f446482d505a6027c2d680ef12ee054c31949c185f61d042e1825b05ca1cc44d985fb082e27024d9c30713660a3c39f81c10e8a23643a1498989fe094427f85fb082e26244e0c98d0d2f0aec1b2432386461a5c02a46678d8a199a4c4c251138217ec20b898d1356229c31e8988938317ec20b84bf131a0954019804101060f4c25d8477013e04924dfc1a5128126f62fd8417097e11fc17289b9135e1bcc3b380971102106c20f81a50b360de430189bb8a9e14a43c849af897e26ac4d7811902f601840f682d585aa16cc16749b988fe022c0918941083606942cd89b7843226d62a78602925b16fc49649b3860e0cac3a484cb12e126be25f89ad135e26c61ed84ba935f26ac25f89ad09760f7409288c3042926b623b8043024911d623a847705a5) (ReplayFast.packedGroup 6 0x1a7636586a88d1f1b2c34e466d8d961a3a332c6cb0cd9015636480548cc31b2435a45158d86145202ac66100a9195633280548007195400146518ca2000a32bc657000520f6155883c91430acc45049038036250a0f9c5cb03e5238e13788e29037172440d48ed87e223b2477c5f911dd22ce02e88b28cb7006432d461f8ba2187a479c45f11e5239e2ad891091af09bc46b489b84c6239a060c01b0181071600e81c48a2b0ddc28a437b86e20dea26cc3e709b113561f384d489af0f9c26b40238032008a1cac01f0729031600d80c48187006c061432d86760cb2117c3f1045d21e61f7890288030fac200440387d6100a1ffc3eb07fd208e11881cc8afb0fc42be44ed87de13b22bfc3f10afd16061f8858089d70fbc27544bf846a25da073c11d120d0206073808111750d2601b87ce8103039c04082fd0e39020604084bf01ce21e44ba808105fa1c444a882fd01ce1cac4ba86eb012e22040d283491186107c2a7837910450d2612d83490bb6025c44082fd0e361c5c367848b0e46254c18f87270e321c944ce872108aa226a4cec0bb01b6267406e49958ba20e5c2964989880e02ec21a495185fa267c31c8723091625424bac08112ea0ac4192836492eb039c4ba808092970e5c4a5497590f20bf4388825b05760d94183887d051e22c60188988913723644e188408ccf199c02a48798b860bf4388481f8ad618ca073c0e71136207a196c5cf0bea18ca073c0e7010200cc44d89a3065a0cbc43c898a9137039c04084bf864a268a073c0e70066010c096800500260fb41f583a90f81039e25f889b097e0b9407380330de6025c44081a5008622c24aac5170a4108f60e4823c92a7176c12d890d051e0a4430c819b016e0894341c1c50d06192e365864b000522c609682190422151c00281f70462077a43cc0410252042c1e181af10f112fe01984be91370b943b3487983ee08423ccc02703b512fe0d784be81cf020401980e70f32207e17287888f330fac1f787990a17142c23087c08f3317ec15d836f06ca0cac31e40e7810200cc07382b106ca26344c540e78102039c34b434986420a4409e8970859f122c30140e7810200cc073420f85ca1e42073c2cf131a229c15d836f0f32083c2fd83490092207c0308155029a054409380e7113626ba40fc2bb0466084c0d888df006e1f22107c5fb06920124107881f00c205540a6812703ca039e01b80e70802142a40fc23703b90d260948349029a0d3c085823307760f0c10881bd0ac91e662fd863c8d7313bc31e4349825208540a68233069d0b3e4c6887c8243122c4a0408182420d2416780810f3e1e64320807d04de238c45885a7028a21dc0ea82a68c8301f443c434982421e643cf8033059e010c094810304a622c2167c799103e0bf438a86b901021e7c137864109161e9441081ed06920b3a320c0810c821bd417e8715103e26ac13786b90f3e269c0d286d70a9e010c46187ad0bea0b4c0828115078a0f6400b807911c5230e2ed8602903f1e6435c81470c821bd417e871501021e7c19d83370f5a018441085db00ee1e9424589a7034a26da35cc0810f3e00cc17e871512ea1e6413789ab097e19f40248209078a041416744bf8dae010c25f467d802204b2323c0030356191c364867c8c831e643208081024209bc3cf88e9030605e424588e300c217642fc85f703da0f14024881e8c83048401983b780862712040c08102410b260d8852881031da413883b7057a1e6437a803305921ae402180810f3e010c04b8881034a190410b81ed10421e94245888d883e0de429487a68c831e7c10382d5020a1902040c79f025a04a408181050022004c446821703da07bc03083c501020f82446c1050f3e190632087a68d731bd404b879f006622040d286d70a9e010c10884bf03da20843d28685891626544a444bf918604b40948211020a151c1e2800507aa020a164c79f00660b2411684be85930c1c37a82c902b2025c12d85c3051e07044aa42c98dea0c1c04b825b0b861e7c3ce86d9006624fc1478291110202e40d289530092010446587ad0bb618644b884c50592122c34242c98c06106c2a7840504260b1c16481ef11191a16112819b090e135435c86c70d0a07121dbc3b70f3e26ec02189c700fa05e445849c78066271604f812c937726ec3cc49c3816a070414949bb8f3e26ec0c1817900c207b416a8349822e0d2410849bb8f3e00cc4c681af0086230e09488c30421263604f896e930f17dc16846d7808608621dbc3b7006608b43cf84bf897e094c03046418ac215641e244bf828e05340218128876f1e643b483b70f3e17ec25f81870306232c32044bf897e1da21a4c1bd0f4d0d1e1a4805b068d12fe1db879f006617ec25f88cb0c7d12fe020896f12a6022c0d28880876f00cc1db86d709de12fc3cc46d78dae0c1c2e1879f0f4a0b943c0897502b2060c27e88cb0f5a176c30c85850c0525d61728781006606bc0218953825220ee16382108daf00cc24582e50f020edc25fc8e90f4a0c1c2e1879f097e13140aa89710f5a0cf426e897500c112fe286850f08c203a44b7812d009210021dbc30704b6170c14781af03820772079c02b01ed00ce17d80f300661ccc36b873b08fe0edc4a984bf0dda025c4d381a505ca1cc413789871076256c2fb811d023e040c168822900c2))) (q (q (ReplayFast.packedGroup 6 0xa8414f81c71606094412b80610d96052c4ad81f4961f00bc586c1b703c92c2e1ea840295e317bc5784b0988fe1832583c56b0a612c163d182450e7d2c0e4df836496030e5c1d54aff864a0d9a517c5c7145e198c267861a95fb0fc41f7862895f700d40f24af98296034257bc1dd00f6078257ac09901261bfa579c2fd05de1eaa578c26d05a521ee38e83c4853b21ec14e4aef8b7e0c4430d466b828619aa29ac5d1072e14d2524c48b14922ba2576c5ef0bf228ea575c55f10992ba64a2860295cf121426484f8854b0aec12b824f1316018406382a495cb172c2bd83330c55223e159888e95c703e40a280f4937f06244df422f8f12129c11741d383a60ea2570c55f0362255256dc79315c22b6c3c84ae1836e1e4256dc51715b52b7e17d82ff0e9a1c4c56ec2b5036a299a117c4b90789052619885cf06d20d9c0a4822e95b714941c3878495b301bc03584fa95af15b42c84ad58176037c099893e888b137c22184450b62033c0a8862c95a705c4568c48b09f12b3e2d18436959b023c32549098b8e14cc0e086c282a7054c06a4149828a05244844acb8ae215b44294ac9812e2522563c00500220782562c1af00860864108854703ed2b0e04280c0921324241504925924a183a224c4490886054c067496b8b16272c2f1861882ab1114224896b0b7205544da4ac1835a09f255fc29f060e164a55ec0150a3d2ade2f18ab69577101c2194ab9862609041ab4ab78bca214a55ac0a104fd2ace010823f03b52ac628d85ba955f128c2124aad8bca185a555c38511e9272e1fc89ca95530e4c21c469f86f6195c34f4aa78bda2a96251860c939327243984aa38312130a550c5eb0c1520be55089c90ab620ba550c60b0c2217ac417c789105d2a7e0b380da953b145c2994a9b816a13144a94a99836a259a54bc2f105be1d3253fc2df14fd08de11b82390c552a5611881f49527179c3ca4a9184b60c441484a8f835a2412451c26f11452a3635186aa9517036c4bc84f8951316b42db852c950f167430c4a8584d60ab41514a8384ca099c3254a81870614942da842694ff0bc417a82f70e9a1cc43898a7d8372299a53dc5c50996185a4f9c5c5086627cc30b4a79837e0a1253bc0ab0e4d29d6055871094e70fe40b788a494e3022c20e4a6f8f8e0e5c3fc4a6d88161072098c131027a13e2134c2690816169218bc26301720c5a51fc4df147d29ae34e8a2f140e214a534c0b901b5299e055828494cb06ec13e4a6385be0b943a74a618632186252fc5730c31297626285490c65296e2b6861894b302ac3914a57892a29562a9860294a70aa41358a51837e09f2527c3e307ce13da526c37506e21062525c90d0da929262a78601124e149a523c9f51432214a522c7390da21cd44294a438fba1edc3718852948322ac3064a3f88aa143246dc5d111b528f60218016862f0c5c1484a3b8fce0f1251cc7d3078928de2f685eb0dfa0f1251ac5c10c3928ce2f585ed13d528c62e1874a945f0c8418f8662945b09ac154827c945711ac20d849b8796126a2b7c64b0c9a198c2b786aa94530ddc131876a944f120427c40198036006406f4a2584d60aa413f4a238c6e18ec404485d90ba1eb2510c3c9078e107a50fc3e307ce13ea359c3f5091213da1e5c41b0796107224dc6530d66126a358c46b00aa199c35886bb09aa101c438841b0796126a50ec1110835286e23584d494330dd41b8841c942f1d9431b874e942b1d24509c80f1423157c3074a0f82ba04f406d446b881211ac20d431d8bce04f418e4a0d80aa198c34d864b0816106c20e83cb06f513fe09981350c3505de27f817694170fa41f3861686ef0dd41bb85a49413179c267831c8637179c18d8a078ae21862502c56b0a5d280e0dc828494030c2c30d49ff860e0d924fec4fb0b16164a4fdc4090902106a18ec31d0c3527e62f585570c1d27de3cf83c493eb006c00c80dc93e70e4c2b5852c93e30c4c18a865493df15742ab89ea93db179c18589d693d71d5c1e249e98a8615f24f3c17102ca1c8a4f2c7710789278e04a848d083527862f389d693bf06fc48a49dd84d609f24edc52d0a6608e42bf49d98902122435749d78b8a22d24eac6550d460e524e9c14d02aa11f24e8c4c9099e214a4acc9590899022620580b7011111b6205841a81fb186c23680fc939f19b433149c98f1227224e6c0ab0259272e1fa88529393183430885eb0bda158c1e2486d810e03f443680c2938f16d422149c58d7613524ddc9b70e1a0b6c38949b785ba0bcc39849af8b8e0a3a4d1c5cb0aea14b24cfc14b01a926760208210931316c421249778f6a1f64370864e8d83196436049758aea146c2a6469784a21a5a2b2c38f002a159410c49738bf211f24a9c445088e17441cd49518a3216ea4a1c1050bf2242a488c3db07b210a2483c26f067617d41684885804e020a428c24d04aa1b2a41ec5ad11091b2e43e806102060b52364c0f901de114c06a46c78b7210a2362c25b05211b0e12d828e8a6314c42d485348d7f1f4c4b946bd8ba620f235ac71d10a11a662e48988873b0fb41ce439987da0e621cdc3ed07350e561f283730729195e34c86568d2b1a6434a46898d321a2233cc6990cf119d634c867480071afc00146a98d7e1af2328c6c50ca1145636385148cff1b1c33f46718d8e19c2351c6c70d45) (ReplayFast.packedGroup 6 0x24121f5ca25002228b20e9cbc503521f9c1f783eb0a162e5438e863b0c2607341f6805f00ba0ee41f88287069e2bb43f187df0f822a240e9860d12621f4c23f87570baf101c04c841a8a17073418387db13c2275c26587890b361f8c19284350ee202ec37e83a70eae2f1c36141cd839a16b459b850b0dfa2cd43eb87af0eae2f243b885d70176096c5e38292966b2cd40e6450b839a2f242854b3783521f9c1f783f11725142e3b881cd166e1e245e0850a966f169c2d683c105a20b4c59b8b99952a2eba59bc3bf00ba1a5c0c28108953314dc3f1497d8cae1a9236dc9590fc507360e68bae8b0b061434b43a78576075a0e6c3a70ee207040e6850b0f11075e0d98bb0839b0e9c0e681d7104507360d483b915da0fb402f83f105a216dc29681cc8a1706a43f3826317760a3a1d3c2af0fc60fb41f881cb053e16dc29b41a98fc606a43f585cb03af1f7c1f683f112f906a65e6879f0bf60fac1f786130b0a18f40eb819103521d5c5cc87d30066142a0ebc7df0c2617ec2c2863d179a1e7c5cc87d3074e14245d184990e3a2f2c5cc87d30b0a184c2fd863d074e142459b87d7080e1f0437e8bcd0f3e0fb41f586db012e0b9448f878906f20ea401080dd016a02ec3b88325053a075c1b243a78fbe1f041f683eb074e0de45cc87d3166e1f5c20386fd179a1e7c48f88710eae022c54c4ba38fbe176c5e6879f0c06153c2aa873b04a202043ab8ba315312f2e56e875697331f7c5e587c107da0fac5cc4bcb8c2617ec2c2863d08b61f02452c251010116162c2875703531f7c5e6879f056a06a45e547af92621f7a2c2c5db17aa0bf438e86db0b7e2f343cf82fb0e760944040836702b2063418387db0c320b3c2c288a48db7176c5e6879f0f5e1b6c15d82af0dfa1dc404b82fd05f61c7439d8a5704a202040ac818d01b61f6c05c82cf14e627ec2a88a6a97ab1a043e94bd38fae2cde3ef8bcb166b17443f146818d021f8a0e9cb3507da0fac0e9468187da0fac3ef8b350f82074e1c181d3112506a60da85fb07820ee42d68b3714ca15a2001c0030d0206a25e6cbcd0fbd2f460d6826d179f02ac1414bcd85be0bc417a82f70f121d5c39d871d01562ea25e5c3ed07e225f43f14bc98ba61f8a5e3c1c116692f163b88bc38fc6072c59a4bc183822eba5dfc0ab177b010c0954b3b96760b4a4acc3ed07de0fc44ac4bbb87de0fc4183831917261faa5dcc2b7127526d614f89b505392ede158818506c92ed62a78200943b132c30e410f821e28725d9c26d12712ec6052828497372e6c5d7cb350fc52eb613582ad04fd2eae136805f078207d41684ba98376258a5d3c9c70a6d19660b98658974b06bc36b4ba3835e002c10c4ba1835a259a5bcc26316f12e7e0578a24888b17342224b9b8b862e6a5cec2ab151d2e6e3f181cb0ee126be12d8311135d2e661c183a6972f09b4058828295fb172c57e49598ba225625cac63b031a12c42874b938c6e18ba4e0caa310fa27025c8cb21165a01825c7c13b01b52e363f880970e0916662ce828e852b0284142428d852a16641464b8b80661e824bcc9790c352e2652680910c952e1e25a812c970b0bc43b44b838bde213a5bfcb7f06ad2e0612d893e96ff05c444f86ee96fb0e14056842696f7182c1ed860c96f30c644d74b7784da09fa5bac55f0bda183a419c26d10652dce047846c93a316142b884fd09ee05bc4e84b718bde27e4307855d13c92dbe19382d4948312c45204b6d83662dae53a828496d30e3c3634b67846608425b2c10502512d8e245841e96c307b41084b5f8bf22d7608282d2930f151c4c34b5b831200f40964b5985620a82548c5c7152128160e08a0496af04140954b55820a25ca5a9c5b50a3d25ae1f1896a94d7171c5354a2b943228aa2b2c38b0ac923c62ea88f08113023c0444b3587da0fc42984a0d94322832535ca0b14d51ac61f386b094570f9c515456f87d215ba2b2c00f0ac92c8e2e28b2295970fa456549cb87c6272a40cc5c9103113461f384d093a30f9c4e84b31836e2cd2437c2af10dd256e157895a95bf0abc59848f188b223c2511c2e915bd0226133808883e718dc0f9479984a61e621a0c5cf0681247628b891c9167015c459485d944621724bac5f112e9268e28d89a296a31cec1e24b4f8f120f12576c5f715d92d36021812c96971fac1e24b4985e20bb450a8814968f07b41684b45814a06cc1404b4395c603525a0c1ef05ad2cfe2ad860a967b02ec54f420b807e0054003820304160b4c04183e10232042259dc32703ea0b5a59cc07300e2164259bc5a90a412cd61c38b15161614a2599c1cb0ba62a7257dc25715f52c0e192826f053d1e660d78798936b175457c486f8ba6072c1cb886f0a66095c12789b490df072c43785b70b52072c58148f7870623da598c9c11546262a597c5570c1520d6289859f106a14924dac5b7131626d40304b2d84de071c19b829e965712e43084b2984ae009c0f249c193820d9a593c005158e004c0f285250456145c0e64b25891a13f2591c4cb13ae166c2194b218546054414f4b1f8e121bbc17886f4963b176c30b4b1b81561c9258cc03d02490d060e38341053d2c5e0ee800703c5112e129802708952c56017838707512c4e0e582a296232c443b182e10e8d2c4617282e90e592c0e14f81e3006a262a4adc26f064a)) (q (ReplayFast.packedGroup 6 0x1bf42cb86bf12921eaa35fc2f105b222743ca87e304a606bc01381de8c4f1e8417887f48883170c51280d704e21afc22082bd0ed20bb416c872f0ece112c43b444187de289435f833b1726035c2fd86b5088228940e585bd072e236429a85330c4e16d44b4844c97271e8416c878a8d7f170c35f876905de0bb416c87110e5e1d9c02181af11ce2a2454cca110ef12a2625384b913c91afe51280d70bf61ad41f786bf151211024c5c78105c61c52220c0d7144a17ec35a879b05b21f240e58a250b7a145c54e8adb160211044c54a89839616f446c83970a6616dc153896995121e9a35ac5c10d6a1e8a35fc7a105de0bb416c871f0e7a1e2c137890705a604143f181af0d7e094c2b1866887df2a6451283ef0b861dec4b488110b7a27864f088a705ca1e4a4b4c2af066218dc2f489c112d21c9c5c8c2f90e892e162ab8526966f17043fe4a9995320fbc5128b370b8616f4545876c966f16f40e58a8b055e2cd621787c895e7072c58b4a998b82244c3fd43ef944a16f42e083ef0f521e8c545879a87df0bc41f74a8b881e11441cb8443134613943d783c4873f10941cf842887df0fbc3d489130f4d1ad62e08a8a8a3b12cc1e243ef95e6103c2e18a250b7e16f417782ed05b22a6428e83ef100e1ad43a0878f0bd212dc19d826f0c1e0b4c4d58563020a0f1228ec8110e4e1d143c985e9096e0cec4c58a11135614721f7ca2515e60fbc48987c89533103c20b877d0ece1c441dc872f0bd2183c2b1855b15322792580c33b04de0a9a489c51711fd0fbe0b882ef081e11441f783971226268c045842515fb105c0e681d287df0b64176840f0b8616f43bd87450f260fbc19d89ab0a3a262a489c40f08a2244c4444af38b82289406b8a8b8b7a26a43fe87ff039617a416c878d067609bc54582d295bf071c0304a9989ca2d52545caf9054d28962df8a25101d2a2605a8512944b16fc2e0880111f624b40e588d90f9d11161cb844493c3204417e8726938318dc42748af84de22ba4c5c5f5131526fe17882d90f3e1e5445c898b84de16ea43fc38908510fbe0b88451081e16f41c183ef084e11fc0458a8a8293052443f49658fde12c438f495b901212c43954959894e28e2471c2530fc5232e20783ee80bb01744e048b780ba2e42437c05d10dd21ce02e88728cd7017433542a580ba0a92453c05d12b5228602e8ade82ab01740aa489980ba26fa1e2c05d07891a3602e868c90a3017442846cb80ba1b2a43ec05d1315190602e8640868701741a1487780ba232a42cc05d114d20ae02e88a09043017443b47eb80ba20aa3f3c05d11311f8e02e88e28fbf017443e46bd80ba1af2030c05d00c11f6e02e88208faf20443e9c2f10f511ebe017838116011e7e5c2877c8f13129c2ad8b4a8ee31d243abc2fb102919f6092812d08ee042a283c0490422141c33e473b8e221724390471d913a1eac17d87328dfb2bcc39482f10e291b6e4b288148d4f017423a83c483bb06dc0ee4513812e24a2004c1af03be0024002842a8847108c0098424885f145c48743f18a2e27e44ed43ef88a2205a1f6c47f0c1d0f262098b54878327e454a43bf8c8618421dcc77d0ee612dc388434f89f20f2427d41d38fea1ca425a84a51475073625b84a3096621ea0d4c0b500bf09bc151405d973607343cf81d30eae0fbc1a7878905b61cec02e823f00be0b7438e405f80be2b1202ec1d30eae07343cf83ef0db61dc41a7878905b61cec0d487e706120efc02e835705ba056438e810b024e028437e81710fb60ee43ef8a4087730c24131828f03820a4405a83ed07e2179c3f1861b12b21f5c49f842f0dfa169415c8513158216b429b434f8db606a43f383b915da183c306834f0f5e0ae437e81a90fce09b41dc8aed0f3e1dc41e0873b0ace09140da828301161f4c3f586350fb605c41ab80db060e02ec35387d68fa706a41dc8aed00be01741e08613069a2e6416847af84da0f041dc8a8f0f5d1b6e0d487e707820ee4155826b15821b6c3c48aed0c1e1ebe13e81b50acd1b6e3cf82ab04d62b043d743ef83a61d5c0e6879f07de1e2436d87af85b61cea36dc1cd03a61d5c1f787890f3e0fb41f886db0b6e09642d6826b0ee20c2414781c115311b6e0e98757035a07341f787890f5e1f4c23f879f15820a0c155808b0ee2264418482630fae0a4436d828e87df1ebc3e9847f03521f9c3cf805f00ba0fbc1dc83f115da09b44f0873b151e06b445b82ab12c6181c04580e713220b4c3eb88590699278612289e0916f06a43f383b915da182c13683bf00be017454781ad17a20aac4b184bd01ce18d445b49e183521f9c13683b915da07e45d5830706ae0bcc38e84b10fb605c437e892385722ad23d7c1a90fce12dc38e879f0f5e0b743c447af83521f9c25b871d0f3e1a04179873a8d0306b45cb41d38d02074a353c3ef07e21a9a1f5c5d504de248a0e9cbd303520ee43e981d30f122bb40e6879f0fce101c3d783eb08311f7e31a87ea8f5f07343cf82ed0f5e1cea3e0c4b10c851ebe1bc81a90fce1f7c0d8855f0a510fae23f82ed0e760d3e50887de83a7073416c879e839b06a43f381cd0fd617a431b8afd0fc507360e6805f00ba184c0e98bc3069d074e0e6861303a61f5c1f58757060e0c943b886c50d861b6e05a81c10db50fae02f805d056a0fac1a7850b8366) (ReplayFast.packedGroup 6 0x19f40a68124818303040d985d303962a14072888e9777132c51a4a1d8ffe28743fa4bad814a2eb25d1c1bf1019175e24685d683531e8c26581cb0ba61afc2cd85e7086a06a43c040c181821e943d682b3116a1e8c5d187810bce1afa5d1c0c10566072c2e9826f116e2bdc0db87a6916b11643cd40c181821d744f680c10eba0acc17882d905da201c3c787410bde112c3f140c1818227b43b28bbb0e9a179c1858ba3116a1d6a5ddc2b30396174c02f80e5175f2eac447482f8566072c2e982f305ba1cb4417874c93db0acc0e585d305de0bb4466870d105f09bc3cc88b6818303043b289ed174620ba5d5c1b70ebd2e8e22c875293db117c3a9482f8eb60acc0e585d30eb2132c51a89ed016a017c3a646bf8996072c2e989d70c2e0c1c2b5829f0b6e14ba060c2b303960b6417680c10db61e5c3a485ef0f321f8a060c2d90d7e0bb40608ba3175623e45588643105d2eae17686bf1746117c5ac8b949747118c39e80371745030614380d7082e118c01b80c1174706bc44746bf8566072c2e980cb160e017c55881af013e00ac35f81da9737132c55d49d587ca2752561c37316461eca546c01b003e260436f46758996275c591899909ee178c2f28395078e2a32060c2ed0e7e1cd439c84cb080e28d421983950d421a943518675158613e41a784810d3a178c53d89d70a7a0c542d2826101812b0e203816106aa2b0c4eb89fb0796178c3554b978e4227b43894b9585e21f325acc64317052cde44e876305ea1cb2558c8a90e9a0b6c3964a638972011409649a98aae190c30548fb82c213e247cca97019a1d8a478c5ef0c150db6071836c882b17bc13785d30fc6027c4b784a70972105415883c4904310445aa438d871a005a2dec12d002e12e41c8436d83062082158c5eb156103ce0038015075100260798b370b861dec0048707019623ec2de88f106620ac45318b590f2616cc43a836d0c6e0b9440848f181e616f459b80090e0e170c3bd88fb01960acc457879305b21ea2079c5c311f2072c07985bd172a032c15988f081e7170400485bd0e020acc07982a515e503ce2e080f30f4626a419d8ae585b21e324d4c0090b822e5c38048f98b7a03cc4d480090de223e43b6436d86da2b9431648f988b20e5c01b894b13460eb41e889e509ca23e2478c2a30b7223c43e48b998b6e072c4874b978b82072c15985bd053e16dc48787fa972b00240e585c10e021c1446c86f89727004c2924b3590d2182c30685570e5e2a2417c8710925b12e41e241dd813e00940c180f081e717042df8009125a1c2c40080cb01e60acc0e58b070c820772079c5bf0b822004004870b01e611643e740f38b7e002438585c1100224b406582b301e52c1e15981cb053923d61c788f4854b072c1524ae589d20182564c1cb054a078a2f9c5f309ca18ca1ebc3d70975149e1c781bd0a4d2a2e0c7817f00c1298e06588a2947b027c51e489583622252512c459072e278601b89c7870e0eaa4d9c45311790dfe1bf8524935b060c030497583de25d24c7c9ad16a9262e3a0855b0789254e40f859090570d0c41548e3836e00f400b419780b2065a44fc18301f11e2627586328d7f190407746b5805603cc07a86410022076a317c1c107262c1a222c2ef05da0efe3068b7b0c161cac3c487488683227c37a41498ac6034625c83be801316f40a480090b86289431c80d1166e1dec26f8331055e18b431785b30be20d02068c0090292289431c85c301ae16f406884df0d6a11143b640d18c7216f406889a883bb07744074341868215f2222c455088903460e58331055e1ad414e84e301a11ad60e58331055e26cc316444f8bd218d431443ef908e1f2214bc455072e271c29940098012263c2df800911f62cdc0a485bd050e1afc3d487d705b218d43c9833b1189002600482970b861e7a14bc5bf001224b40a486350b861da41778a410e2100260a485bf01ae16f414383ef0db61afc35a80cd06760022066c2711729002637e871d0012189c26f82710c6615d42bd87db019a298c178808111c61e02066c71d0dfa1eac16c879504de1f8c1698043004e094c082808307f628ea004c4df089e103c54581cb12a60334004863306860a5c3cc4009895615ec030825300111ad62e087a305e21ad21f7c287029216fc06b85bd0bf60fbc35f86350d6a231419d8a41119b262c220c2ef05b21c4a1f7c5fb09de1eb417782ed05b21cac4ad87490f2e22e43f1818b04a601040948105035e221447383fb169505262de8a250b8611041f7877b055e05244f08810829318dc2f4814887df11042e185c107de1fe43bb886f0f8d165e31b85e90c190fbe22085c30b820fbc51285970b7a2cd43b988cd15921df2466c3ef0b8616f451285c108822cd43b986370bd22b9419588cd10d21de2572c5e90c6e2b942e189a90b2e16f431684e910e601841b5818913c61c4259ac1cb06620abc581829f0b66052431b8b9310de2cd25c9c7ff05ca1e324dfc7f505ca1e2a220c5c30b82110440287f90eee072c40188d90f8d11062e18a250b7e16f435f84410f521dec3eb82ef05da0b6439387450f260cec13789ab05a61f8c08281af04a624d41e246bf84e216bc2d885e90bea26fc5c944418b8611043cf81cb0d7d2e564b48b938f56298c3c0496985e20b643ca46bf87de189c04b85c30f3e)))) (q (q (ReplayFast.packedGroup 6 0x11645f18381181228e40ac888e8b7b06bc0158043002e23942de441596da2a2406b84150f3a1b6445a84630f4600dc26585d70c3a1c5431780bf06320c7c513878108fe06bc04f80431642005c4738105070227da027c09114d9012e32b86510c9619cc061804f009604c451785e313b1265e2af8c150e2a02644cb8866982b157c0d88925094e12e44fb85eb1789105620a846315120c445b689af038219d45f1c2711796027c01b827117962b940d78043002e239c1c081e1078a03ac44748e581d62f8c1c8824b1269105622c842d15122db406b82ef152226bc05a81c1082a1c6404f88e497130fa41f3859291cb1c6401581af0b7a03ac4728be2882b26bc54883110abe06c45c4819b157e249423f814d0262030c20a866e971326bc5488311157e096c13b8091124a11fc5278a4d0262196406184c90cde19cc5c481c30cce05cc1ab896b09f92db65b687a1181f0bb439e4b6d9512035c5b682ed116a1e8c265861d017e175c36c879d0c5e0c6418f8781150a289a317c4cb0c5e1ea24d4c2e105f21e0438a85ef1182129c25c89a913ed2db6544873306222db433a873e96db116439b4a8981821da4544874b18220ae45b682dd0ecd2a26060876905de303c388872f05b21d9c0d7809f0086239c544812d12de05e4609806081c7038c0758be31827092c5b04c11857209b45a24c0f85da1da24bcc9790d892a6e54d861a86ef1eec2ed837682130b4408482d6981b2d444fc874298171d8c3ad85db09962bba604c4cb06222bbc2ce85e30bca0a3c40d859309f608944e54c078e8e0b7c3984c05870e14a2601cacb156e1862600c5930c361794565446d880e102c061414d812211b2084c14d02112ffe0528a0297fb09b455a462f8d862e6c317859297f717bc50884a70972010c0de8bf991ce0f12542c47f09162a124f6c7ab0bb60b3c2a780cd00661c7404f89ec8cb30c4455f859307d219625fbc17304860d5a32cc3110c3623ac2c985d90b36178c2f2828f1182089423f84f709f210641e386590d5d2fa600a83aa92f709642dc897b05212a4e188897115262bba5d3c397074602d45d34bdb83720a0a5d3c5d1051a0a440e0859d11d61864262856b174d2c8604f8bbc835300b40d4451d89461472583c2f70ef919660b08658957f006c00e828c950b1eac51ec5ef1181289e27c8bdb09ed27b60de8043042e0864096812b03da19aa4bec97d072927860a3834c938f0f1c20c488f820a2a12424c26d10911afe2af88f080e301c451346b58ad607042984675885a2b0c5cd89d707ca0e542f185e50cea1a84244869c8b7b010c2de43d7808604b4092801708ee0f5a20aca4d0c962a0c2058291010a106a1f6c3ed09f10d26188830b0ecd0306060834901821054456880e882b030440941a9870e065e0de8a3c82ab0acc5a240c18056065c06081b3111d03063e580c1032e05541ce89c682ab0acc0528154832f065c0d4802b115a200a0d4c805032f0acc06081970f5227840d44197832e030420a89e10566280435a80b50d7d1ad60e582b30d69227e01b87ca882b065c3eb8760832f065c3d4879b006e22b43d34197882a227c0cb46bf899610d42cd86be915b06dc447489f93da00ac5d744158182065c4f081cb0ba60acc20a80a3096e257c45685b90a5e2c8414f823b00c200c444f4415856610543ad84cb0ebe072c2e98b99108e15ac55f441583960acc20a84cb0d7e166c21a80b50d691056572841505da1cfa4f0c1cb0566032c35ac6b5160d065e0cb85d5073a03044f087ca938f271c405495f8146257a0cbc0c117d21f2c0cb839d13c3278440541978182065c1f5c72505de1d7a0cbc2b3006e032c07b8bf707d6065a5fbc2b3006e032c07b82a1053a16e40e3844710f22c3a1f5c2b3006e032c07b83eb0c822c3a5f4c0c10f96202c159803717ee027c1ce8be897ef027c0aa4bf5956217bc3068b7b0c16129c2ab89ef05da2d425f9c40508652f560818bd482ab1754065815501ea00b41cd4bc785ba2f1a5f8c7ff05ee1c824c4c4b71312183a513c07509f50d2e2648a26823b2bb43f340c1818204744094197828e065c1a54bef85ba0b643874bed80562f9412581af17d7071c0ed411d823a03044024be9870e238c5984be397c22f8a5f3c1b3050904765d680c1023a1ea25f2c02b013e2f840778be382f2018208ec11d01822f8c22f87f297c703043e54be18062060c077411d823a03043b08adf85e22042500c75b05e21ffa4d6c70f06db0bc4394422d82f226b208ec11d016a280422c80c117761ff208ec0c117be08b4500803701820db4183830b0f260acc14e88870532060c08e80ee86db08b42d38a0108b203043dc87e10ffa19d414dc47f118104762d385ad05360b4c08e8bc8845b2804060836d17be00dc1598be1006e0acc0c18179045a0a6656f829c845b09bc14c834b045a078a1b6c03705662f7c1b68be1813e03ba500c0c114022f7e3b082ef0e4d280604f841708c6032c2ea839b17be16e4137844d098a1e4c2f38a0097bf032c2ea82b306da14425eec4a707892f6e039817497b30d5427c4bd786e60dd43d984cb08652f560bc8124925b129c4964bd389722d2a5e6c01b003e10e25e5c75b05de1c825e4c5a711812f1e466874c978b190c4344bc385e61c3a5e0c2ef0e192a16253812681cb) (q (ReplayFast.packedGroup 6 0x5c44de84f9132210142628bcb0e32236c5ef439187220b641dc8ada8a5306c4130c55f1249097e2d1825f04c21a7c48f43b988fe28f21c8c2d900960dc41c880d10a520c444d785bd02e21c141dc86f28b7b23ec32c452985b22b6c2f782ed0a521cf45e287f08a5323ec0a6852902e2144c04b84fd1322107c51080c50cde1a3c1bd452980961c141dcc5ef178a0ee220ac9270a510ee6138896a86eb1794264861a86e30dd41b887b1123e1bda1c8c01b0dba144c36640d18bca13245ec861a8097012c06886db0721034602580d1072329443b241bf837e224a0a4c0c11301034602587ad05de034439540eb8702005a068c7ad05da0b643a48797035e010c47380f102922d2a060c6a10729012e02580c101a21e92074ca050c31034640382f70e460bc43ae82b90142280c46940c181a203040258803100a06dc44940d180961f1a060c04b0f4a03443ae8c1101821e3a068c04b01a2200c3d282ef05da1c8c0d4874081a3012c3d282ef05da0b6439187410f1e027c01581af17f6010c00b839107b20342071c5191709030647282dd0e45012e06080eb0f46132c02580a701c61e6c1dc840501d2109a1dcc03708660e4c42f87a683af104455740ed844a2ada071c04b08be038a075c04b014e03040258453081e109c07180e987061e9a071c79b0183012c07180c101520ae430f8b7714fd030607180c101d603a407640eb8182012c07180eb03ae103c47a875e83af012c07182f10dfa1c74051802b035e010c00b83850f9903ae22980eb01db302c3a540eb88a603a63cf82f101d61ffa071c04b01c603b407480a905720a1413f81ad0b7209b44af89ba81d303a43878bc705e617bc39688c1094612cc0eb89ea81db03b402580e308a6117c060876d0f8a0ee405488b4877305ac3698751181103b602580e308a603b438780a905722ddc5cb40ed8096038c074c643096e028c42786110b6616c42f685eb1222248c4f540e381da038c02582ef05da0ee445e80e887731c3446685ef118207340ebc55b02f3190c47840ed81c6012c22980e984e20b6407480eb89960c4412d890d158626bc604881b1646164c0b9822513a903a65e58b590f19038e060804b082e0b6407185ef0ecd038e2fd82ef07722302025c04b01c61e843fa82f70e3e0bc417a875913521cf2071c04b0182038c3d581d701d1038e071841501da1054075867517e228043ff82b901420a1417a81ad0e7d03ae21684150622035c55f89ad02f203ac15c81ad050a022c4f689491432122c2d185bc82f30c4437e8969152202d4015809f008606bc0ee817907ad26b606b889d166e26b44f6848b0b320bd412c8ab50e1927b639480a10c3f2e8c14244158ed21df420a82f70e21105620a877c81c7038c30f80ed0f56075e17e81d681db27b4177848d01ae0bdc2cc87630b460ae40d680ed083527b617b82f30e8d187e583876881db022c14240e381c603a60eb871513da1e9a071c61f01c603a4076867518162fc44d4c2b9032d03b633a87ff05ea1cfa074c459144e03a40764197835a0a52076c0eb035a0a14050871881d7035c3b1870f091616642d1841906f200ac0cb875e81d30ae407480eb01da26a43874a27944e1ca417a870c944f2cdc4d680a1050a06cc59b49ad85722cda071c271135a22744b4802b013e010c0d780e304e226b444e89a9835e0f5a30fc7690efa1c4420ac41505e229b43a5441585720bc43a540f1820a129c590404b9512105402587a114a20c443ac82d90f162a4417780b50e3e303c04f802b035e010c0ee80f102f305640bc835700c208fc5b0404b8096187c0eb46d98a2e265230fc04b1512105430f83190f020c7c19089a90e661b6404c8881034a265e4cb87a68db317bc14d81af00561c5404f8043002e0de447385ef0db21e7406b8a2708321314202879b070227dc08284a708f926a64d487a68c5f14642ab85208c3f18bc30f49358336071230fc6c5016a1b0c30f87a28ccb30543d3461f83821ea430f879a80972944025459986222afc33a8a4d0b79012e5448415009619d43ad86650b3212343878a330ebd16662cc875e8b7b0c4403a88fb051e16f40b58ae70cb30d5c49a84fc8b3323ec3a886d3062228cc32c870f099205ac1ab821f09fa186449a85988b7b0a3c2de82908ccb199418887510cb213145d3876092d7190c5fa48fb899e23ea10fc35709fa087c4b54935843a25aa025ca890622105406b8a91016a28bc176867515ca1cfc5e5809f009600ac0d7804308fe03c4473812b02b204141ab83c5047e24d2517c42d15120c4420a80d7009611fc5e488c10b6217644bc404b86222e244d78a91157e29340a681310186012c33981c30cce01d60b9835700ea13f220ac415145e29443ac4a2f882a28bc0ebc86103ae1d3a517ca2f151210545b6867517c61d6a5b6ca2f16da2f8e15c8bfe96db116420a87529467157c0d88925097228cc5e24a2f9512105451786750eb61cfc47282f30e4129b60508be68ceb0c4433a4a2f882a1164332ca2f0cca294615c81d6945f1d4c472c0a1116b0ae45f3466597861cb2328c2b914a116f65c485bd0836166c23686190ce6089433345bd810a026e061866f0cca026a20aca8916da10543d086dd0f620b643c58a91135e0bbc05a81c10e3e027c01581af00862fec00b88e70b7a) (ReplayFast.packedGroup 6 0x5c41a5859906ff12241bf4599928a087a0b5c68701a206943098351082e0004025870902d61664141847f0b6623020b5c3510c26012c3d8816b0d9b02ac375416b86a2184c02586cd01a2069420b800102d6123410f85990116251240dc0ab0e511ec606887b1117a0d4430980d10d0e1ec4188885f02e2006447d85ef05561dbc40d48fb85561df242fc35100960aac37847b1834a24144ee83488d0f0d44309804b082e00043d886870ddd1ec624585db10be05c400c821f10be1ec40b880190622122c155876f0db122f6155834890bf17ec30983510096162c37682f705be1bac379826d015624bc38247b181a206944828a7e81a3184c1a8841701a11aa645e827c81a3012c000803b0d52034418383110f62162c17a877d04d60aac42f8a1d016a0a844a688bd802209fa42fc2ab04d6175415080b51252022c5f347b186221ec40b8801910be122c2ed8a0b0db1217e188874710be1df40d6848d0556299c39447b18e121bb437882f7035a0aac53386ea8b170bd438440d181a205c400c858b0bb6122c10fc61b0992293410f458b82e200643dd87e50b161224240837e81a31bdc36687090bb6122c167861900ea034447d87b090bf05c400c890c8d531bbc3b186878da61d443aa81710bb6122c06886d9043f23ec10f43a58d521a1a139c4b9117900ee01d827310be0e9433282f30e81199616e878f0bde059404a80db01c21b843ec88c108fe106c4a289910b46102448f8777062202e4577828f00da186426a82250d810e9601d82730dc21ed43ec885f0bf60e9424d87770622197c0b6815d0cca187e07686190c3615ce35882250ae60a3c2d18a2a81db16742cd861f051e0f2c07685928ccb023c06c8291051a16741328619044a25da32fc777062214a61228356893709ac1558a5904fd0fde24d8944874b00ec139804b0dc2217c2fd874107ee1ddc18883150f1e179c131831711362de430c861b127e02d40e082250ff206b41d2816d01b21ac21d2c4c50dc20d5c11f83a50506022c070806d0d610e962d685b912f6113423383a503bd0c56136831487ef00ec42f891f0e810c5652c8bda8627079c16140c5848e0d5a01dc52904e605c442f804b0032249c06283530075090e1a4871303d309ac0f4417984d60aac13f403b891a11fc0fc830702e200ec121808b01c201940bc80ab1375090e1858311060e05c456d806303f217bc136817905a2183c01c806900ca261c27d80df152a07d426580b500b6066409687110e421754153403b82e2287c244848d007507a615580ab04fd00ee18a831300aa197c23f830b060e00ec56d81798bde09b4168860f03ce2ed2062c92704e614a40b88019062a0c2c1888a4d16e6287c1a584f909fa132c33283f7048601bc03480e101be0314337869d159a07a4100854f02f22b6a332c171143e0c541898b7309f2132c1888664924f14a4185892708fe190c4a4c60d0bde2722493c27302e200644868528923f09ac1558ac0921b05c450f86d88a5314a413981710032162c1a58b89091a122438b837e8b1705c41a58b89149a13f41fa837e8a5309cc000817100320d5c1a5858b08fe12241228b8906fe1cd429487b68b1705c41ab810d0bf609140b884fd06ae2e24446858b0c312236526859b138e179c2f185e5060a1a54357485f80021d74139817106961d543a886d307220dfc185874d0bde206e14d86d9862a0c440b88ab909f213f45b984cb07f219964f88671018a196c06f437f86ae091c1bf43c9894e0f22139c00100961c0c37786cd0dee190c36c866508fe1224240860d0c22176451b82730ac62fdc37646d9860e0c4418586f10de609bc2f78af10c1618345bd8477130e0f12332c6650836166c20386190e0215ac38387050db21be2332c08b0e0a1bbc0da85998dde0a1414182ab04b2166437840018002012c37a87a50f42199440d87ab012e069424585db059e153c446481b80961e9437a87ab012e04823d8c5531595199600087b10f42206c3c088cd05c21994399481b8f4a2a1402586f50f4a025c0d2841f10be206c38a82f9132e1cca40dc5ef103623023d8c0010f4224343d2804b0dea025c13b825d0f612436000804b0f42269c37a48bd8aba183a42fc379034a038c3d3481b8972129c4fb47b1950a1e0234fc5ef0c1909ce30c82730c351a3e56c80de8cff0bdc39144758c1a2dec23a4675878a010c47346598ab607bc1094627894e2d9223ac475097916f62b68540872312241fa84fc86ff2ae41ab8c03099e27f2139c4cf1595097e28c8520835712e40cec5630c1d00061c88627072209c4025834105e21bf438e80cd012e201c3dd86e70fca05c449480e104be09cc0008311051e2dfc03685bc800305c404b80e105e21eec37387e504be09cc0d2892905da1df432c8315062619d4244880d0002018c3f18b950b5e0dfc576400186260c544f88ab70ce219fc0d58001033a031420385a48ceb13f4037865a8cb30bc43be81a504e22dfc11f880d0cb22bb42b089188cb3203413787e30cd223b440883b98ba6072c423425f812e269c13b848904bd087e10f861887230e441dc461f8b36178c51543eb81c22acc1ab43b985b21e3c17687410bde2f144014391809609c417782ed07221bac38683b908fe14a41f545bd8336087448143b984e21c7c28980b5012e))) (q (q (ReplayFast.packedGroup 6 0x34417983390005034600186ef04da0bcc37685ef01a200043098351055a06b4125896307720a5c3078563040e0f1416b82d1020e0d321dcc00b11cd0ce66088924855b000c2f780010dde1bb40d68659052e284438240d181a2000c15688a905b20cde3c98ae10f210ab606883b900062eb40aac89d15610346000800307720ab406882ed124e1d0c39b8745006e22b2068c3b9057e034419c833702aa01840188baf0ec10ab61dc882f021a26ec4b482ad04d62b021dcc3b90de6225616c82db11290ee600180010c2620bc1dc420b8776082a4c6c5d3131922de13788b69057173c41549ad84da29924b4c35112d126a62f489c0932f15b44e84979801225e2105c05704150fde2ed83f6931b0abc56446878d7e1a1a4bdc1b7164d03b615c80ec92ef17145cd42a58ba60a92471c02711c5252e22c894a92c300244b0401f803e2752470c26f11c125ae22f8aaa92d304345e3495f85722d124a7c5ef05a525362538b748d8b002436246c380121b0a47cc35111f117ce2e685f2915f173c58042b78b9e22ba14ac2b7052924be0558b76924f17bc49384b1131a1f8a493c5ef04de0fbc256849f10f604260f78108905f0bbc179889502aa20bc3b049258e5a22763af8ae10ec12256377891f0dd90ee613785ef0dd60ee438284b111da1eee0db89248d7b094c48c461f896212b424f870d135621ea26acc0d04e61d0a1f7c72514221c321bfc9ef0c1d034613780d10566012c3b0815584de0552068c6ef0556034214bc4ad0f610346068890480070004277837f0dce1eec3f28003052e025c1f780c505de134e1fb861b141e249a1f7c2d90f2a000418383110efa09bc1778729054602d444e83551356255c2b9802100920fbc2d388d70fc61f6c12983fb01050fbe15381cb10210a8e04b835501b50a5e1bf80030fca1eec373876307de0314151877d052e02ec49f88190b3a2a0c26986190ae2198a14bc6e70f761f943b183ef092e1384062800109de0a5c05c80d906ae2ae412286631206199c3368a830d760c1414782bf0bce068454985a50812135214bc8110ffe174414681c1052d14d65418290892f031400084ef02ca025422b8ab9017602e433386bb1436186c600849712891386062800109de187c0ae8a6885470dfc1f7861304d60aac40881cb0ba60a8c05a829713020e4c35e4297902200043ff82970b2615ac29a87cc852f1ffc40884c5052e1f3222bc165012a036a1f7c30706160c443ca877d11f609b41f7400386fe00041a88709125e1d8c44e86fd030e027c40880030ffe00ac0d78043002e04b41bc88948007115c40687cd006e23641cb83ad03921384001492f86fe1c2415c89ed05e62f8c3a344d185722ec21f7c04b10210dfe178837e87731c1c1dc870486ff176c497837f141625c430c8a570ad615b42b880c5129a1d44369876109a21d6c1f781c103961d2c146828f04ca240a1f7c5d10a6a0fba4a6c2df15b606cc1bf892f0bb625c452b86190ada15c40628a0b08d6022c4b1446b941e11ac52340c582da03121bfc30b05ee0bd41bf83490e9a1c4c39882ab14f90dfe17a82f706220c1c1bf874b0ec21d7c3a9826f0396174c59988d9054e0e4c3ad80b513010dfe1bf826d05562e740258744925f0bdc49782f5129a0d4416f88f9180e26a4389494d85ea0bdc499870f0e5a1d7c0d4875292670ae45fe8a8f0e1924be49782df0de524be17b86eb0dde09b43828929836a2f3a1fbc5e30bca0fda493c6190c3615c435843f78b360fda490c4af1241225623f89988fd7157c3f58894874b15842ac89ea82d705740b541c5874a0712486c55d16a11a1e2f786650d0d22f62f786650c1a182c5bd8725093e0bcc1e2855b0e8522364dd885f111a183436c860a911b17ac2f6887a90bf12b42b186108cbf19945e1865e8f63127c1e246d98ab6127c43d46878c1618345bd8557093e21ec1798b508cbf1cb415f85ef11e225245bd855b0cbd1996258869e8cbf127c4f5437f8e5e06e41bf449b89361d122d4cabf0da916663ed81288ae72bb45ae8a3a893729dc237c1b912c50dfe53a8962862b06ec14dca770509065e257812c805b00b44a741018b521532076c725032e1d0a068c6f300222dda025c5d3126500ee237840b0201000e1fe806080030344001800105b61e3a000c0d106a2184c025870300060a6c20b80010eba0c54403803b034a0dfc08687b50dc21f64136890505060aac04587770cbe05740b680ed15de15cc30c437f85e61c8a18ac2f500050a6e068861306a2105c000875d06160c443c7877705560a6c403803b034a241214dc2f70935000e068861306a2105c000875d00961c0c3da86e10e820a6c403803b123e19943bb83150f1e226c5bc80b70336000a14dc0d105360d2e16f878e853703443098351082e00043ae874105ee0c5210fc3d9002d05ae0b6866281d303a45bc40d18c260d4420b800100960344343816b0dde1b4c3a88755043e05c41a5421f82d6184c1a8841700021a1c3b1830b0e9a012c37785ef05361d5436986d882d722343098351082e000406886870f6205ac1bf81710032069414185b30b3202545c4885f0536087a446c7b102d605c400c808b0b332e2450c859890bf05c40fe835686ff05c400c87bb0fca0d2e1ab834b03fa166404a837f043f087c44684fc8b33) (ReplayFast.packedGroup 6 0xe0203dc2f505ee01ec3a0877714b206e4155828480f709b45af82d105a60bd417b8001082e035c0cb81ef03da0dcc03d842d07032be44d8407b8fb601ea1b9c7db1241065e13682d105a61cbc0cb842d15f222bc11887db0a01065e13682d110a60b4a01fc2f7032e0c1c13680d705a60a1c42282f50e1a1c8c16881ef03da0dcc39080bb080e1cec3678717061e0c3407d8355000206e401f8a350112135c06d80df00c6022c0108061002e1c64083838110f50dce2e684df0c6615f410fc3a30e31065e06b826d060e0b4c168835116be040c0cb8115022e0f5c0f781ed043e09b4183819707ae0b440f687da843f0f140cc866b037201e410f8668832f09b418382d1061a0c3c0cb83d703da172405d8407085a0b4c08180fb000228d40448a8d086e0dcc26b806300c1135e33386550cc61aec3268a8309ae16542ef85a487af09b417a89290e85065e13682d302062d7c16882f505ee17ec20b88d303de07b40cb8a5900c206e401383d6832f0f14024819691a7234c39f85cd09be12fc319432d8b9e0cb4477885693630aac15b450184da0b4c08182d10e821cbc2e788af00c22704280407b84da272416882d30bf62d7c42981ef12421f8c02089d514b204b40dc89b107ae01ec33449d5939209b45af82d103de24843f189d18082065e1e280ab032d273613684df065a258c2be49218eee0f1453a892090a709b43a0873f0e5e173426f863313820aac4da4501865a18ac055803d0a0204b23d9c7b30dbe214a4e4c5f50bee17e440487490e562d2c4e3c4af009227324e0c54915291ade000830f0d3202ec26b89810d6e0dcc34e45958b2a068414949b78e5e258c3a249038116025c38788d5969a1cb2358ca0b0bb61f9224bcb89143216fc1fb86b10c35011e2fb8496807f00fc0238061020e21ea366c5f71681047609581270092010408e46b584de2d7a2ccc5f9020a16e45af82d7008608cc2cc44d385ee134a33bcc070c3f0bd446a45a9957a1482047c3510e122c7c04782f70d99142e15c8a6d0a161c4a270c761072e1d6a269c2ef0ec5023600087f0810f023404380da892f151c16b437f84c624fa1a6c26d106d0cde05d833681d3171c0744349815a04b21a3c5e71536226a19bcacf127d0c4e05d83370d6a0a32053c0a715010c2e2f7860e81fb17bc508408f85be0bd43798ba90dd9000606880fd0002025c17784d2800303f4000808f01a21d342f385bf0ec2186416e856b09a60c2c06c889b0e96174c0e588470ebd0c2e047800101fa16fc3a685e7092e186207ec00106162b6a000c08f0006034407e85bf00020c4c269808b012e1c3c25889250bde09141ab8159111e090a189c5bf01a2000407e80030bde0c1c1888313012e0bb41aa80db016a0d1c397871109622a621a3c5ef04de187c15387451422202a153c5d303960a9a189c08f000616fc00080fd0e1e12c42f7830706221d2c1378b5f04870dfc3af40fd85de023c00182f31249023e1a683490486134c04581790b5216fc068834d00060d2412184d3011605e407e80c5000217ec2708241048a023c18940fd8f06179c514408f811e022c2df8b8904e206cc1418259051e0a4448180b9033e198c33b866d060a179c07e82c28627091411f861306a205e41a382430e221d9c39784b10bce06b430c877b050615ac12c8bbf158a08f407d831289c3022c121817906ae056406c84e105b6226c397871109622d32270cb890f06271c3b342438616090a24bc58906ad0d261a685bf01a2059404a82dd003228643c389b7123e0d2424b8766869b13841a684d3011627024e3c29115061674503816a938309b44d744d381a227d450c80d10b7e03145c4800109de000c2fd84d2869b13841a6800304da16fc00083070622258c38884b116be2dc43bc49638556012a270c34d000609b42df80d102ca025422b8019143202d44b18b8906ae125c12284e10556174c58943a388aa0e8a4b1c311000623741a682f309c31cbc26dcae10ef10d36001826d0b7e034400085fb01ae136c1a68b8912c60aac3bd8abf0f7213844dec08b135f06cc141496394ee09fa1a6c5ef04da0c1c1888af111521c4442284b1069a183a46ec26d11530aac35444db8b7e03440b280950032286426d83111712125a26dc0d102ca22a426d80d108ae02d413683070ef60aac46e44db81a2059426d88a986ae09143bd891f0e89136e00185ef04da0c1c16880d10b7e115c05a809500020bcc1a6860f08fe12b424f8991078a07bc39f434d8bde09b416889870ef6247c1558a9505390cde2e38a87127d0a5e26d83c8830f2e4c14140038b7e000a068c5bf030e03440018339069a0a5c472892505b20cda14bc003030e034419c8297069b07e416d8ab111ca1bca19cc3510dd61c4c16d870d17c60ab20c3c3390002000c1a68187096222a41db85ef124e1352454c4b1030e17bc17688a90ebe0dfc493c09f111d22a61368922869b0ce400180d1069a1c34417c72715c21c921a6c2ed18221c3a19cc0d10dd6000c19c86ed17f61c1219cc00301a21bac00084b10c2617bc17686ef04da183c47687070e0a1be428b81b5132a1494141870106f2022c43842ad919a1c3a068c0d105ba0bcc1568968866f0cdc39842ad8de62f8c3984139827204dc475829081a30bbc06842978e0e1c1457086ec81a3)) (q (ReplayFast.packedGroup 6 0xc343f28097060e0d44150880702e21c7416882d303da040c030806307c10a86014877d06121e540aa830706a21c7416882d303de07b408187db008615cc03081bd87f6094c442415587020c540aa8bef0e1e1d340de826f0e9602ec22b41bd862a055438782f30e5a2fbc3a68381080e10b400082a111560c1c06b82d105a607bc0f68af908ae278c05d875d0e9618d42e782170afa18aa0aac3150542055418a81bd070216b42e082590b6e101c137874b017620741498393038214cc3b041bd862a0a840aa8001060e0a84455850116be0e0421682d3020613ac18a875d06aa00044558b5f05a206f43d986330c1e152411a85fd03e9140615080010a450c5618a826d04d61cec3c4431585420e0418a8501057e1b7c48f89ba8a030c1c1aa85dd080e278c38988dd0a021c422eec5dd057e0b7439186351119177600088ab0bba1c8c179845701761b022eec6350c1a182c5bd847f093e264404a87130cf621ea18ac3150b96173c1aa83810ef6140605d89bd01b50c56150838100020c1c08685010bba0b6c18a45dd860e22ac21685230bba2b6a280c2a10d6e0b6c18485008bbb2bc40818b5f0bb91b063a0891f0eed10de1fc84fc8703000415088ab06aa0c1c1c087550da61d6c463875d0f6210dc5f7870f0e9a0254246826f0e960c3418789fb109613f426c83f90d8110de1c0881f061210da40fc381060e0a8400088ab0f621d6c463835101ae1d3413782bd0ec21d4c3af8397166225ec1c388e28f630e043d8843690370b6c49247b388fe12e427c8a5d13d51ec61c083070542000445583090e9a1d6c16885cd0ec21d4c3af8397113a145c25f852c87031cec1c0826d04d61e2636f8ada870322a439d83810dbf0b74184871087032b6c18382a1000200a41c0873b06aa2bc407d87890dbe1f543fc87750e420c341878095091a038408989fb0f62212a3c4c3070542000401483810e761e223d8c4d900ca1b023c4c5cd060e00044558af105a20d543d8878903de07b426d81ad061a0c3c1eb8283011600fc31980e10afa196c570806f0e4a2c9440147898e6e1d143c487428f6307e417987270e321c943c4c39711b2145c4e0852c8e770a8435b82db06121cec13585008e7722a428045dd8bba1e22373c91b0c1d1ade56d83a384da06cc5e74381915618d44638a4107461c8416e878c85430e04014876300520c1c35b872905ba115c3ca80b5017609b43be85cf05410e060148763070216cc060830911f61aa21c0c0290e761ca416e87950ec609b445480290ffe1cec39482f30e8e0b743ca83070ec609b416881ed03de0b4c04a87e50dce0d5400080d70efa2114186830f01c21ec41c08807091a27ec42584fd09b201bc36043818ffe17341c086328f63131426f884b100d1cee01487630d6f135c08680290efa0c243ca826d174619f640d82828cc70c243be45fd8a86158c4f545df93de1d7a13ccb7b0c16150c1e2419984f206622eec26d05a22d7c2a4823503ea16560d583c4854323ec15045238c6a2902204c4090835140639784db89b61dea270c55b1749135e13588a8895f1ca42578806886f065c3a543e989ca0f220cccac50086016402d81990cf90f8632d80e0874709b43ff863516f6182c30682d10a8e1ec21c0c57d06a70e8c3e640c18bd217d43ca4029800203040148765000217ec1a886da818300a42fd80c1040f17d447c40c185e200a410380c10b9e0c1c3ae85fb06a2191431684c515a5081e1788206842f09bc153413382662e3a103c0c100520c1c2fd82f7152e2cdc483870f0bea09bc46b87e3135601045af87db13d612bc1fd8b4d002600141f082070105065e3b0875f0ea6138459940c1805217ec183835106aa0bc454b85f501821d7456884c5032e06f62e58760818300a4178874b05ee1c3c54b85fb166e0c1c2fa82f506aa03042d685cd16be0b443ad81ef03da02ec1e287db0702036a060c2f100520c1c54b874b09de170c2fa875506aa0d4c060859b0bba177c2fe85ff083206f43ad80bb146a1adc26283c712a506f626f881f086d030617885c30ea21b4c0de875b080e02ec4c080db07d203020dec2f1152e0bdc38785fb166e010c2fa84df0c6615ac21b854f0ebe06f410b821903de07b43ed857d04a6010c0de821703da018408185230026049221bc59107e61d843af8753072e2c521f4cacd150616542d243e38faa1eca1c0c4af12050c56135828712c60aac4db8315101500a616f8adb00520c1c1c083d78fb205c450f438180021fa41f283e701d61f542e685f5076a0ecc1d8805300a201341f483e309be18cc1c08a4507ae0bdc38d43d784da2d7c16982d1020608d42a480610fb627421c0c2450aaa1642075c5c1157500fe23c8856805309b400082f705ea00a42fa874906e61caa014c2f505ee09b4183800105a60b4401f87490e5607bc0f68b5f02062d2c03080ab008606e401487ce807f0e0417b803f0b961c9a01fc03f060e13bc1aa85fb06a22b442628196805300a4075438197a20f5a1b9c0ab17b5065e322862c80f71914315403f85ea0bdc1368307000200fc2fa89c910121d2439587db03da0b5408a8bda807f0bd417b826d060e0004168803f10121d2439581ef03da2d7c5a587db138d00fe136830705a20b4c17a82f701ae00fc03d870d0e221c8c0f781ed139a) (ReplayFast.packedGroup 6 0xf120aac26d08fe12e420d83c5080a0ac4402407b86a2035c03d82bd00da00a41ab80c5048a09040aa84db00da0004291815d803200a420b80d707ae227404b86c50d8622041b880b9016e066c32741558052055439680970629055639782ed0e9501ee136837300da09c408682bf0bf600a41ab8029048a090412386d10e6a1ce4182872f0d221a4c2e1866701720a4413382650c9901b603685b30bea23e433b807b0f2a0b740d6867c80f701b42fa83ea80db01ec03681550f2a0b74394415585ee0b7c389406d86a201ec37e806d0e520bcc3a38155123e1d8a0aac07b06a21bf4036877d0e5202540b287e5005205544038075891a0d5c22b80e100ea02e41a2415586a201ec37e806d0e521df422b80b501760d4c3ff406d85ee0bd4387870d173a0bdc17a870d0e1e00a403689e70e460d5c10f844e80db0bdc17a870d0e1e087c17b871100da05b40ae85c30e361b3c38b802902aa0a34148859d0b42168c133826514ae106c2438601104e14d42b7816b044215020aac2f7016a02ec39084df02a901b617b870f05ea1c34036821f81162ea4392406d85ee00a41ab80e101b601b405c82410e36196a0aac21f0e4d01ee03d88f902aa247c33b415580f600a41f5877d0b861e54131828f127e1ffc0e08154843b170c131828f043a0c5c1f0415582aa20421a9c4df06a620421f5c2df15b508d60218b67158906f60218ac5046a084203dc3fb05e20d4438e82710052035c0de880702e22dfc289823f016a0fac2e7826f0676235c1538ba513d201ea1f5c09704e200a41a880d70f3e0af418ac6c3110207040d283ea837b0fec1a8871d062a09bc19d88d713561f8c5af87db078a01040de431587f60d4438e82710052035c3cf82bd062a21dc36181c10f310c561fd827106a2035c15e879f0e3a0bc401481af0086304c3628b810d8602d43ff81c10b9a0c543cc85b90b310fee1d183fb0eba2cdc014835101ae112c013825904de0af43a585c3051e2dfc0e0823f162d112e59b835101ae0cec43b82bd0895113e24584fd0b1a2ba21fdc3a3166e00a42278043035e304c3ed83fb10ee1f8c03080270e96138c08182590b8620b40ab43fb835e010c1298669110a26742a383fb13d517760958077024d166641c806088eb0bd43be402785a22d7c16981ed03de27ac081804300c2094c5d283d507b2221408a8026889f1374250859916a90d16120865a804f009c0d780168477222c2e688c709be11d40a3844f04760d122b9c25b04ba1d9a23ac8c709be28fc414850f07aa100219bc5c9066d085e0a3834482ab1f3446c880c8053085c000802902aa20544558475012a0bcc15187490a57157c407447582aa000410b83550052205445583070e5611d43b2809705da0b6415180db0e921e5c2ad856301762d2c35a877e88eb055400084750e550a8e307829788fe264210bc155000214ac3b283510052205410b82a30c0e200445582d90f2e0bbc176872b0e9223042ad8563052e2d2a295c0010052055440a82170546181c45584750e560bcc50a44758546135c0aa80010052205445583070efe0c243cb826d16be261c5a58273101d0a8e10b8155000200a440a88ab06a20a8c3b282ef0c1e1f0439542a380020c1c0aa8029102a22ac15184ef042e0d4432142a38c1e2024151849f095a0b741798b4b0f2e20cc3a4444589de190a151c95b0c1d085e0aa8001042e00a440a88ab060e0a8c3b282ed05b218345bd860b0e921e5c2ad826f0d4d0efe16d82dd077d0a8e26b8217800205543bf83090f2e00a440a88ab060e105c1518217088a1d9210bc26d15e211d40828b7b042e182a151c15500021dfc184879700522054332872b060e22ac15182ef0ec90a8e136860d16f6182c24f8217930e2d2a0aac35502a9081e071880a82ab055404b82a30002081c18382ef05b2036c05a80bb0a562b6c21688ab042e0fa4393452b82aa025c4c8847f05da000410388ab15321cba280c3e507ce03aa1f4c907115e071c13785cf11c22d7c0ea89c10c6618ac31a84ea85470d54103815504e20a8c17682d917961cfc3c68bfb0ff50a8e00082071156055404b850105de0bb416c82a312ae2b6c18380db016a0fa438882170e4d0fa62e683e90a56096413782770e5e069402181ab17f114ae18380db016a0b4416981030a56086c2a481ef0ae6075616881ef05a6040c15b88af03a2075403086690ac60f122b9c9e50ac601840d786bc8a931cbc10b87448a570c1c1698a1f026614aa151c50102aa0b6417682ef060e000410388ab118e1734014841701ae0c3418783d7054602d44ab854915b60fa42b985b90cb60fe456c84fd098a11fc223844d09aa28442338397101515ce187830d060e14ac45f45498cb60fe427e847f07dd14ae16881030cb6018c56c84c50c6608d40304501860e000410388ab118e05541c0c2ef05da0b6439187410f1e2fec40142a1834a06ac1f48674840f0554138820702aa09c4150838104de23e21c0c2a10b7216b4014815504e20c1c1a880d70efa0af4186830f05460d5438e89570dfa02ec3ff80b500860c5440386450fca18b42628ad90cb50c5646284df0c66113422384550a0a14241cd812d0a562b1a150c0290542055404b830706a20d5406680db016a085c40842a182aa0d4437e80290efa05541848795061e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea41dc87f2877f0e6c3d482f707361ea41d782f509350ebe1cd87a90f260b741d78792877300645f18706875f0e6c3d4821d0ef60b7c067c7270366033a1cdc2b5073506562f3885480b3016402d819480df153c30188c30bc21e4c037867b10250e8e256849f06f62cbc1e2439d8a9e230a09ac0b901b604cc09a881882b702e40ad80da8737202c0da880b050a09f42db8b9286f717b41a6c5eb0789011e1368b770652039c0238b3a80df17842ed87930656204a02ac48d0b86025407080db10ce27ec4a284f9069a01bc05c83c706f61a6c33080550c92136418f8a5e871f1734315438781620a121a6c48d12790ac6101822903e9087610e826b1262202a14dc0010fe5087614d87f301620874405429b8f5209ac00c895f0e0d033e086829b050e033c15c8706819f20443d480d700321fcc41b834d015e12dc2d685b30b72108c30686c7070a003c1cd812b019e04b41588509089a11921bfc81105f60bf43eb87450e4e0634255834980860d221b9c22102510d16277834486a713bc3e5880b0f52006417787070e4e0d1601b8387013e06dc4718c0516162cc41d7845907390cb64fc838f12020f1218ac3830f950c26128855f17490c163e5880b0362029a15ec3b70e390ac623c893684bb002412e85e70b490a9e1b78367031e1f7a150c105177904ee149828f0276030a146c1c10d85099e00485c10eb509962f38a6084bf01ac0bb424786321b12122c40f0845090626584388477000437f423583de214410a4221913207b45b7421f8b9614ba10ec26b055623420f4c3bb0786159a0eac407146a10cc05e897c817f10d421980bf003d03d65a180f4837b19dc3d5873305d21e020d6c13d0d89009e01387428333098c184893e832f02ec3ff416d894a2d5a0b5c043002e15940f7821082bb156412f40cf908a033c0a2812481b306c407140c580b2094c5624075896a12941e240298bd209bc19d827313f22d7c1e24027836a0d3200cc00100320d4401387650db60bbc176874905b21e5c455872b00521f8c129806d0a5619a2036c1b1101d00a600c8001004e1d941a886db11560bbc014817100d900a6013835101ae0af400080190efe1d9404b8029062901b64ad8b48804f000400c80270f2e0b7c40a88ab077e0d4432180010032009c3cb82df102a22ac16d874905ba1cac2588a12804f006400083a30e560bcc3a48027123e000400c816500520d5c04a816b0efd009e00c800107461cac179874900520bdc40a8165035a11bc1dc8357047e05b45a5849f01fa203a00cc351004e00640368969055901b60138019000201b4455807513ce26ec06282dd105d03164dd81f900521c4c04a8357007e075203ac9bb0c6a217c446860d0c160b7424f855b169d0066013801900da2b6c16c881a803307a400c403f923e1cc200cc027000201b44558351003203140b8807501b200fa062c02700322ac4000806d11560d4403a80d9018a0b6444e40c580520d5c12080c5156205743b340d98c6a12c411d4075805201d416c874b06fe1d6a03ac74d0ece1e342b9893e807f1e3c16c875c8033009c000806d115600a4291801902e21e3c3bb82db0b86098c3a081ab052206b406c803f08fe129c20f83c506f2038c401403f9422200a00cc027005201d41ab823f003206b411a4019805201b401380010a4601d41ab8241047e0064062803f04e204342fd835101ae065c50f821f04b206cc0de8469043a08840cc8b6a8443287c2e18317127e199c35d84d90b1e13ea10ec767060a170c14880b9139d06f6014802700da00042918197043e06cc455807506ae08fc0d5835101ae08840de808b03320a120deca1f072200a41ab8241018a06f410e89e4844313845a7421f80ea287c0148357018a2f6c04581d5043a136a0eac16b0ecd06f650f8001115614e42ad846b07d9065e000806d1156009c2918075035600a401f878f0eee098c0d6893f06ae1fe411f81bd174a17cc4c54075805200fc1a8872f0e62170c131893f051e0d5c58281c10e8a1d0c46c8736807f0b6c56d4027800201b445580750b9e09bc19d82d3004e065c01f89e6832f009c0b8821f00ea09bc000833b00da22ac06b8b5f0442231c3ae82ed0e8226ac2ca4027843e000403688ab00ea09bc19d82d30b9e009c0aa88d7135600fc0cb82ef0e46144c05a82a70afa0cb20cbc89d02a900fe31a803f0c59009e10f8075067609bc000806d11562d7c0cb88d703aa02d4013809701b5065e03a821f01ae000403688ab044210b40cb833b118e0a1c3a0872d0a2602d42a4419785da065a110c26f06760b4c57c83e8843f237403a407b923e1c3203ac06d00f601d40b289e70c6a1a1c392407580f601b40148075043e0d5c110809505de05ac3a5422180520d5c12080c502aa0574388421f80ea01ec000806d115618d40aa885f0cbe183430582ef0db105560aa8bc10e59055617982ed0e1d01d6014835700da01ec0aa807508de022c26d816b848e09041eb816b01b505b62b1892b061501d601485290e821c3439c872f012a01d20b5c0b907c1055603686350d0e22f203dc00100da22ac014807b02e205540b587770eba025c1768b8111021d0415087f882d70004291806c82ab22ac291826d02b226f4086815514b2223a0aac16b08fe26443fc85cd02a905ae401827313f2) (q (ReplayFast.packedGroup 6 0x40439380b3102201bc3d4805d0fe6033c3b082ed05b21d1408d87928203033c03787a905de1d82059c0cf00de1f4c3b0406f819e1d8402e87f3000e20141bf805d0fe6001c40284a90c760fea02ec0b310221c1c00c87a9019e1d8402e8007100a0bf4393818d02021d14037835f01010406059846b102101be38380190f52001c40280cf0ec202cc40882fd0e4e063417287930066105c021806e8167001c4028707003200e63d4863b0071017605980cf0ec20174003837f100902ce05987a9019e1d8408082d90f25040602e8007100a12a408083d68237001c40284a90616158c2ad83c5015a0a82080c0b30f52033c1768760816701740038805019e1d84059837f09520fea059c05d019e1d8400388050c760dfa02ec0cf0ec21c1c00388050fe600643d4805d0c76204417e8727031a22941e0405d8fe6017440880398072202a02ec70700321ea4067876105fa0b9402e872680df04b408d83728073001c40283a307f5001e01c8707019e1d8403787d710220fb405982fd0e4e0614172879305f61d14021812508ee2f5400383db0935001e3468043016613bc1f48215043212ec0f6800707a603ee041806080df02cc23f80cf0ec203ec03784b909660f741ed87270fe60be404c8745128206941f5406f81f600e438380b300de11fc067876102020be417187450f26081c1e284770946242c3f980991282069415d8251054e181c10981ed10462a2c0ed869700621f7a103c1ef0ab6094432c800d04290426195867a82031c9c01c870710160d143e540fb819e1d8405987a905de1c9c25b83530fe501be06787610bde0dec3c984b905c61c9a01cc0b308fe033c3b0821d078e04043f989a7083e06941bc80390e4e129c25c8207078900e6059847f00de042410e80cf0ec204043f989a7078e069430382f902ce1d1410d80fb022600e41f5421b80de02cc084821d019e1d841e381010fe61b940b387b905c61e4c302860705461f8448580550ef5040603780b30212087406787610c6e204c30283c70c0e11fc3dc86e5096e12cc2518727078a0be4171816715ce14e43a2879301b613f427c884303de1f2c05a8131098a1ff44e5840f08a2086c22385810201087605980cf0ec2204417e82fb0e4e1d1410e83db06c21fcc252849b878a1564405436181660424067876110220d44019421d81660424067876110220b943c982fb0e8a0bf4393835107d200cc3f9406f8166033c3b0806f02120d4410e881105fa0b9417d80330e4e1e4c3a283e90fe50876059810908fe033c3b083610fe6269c0d2821d09720f7439382f90e8a0fae128821886c312cc10e4109819e1d843d483eb0fad01be05980cf0ec20f6c03783c502121ea43eb801909461fca084c0b307b601bc1e280cf0ec20d44084881105fa00cc39384a50fe5042605983db00de0f140678761094e0d82037c0b308fe126c03781088937033c3b087a90fae0bb42ad874488af0c9413782d0878f033c3b08093012e0f1a1f5c01905de0f1e3f984b70e4d0d8639382f905c61d143c986bf1015017602e8792816702cc4054315830a0aec184c03708b203e2130c1af182502ce184881101660fac39340b3862a0c2440882610fe6033c3b080b30f960e0c36384290b620b943c9836107830bec3a243618692062444c87df168d0c5606787610fae0c2605982610fe60c244fc860f0aba0f1418a8900861316c443f837a84c3098439380cf0ec20f1c3838019012e1ea4184879306c220442458ae905f6153c3a28251073622921b0c3090f260f1c38380190f52098439380b313f217bc139869f078a223c1b18361161e1f2a184c0cf0ec20f1c383809704c21c9c184877b1102069400c87a905c2126c3a2881104a227e42af894d12320f12184c3c70e0e00643d480cf0ec2098439383c10f260b8424d8745061220421e0c8a1055e13bc453826f064a23242e7883d05a218f44da830907810f1e067876106a6033c3b080b304c21c9c0c282bb113e03bc1e380b50ef61b14183814b824e0d940a58872878f061407780c710e62c32130c0cf0ec22e440d880cf0ec20bf413088108167033c3b083c70fe6115c1a9880b0f9606c412884d90166136e01b82bb03c9136622b880b03620f1c3f980cf0ec20d4c1a882611022229424d844f0f25126e06782e50ec1115e3a280cf0ec2115c170879288af202c1e387f3019e1d841a984570e8a13bc464846b102227e4307855d078a0be43938943001625ec1b0862688d7033c17d876088af1d1422b8793019e1d8417d869f1021115e06782e10ec1046e059844f0206046c346801110760daa227c1150441112e1b7836904aa1f7a1fdc0cf0ec2183434f861106f61e4c2b182e10e890fb6067876105fa027c39343c7819e1d841e3879305c60fb21e3c0cf0ec20f1c3a282f907db02b439343c7815a1c9c1f583c710210fae06782fd0ec10fa625a84a5078a010c11a43e18fbe01841dfc103129d0ee615d82a6875f00ac586439b913208840f68117042908761bd860a814f117c05341099022155c40540cf875e0efc40885ef07361ea413683b9019e128c25984b7078a1c9c17981090e89033e1df839b043a1dec06783bf10220ebc1cd87a905e60f5e3a283c781fa202a1dcc39b0f521fcc00c8707075e09b41dc874505e6248c39343b98736) (ReplayFast.packedGroup 6 0x14ae23f849f0a33293c02c446b8aba11aa1fbc79d0fba15cc1768738848f18ec3df8037057606441fb876f10b6040405a82470f0d095e2d885eb04ad13fe01c8397068910e605d84388717156c29a40e9863203a21c0c0ad0b622bb425a838b08510d2e0bd88990d1a2d82101c20310a101d6129824b00c10166401805900ea1c8c1a587a507020bf43ae4381870206c45d082b5145a25ea270c2511061126e01c8261872e112203ac34b0f4a043424d878f04c2138403a875c89c313841c0426187022264110811704c101d602c83810f4a094404087ef035e010c1a4821103de01d224dc38106961e94086849b0eba138652c8ba089370b9402c44658362111a072c09f008603921c1c5dd0fce049a1a5c34b0eba0bc402c434b86960e0c608870286970d2c02c43839006119400c87ef0f8e0e040d883830a4a05742da8075015a10a2232c67f00b10e06232838103661d72232c74100b20bfc02c83810eba1d0452c82f512ce1e92210c56b054d0fde01b852a871f06941f6438983e20182146c365051a049a1c0c05905f61d02198c2bb12d908161c18a81084210a209ac8510d1a0814081837280b304d402c875d05720cc45f34135900604d43d2870300321fbc40383810712147446587c6871301643ae81b50c5e201a1c0c0590eba06d409a87a50e0600643f7838111061f1a1c0c80700b21d742da8519016214742118429070611921a6c451019d0cc602c80a50eb904d609a80590eba0ad4198897b10050cc602c875d03c30ad45f341c583660e1a09ac0590eba294c4014059900e01640e281e10e8204d4401431d89460eec19641358f8e0e0c09a890083c307143a08059100e078428e83c510060e242ae831d026b02b409a431d96a610a212fc55709c1095e28e842283c31f1c401855711ed07161fb8806822317bc41f410f896e00a202cc05907021e9202cc25706a207843f78807021e044402c832b0f1e0d3440141118eee096c04b800910122204088825f0bb217bc3c783170632071212fc09711020694584841f06f2200c43480e3063a1d0409ac2f90e45044637087d90176264409a893f01b6037418f811104bd016604b85e900b21fe4584899080b317a406b85cd071e18b4274887306620dac2bc8059063a200a198c36b11321c8c17c874115d6200a087c2570fde035c1a881e1021e0cc424d89b8821f043c404449b91421c8c12882f90e81125e114866a84af201c381835104ad0c761398bdd0c190786403838110ba1fbc29981e10eee043e3d282af0e06002404b831d01b60374087806b09fe125c24d878e892f002437087d905c60c6c0bb431d855e002404b86e1016a21d42b8878f05c60c6c170831d0e461d0444c825106ca0c1c43e8063092d15c6157849b864a09bc02541e18a661c0c00487ef012e201c1c0885d04b622040f0802101ba255c05c80bb021e071418f80970012043c44086e10fb2126c30b8a1b0d76199c59c81ff0ae1126e2b587f90072200c1d1849b078d15c6403874107ef15cc40141c58c32186c14785711436066c0e2410f8f6a1f642cd810f07ed0786299838103c214cc381825b00121fbc0e082930176201c1c087a50ff200e404b8881034a18dc24d880307e3111c30383f083c31fbc3818097110206943d281df034a0d7c0f04533900e0e0412bc7a50576002412b85b7054a200c48782bb03820724545802b0eee096414980b512f603ba152c2bb054a14ca2c6c36505a60a36081887284af1e9415d87c7100600dc2b9852b0e821ddc17082f90f1e1c8c47488df07c2095c1b281e3060e0a321c0c381100d16065f280c7818e018221dc43b03b90d3617082e30e821c8c2af8869165625341a6457d8176226a115c1c900c105161b4822b028a01f4030457b81760c7c190821b8872086c00f42cd87a60f6c021810302321a342838219104a07b416682cb04160182049c093153d15de05d80da800f25fc003421f843e001a260c4c1000d03a6074800686270c4c003457592c6001a025c04b000d15ce5708006837f06fc003456f9122001a2b2c8ad000d0a9615280068a9328940034541908e001a29bcb99000d14d64ba80068a672bcc00345319226001a297c947000d14b64a580068a57263400345238f5e001a1f8c3f1000d10be21780068a3721bc0034517953a001a289c909000d14264ca800689fb276c00344e1912e001a26cc9f3000d126e537800688d72474003444792aa001a204c9a3000d08f611e800687f7210400343ed9126001a0f9c1f3000d07260e48006872f0e5c00343eb8af6001a1f4c575000d0f762bb80068397072c00343d78a62001a1e3c52d000d0f0628d80068747145c003437f84a20daa1b0c2bb06d10d6e243840886a717b430643458a66001a182c2b517650a9e29b8006854709b40ed429b86b60b4213fc8db000d087646c8006843705bc34742078a5e001a0edc2b504fd046e2e58006819f2224003406f9666001a02ec5d3000d00e62e88007800e20140678761007220441bf805d0fe500e6003880500de00e202ec06f019e1d8401982fb05fa1d1402e872682030aec059c2a706d2095c3ef405d800e201402e806f0f5206441db406f819e1d8456f80cf0ec20bb40378813000e201431a8745000e20143f5880a80df0174003880505361174182874480bb))) (q (q (ReplayFast.packedGroup 6 0x8d60758073003d079e058832c817f01cc20380be814f049c0058128813b01a418c8209062202740d281e70b86132c5e6842d17ae0a2411a80a70e9d08d62658069062202742e1842d17ae082418c81a503ce0a2411a8bcd05161d7c0d287c9006e260c26d81c1039209444b08a8b0e8602d407b81a708be07543f8428b813a06941d18525088e0de42a7828b11fe0b361d1828f83461f0a145c5c3085a2f5c034831f0996101c07586b3133202fc1ca848100e20fe43508ad70a0108d62e18bcd05762184053c1a50f361e9c2b980a70e6608d43d042898b862f340d286ef0df21c142b983ed0dda1bfc11ac1a703a9079e0f3890504430ae415a86f483cf1bcc2cc8780813b01a418f8321099610b42e18bd7013a29ec2cd85e50bc610cc00f8073072a1a84280834f079e2ce204ec5c3099601a45e6842d17ae082418f83210622027400f8169881a086a04ec06906322b6c2e184cb00d2080c30a856b04420a4c2c384fb02d2019c03184f708fe160c2c480bd085a0c1c2f7809d03ce0b442db85ad0b7209b41e384d90732101c09a888101160e7c3f881a3836e245204ec5ef0b86132c034822104062f342168bd704120c64183861304020fbc4a48445046a16dc2d6826d09b2167c20381a3013a220409a42358bde0b445af83e103da1352039c07309f108860e0828b15520f5a10dc56d1596272c1a784f7092205d2104c069063e0c8426585c30176086a101c5a3051210d209ec50b0dd624bc37941358ebe14c43ac40698996170c4eb859311d6166c2b5828f086607041c983d680cf019c03484fa80e701cc27b4071899601c202ac0db00aa0372091c5db12e21864148856d027a16544e240fb892a121c2e38319127e0c5c4b88265143615b42ca86ba815717ec17282fd0ee21e5c395806d80da010c11a406d815604d4036844f01f62d2c082804306e503ee0248129020600442838005043207b41ea80fa80db02ac5a68221022e01b41a540ab859a088410183db169611cc238898f059a08841a881230155080e10182510dad080e1a88329059a0b541048202859b04141668b4a8407080c1cd8351015514ce2538bd2846b08d42ac880e86531eb43ef8041064e2264194868d01560b1c0828507169502ae3d6812506e602ac3b28603169612d425c85328c07189c2528533902a00cc3fb44d7864a242c5db89b481fb1afc07e8445095106fe26b85330fee203c0df87ce8a67294438580190f5a0ad43bf880f036a0f44482872b0f2e14cc04a80190f5a1ef437482eb102a0f9c2e9cb3d009914ce528870b00321eb41e8872b056a203c29985d3102914ce04a880f0f7a1ba41bd860b0c1a2dec2ab847f16962644026849e87a30ad430143ab875a0f441d5418b8316018213ec37b165d06ee3f881b50f8614cc13e87f1037606d422383a30a4a0f6439e82b50f420bd43fa837b0aae28e431c82f30e3d18e6253860c8c6b1f7c16842b1856a09b41b3836910e622cc0a185f705aa0ac4482462f86560602302c33510b221cc0c9836e8c0706cc5334181856a0d9c1b4818110e508ce10c821300ee051e0a382328a6716dc48a41bb8fe206ec29987c28bfb17d408d862c8be706040c98060846708cc03045dd8b9a137c31643b180ba0ec21c1c5f9020a0e0a276c49f095a0f1223cc47909d91766208849d102d174e17582ff0f2e26b43a445d18132219a0bbc5f112a101560358176809b013402a45cb809a209a2e2c04d156d05d602681748493013412445c1809a2762191c04d064505de02681768b4301345064595809a194a280c04d0d3911ee02686ae888701343334409809a1aaa1f1c04d0ca90ed6026865a8763072c2a0437b87620dec2d78abc87670f9c2d043b18bda17ac2ae83c486f716bc356837a83e70da41b7832f0d19014e23d810a80a31bb400c8732809b1f743df85950fa2171437d80190f3a0ed41d983b100a60144026850107c600e41cb851b0ede170422a81f30fd2102426f84430826148c1e241f38b8607cc35845c58a921f54280c5950a021f422e0c5950fa207cc3f2848b149d168625686108b3302944b341f383e61efa0ebc1d7084a13b42544595876a0ecc1d8805300a201342988a428b1f095c254860c83e707cc3aa83b507660ec40298051009a290c29ac1b50a670e8c48a405582ce01520eac5c903a90d1e2e38346817f172405f452b86a2229209cc5c7027109062e2824084cb171c13241958b8e065212bc3e504ad1466252882089df12a44b2446389de118a233c4ef08cd12f627784bc897713bc25d450f89de1912201c4ef08050ffe27783fe89db13bc27644eb89de13aa02cc50f00b1143628680588327064c02c417d82fa01620c0c18100b112862508058893f127c02c449d893a01620c8c19100b1115622a805888c3118402c43fd87fa0162271c4e300b1137626e805889bf137c02c44ad895a0162255c4ab00b1062e0c58058896312c402c45038a060162282c50500b1117622e8058895312a402c445b8c6a01621fbc63900b106360c6805887cf18ec02c43e588b60162123c05b00ae1b2a0f9c7dd03e614c43e841f387ee1efc3ee846b03e627e41e285ed07460f9c1f280eb0faa00e41cb860d0c6e13f20f9c7bf0fba11ac1fb847f0a621f4429583c503e6155c3f48447034a269c37d82470a31) (ReplayFast.packedGroup 6 0x13cc05f841b010a030a063c4b1018d009e013872c81a70aec06940fb87d218ca069c1850146034c07c80370e6d034e22f873680d7053c23c405581a61d24035872d05ca1cc402a80990e1a022c04b86ed00021ccc0c28033024e0414096804516a217dc5ad87df020601840f882d10b6e003c00685250e85034e035872d00aa026438680970dda022c17287310bf61c7459b818506560aec019828c80d7015403580510572022c53c874280d71d0c15a8055011606d414085b703461cda02ac2a30d0a06f402a806b05d6048a035c1bd00aa01ac3a482a300ba1cbc39a870d01f61bb406981238e6209b4498874281f706f402a81b30529034e13180fb118501ae15a83f70c5e0604398885905d62a8c3864055837a17ec02e872d16220bf4398870d031a080c02a874907ee17d4195836b0bba21cc06984e3119d015610186ed05460174397872d15d217fc24a835b05fa06f41a887350da2048c099831f00aa01ac05a873f00ba1cbc2e187370e8611541fd412384b6170c5c0812284071cb402e872f110206940de82fd0e1a063412d82bb00ba1cbc2e187371306270c10141bd8bf61ccc17b80510e6606f44998b368547017439787430a9e0a7c39688810c02069420a429f8366111a14ec37b0c1909fe05a827e828b05141b342899216125c22b423188ae09bc1b188990462135a120c26b0ae9017602e87370482032e0e580ca80bb090402e81cb0e860abc29b829e84831d0c12080510a621cf2120c2410e860976159805d039622dc0db8af6848309041388ab10e65092e25483e5070a10aa120c2410e7a1cb40bcc0b102f109063968bad00a108ae04b89a7083e06941bc80e30e8508861bc899284030dec305860d094e05562ab890c81970abc197887d10e6131a063c45b0c1901ee01881cb00ba0acc41583430b6e0a7400380c680bf068c3af403f8402294401f85d501960a94159874f00f6017c3c0407b807e0acc06582a5057e0b844668bed0e6500fe15980cb007e0afc16e82db00f62fbc5f68ab080f7239403d403f81960acc0aa822104d6194449d808d037e0adc01f42218566032c110874d15622fb4220422185661754065805f8396017a0aac2b30baa032c0fc82f30a162ac40aa8b2d110e027c5f0806084370acc2c042018ff608043e2420984962faa101c03708c203da100c0370ac9076e1e284b90dcd068621f843a81fb105c455837b011903760e0856b098102f605e86eb017603f438786c506420c7c035871f0e4a1c6406dc1b707d901ae05d809701ba036c03583b481fb03f439480bd0dd602ec44d87130342006438f82f50d021c320d0c0bd0dd602ec44d87150e2605d613689310e4903f605e86eb0176226c38980690bde03f438a83e70c1a11fc277899101160a8a07ec0bd0dd60c44075c33707260c4a05ec0bd14a21c3a05ec069017a1ca437e88bb03220aec17d870d04a21a5c18387df11621b0a05ec27100d2184c05e871f09de1174075871505da1c3415680fd0e4903ae0c883e70a1a040426281950e2502f606b86cf0e2e01a42e1840701a21c540c883e702021c4c44d8b7904ba0c6c05e81a10d0501a62e18287099601a41888321063e0274033825b06ee292c03880d703b60bf4075848f090605d40ac820109f505d62e184cb00ce096c04e807101ae076c17e806906220c8418f8287149603ac23f8175057a1c520bac06900e202740ba41db83b6027403483110f5601c406b8067050e096c2e18a4b06ee0c7c19084cb02b2061427c834f09f61ca4242820189960fe410d85c514f5076e04e806906221eac0388175860e184c0b3c6b906c103ae039817509f1007e033825b0b860274034831f0996007c3fa80bf080e132c075837709121204079c0f3072a29ec35085e30a0103ce30a8304803f01c406b8067050e096c2e18a4b013a0ddc034831109962c7417e8289003e1e8438f8073030a11fc1db82fb0e7901c62e1806901e601c40ed86fe80e30a2403840f38b86132c033816704121be4034825b013a0ddc1438a4b00e22c7417e801f00e611fc18886f506321bcc375806301e605a61c98bf3073d03ce2b583d701e613ec0ac8127020608aa079c3f305f61bb4079834900860d2a00fc31f06420c44265801f02ea10341a78aca82cf019c03882fd0b8601a40ed80ad0dd501c62e1809d00d2076c3844067899601c434c8069026a0c440b3809d01d6019c3d587290e122e8c14a407182ce04d404e806906320c44309816900e2080c10080bb00ce0902101c2030e261c7c136893a8407080c3c587851272117c2dc8b7c84072ecc35c81ba84031bfc3798bb30dd501c60348311026a170c0ed822080cf170c2658b1d00d2080c2168bd70bb6059c18f83190622007c039806700e2123c241820108620c162d2853d072a0c06351840884030a4c1ca86a10d4a19b428086890a7e14ec18089350401076e265857a82d31eac3ca8729060a1fd20b3c135013a01a418c8311062e059c24987ab0f2a1fd413681db011602a459e870882cf04d418b85c3013a01a418c8311099613e40b38169163a1eac3ca87090fea09b45dc416980d20c8426585c3179a0c7c03984f902ce10b45eb831102d2007e18f8321003d0c5e2658069063e123405f4135813a1d8c14481348517093c545428980d20c7c19084cb0916)) (q (ReplayFast.packedGroup 6 0x8063d682ed0ec9079e254860e836306c426d414981762b340a4417d894205f20f2c411102d076e4a6800683a3006438241cf9002203c10e87ce839b1c0400c87ec83970dec43441bd8362001a0c5c2df05ba074a0bec17d095a12ba0beca3b096221ea0b4c5370095042617a874e81e7132c53d81090b2616742cd80f3086505562478a548273072c2174135867a0b42097c1e10d5218dc09785e90b5a09ec5948ac7000a216411b81e510f218b2099c2bb025e2a2c199824f06cd04be1b4836f066a21ca090c60d167e0732085c2e30f2104262648aac819f0dec2588a1081130f0c1de89f904fa12f442e405d891604840d28ae904422d8a028c17d0315007e00f80510f920dec139808880a3007c25b810900a2213c14e86110bd6159a028c01f019e04cc3d38257026612dc028805c819f042400f80cf01121e9a067c0cf0212007c25b810b011202b409a883f0ace12dc09a883f0a86151409785ab096e257413389a9101e1de43fd84cb02d2072c15341358b6204be1c28428811302b4044410b803e033c08484b7050e04bc46580890216022c1c78880825f007c09787fb050e11444d9814e825f26a4034880e819f007c25b80af019e257409789a9026a203c03487fa80e301c43804135973e1de2097c01f019e1e9a084c01f000e0424097813904ae04d209cc4450bd204d613987a6825f12dc5c1884f0c221e042d88911015e0b843a7410b8eb6285c09a874a821304244d4837d077a0eec25b80ad08521b1c2da85ab0b62076c41f817b06ba0f7c095810b11da0b4454a8206821312dc42786110b6202b448840db85c21e4200fc01f01fe1fc200fc7f10f4218dc3fb83e70f860dec084856b01b6007c3f68039072e08740e883f082130e8c28483b10211036e1d183d10eb20dec31b87f707ce007c3f6850900720e5c10e851b04720fc40e081cf0ee622644ff86c2803f007c53d87730bce036c3c541098fda007c3b940ff86f60a74139827d12b1036e1578231064a09bc2c640678e96019c3ad40cf86f612dc13981e6811312dc196405d84e627e44fb40558bce03a2003c0070e6d00be04581e0800f001c39e80db0e85001e101802f0e7e0174397800700d206f2003c1bd000e1ccc3a48637011222ac02a872d0c1a2dec10080070e661c3425e82e308ee11c4398832b107a18b2044c0550e5a00bc39f80070e660174397813300d21d2431b85e9109a26a43068b7b0e1a128c1718b5102121cc202ac0070e660784017873f000e1ccc02e872f011602c439e81bd00d21d2414b8596805f001c39980890e5a00bc56e8742805f00bc228873d08b21bb438680550e8e10b409c4089805e114439e84590dda1154216805d0e5e1cd43688089009a1c32044c02f08a21cf402a874700ba1cbc22c86ed08aa001c39980890c6e1d243a180cf063200e41cb83a30a25033e02a87470e6a001c086874306f609cc04b89fb0e620c0c34a80cf08f61704359822b098a0f245a840cf80ba1cbc2e185390bc615b45a88617098a0f22044c02f08a21cf402a82010e8d021e2e5847b011219e41608087025e03fa017c2050e7a080c102873d085a033c386802f0dda04e602e872f0e6a1b443a1804d027100be067870d005e1cc417181550e5904062d783c10c162dec2b3402f805e001c39980d387720a2c08040cf840200be0038733005e1d2431b874700aa1cf420780cf0e1a0bf4091872c819f001c399802f0e9218dc3a380550e7a103c2e6805d01a6098201ac32705a500be01787310bce0174397803901d2226c2da80ce805f184c01a86b90bde00d410f83970072001c399805d0892148c01785b50b720eb45f484ff0a12100c4e0829b15f5087e1cb80070e6614b401b82bb002a0eac1d68b29080508161cb805d11e6053a067c0b5019d00d6003873307ce0fdc1cb80390e8e001c39987430746087428484fd039227042a1829f0e5a2c4417e87310e1a1b2c1fe80350759080e02a874682bf072419840b982be0c8405c420184021d0a0dec7430273001c39983e702720dec30541558366001c2cc8732829f103c24d413387ce163a091c3850162109a05fc14f09d5009e207803912f1001e003874700aa1cf405f873106a20bdc386871d004d01461f285d8800f04cc3a1855702aa048c02e872f017e1cc4000874906a20144608872d05de1c3425381050d3e06d400386250c421502003c10516be20f42db8927000e08b20dac1c1152a1b0c09dc30705a904e60aa849f053904ce09180010e9202fc39885ef0266116c3054133817e1cc42f7860f02460174397813905de1c340008749017e1cc42f786d108fe129c25c813316a20f041f481b50b86096c0a080190d860c342218673027506d60e0821e8277046c2e1814d04b61b0c09d8307046a131407d4173829a192a0a0c131061e0a4209cc12306a2014405f873118221cb2099c173086d02e605c8139099e0502091c73d017e1cc42f7874302661cb4091860f0aba079a091c123094612cc3038b5111ee1cda099c2ef017e1cc42f7870d096e1354056831c82471d0c05f87310bde048c3048737094612cc47b8b508247048c0aa8742824702fc39885ef154902fe05f82df0e8d02fe16e870d017e0b6425b872d015e1d0c39b81b5040902fe16e870d0e7a0d4402882d911ca1cb2042c46d09ea) (ReplayFast.packedGroup 6 0x1c2c0df876501ce0064055881510ba0a740e582f912b5039e40780e70fee0e8c3e781bd1105039e0df80e70ec901760df8765101e1f3c02e87f707da06f4073c0890ead0176036870b0f9e203c1d180e7037e1d9412d809704ee01740d288150a4a0c4c2358379088e0b8417c88710aae1e5c02781cf169604140da40e586f6080a06cc25707650226176816880db01b409e881480db203c036808901b209540df876505da217414e40d98f76022603681bf0eca12c44ad84a9093e12b45a582ef011101b609e8815037e1d9403687f701b203941a8816881cb1eb422282db05e61e5c5c1804e81b3203c09e8313102901b609e8815101e06fc3b280d906f217440278175019e0c840c2806d01c905d60df8765027a205440780e701b20de42e8804f05da1eb415d8185031a27e423f841f1332022c400822b0a2103660df8765101e04f440a8175009e03640c782ed0f59063e09e8815101e036412f818d827a2054407837b04e62d2c0c281bf0eca0b84493879681b30dec10180d90a6505d609e8815101e039c0df87650132220417c81a504aa111a0b4c2f9003e013a09ec1bf01561d92073c1bf0eca039c055881481cf203c3bf81bf0eca039c02782e30f2e15c417787ac81cf06fc3bf87cf01ce080406741338956013a067c1cb088a033a097c18d009f1c9402785310e3d03a6058834e81bb16fc18d40bd881e0d32003c251000d013e392804f025e000c38a81330e2603a43878a530e2202f41328b7901ba1c82099c04f025e000c099412f8e5604bc38a80190dd604f4389872501d21c3c1368650827b04bc38a804f05be1ca2097c0e90e1e04bc389813d056a05a209ec04f0e521784074870f059e153c14f872482671c54097c0e902ea1c3a074c04f0e5203a439580030e2a04bc09986eb0322089a099c12f009e1ca4074872b00061c5404b82e50e2615c4388888105f6089c0d2825102b217cc07081c90042077a097c04f0e5203a4395872500061c5417d88bb0d7209441dc89a100b903a6027872901d21bac04b812f09162d8c57482fb06f21c942a782c8825f03a4375804f0e520b9438985f500321c54195811b07ee18b42ee84c50e421a642b8871081d304bc38a804f0e52089c17282fb031e2a2c389825110b20fac074412f809e0db2074c1ed047902760f68060809f03a40278711013a15c438a409d8e4a013c38880e900320974375404f81d20afc02780190dd604f4387872505da0c4a027c0e90e2a013c069813307ce1cac04e87210e4a06dc1d18039088e155c27e83970e31013e074871502ea1c3c12d86eb012e09dc39281a501d21c5c3678313106a15bc0d381ff03f60de4027841f083a195c23f859b0d3e18dc1f3872b0b7a1702074c71306721c5409780e90e220abc09c872481d31cac05e87210072179c39283a301d104be39282ad05c21c3c15a812e8673006419c413d857204f21b9c70900321fd2197c6f900321f0a0e8c7f103a21e9a0d8c5eb065d001e0d8800683f30e9400341e983f207a200fc1f9003d04060fc8100836b07e40da42098412001a067c0cf000d04860908006869f11bc003406d80da001a0cec19d000d0d2e2938006846708cc00343498716001a1a1cbff000d01d603a800681cb039400341f383e6001a1a0c4e1000d0cde297800685930b240034331934a001a023c1f9008d0cbe59f8006865b0dfc00343298692001a193c44b000d0a86150800686431614003416b82d6001a18fcc13000d0316062800681b30364003415d82ba001a08ec11d000d0c763668006862f2e9400343138ae6001a0d5c1ab000d0c4632c800681e303c4003430f923e001a0d4c1a9000d0c360fc8b36860b2fec00342c183f21c72105c20b000d0af63cc8006855b2bac00342a783f22a52151c697000d0a6e346800681030204003429783f212fa14ac96f000d0a36473800685172194003428790d6001a020c041000d08361068006849b093400341ef83de001a140c1f90ad109ee2ad800684cf1564003426383f2159a021c043000d0946128800683eb07e40fa4215842a001a024c049000d09862b0800684af158c00342138426001a10cc219000d09562af8006835f06bc00341b98372001a129c253000d093e12a8006828b0c945818145114508ee2538382846f17bc168423580d20132043c0970b36178c1e58086846302b40228b86845702d406486c510e627fa113c2fb044b14ac00341cb8396001a0f6c1ed000d04ce31b8132835b089411386c2827f04fc0d642118422001a110c39711e5087e2f18a5a815717ec05586da837706ec3ac41778fe21fec40689b30e4905a61fb821e817f23bc05f8632821f2de430c81c1084100a601487050df21bd4073c2af02d100a638288950de609bc047870b067617a411086eb021e23844a780290dfe241c073847f125a07c40bb8061080a10641bc88e28443088417786ee8443247c00388dd05b61bca10fc6050301079e43e836683cb079c22d83e70e16079437a4169819605a20f3c705053a09f4276408f811e07960f3800703ca1c2411d835105be0d0437986810ddd079e2c581e583ca0dec38241e58476079c10f823b09521c142ab855d078a079437c421f84760f9437c42039422001a047c7050406023a102c465000d080e3098351088a08ec14e827d0a39)))) (q (q (ReplayFast.packedGroup 6 0x70c1f18671010900a60ef800d0006017c05f80190b9e00a4015803d08fe13e44a0815901160acc01f8a35016a01ec077403d83be0bbc02782ed00be0b6407e8351013500ae001800d017e069417681df0032017c2e7802905de013c159803f146a02d415b803c802f11fc16c809a8007077c0d4800d06a2000c17680190e120bbc02788f900ba143c00f88b901aa04d404f822d008606bc01580a717aa04b400b810500ea0f6425d40bf83be0034177804f035200641a884c505b202fc38487950006143c02e88b905da035600f85fd026a027c19f822d008604941638174818b077c177804f00be03f41a8847f013502fe00682d905da02fa012c135052a009205fc1df00be03f4177804f06a2026c25c84a715b60d241e2409b84061e440e8801f026a026a022c045009d026e101879103a2007c3c881d1004a027c14a40458ef20c143b3403d856600ac06281ce801b00340d489250ec5003600682db0e9900363af800d007a0bcc027403d83520c4c3b1402580c221dc1df400d83be0064377801f03521d8c04f823b004a0114006803d001e27ac071808d00ba21dc4a7823702060e22012c1df004a017e000805c804b077c00c86ef013e06a43b1801f047603f412181df00321bbc04f81a90ec62f540fd801f01fa24b401285cf0676241c4a782970a9607c405f809b00c100960d48763125a077c00c86ef013e2f540fd801f01fa009411b82970a9607c4030809b01aa077402f84628137173431981a10b7500963a581b508fe077c00c86ef013e04341838877004a2eac00b8379083e266420c85a30816050404d829083f7077c00c86ef003e027c07e8305011a017409a822d11aa0d2449641a985e2077c3af82f7009e006437782f503521d4a0efc2cd0fe1075e1d181a2839f082410d413583da04d209bc13710d9073626f805c80eb01d418b41918f220b84128415f82be2a2a0bec2510421059e208845d093a10920a9c12d009d049e3ff80690ef9047e253804e821f12940274109850e094448b821081ff16ac2da85e7021d03ee18c834681e30dcc3d540d78fda02ec3b940d1865e1e6a035c1cd0f4500b611481f4803f16dc04f80f103220344016892714c6007c1e2841701fe01ac100829d00ba0aec01580d701f603bc0d180b517761fea07dc09f062a035a035c0ff01a200b40788927013e298c1e2806b01f609f43d340fb8b6616b407d844481ff034401680f1124e027c53183c509621a7c4fc83e70f4d035e15d802b06ca03bc07c88730192118a016c0d7013e03c4016812700d614640c880d10b7225ac12e879b04620f14100826f0b6616b43168633052e15e41ff824705aa1b2c08f802501060d7c36440d7813e03c4068802d0b7225ac12e879b0402059a016c0d100d603c404f826d005a042406b820103f5035e0c885b30b5a01ac07f8633052e027c078802d0212035c13680d103f6091c16a8105023e0f141e9815306be18c41f5806082a709b4068809f01e201ac01681090b5a03fc2d981fb032218cc14b824710e60d9207fc09f01e201ac016810901ae034413681fb057603fa0a5c10d02f904262dc8b55025a01141e240ff813e00ac0b380ef01f214140a5402d81e209b4084815301fe00b43a982fb032103fe04f80f100d603fc06b82bb0c7d054e08480d10f5603c415d802d0f99042606b809f01e201ac07f86b881af03c4136819101a2027c06b874f05f61eaa06bc20106c103461368351032203442dc80d704ba03c404f85b3124e298c25880c7078a27e4046805c81af03c404f80d7021212dc093c6c7001e04b2084c0f101ae249c04f8a63078a0d44084805d011a111413e410981e2035c493809f14c60f1403580ff8b6616b407dc22701f5035e1a8806b01e2027c2d985ad0b6e03fc08480d700b904260468001051d03fe1378351032201ac078809f01fe017423a80690212114c12f410985ea1ffa07fc5b30b5a035e11381de80d701ac136815306a20644068c10906a20b02035c153013e03c44938a63078a16e406b81cf00ba034407f81270d3e27e4081806b0a06075c04640ff80ba0d4425884b7088a03fc04641cf813e03c44938a63078a16cc2db82270456188c0e7812d024a181c165854c839f027c07881530322249c53183c504da003400780e3039d054e078809f04de054c11e420184021f7a053c0a7024a11c402284ba853b089c31b822a84bf16e44b588f50f91054e15d802b02a50976255845d084508f611e879a845716cc115423d8b6e068c3d3422b8cf6182a0a9c0f901de10f40a9402d88c200b2113c87704030b1458c41fb8e9e2e2c3d541df8a1e18b20c8c04301e2027c09282cb17aa05d603a81af042103c6116819102ea06143d380f102ea0bd4406417581e205d404f802b036e077c0db8281088d077e022838c81e306142db80f10f4e068c3cd40f182ea16cc078826d03be09cc0e741df82ea24b404f85b7078a0414095800d001e14942d98175125a183c13180f0839f0bb43af40f18b6603c40dfc1ab078904260848762836b002451841918086063a0bac22d0b6e05d42d681c9040d063e0d7831e831b176c167417587ba08b20b5c76900021dca057c0af009d05a62aa82ce82a3095c1e2413d84520182073c99f05aa054406a40ab815a05aa036c27b07890176407805d00da) (q (ReplayFast.packedGroup 6 0x79a02bc00b00ae1e4443189048143049403040578f6e1b8c13281b3050a0e1c04587f10d0a2d8c24583cd132d002e01487a700ae0284005825106dd002e01487a70326051c0f0800b00b502861b38369049a17ca02bc0290f4e06042fd80290f4e015c3ef817c80af064c261404b864a2bfc02b83690b4e0a22014c04b05e60d4401480a1135d00a61a880a1005222d4382404b86a206cc02580a101da0a0c014870480970bdc02540a580e602fc07a404b86a202bc02580a503a1012e02580e905ba1e42057c0af0e0a00a44d740af85720d0a025c80d009622ac1a880a1029e183c08d80ed03a1028605080af03a1053e406825704f60f141a880ed0e0a07440148901002a0a0a0a2c60b0c1a2dec13d8123823e0f12072c5b713bd02c60638872805300a413680e50c3e0394058801903be0bcc08d40e58032077c01485b7037223f401480b104d600640ef826d0b72039408d87910ef200640ef8199011a048c22887fa81cb00a40dc80b104d609b40b280e500321e540a782dd03160d5c021823f028a08420b2c2df0f21053e331879481cb00640ef8171030502c6014801903be02c4363838516d21f22014c165003a00640ef802905e602b408d814e805300640ef8165003a16dc07284a30051039600e816501ca1d7a0bcc5b3003e02b408d80430c1e04ac13d81050789059600e801903be16dc269830d02ca043c014c0290ebd059600e84d30032077c056814f96d21d7a02ec3a300fe111c14080c100f60f1c02e839881eb07b416840a98f9a075c406404b8096023e00e875e811b0b743c2404b8f922034054808d00961de403487fb08a208840a7404b855609ac0258307175a023c05481710a520c3a054c08d02f202341f284a9048a1fec0c287790152023c0b285770116092a054c3e5057202a401b80f4830b02bc125418382ca04ca02ec1cd00ea0172053c0ab014e01820bec80d02f70ba43c84173854e0a5c103416d8b5e09e20b3c3c3020a07d416b4161857604741b7415d822e18420a5c041009d0526262827e828b151c10c4129822e04a20a1c049043104a608f89f6809f04a4027412b8256013a0a0c4b1009d04d6250804e825b05ec02740418082013a021c043009d027e04f804e815b02b40274115822a013a092c189009d04760c2804e823712dc02740a18142013a024c049009d046625a804e822f12e40274105820a013a088c119009d040e081804e821b045c02740fd8c261112071c6130d710356309857e80bb18a402e40cf8c5a0172066c62b00b9031e271805c818b0fdc02e40c187d2017205fc33d00b902ae19a805c814f0ccc02e40a389ca017204dc4e900b902461f5805c810b0cac02e40838c6e017203fc11b00b901ee2f8805c80eb173402e40738bea0172037c5c9029101b62ed861880bf0dec59a405b836605f202bc2a90289014e3208232802f127c00b40518002077a01fc03f00de10b41cc404583de0b5201ec051009d00a600c81df00520d2a015c4dd00b900a613082670789007e259819c803b09c417682ef009e007400f8029096e00ac2f78111007a06ac036402b80560d4400e82ef009e0bb416c80cf0f2100ae00e82ed04e20bbc027801f05b20bc4060802b04aa09ec12b83c5094e00a43c8803d815a0a82015c83f0053077c00c800d03c9007e00e82ef009e0b641768271003e0104014802b04f60a3408881bd011a0d2402e402b85de013c00f818305da010400e827105b200a431385ef037d00a60c1804100ae00a411782950252028c029800d04060234063805c803f0074177804f05b20bb41388351003e00a4117802b00ba033c04689490146111422e81671312095c5a7402b803a0b64177804f003e09c41768029045e0bc406082030f2100a62f5827b107e077c00684b100021844012c45b00b9007e00e82ef009e0bb41a8801f004a0cc413d887702220174067808c804b0bbc027801d0bde0bb40128105037d0096177804f003e00742f782ed05e20d444a787e710ee0174067808d15fa0ca200ec2ef009e0bc4176827106a2033400e809f003e0094014802b023a2bf4006814a8057040c030804303da05d2014c09f008200c414a818304a60494041810507a628ea012c351019a0bbc027801d003e0bb40f7831d0206009200ec2ef009e0bb41a880cd05e20dcc20b80ad00860e0400e81d303de00a402d80570206238416a812510ee2782014c2ed06a203341788373082e0bbc00e81d303de013c012c04302e9007617682ef009e0d4406682f106e602b402183290256009403c807f00fa00740568381008605b40f782cb058e28ec10580aa803b0bbc02782ed06a2033417883730652009403e8043003a0842012c373015a010c09583290286063c030401d85da06ba00bc3e706a5003600682ed002d006e00d801d12c21b5200bc025034a00a40ef800d000603f405f82ef009e00ac00b803d0ef2076c139815d078900f600484f902c2096c525801904ea0d5420d86c30d8a11b40cd81730cdd005e006800303be0bbc027805f01fa0d4400b402b83be09d450c40258052077c006800300be03f405f800905de013c00c82d905da011412d88811496022c0158a4d0f0611fc37b801f004900ae0ef809104b6002400c80c509f201cc27b814106aa1b0c362802b02e619bc0ea80c28057) (ReplayFast.packedGroup 6 0xe5c18c8195113603fc0a440338366094415a834106de0214053805300ee01e402d8547021100c608e8763054a0aec151877d060e029c36181c10579009e01b802701f100a609680a0804f2b8c439815e804701fc20980a3072e113200fc131099a187200bc1050255005606280170162005200bc0c500910056097836a801701fc03d8030800b002c3af8005101a0bf4005875f000a203417d8023002e005400f800501c5005e005875f000a203410787a7002e049409680610fbe07b416a810d031d005e002880d00161d7c107801500521e9c002880d064e00cc00b87df06b211fc0878119078a01040f7839d042900563d380450052002c3af8005101a009c1ae8363024a04b40308015041d009e002880d00161d7c1078029015a1e9c014803b010a010c0878026808b0014406800b0ebe083c01487a7010a00cc092812d0536018400ac1ed014a0b54088810d022a1b1c00a8210806700a43d3836b0086043c08c829b078a040c02240298fe21e9c002880d00161d7c019820f003e001440687f10916002c3af80290e0a2e344d38ae9034a153c1128251024a04b404e82128053047404f8028803f008c00f87f102661e9c0978043815a00a200bc0170fbd007e3d3812f003d00c606080cc8053010c0a94027878a07bc16a8043020605d2011c00b011d007e002880d001608943af4017808202b40a94009819e0dac063829a800b002c3af8005003a1e9a002c00b0ebe001417c80050016005c1f380830ebe1edc371800905c61e4404980b50ae21de403482350ff61fc405e87c88013005c04183e70e0a0a943bc80690ff6001402382510e0a002c3af8099091a25040d284db0f910016005875f000a1de4004857101b5002600287790012094415787c901960d940ac8125025a018414c81c7016a037c01081e2801300140148778800b002c3af800905c21e442f780050c1e047c005875f002e0f9c00f80090112025c440847f022e05341e2853900950016004800b0ebe005c1f38083003e02243e480690ff60e5c303802304c60f7c1ec83d5075200844ab8159000a054a011c5450a86142200fc705013e1c1400b808307ce01a415d811d0ff60c243e44009802e020c1f380690ff6002c3af80090fe2007c3c885e70632009c22887c8803f046c2f7830b003e09ec1e28105009a04940bc87e68013005c005875f010600243db86e3012e2204011879116f2226c0cd80b70c8d008e005875f002e0f9c0418009012e22040d280690ff60d442fd82bf0bde0c0c348865d04a20c4401883c50826047c082847d06161314026815901c22b64011403184ae050a004c01701060f9c034800b0ebe096c2fd80090e0a05dc02780310f21013e1f3808300d2179c18c8b791136282406e8375043e04dc161819f03d61a2c338851504d2030a018c01707ce002c3af808300d21c1408e87fb05760a8c18387df0d8a00c43e480b508b203da026c1050296013c3ef820d05a9011e03187f0802f002c3af80170ef215c4157879102160b840574017808e025402b8705009a005c3db86e3046a01b204ac00b0ebe1fc40448aa704f60542036c04d002e01a43fd804700da1f240808075872e00e41a283c70392150c06a406d808e09ec12b83c50bda0512026c0570e0a005c00580470ebe1edc371806d05f20b8c13d82570f220f142b88aa70ef21fc4032804c80db22ac005875f00ea01b43bc8571055e036c057407580161d7c3f88089024101b604a800b0ebe0b843c8808500ae1c1404b88ab002e011c2a781e900ca1fec03a888100da033c0fe856b0a8605b404d87c90b22098c43983f307b20d9c1cb84ff03b20ea204ac8ab0289019604b80bb00ca13c434c405781a61e44005875f05c6015a00bc01700161d7c17082f90f22050434f407d83ee05d2036c0850199019604b899080c708843e4405780161d7c069819102c1012e005875f13f61edc37182e1034e07f40ff87910ae2172c3bc83f50d660e442c8813f02de06b42d040479542011c1e2815d11e21e4400582e30ebd011e2f6860a80530a94382400b80c6012c01487a70016203402b83e7056a060402382e70f21018e005880d00521e9c02b83e7002f005c0d880d90789011e2f7869f008e23c202bc04b00521e9c3db86e300c601943f880570e0a02544c887c90ff6013428d877880cb071401482b50f4d018e01487a7056a1234031400b80161c1402bc029074e1e9a005c0290f4e0ad4005404980e601fc067403b823201240a9401185d600ea005c0290f4e002c3bc87c901960902005c00b0f6e1b8c0088285070e022c58d85d30fe10046008805716ee1e42005c0570f222ddc58d80290f4e002c06280570f6e1b8c01d8063838a1fc201dc5db0932025446185510aa6056c1ad841b14d611ec0b1867901c200ec032811280af0bac025c0290f4e2c6c0f0400b80521e9c3db86e30016015c2ed85bf00fa0c1c0258791064a1f7c3bc806301720dd403681551595012e174804a80fb012c0bd802905621e9a02bc04b00521e9c02b836706d201f4174879104da01cc459813d0c69015e01487a7010a05ea025c0290f4e012c02b8085014e1e4412782eb024a0dba02bc0290f4e0d9c1b4824d053619ac09682eb0f2209b403982d2809700a43d380570ef2012c3c882eb015f07cc09681250536))) (q (q (ReplayFast.packedGroup 6 0xf9c478869f093e177a003c3e7016a05043064005800a06cc2688003000a001c004400b80360342004c047001202e40684009809a028c0d9805b07b2031415a803300ba2bec0058280800f001400780470172004a002c0a9000e0bf40024007800e1d8c002800905ee1d3a004c003005217cc03f82ff00120bac3a64007800a1d8c17f804700a21d3c3ac87530da61d443a5800700221bba005c0a70015001600d80050ea600743cd40058006001400c80a9002a01e200cc003002a0314014803d065a035405580a700c6010403e400580360014023801380a21e6a002c01b000a1d4c3e682fb01250016002801b0006004c3e6812f00f2011c11287c28027028c3a586ef0e9a0c64075805500721d6a002c0030036008c002400d80761d6a002c12f06a2011c05f825100ae018c0548005016e020451c4005826a010a001c013001a0014001807f003206cc04d8379008e028c0ef848d0832101442480b9011a1e6a00cc013001a0014001807f008e028c0d9805b06f2031c0ef801f00320b6c28586f304da2124141840514e1007e05c879a8027003400281b314a2011c0ef80a3002603c2006c005008e003400bc01b0f35004e02d804b06f2153c2458985059d00160078003000a004c06180a30132018417c8083016a2dec091860c8027006c3a94005808e000c01480050ee61df43a582fb002d001600180050026009c01081b5151a0d4405187630ea21d4c3ad848b05d201e417f89991322007c042837901161554167859d009e00bc37782bb023a00dc1b280ef01ce151c016402f94e624fc05d806f0646070c14940278052009c00b87ff0bae00c40328708805301fc04880a4804f1d8c3ad848b13320de405e40138026006c011c75300430bec054401b814602ba009c1b50026006c06a854f00420bf405440218152122c1128ae9023a025c37c401b8146142404880a9002f0bf4014822480271d8c3a9809d038202fc2a780b7059e008c2ce899a800b011c3fa80470eb2096c0da8003000a0bec02387c304a2011c3f686dd06a201fc05180070dfe24fc06b82930382088c036809f040e00841c983a10ad62b5406f8439018205bc279854f04921642002c2fb04b6011c05f805700c628e43e1809d1386008a001c0050006011c0ef804d02d601a400087a301ca1e6a001c047000a000c006874f018e0be402c80b5014203f403081290c190016002800f856a01ec0f040058006001406d805300c2003c009876b13ca11a400b877501ca1db200bc5bf099625dc35980f3072a15b4180401380d2032c03080530146004c00b80af0f89005e17c80a30072015406682bb078a1e1408f80c910e602b2009c351004e019a007c00301b6032c0308053000a02d400986f10e96279404b82f9023e0b843b38105006a096413b81a5001d004e00180db01960184029800500d2005c0338071078a0be404b811f11020b840d2878d020a003e04d8013001e04aa00bc00301b60394065806100a616fc002875300360be40238371014600e402a86f9078a1e1404b84690826047c082888112e6069c0438173098a04ec30d4005808e1d6404480c68007011c002800300a21eaa001c003008e077c2ed8017059d000e02381df00061eac3a785db05f60b3c2a780be802f153c0264005802e00bc002404d83660282002c7cd000a01da017c017009a028c0d9802f011d0136023801704e2038c0dd4017802e03a402680a90a9e011c05185db059e01d43e1404d81ba033400b804d01ba005c039876305f2047415d80e301650376023801700e61fd4384877d0ec6025c44081a5014101ce02385db02d20bec3ac4017802e011c05f854f00ae018c039818d147103560d7825101c2030200bc01701aa03a2026c0ed009903561e180d501ba03b617d87cc819317e420989d302fe0324273810702ad037602387590ec6122c2aa88c2802f005c049c251057602b2026c74d0e9600e40518054802f005c23f80db0a9e230c054401787860eec06d828101b6011c00b854f00e2019c049804301ea049a021c105009a049409687df0085005e06d854f008e104c00b80e508ce037407680f58bb60b3c4df40e5814601d200bc047014602f40578379001e004c3a980e5002d03b63be80fb0f2900d60b38105006903a603382fb024d024e17e8093032e1df2072caf505fa219c3fa40e1801e086206ec74b01f61d3206ac0a30a12027411c80a301aa142206dc0a3013102960e480a480e7015c0318a3a8013031403980850011036602980d88187020c06140d980c20f12038c0710de100160728004819b1524002405d80ba001201fc03f0009001e00380048197095400240c786260012061c1cb000903061648004817f081400240bd866e001205cc535000902de0fc8004816b0dec00240b18aca0012057c1a3000902b61d78004814b150400240a387460012050c4470009027e28b8004813b0874002409b8ade001204cc5a9000902560c3800480bf017c002408f9492001203dc97b000901e6511800480ef24c4002406d85160012031c267000901862ab800480b714940024059836e001202bc2610009014e2ae8004809f147c002404b8a420012024c005055e04e200ac0850029011e2988004804f009c3a9404588020162021c06103da0b52013c8610a5a116400980268077) (ReplayFast.packedGroup 2 0x1e0402a857d007201aa004c1b3014609b404a4007800600140038025016a028c5bd809900c20f1424f860c800f001c02381df0002005a003c003000a0f9c063800901a6006c00382e70f0900260018005018e002400382f90ea500260f283e7018e06d4004805f0e95002600382f900121d342be800c8013)) (q (ReplayFast.packedGroup 1 0x14c030800100fe0094014800901720f1424f802b019e20a410b804480131a7c24f80d88003000c0028007001e011c0b581df0002028c52881e50012) (ReplayFast.packedGroup 0 0x4001803f006e02c2001c04700160124000c003000a001c00780b5009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364248 : (runProg 6 (evenMask 217) (s2364248,get4 s2364248 0) p2364248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h66 h73 h84 h94 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2364248 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4146,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1099 u150 150),(R Z2060 u120 120),(R u30 Z3178 30)⟩,⟨(R u71 Z370 71),(R Z1338 u122 122),Z2330,Z3495⟩,⟨(R Z625 u5 5),(R u30 Z1521 30),Z2464,Z3952⟩,⟨Z794,(R u66 Z1751 66),(R Z2857 u120 120),Z4050⟩⟩,⟨⟨Z141,(R u7 Z1141 7),Z2145,Z3244⟩,⟨Z478,Z1390,Z2359,Z3644⟩,⟨Z693,Z1572,(R (R Z2589 u116 116) u122 122),Z3972⟩,⟨(R u1 Z827 1),Z1848,(R u57 Z2927 57),Z4070⟩⟩,⟨⟨Z287,(R u56 Z1191 56),Z2211,(R Z3313 u124 124)⟩,⟨Z514,(R u30 Z1457 30),Z2380,Z3757⟩,⟨(R Z728 u143 143),Z1597,(R Z2722 u181 181),Z4010⟩,⟨Z917,(R u101 Z1896 101),(R u60 (R u57 Z3002 57) 60),(R Z4104 u36 36)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u57 Z1245 57),Z2267,Z3382⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1505 30),Z2415,Z3925⟩,⟨Z768,Z1651,Z2798,(R Z4029 u51 51)⟩,⟨(R (R u84 Z1020 84) u116 116),Z1957,(R u57 Z3112 57),(R Z4122 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4152,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1108,(R u57 Z2070 57),(R Z3205 u122 122)⟩,⟨(R Z410 u137 137),Z1353,Z2340,Z3506⟩,⟨(R (R Z647 u69 69) u73 73),Z1554,Z2480,Z3958⟩,⟨Z798,Z1755,(R u56 (R u52 Z2866 52) 56),Z4055⟩⟩,⟨⟨(R u66 Z180 66),(R u71 Z1158 71),(R Z2168 u122 122),Z3258⟩,⟨Z482,Z1421,Z2367,Z3663⟩,⟨(R Z702 u94 94),Z1582,(R (R Z2593 u116 116) u122 122),Z3978⟩,⟨(R (R Z885 u2 2) u20 20),(R Z1867 u116 116),(R u121 Z2936 121),(R Z4074 u51 51)⟩⟩,⟨⟨Z293,(R Z1203 u20 20),Z2220,Z3318⟩,⟨Z526,Z1488,Z2385,Z3866⟩,⟨(R u71 Z740 71),Z1602,(R u101 Z2742 101),Z4016⟩,⟨(R u84 Z950 84),(R u37 Z1907 37),(R u57 Z3015 57),(R (R Z4108 u36 36) u50 50)⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1254 57),Z2276,Z3390⟩,⟨Z588,(R u30 Z1509 30),Z2427,Z3937⟩,⟨Z773,(R Z1655 u94 94),(R Z2803 u120 120),Z4035⟩,⟨Z1030,(R u37 (R u7 Z1974 7) 37),(R u121 Z3132 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4160 u51 51),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R Z1123 u94 94),(R u121 Z2096 121),(R (R Z3210 u94 94) u122 122)⟩,⟨Z450,(R (R Z1364 u28 28) u155 155),Z2344,Z3601⟩,⟨(R u30 Z668 30),Z1560,Z2486,Z3963⟩,⟨Z803,(R Z1759 u97 97),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4059 u50 50)⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1167 71),Z2185,Z3262⟩,⟨(R u66 Z486 66),Z1426,Z2371,Z3742⟩,⟨(R u7 Z710 7),Z1586,(R Z2643 u116 116),Z4001⟩,⟨(R u84 Z903 84),(R u37 Z1873 37),(R u121 Z2940 121),Z4085⟩⟩,⟨⟨(R u7 Z315 7),(R u84 Z1219 84),Z2251,Z3323⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1495 u94 94),Z2394,Z3901⟩,⟨(R u71 Z748 71),Z1606,(R u56 Z2755 56),Z4020⟩,⟨(R u84 Z998 84),(R u101 Z1932 101),(R u121 Z3039 121),Z4114⟩⟩,⟨⟨(R u7 Z342 7),Z1288,(R u101 Z2304 101),Z3425⟩,⟨Z594,(R u30 Z1513 30),Z2439,Z3943⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u56 Z2815 56),Z4040⟩,⟨Z1064,(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121),(R Z4134 u50 50)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1128 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨Z459,Z1378,Z2348,Z3613⟩,⟨Z682,Z1566,(R u121 Z2519 121),(R Z3968 u36 36)⟩,⟨Z809,(R (R Z1813 u67 67) u97 97),(R u57 Z2922 57),Z4065⟩⟩,⟨⟨Z247,(R u71 Z1174 71),(R (R Z2195 u44 44) u171 171),Z3300⟩,⟨Z499,(R u84 Z1434 84),Z2375,Z3753⟩,⟨(R u7 Z720 7),Z1591,Z2700,Z4006⟩,⟨(R u66 Z907 66),(R u101 Z1889 101),(R u121 Z2944 121),(R Z4093 u51 51)⟩⟩,⟨⟨(R u71 Z321 71),Z1235,Z2258,Z3328⟩,⟨Z547,(R u30 Z1501 30),Z2408,Z3909⟩,⟨Z758,Z1637,Z2786,Z4025⟩,⟨(R u84 Z1004 84),(R u101 Z1937 101),Z3105,Z4118⟩⟩,⟨⟨(R u71 Z365 71),Z1317,(R u101 Z2317 101),Z3449⟩,⟨Z598,(R u30 Z1517 30),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3948 u36 36)⟩,⟨Z785,Z1712,Z2847,(R Z4044 u50 50)⟩,⟨Z1076,(R u56 Z2031 56),(R u121 Z3150 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4147 u50 50),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1103,(R Z2061 u120 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z386,(R (R Z1339 u94 94) u122 122),Z2332,Z3500⟩,⟨Z628,(R u30 Z1524 30),Z2467,Z3953⟩,⟨Z795,Z1752,(R u56 (R u52 Z2860 52) 56),Z4051⟩⟩,⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R u7 Z1146 7),(R Z2164 u122 122),Z3245⟩,⟨Z479,Z1391,Z2361,Z3645⟩,⟨Z696,Z1577,(R Z2590 u116 116),Z3973⟩,⟨(R Z833 u145 145),Z1851,(R u57 Z2928 57),Z4071⟩⟩,⟨⟨(R u66 Z290 66),Z1196,Z2217,(R (R Z3315 u120 120) u124 124)⟩,⟨Z515,(R Z1473 u157 157),Z2381,Z3769⟩,⟨(R u71 Z733 71),Z1598,(R u101 Z2729 101),(R Z4011 u50 50)⟩,⟨Z928,(R u101 Z1901 101),(R u60 (R u57 Z3003 57) 60),(R Z4105 u36 36)⟩⟩,⟨⟨Z334,(R u57 Z1248 57),(R Z2270 u124 124),Z3384⟩,⟨Z579,(R u30 Z1506 30),Z2418,(R Z3927 u50 50)⟩,⟨Z769,Z1652,Z2799,Z4032⟩,⟨(R (R u84 Z1021 84) u116 116),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),(R Z4123 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z4153 u50 50) u51 51),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1109,(R u57 Z2074 57),(R (R Z3206 u94 94) u122 122)⟩,⟨Z440,Z1358,Z2341,Z3521⟩,⟨(R (R Z651 u69 69) u73 73),Z1557,Z2483,Z3959⟩,⟨Z799,(R u66 Z1756 66),(R u56 Z2869 56),Z4056⟩⟩,⟨⟨(R u84 (R u66 Z181 66) 84),(R u71 Z1161 71),(R Z2169 u122 122),Z3259⟩,⟨(R u66 Z483 66),(R u84 Z1422 84),Z2368,Z3665⟩,⟨(R Z703 u94 94),Z1583,Z2639,Z3979⟩,⟨(R (R (R Z887 u2 2) u20 20) u50 50),(R Z1868 u116 116),(R u121 Z2937 121),Z4077⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1209 84),Z2221,Z3319⟩,⟨Z529,Z1490,Z2388,Z3868⟩,⟨(R u71 Z742 71),Z1603,(R u101 Z2745 101),Z4017⟩,⟨(R u84 Z952 84),(R u37 Z1910 37),(R u121 Z3036 121),(R (R Z4109 u36 36) u51 51)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1265 121),(R u37 Z2278 37),Z3412⟩,⟨Z591,(R u30 Z1510 30),Z2430,Z3939⟩,⟨Z774,(R Z1656 u94 94),Z2806,Z4036⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u121 Z3136 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4161 u51 51),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R Z1124 u94 94),(R u121 Z2102 121),Z3211⟩,⟨Z452,(R (R Z1365 u28 28) u155 155),Z2345,Z3602⟩,⟨(R Z674 u142 142),Z1562,Z2488,Z3964⟩,⟨Z804,Z1765,(R u57 Z2919 57),(R Z4060 u51 51)⟩⟩,⟨⟨Z185,(R u71 Z1169 71),(R (R Z2191 u44 44) u171 171),Z3263⟩,⟨(R Z489 u73 73),(R u84 Z1428 84),Z2372,Z3746⟩,⟨(R u7 Z713 7),Z1588,(R Z2644 u116 116),Z4002⟩,⟨(R u84 (R u66 Z904 66) 84),(R u37 Z1879 37),(R u121 Z2941 121),Z4087⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1220 84),Z2253,Z3324⟩,⟨(R (R Z543 u67 67) u73 73),(R Z1496 u94 94),Z2401,Z3903⟩,⟨(R u71 Z749 71),(R u30 Z1608 30),(R u56 Z2767 56),(R Z4022 u36 36)⟩,⟨(R u84 Z999 84),(R u101 Z1933 101),(R u121 Z3040 121),Z4115⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1293 30),(R u101 Z2307 101),Z3427⟩,⟨Z595,(R u30 Z1514 30),Z2444,Z3944⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2821,Z4041⟩,⟨(R (R Z1070 u69 69) u81 81),Z2011,(R u121 Z3143 121),(R Z4135 u51 51)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z461 u2 2),Z1385,Z2353,Z3632⟩,⟨Z683,Z1568,(R u121 Z2525 121),Z3969⟩,⟨(R u1 Z814 1),(R (R Z1814 u67 67) u97 97),(R u57 Z2924 57),(R Z4067 u36 36)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u71 Z1175 71),Z2197,Z3306⟩,⟨Z503,(R u84 Z1437 84),Z2376,Z3754⟩,⟨(R u7 Z722 7),Z1592,(R u37 Z2703 37),Z4007⟩,⟨Z908,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),Z4099⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),Z2260,Z3351⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1502 30),Z2409,Z3918⟩,⟨Z759,Z1639,Z2788,Z4026⟩,⟨(R u84 Z1017 84),(R u101 Z1939 101),(R u57 Z3106 57),Z4119⟩⟩,⟨⟨(R u71 Z366 71),Z1322,(R u101 Z2322 101),Z3469⟩,⟨Z599,(R u30 Z1518 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩,⟨Z787,(R (R (R Z1735 u2 2) u36 36) u50 50),Z2850,(R Z4045 u51 51)⟩,⟨(R u30 Z1081 30),Z2052,Z3158,(R Z4141 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4148 u51 51),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1105,Z2064,Z3187⟩,⟨(R u1 Z389 1),(R (R Z1340 u94 94) u122 122),Z2333,Z3501⟩,⟨Z635,(R u30 Z1525 30),Z2473,(R Z3954 u50 50)⟩,⟨Z796,(R u66 Z1753 66),(R u56 Z2862 56),(R Z4053 u36 36)⟩⟩,⟨⟨(R u66 Z178 66),(R u7 Z1148 7),(R Z2166 u122 122),Z3246⟩,⟨(R u66 Z480 66),Z1392,Z2362,Z3651⟩,⟨(R Z699 u94 94),Z1580,(R (R Z2591 u116 116) u122 122),(R Z3974 u50 50)⟩,⟨Z864,Z1853,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4072⟩⟩,⟨⟨(R u66 Z291 66),(R u56 Z1197 56),Z2218,(R (R Z3316 u120 120) u124 124)⟩,⟨Z519,Z1485,Z2382,Z3823⟩,⟨(R u71 Z736 71),Z1600,(R u101 Z2732 101),(R Z4012 u51 51)⟩,⟨(R (R Z940 u20 20) u51 51),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3011 57),(R Z4106 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1250 57),(R Z2274 u124 124),Z3385⟩,⟨Z581,(R u30 Z1507 30),Z2420,(R Z3929 u51 51)⟩,⟨Z770,(R Z1653 u94 94),(R Z2800 u120 120),Z4033⟩,⟨(R (R u84 Z1022 84) u116 116),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4156 u50 50),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1112,(R u57 Z2076 57),(R (R Z3207 u94 94) u122 122)⟩,⟨Z443,(R (R Z1362 u28 28) u155 155),Z2342,Z3545⟩,⟨Z652,Z1558,Z2484,Z3961⟩,⟨Z800,(R u66 Z1757 66),(R u56 Z2875 56),Z4057⟩⟩,⟨⟨(R u66 Z182 66),(R u71 Z1163 71),Z2170,Z3260⟩,⟨(R u66 Z484 66),Z1423,Z2369,Z3666⟩,⟨(R Z704 u94 94),Z1584,(R Z2641 u116 116),Z3999⟩,⟨(R u84 Z901 84),(R Z1869 u116 116),(R u121 Z2938 121),Z4078⟩⟩,⟨⟨(R u7 Z306 7),Z1210,Z2222,Z3321⟩,⟨Z538,Z1493,Z2389,Z3895⟩,⟨(R u71 Z745 71),Z1604,Z2748,Z4018⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 Z1911 37),(R u121 Z3037 121),(R Z4112 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1268 121),(R u37 Z2291 37),Z3413⟩,⟨Z592,(R u30 Z1511 30),Z2432,Z3941⟩,⟨Z775,Z1657,(R u56 Z2808 56),(R Z4038 u36 36)⟩,⟨Z1051,(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4167,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R Z1126 u94 94),(R (R Z2112 u73 73) u97 97),Z3226⟩,⟨Z453,(R (R Z1366 u28 28) u155 155),Z2346,Z3604⟩,⟨Z679,Z1563,(R (R Z2511 u50 50) u51 51),Z3965⟩,⟨Z806,(R (R Z1788 u36 36) u51 51),(R u57 Z2920 57),Z4063⟩⟩,⟨⟨(R u84 Z186 84),(R u71 Z1171 71),(R (R Z2193 u44 44) u171 171),Z3293⟩,⟨Z493,(R u84 Z1431 84),Z2373,Z3750⟩,⟨(R u7 Z714 7),Z1589,(R Z2645 u116 116),Z4003⟩,⟨(R u84 Z905 84),(R u37 Z1880 37),(R u121 Z2942 121),Z4089⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1222,Z2254,Z3325⟩,⟨(R (R Z545 u67 67) u73 73),(R Z1497 u94 94),Z2404,Z3905⟩,⟨(R u71 Z751 71),(R u30 Z1609 30),(R u56 Z2768 56),Z4023⟩,⟨(R u84 Z1001 84),(R u101 Z1934 101),(R u121 Z3041 121),Z4116⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1305 30),(R u101 Z2310 101),Z3430⟩,⟨Z596,(R u30 Z1515 30),Z2450,Z3945⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),Z2843,Z4042⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 Z2025 56),(R u121 Z3144 121),Z4138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1135 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z462 u2 2),Z1388,Z2356,Z3633⟩,⟨Z685,Z1569,(R (R Z2537 u81 81) u97 97),Z3970⟩,⟨(R u1 Z821 1),(R (R Z1817 u67 67) u97 97),(R u57 Z2925 57),Z4068⟩⟩,⟨⟨(R u66 Z284 66),Z1177,Z2203,(R (R Z3311 u120 120) u124 124)⟩,⟨Z509,(R Z1443 u124 124),Z2377,Z3755⟩,⟨(R u7 Z723 7),Z1594,(R u37 Z2712 37),Z4008⟩,⟨(R u66 Z909 66),(R u101 Z1892 101),Z2999,Z4101⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1242 57),Z2262,Z3353⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1503 30),Z2411,Z3921⟩,⟨Z764,Z1642,Z2796,Z4027⟩,⟨(R (R u84 Z1018 84) u116 116),(R u101 Z1940 101),(R u57 Z3110 57),(R Z4120 u50 50)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1336 u94 94) u122 122),Z2325,Z3488⟩,⟨(R Z621 u5 5),(R u30 Z1519 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3950⟩,⟨Z788,Z1749,(R Z2855 u120 120),Z4048⟩,⟨(R u30 Z1087 30),Z2055,(R u30 Z3167 30),(R Z4142 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4151,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1106,(R u57 Z2067 57),Z3198⟩,⟨(R u1 Z398 1),Z1341,Z2335,Z3505⟩,⟨Z641,Z1553,Z2477,(R Z3955 u51 51)⟩,⟨Z797,(R u66 Z1754 66),(R u56 (R u52 Z2865 52) 56),Z4054⟩⟩,⟨⟨(R u84 (R u66 Z179 66) 84),(R u7 Z1149 7),(R Z2167 u122 122),Z3257⟩,⟨(R u66 Z481 66),Z1393,Z2365,Z3661⟩,⟨(R Z701 u94 94),Z1581,(R Z2592 u122 122),(R Z3975 u51 51)⟩,⟨Z869,(R Z1865 u116 116),(R u121 Z2935 121),(R Z4073 u50 50)⟩⟩,⟨⟨(R u66 Z292 66),(R u56 Z1202 56),Z2219,Z3317⟩,⟨Z525,Z1487,Z2383,Z3854⟩,⟨(R u71 Z739 71),Z1601,(R u101 Z2736 101),Z4015⟩,⟨(R u84 Z948 84),(R u37 Z1906 37),(R u57 Z3012 57),(R Z4107 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1251 57),(R Z2275 u124 124),Z3386⟩,⟨Z587,(R u30 Z1508 30),Z2421,Z3935⟩,⟨Z771,(R Z1654 u94 94),(R Z2802 u120 120),Z4034⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4157 u50 50),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1121,(R u121 Z2093 121),(R (R Z3209 u94 94) u122 122)⟩,⟨Z444,(R (R Z1363 u28 28) u155 155),Z2343,Z3599⟩,⟨(R u30 Z664 30),Z1559,Z2485,Z3962⟩,⟨Z801,(R u66 Z1758 66),(R u56 (R u52 Z2878 52) 56),Z4058⟩⟩,⟨⟨(R u84 (R u66 Z183 66) 84),(R u71 Z1165 71),Z2183,Z3261⟩,⟨Z485,(R u84 Z1425 84),Z2370,Z3670⟩,⟨(R u7 Z707 7),Z1585,(R Z2642 u116 116),Z4000⟩,⟨(R u84 (R u66 Z902 66) 84),(R Z1870 u116 116),(R u121 Z2939 121),Z4082⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1213 84),Z2250,Z3322⟩,⟨(R (R Z540 u67 67) u73 73),(R Z1494 u94 94),Z2392,Z3897⟩,⟨(R u71 Z746 71),Z1605,Z2753,Z4019⟩,⟨(R u84 Z997 84),(R u37 Z1913 37),(R u121 Z3038 121),(R Z4113 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),(R u37 Z2294 37),Z3424⟩,⟨Z593,(R u30 Z1512 30),Z2435,Z3942⟩,⟨Z776,(R Z1658 u94 94),(R u56 Z2810 56),Z4039⟩,⟨Z1058,(R u101 (R u71 Z1999 71) 101),(R u121 Z3138 121),Z4133⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1127 u94 94),Z2117,(R (R Z3232 u64 64) u191 191)⟩,⟨Z456,Z1373,Z2347,Z3610⟩,⟨Z680,Z1565,(R u121 Z2516 121),Z3966⟩,⟨Z808,Z1799,(R u57 Z2921 57),Z4064⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1172 71),(R (R Z2194 u44 44) u171 171),Z3294⟩,⟨Z496,Z1432,Z2374,Z3752⟩,⟨(R u7 Z716 7),Z1590,Z2646,(R Z4005 u36 36)⟩,⟨(R u84 (R u66 Z906 66) 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),(R Z4091 u50 50)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1225 84),Z2256,Z3327⟩,⟨Z546,(R Z1498 u94 94),Z2406,Z3907⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2784,Z4024⟩,⟨(R u84 Z1002 84),(R u101 Z1936 101),(R Z3050 u124 124),Z4117⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3443⟩,⟨Z597,(R u30 Z1516 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3946⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),Z2845,Z4043⟩,⟨(R (R Z1075 u69 69) u81 81),Z2026,(R u121 Z3149 121),Z4139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1139 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u66 Z477 66),Z1389,Z2358,Z3641⟩,⟨Z687,Z1571,(R (R Z2588 u116 116) u122 122),Z3971⟩,⟨(R u1 Z823 1),Z1846,(R u57 Z2926 57),Z4069⟩⟩,⟨⟨(R u66 Z285 66),Z1182,Z2209,(R (R Z3312 u120 120) u124 124)⟩,⟨Z512,Z1447,Z2378,Z3756⟩,⟨(R u7 Z725 7),Z1595,(R u37 Z2716 37),Z4009⟩,⟨(R u66 Z910 66),(R u101 Z1895 101),(R u60 (R u57 Z3000 57) 60),(R Z4103 u36 36)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1244 57),Z2264,Z3372⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1504 30),Z2414,Z3923⟩,⟨Z765,Z1650,Z2797,(R Z4028 u50 50)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u101 Z1941 101),(R u57 Z3111 57),(R Z4121 u50 50)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1337 u94 94) u122 122),Z2329,Z3491⟩,⟨(R Z623 u5 5),(R u30 Z1520 30),Z2463,Z3951⟩,⟨Z790,Z1750,(R Z2856 u120 120),Z4049⟩,⟨(R u30 Z1094 30),(R Z2058 u120 120),(R u30 Z3168 30),Z4145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2364248 ok2364248)
