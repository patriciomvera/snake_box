import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2470868 : Store4 := (node (node (node (node (node (lf 155653) (lf 129754184630412) (lf 15101272217) (lf 8523833435)) (node (lf 14027202705) (lf 105015642742935) (lf 6913040483) (lf 3211535)) (node (lf 87971467575436) (lf 1153027620231119008) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 15235113123) (lf 53331750395977) (lf 132507192058031) (lf 15235113123))) (node (node (lf 1351813) (lf 12819226791) (lf 53332555816989) (lf 140754468946156)) (node (lf 1237015) (lf 104465551409306) (lf 468429893160960036) (lf 3326247)) (node (lf 12819095707) (lf 1026932878649892996) (lf 7449960547) (lf 125355600674856)) (node (lf 56627600613411) (lf 132505178546321) (lf 9445818464107210014928) (lf 56627600613411))) (node (node (lf 110511187370117) (lf 12953460911) (lf 12913153249393756520478) (lf 9445881521099197104318)) (node (lf 118209782210711) (lf 11732417495893667069982) (lf 4353927054535982366758) (lf 3162439)) (node (lf 53330676293661) (lf 3246987285079943315464) (lf 132507057873125) (lf 117659958689846)) (node (lf 819750800968704162) (lf 14497235140) (lf 2056439) (lf 819750800968704162))) (node (node (lf 1302673) (lf 3691405347) (lf 436900847076180048) (lf 1157564758318907584)) (node (lf 10671595675) (lf 9371810785588483047582) (lf 7584161895) (lf 3342675)) (node (lf 123705863938193) (lf 1925325) (lf 9298240007368016167116) (lf 131955757547606)) (node (lf 8560081976655523119240) (lf 6510288983) (lf 8523800663) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 4228259887) (lf 1794139) (lf 2072827)) (node (lf 3422740499) (lf 9076626847213796245654) (lf 6913024035) (lf 3326223)) (node (lf 2080595991) (lf 1613893) (lf 132506789404873) (lf 1245208)) (node (lf 55528088969221) (lf 62128917192777) (lf 1080995317913796782) (lf 55528088969221))) (node (node (lf 22541129293829) (lf 1450033) (lf 68725987057693) (lf 2089087)) (node (lf 30238650343447) (lf 137450900242586) (lf 130307766132933) (lf 3326257)) (node (lf 1318945) (lf 179227241021511) (lf 16040943787) (lf 1490998)) (node (lf 56628540137507) (lf 1728595) (lf 9445818464106941382832) (lf 56628540137507))) (node (node (lf 110512261177481) (lf 132504104607919) (lf 123710025195679) (lf 141304359002337)) (node (lf 18143619768329) (lf 12953575583) (lf 131407143526567) (lf 3342663)) (node (lf 53330676293649) (lf 114912455614661) (lf 15906726117) (lf 109964048269376)) (node (lf 1384489) (lf 4353854988144777773126) (lf 2056419) (lf 1384489))) (node (node (lf 3288473613) (lf 12282388627) (lf 436899747296051232) (lf 3227907)) (node (lf 14698111123) (lf 35738221944865) (lf 7047274537) (lf 3211615)) (node (lf 123708011454617) (lf 5436448837) (lf 69826572574823) (lf 126459138850916)) (node (lf 1433771) (lf 5973401625) (lf 7986667575) (lf 1433771)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 4501428942933745877018) (lf 2056427)) (node (lf 1466515) (lf 106115288719513) (lf 15772475619) (lf 3178785)) (node (lf 6375596055) (lf 1459221259950268420) (lf 132506789388457) (lf 125354526933016)) (node (lf 125905424130211) (lf 12396644407632368042000) (lf 62129856946257) (lf 125905424130211))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 1826911) (lf 572024230805094494)) (node (lf 47832447049751) (lf 1564735) (lf 1062975421309026468) (lf 3277117)) (node (lf 35736342749209) (lf 15436677319) (lf 62129722712165) (lf 1835104)) (node (lf 100616656707747) (lf 1761491) (lf 974899) (lf 100616656707747))) (node (node (lf 1207006483456303108) (lf 12953460881) (lf 140202699612375) (lf 141304358772929)) (node (lf 48380659310600) (lf 140200686117047) (lf 9076843046387410583718) (lf 3260747)) (node (lf 106113677910173) (lf 8560226109437932765320) (lf 16175177957) (lf 138551351017536)) (node (lf 26940786647049) (lf 9076798002144061571270) (lf 1859763) (lf 26940786647049))) (node (node (lf 3288604689) (lf 34638307680279) (lf 123710025113761) (lf 3326211)) (node (lf 51131384602653) (lf 35738154827808) (lf 62129454227497) (lf 3342687)) (node (lf 2617548835) (lf 7315497029) (lf 69826438324271) (lf 139653412798566)) (node (lf 15771984035) (lf 5973286937) (lf 16577781975) (lf 15771984035)))) (node (node (node (lf 1122437) (lf 16040468655) (lf 14698569883) (lf 68727664902236)) (node (lf 1286297) (lf 101717040758936) (lf 1876069) (lf 3260709)) (node (lf 10805829783) (lf 125907571875973) (lf 1049465172316979368) (lf 109961632350236)) (node (lf 125905424130181) (lf 132506252353741) (lf 508967238281003056) (lf 125905424130181))) (node (node (lf 9740061028098951421956) (lf 11215908654132681310224) (lf 53332690001951) (lf 572022031244836926)) (node (lf 100615985504407) (lf 69823350956079) (lf 61029808136231) (lf 3350935)) (node (lf 35736342732825) (lf 57729796874311) (lf 62129722662989) (lf 2064508)) (node (lf 127005875314855) (lf 14430134419) (lf 811091) (lf 127005875314855))) (node (node (lf 13758603405) (lf 132504104607913) (lf 53332690051153) (lf 141303419248833)) (node (lf 10805780617) (lf 12819292319) (lf 62129454243941) (lf 3211601)) (node (lf 123708011454623) (lf 876621) (lf 139104127590605) (lf 131954818023496)) (node (lf 468400752277356552) (lf 9076798002144061472918) (lf 974951) (lf 468400752277356552))) (node (node (lf 10805715085) (lf 531458844581576742) (lf 1153045214564843680) (lf 3326217)) (node (lf 414364153013288972) (lf 106115288670369) (lf 7584161865) (lf 3244399)) (node (lf 2886000675) (lf 15906480325) (lf 13503584176538450182190) (lf 2886000675)) (node (lf 15906152589) (lf 123709622509769) (lf 8523849851) (lf 15906152589))))) (node (node (node (node (lf 286725) (lf 129753781928076) (lf 14564270233) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 7181475939) (lf 3244303)) (node (lf 2214846487) (lf 1153027620231053472) (lf 132506789404901) (lf 3187075)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 140203907735727) (lf 8338730055520019054755))) (node (node (lf 1613957) (lf 16040452263) (lf 68725718605853) (lf 17181942010)) (node (lf 17044108140563) (lf 137451705614506) (lf 486444291670442020) (lf 3260715)) (node (lf 14966579355) (lf 1630279) (lf 7449960491) (lf 126455112319016)) (node (lf 30239724216359) (lf 132506252353681) (lf 9445818464107210014896) (lf 30239724216359))) (node (node (lf 110512261111941) (lf 16174686383) (lf 12913288357382577635358) (lf 9445881518900173848766)) (node (lf 819742003801809042) (lf 11732696719620923834398) (lf 131407277777123) (lf 3211591)) (node (lf 35736342700049) (lf 3837319124235667931144) (lf 139104396091627) (lf 131953610063926)) (node (lf 1035923583082487970) (lf 1761367) (lf 2023651) (lf 1035923583082487970))) (node (node (lf 1433745) (lf 3691405331) (lf 436900847076180000) (lf 3162371)) (node (lf 10537361555) (lf 1581121) (lf 62129454243913) (lf 3195229)) (node (lf 123708011454621) (lf 1925339) (lf 1957999) (lf 138552827412566)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 8523800631) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 6376104027) (lf 17114816747)) (node (lf 5570224147) (lf 9076653869361651826838) (lf 15504023779) (lf 3211543)) (node (lf 4228112411) (lf 55530505183301) (lf 132506789404841) (lf 105563317338136)) (node (lf 1315073083908046852) (lf 53331750363153) (lf 1144046262788374702) (lf 1315073083908046852))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 68725718491165) (lf 69827243663455)) (node (lf 47830836387863) (lf 68723839311901) (lf 1062977070778040516) (lf 3178813)) (node (lf 18144022470681) (lf 179227241136199) (lf 15772442795) (lf 1572928)) (node (lf 56628540203047) (lf 6107619411) (lf 9445818463007429755056) (lf 56628540203047))) (node (node (lf 110512261243017) (lf 12953460905) (lf 140202833862871) (lf 141304359002305)) (node (lf 48380659310614) (lf 17114341567) (lf 9076870068535266394310) (lf 3162443)) (node (lf 87045020344130017658339344) (lf 128107668906183) (lf 16980484331) (lf 117660629778496)) (node (lf 26940786663461) (lf 4353854988144777773078) (lf 2056403) (lf 26940786663461))) (node (node (lf 2214731785) (lf 1466531) (lf 123710025179345) (lf 3252619)) (node (lf 981871590655615122) (lf 35738289143856) (lf 57731273269289) (lf 3244383)) (node (lf 123708011454609) (lf 6241787981) (lf 62129856897071) (lf 131956697071716)) (node (lf 15772016811) (lf 6510288969) (lf 17114783975) (lf 15772016811)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 14967070931) (lf 2056411)) (node (lf 10403111059) (lf 101717107875993) (lf 15504007331) (lf 3178789)) (node (lf 6375858207) (lf 13758963909) (lf 128108474212521) (lf 131951596797976)) (node (lf 15369281699) (lf 12396716465226405969936) (lf 62129856946225) (lf 15369281699))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 53332690034775) (lf 572024230805094462)) (node (lf 10256777031044749778962) (lf 35738356211759) (lf 1062977070777794724) (lf 3326269)) (node (lf 53328528793625) (lf 15436792007) (lf 68727060930667) (lf 1867876)) (node (lf 127004935774371) (lf 1794259) (lf 1007715) (lf 127004935774371))) (node (node (lf 9731940485) (lf 16174817457) (lf 140202699579551) (lf 141304224686305)) (node (lf 10805780631) (lf 140200686117039) (lf 9076870068535266164902) (lf 3293515)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 139104396091597) (lf 117661166649416)) (node (lf 468400752277372964) (lf 8191327264458147414166) (lf 1728691) (lf 468400752277372964))) (node (node (lf 5436088337) (lf 30239992635415) (lf 1153045214564909264) (lf 3350935)) (node (lf 270233571774644236) (lf 141300197744825) (lf 7047258185) (lf 3228009)) (node (lf 2885984291) (lf 7315628109) (lf 69826438291503) (lf 138554572243056)) (node (lf 11879669901) (lf 15101272279) (lf 16577781943) (lf 11879669901)))) (node (node (node (lf 11074084997) (lf 11745452199) (lf 16846119067) (lf 68727664902204)) (node (lf 1253509) (lf 105565532782744) (lf 59930162274341) (lf 3309861)) (node (lf 12819112095) (lf 15369609413) (lf 1080992019110232232) (lf 1376296)) (node (lf 15369281669) (lf 132505178579089) (lf 508967238280806448) (lf 15369281669))) (node (node (lf 9740205143287027277828) (lf 11216124826914795094032) (lf 69825498701855) (lf 9445881521099734106334)) (node (lf 118209782161559) (lf 69823350956063) (lf 4353927054535982596166) (lf 3178821)) (node (lf 53328528777241) (lf 44535120453641) (lf 68727060930637) (lf 2080894)) (node (lf 127005338427555) (lf 14698569875) (lf 811059) (lf 127005338427555))) (node (node (lf 918820095555379332) (lf 132503030800529) (lf 53332690051105) (lf 1157564759124345056)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 7047274597) (lf 3342673)) (node (lf 106113677893785) (lf 876635) (lf 16980484325) (lf 138551887888456)) (node (lf 97318121824393) (lf 9076798001593970114710) (lf 974935) (lf 97318121824393))) (node (node (lf 14026940553) (lf 531458844581576726) (lf 9445746397715736690848) (lf 3178765)) (node (lf 414364153214640140) (lf 141300197630113) (lf 7584161833) (lf 3285391)) (node (lf 3615787041520735256611) (lf 13758931085) (lf 132507192090855) (lf 3615787041520735256611)) (node (lf 96768433094796) (lf 123709622509721) (lf 8389615723) (lf 96768433094796))))) (node (node (node (node (lf 286739) (lf 129754184581260) (lf 123709622395033) (lf 16980599019)) (node (lf 1204243) (lf 9076653869361651925158) (lf 6778806307) (lf 3260687)) (node (lf 4228128799) (lf 9445602264933327044768) (lf 128108608659657) (lf 3219847)) (node (lf 1351717) (lf 62128917192781) (lf 140203773485287) (lf 1351717))) (node (node (lf 1122313) (lf 16040583343) (lf 68725987057741) (lf 16980590828)) (node (lf 30238247673875) (lf 137451705614490) (lf 486445941139210276) (lf 3178801)) (node (lf 12819095703) (lf 56630687899719) (lf 4501501009324950700074) (lf 131952670539816)) (node (lf 56628003282983) (lf 1080987069898653896) (lf 8892402629997261095088) (lf 56628003282983))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 963857191877664914) (lf 12953575607) (lf 135805726957799) (lf 3227975)) (node (lf 53328528744465) (lf 3837319128084159971336) (lf 16175177963) (lf 138550679928886)) (node (lf 1035927981531660455) (lf 47834326425623) (lf 2023635) (lf 1035927981531660455))) (node (node (lf 11678236816) (lf 1499315) (lf 436900847076114464) (lf 3187075)) (node (lf 14698127515) (lf 35738356260897) (lf 62129454243881) (lf 3277149)) (node (lf 106113677861009) (lf 15705260236) (lf 62129856929895) (lf 139652339056726)) (node (lf 8560118009301034107016) (lf 5973401673) (lf 7986798679) (lf 8560118009301034107016)))) (node (node (node (lf 10872832132) (lf 4228243499) (lf 6241869851) (lf 17114816731)) (node (lf 1237139) (lf 9076653868811560468630) (lf 15772459235) (lf 3277079)) (node (lf 6375596059) (lf 55530236715013) (lf 128108608430249) (lf 109961363914776)) (node (lf 1315106069256880132) (lf 62127843385361) (lf 1144045712696983726) (lf 1315106069256880132))) (node (node (lf 40133852209157) (lf 62125695688745) (lf 12839366271999406604316) (lf 69827243663423)) (node (lf 47832447000599) (lf 173727132655644) (lf 1062977070778040484) (lf 3195197)) (node (lf 35736342749213) (lf 127008023060679) (lf 9224444023324234498218) (lf 1638472)) (node (lf 10846928735012546469922) (lf 5839151123) (lf 1007735) (lf 10846928735012546469922))) (node (node (lf 900803498022609028) (lf 11879653521) (lf 123710025162911) (lf 141304358904033)) (node (lf 48380189523976) (lf 106115691372719) (lf 9076870068535266394278) (lf 3195211)) (node (lf 87046200935750735069642768) (lf 8560262142083443769540) (lf 139104396091621) (lf 125357211287616)) (node (lf 22542605918217) (lf 4353827965996922093590) (lf 2056371) (lf 22542605918217))) (node (node (lf 3288473609) (lf 1466515) (lf 141302345490649) (lf 3285391)) (node (lf 1286173) (lf 35738289143840) (lf 7584161893) (lf 3277151)) (node (lf 7084274890716363292816) (lf 7315529805) (lf 69826572574767) (lf 139653278580836)) (node (lf 1400995) (lf 53332287234073) (lf 17114783959) (lf 1400995)))) (node (node (node (lf 2483134469) (lf 11879702695) (lf 16846151899) (lf 2072701)) (node (lf 1253523) (lf 106115288604825) (lf 15772442787) (lf 3195173)) (node (lf 3468267126628559306774) (lf 15369576645) (lf 132506789159081) (lf 1277980)) (node (lf 11342749829) (lf 12396716473473078755344) (lf 62129722499121) (lf 11342749829))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 69825498701915) (lf 572024230804963390)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 1892455) (lf 3162431)) (node (lf 53330676293663) (lf 1646665) (lf 68726792478821) (lf 1884262)) (node (lf 100617059377319) (lf 1728659) (lf 1007699) (lf 100617059377319))) (node (node (lf 10537279629) (lf 16174686353) (lf 1144037465621479582) (lf 141304224686273)) (node (lf 88520954929289) (lf 140200686117023) (lf 9076870067985174806694) (lf 3342667)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 16980517101) (lf 125357748158536)) (node (lf 468396903785332744) (lf 9076798002144061571222) (lf 1126035161941164210) (lf 468396903785332744))) (node (node (lf 5436219409) (lf 34638307581975) (lf 1013431976446263456) (lf 3178761)) (node (lf 414348759850500108) (lf 141300197744817) (lf 7047258153) (lf 3309933)) (node (lf 3422855203) (lf 14027432133) (lf 13503521126143666995246) (lf 139654889193596)) (node (lf 15906201741) (lf 14564384969) (lf 16577650871) (lf 15906201741)))) (node (node (node (lf 1155205) (lf 12819226795) (lf 1126021967331868826) (lf 68727664771132)) (node (lf 1286277) (lf 12819194011) (lf 486445941139456068) (lf 3326245)) (node (lf 14966595743) (lf 125907840311429) (lf 1080992018976014504) (lf 105564391079976)) (node (lf 1368103) (lf 132506252353737) (lf 508967238012370992) (lf 1368103))) (node (node (lf 92918464454789) (lf 11216124835161333678096) (lf 69825364451415) (lf 9445881521099734106302)) (node (lf 100615985488019) (lf 69823216672815) (lf 4353927054535982596134) (lf 3195205)) (node (lf 35736342732817) (lf 44535120437257) (lf 68726792429645) (lf 105565330604086)) (node (lf 127005875298467) (lf 1728709) (lf 679987) (lf 127005875298467))) (node (node (lf 253969) (lf 132504104607889) (lf 53332689952801) (lf 1157564759124345024)) (node (lf 1269787) (lf 17114325167) (lf 57731273498697) (lf 3227987)) (node (lf 123705863938201) (lf 181426532859980) (lf 15906676941) (lf 139651399532616)) (node (lf 6789194545579406164104) (lf 1777753) (lf 974903) (lf 6789194545579406164104))) (node (node (lf 11879587985) (lf 531454995955236886) (lf 1153045214162190496) (lf 3195149)) (node (lf 10805813403) (lf 869299194036617376) (lf 62129453998121) (lf 3309935)) (node (lf 11208532131) (lf 1062963875027648652) (lf 140203907735787) (lf 11208532131)) (node (lf 129754184630436) (lf 119311441666201) (lf 8389615707) (lf 129754184630436))))) (node (node (node (node (lf 141839281831940) (lf 3288719399) (lf 1008925627905540248) (lf 16980599003)) (node (lf 1812127763) (lf 9076653869361651925142) (lf 7181492323) (lf 3293455)) (node (lf 6375612447) (lf 1153027619828400288) (lf 128108608659625) (lf 92369177608216)) (node (lf 55528088969251) (lf 53331750395921) (lf 140203773452463) (lf 55528088969251))) (node (node (lf 13745036271621) (lf 8781505959783715651750) (lf 53332555702301) (lf 17181941996)) (node (lf 47830433718291) (lf 137451705548954) (lf 130307497681093) (lf 3211569)) (node (lf 14966579351) (lf 179226167279687) (lf 16040960235) (lf 138549740404776)) (node (lf 56628540153895) (lf 1008921229187940496) (lf 9445818464107209818288) (lf 56628540153895))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 140202833862875) (lf 141304359002353)) (node (lf 1253401) (lf 12953575599) (lf 128108608413863) (lf 3260743)) (node (lf 53330676293657) (lf 3837319128084159954952) (lf 139104127639781) (lf 139650191573046)) (node (lf 1035927981531652258) (lf 52232641372183) (lf 2023603) (lf 1035927981531652258))) (node (node (lf 1187857) (lf 12282388643) (lf 436900846807679008) (lf 3195139)) (node (lf 14698143899) (lf 35738356162593) (lf 7047274569) (lf 3342685)) (node (lf 123705863905425) (lf 1679437) (lf 69826572574827) (lf 131956428636256)) (node (lf 163830319898658) (lf 48934106505241) (lf 7986798647) (lf 163830319898658)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 6376087579) (lf 2089211)) (node (lf 1269907) (lf 106115288719529) (lf 15369789603) (lf 3195163)) (node (lf 4228112407) (lf 1459208065542299652) (lf 132506789388489) (lf 117657945423896)) (node (lf 11342749859) (lf 62128917192721) (lf 1974385) (lf 11342749859))) (node (node (lf 40134925950981) (lf 62126769446959) (lf 12839492372788972978204) (lf 69826438225983)) (node (lf 47832446984211) (lf 173731159212093) (lf 1044961022799544484) (lf 3244349)) (node (lf 53328528793629) (lf 14362935495) (lf 1941613) (lf 1753174)) (node (lf 10847144907794660253730) (lf 1522266157846519826) (lf 974947) (lf 10847144907794660253730))) (node (node (lf 1207006482650996740) (lf 16174686377) (lf 140202833862815) (lf 141304358904001)) (node (lf 396334361072549896) (lf 106115691372703) (lf 8781695141208057757862) (lf 3244363)) (node (lf 87046201075363972919820304) (lf 7969930299079227113608) (lf 132507057823949) (lf 131954281152576)) (node (lf 26940786663433) (lf 4353854988144777674774) (lf 1859795) (lf 26940786663433))) (node (node (lf 5435957257) (lf 1499191) (lf 141302345490641) (lf 3293443)) (node (lf 33537319477275) (lf 35738289045536) (lf 62129454227529) (lf 3318163)) (node (lf 1335331) (lf 6241755205) (lf 69826438324327) (lf 131956831289446)) (node (lf 1925291) (lf 6510288921) (lf 17114783927) (lf 1925291)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 14967070875) (lf 68726792364093)) (node (lf 1286291) (lf 105565532897432) (lf 1053968771944571042) (lf 3227941)) (node (lf 10805829787) (lf 13490495621) (lf 1080992019110461640) (lf 105563585773596)) (node (lf 15369314469) (lf 123709085556937) (lf 508967238281003088) (lf 15369314469))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 69825498701911) (lf 572024230268092478)) (node (lf 118207768879251) (lf 69823350956087) (lf 61029808365639) (lf 3277119)) (node (lf 18143888220177) (lf 40136939708425) (lf 68727060930661) (lf 1966192)) (node (lf 127005338443943) (lf 14698602707) (lf 1007667) (lf 127005338443943))) (node (node (lf 10537246853) (lf 106114751733905) (lf 1843297) (lf 141304224555201)) (node (lf 119307817394327) (lf 12819292335) (lf 1908841) (lf 3178833)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 16175177933) (lf 126457259802696)) (node (lf 468400752277372936) (lf 9076770979996205891734) (lf 1040503) (lf 468400752277372936))) (node (node (lf 2951695242168969035784) (lf 279253416822489110) (lf 1153045214564909216) (lf 3227913)) (node (lf 414364153214640154) (lf 141300197744801) (lf 57731139051561) (lf 3211631)) (node (lf 6644080675) (lf 15906513101) (lf 13503584177088541573166) (lf 6644080675)) (node (lf 15906250917) (lf 14564384921) (lf 2056315) (lf 15906250917)))) (node (node (node (lf 13221601413) (lf 16040452267) (lf 68725987057755) (lf 68726725247036)) (node (lf 85772108710020) (lf 16845889691) (lf 486445941139456036) (lf 3309863)) (node (lf 10671579287) (lf 15369543813) (lf 7449976939) (lf 109962437656616)) (node (lf 30239321546787) (lf 123709085524113) (lf 508966138500743216) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 11879702697) (lf 69825364418591) (lf 9445881521099733975230)) (node (lf 118209782145171) (lf 69823216672799) (lf 4353900032388126785574) (lf 3227973)) (node (lf 53328528777233) (lf 3837319128084159971396) (lf 13429734148749317144652) (lf 109963377180726)) (node (lf 127005875364007) (lf 1777861) (lf 549504032302579762) (lf 127005875364007))) (node (node (lf 148437157003280) (lf 1466419) (lf 53332555735073) (lf 1157564759124213952)) (node (lf 1270064574955216914) (lf 17114325151) (lf 57731273498665) (lf 3277139)) (node (lf 106113677893777) (lf 1794253) (lf 16980484301) (lf 125358687682646)) (node (lf 8560118009301034123428) (lf 53332287348809) (lf 8523800679) (lf 8560118009301034123428))) (node (node (lf 14027071633) (lf 531458844581478422) (lf 1859683) (lf 3162383)) (node (lf 88521223397517) (lf 1153027620231119024) (lf 7047028777) (lf 3342703)) (node (lf 11476983971) (lf 1712209) (lf 140203907735783) (lf 11476983971)) (node (lf 1062946280492531852) (lf 15101272265) (lf 8523833451) (lf 1062946280492531852))))))
set_option maxRecDepth 524288 in
private def p2470868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22260f6889506c91d4e136888906c91c3e309841c853b0a7417a82008e1b1c3c3a9870c8e1f0f941f8870e91670fbc1f5870c91630f4c1ea85f1066122be24685d48fdf09b4135800c8f9f039430988128ee31dc40de800c8e0b183c1514703807a020a37dc24104a21bea380c5c70f9d1a0e21a84370daa19b43418671090a16fa37dc7c700ca038415046f38c3e186c211842b0bf61b3a269c26b0551133e26785c309a51bbe074800c8dc708042a283648dc30fac41746b98c0e22ba338c6b90ce11ace35c86b28d531ae435446a18d721a8234ec6b90d3919e635c867886bb1bbc1ae405f8dde017a003c6ef000d1a6637d8698875f1c041d746df8e021bca34bc7010d2d1b1638086c48dbb1c143f746678e0a199a369c7050dc51af638286bc8d5b1c14356467d8e0a19f233fc7030cfd1ad638186b48d831c0c36043af8dba0eba343c6e1075d1a0e36f83ae86bb1b4c1ae405f8d0e017a33fc67f00bd19be341805e800f19bc00346718ce2001a438c23310e10b6613282d88f07179c3c148af87661072020c40300811ffe26d87fe8fdb09943f647d98a221f623e1c28f0f851e4e10d8792915b15a4455c481097922a62f8832d0995229e05683ca8d0b1a1402f46b78c66166411686310b32044c11a86b705812296056827c9147170c25841b7836e089a333c667000d22862b48632913f069c0ea411b89ea13ec3b5407d80fa046a44ec48f0305226e05f82869133012c3a4424384aa090c032489783da0a8a44ac6110545224e21886348d9b0d742ba86cd0e0a1bda448c43107a1223e2fa80c1050d22362e6863e91170994444c61103de0a8a443c5f90c31221629b86189107154425948818b8e0a8a43fc0eb054921f614c830690f710fc21e87ac90f3193c2bf85a290ef158c2cb46918d22017a43ac0a1103921ce0cf817a8297017c0a586918cfe1c0c34843d98aa2065c25943d387a617141ec46958e0a1a52438c22d046a0b0e16186b78d6e017a342c6fb0d0921be1e384be854f0a6417e42a1854e173415047478bae1d1a436c5570b4d21ae158830290d300941aa4867891612b2432c197091612ba431c0bb07a921860da82848ee3175c3b8485f8ac61e823e0c2cf059a01923abc75709fe139c39147578eae1c7a321c2570f81190632185c10c8121761c4859e90b717e430e4859814210c41ea4857831e07b40fd485583da060a429c3ab08660f22428c5f90c69198e3818663000d1afe38086be909f02b4066484d8096078a33bc7010ced1f1614787c4909710a430e46d58daa0d72293c5270b5121262e283c0908f02b4067484587160d12421c5c10509210605480a50cd520fe1c48346907b02b42f4827a90770c9425f483984a20904032478784721e1c02f482987da20a2340c68100bd20de1928835890212ea419c14105e120c628184ac905f0e2423447478bba1d1a367c6cf06b920b6240849c905700940ec48298276209e01b80d08ee317643b840d581aa0772412c5150b55208e18d84b08da31b94336c35d0cda1b42410c19d097d207e2e5831307ea0f0240ec03707e2033240dc4fd07120d123c7c5e70f1d206628381de902f17842fc87e2902b127c2d9861a9027099416282a48d6f1a1437d86b6902314dc30d480f80fa0192406c31b0781202e24583150a0a12ba404c199063e12ba403c2cb0c79201605c806490070ecc1e04247848e0192400c541091a12aa020c041062e0d4a365c3130781092612e824900c9086603e821900c9199633286cb06b91ffe240849e8ffb08dc1c7859e8ff717e430d47e18c4e188c2a185530fc11fe6036806b05dd07360e68171035918e61a1806f067d18de31c85ad0c6d1fde2d885b70c691f9e12587e685b31fb403280e105b20a923f6c1e90fd91fd618a84aa8fe715a42cb47f18b9218923f7c6cd06b91fb616b82a28f130b743c447eb8c12183c32d47e98e9a15343a747e7831e07723f2c1ed05511f1e16387c68fc710dc31a423f847e01923f0c60706c91036207840d08c91f7e16982d500c91f760f1817d03c91f6e16282868fb3093c0cb81e48faf0ec42f683d68fab122c25547d38ab612b2363c6fb0d8d1f4619685f107ad1f3e2e082a48f9b0c5425747cb85a217bc31e47c98902136c25047c7859201923e2c1b50f8a0b34145c5c70515046e10b811b00c91f1616682828f8709140da81e28f83091403247bf891e1eda3dec5ed07a91a3e382868e8f77092c127874e8f730a5439547b7812a0032351c6fb0d451ed612c85a28f671ccc28787368f6309642d447af892a17523d6c05f06ba1a0438286cc824b0a14144812501891eae1d883d68f5318242ea47a7823e024c06147a5886e118a3d1c13905e11e8621886308f3f0ec41ea479d834e12f23a9c3e90ea51e6e1d883d08eaf13a43ab4799804a033a3cbc5e7097a16ec13e46898d9219ce02f86730d111e5621484628f2705fc0e3479184a60c0a3c7c1a704f11e162f3878487770eec2ea466b800e017c33387050d0119a6003866b0cd11e36003835d0cd21c04367478b852a0c1a3c4c2df00c908ee02f823b0f0f19fc38186a48f0b069c25e85bb04f11e0e0d5856b09791e061e585bd04f51dfe1c2842708d11df6210843308c51dee1f083ef0e1d1de618a83c08eef1ddc3b484e10ed51dde27684db0edd) (ReplayFast.packedGroup 6 0x287e32a87e0937f00c401589be91031704440491b815a0f8c48d4a1d834e270250dc4e3064a26122cdc07300e2166a4c2c98507991f0e2e184ac84af06e42f987c28093095c0244a19858a09941424a178bea27b24b2c437086a259250ac09d12df025c00647c38a0e25ba00dc7c3036a091450a801b03bd2856031804d0f85284e3e0888f00c9284613281b505ae0a12507c3c1004602340064a0d8ba60f42407c4e30ad2203a505c3b9017e0f6a41dc38b08cd137626e8481107528261c58346940f0c2c186878c940b17e43184a03827610a42344a01832a079249bc937079927b604989ec91530cb4454885f07a127fe2b4894a8333177c15c85730c65010e021819903c927f62fc88a093f71b5c1c9440f881e037a4fcc2c505fd27de29b89f58902136424f49f38bbe22b205ec2690f82019405e828693e3012c0f24049809207924f7c147044127b608f80c4869713341a584d493d700b406844c7898e0cc2425c5f9109527a60cc819100190a2e11982ea85070a2c141480f864a178421b84bb0b6618c208bc117101d088601b83ed01a1087610e82210305279e276891d0a6e23b424f84a503b2265c1b7830f00621aec35e86650db2107c1c849e58bf614d430d4421884210d423149e38712118249ac4831269278605d85f507ee1eaa4efc5370c3d26d621189b493bb108421a8460900b17cc40246638cc61aec18749d982be27624edc57b092222a24ecc15100c9275e1fa879a93ab122c2a889d3832e12b2446c06d00de167a10cc2d10bde0c0417f888d043127460098310936326c430d49cf80de01ac23349cd926e0f224e5c3250791272612785a2938f10fc42849c5828a033a4e1c1a3033e19aa4e0c5e7015a0f9c19289bc937f254434049bd84fa26ee2de83cc91eb23d406749b992a209f24dbc41f136b17f430e49b3846205241784433887210cc3d649b18b661272446c119023a22324d7c997093926b615c82bb0f59267e272899e935714cc4d548b9845e22e43d689ab8bf6186a4d4c56d0ace1eb24d3c38909c61fca4d2c13b0f29268e0ce84c0934300d41c6899c933f15ac2ce499d89c60c941a2499b89b2177c2b48834915b136445648378bc215a441b49998652214a4cbc5b30c3122364468286932b0e2423340c387ae0f44093808d0185264e45085b30975264619284c0931317fc4c4498f857208bc17748f38a6223ca4c6c3b10781262e2b488a10c6e17fc46c49898c021eb24c3c0a107a526162dc84ba9307180431848c7871e231a4c0c0ad07c620f42de83ca92ff0c8c1e7497d828211924bdc325097525e61c484fd0b3925de0a382ee92eb16d44a54973856e22824b8c23311a525be24584d092db00dc1a3496b856a25a609a82ec92cf199c44bc6c3064d096e1358896848f096c12347db84ca1f6a4b2c32712c71b143674961897a12ec0d2896090b3032c42c846292c31a24193495f8232030a4aec3c112b7008c1904959805603424abc5b70c65201614887c1050a0a1c0df880492ab0eac1d6878c83e307c40c1495384ce09a4006495184c2098c333439b815a09fa12ac255073621b24a7c1a703ad253615b85e30c69252e2f084370c61252611181c0928f02fc1dc87d0928b08cc3d149438ad2177c2cc81cb09792506081811108c524fe108820b03a524f60c681d49277082c36649398906127249bc5b9097d1a4e3318692926b1b3c242866891eb09d40eb48eb8dba244447a87ac83cf120c4758567045a079c292493384560ae417546f5816a033a29fc53f06ba1bd2498c07101a124be118814305e124b609980a9019d24ae01b83429253159c319442d8da210b2493c0370689249629d8618921f1214487492380660342490c6a5047922f613c88bd04f51a4e349818c923f123c258491d805606240ec413182620bb248dc13b019524662a686208aa715642a94137806204dc06845598ab20d922a9c76b0aa60d92481c5551205245e1148302922b051c17849138bba1ca2488c2bf057a1a02487c187093d243608780ca920b00c448248e18b3e23841c786809217074c00881d6921300dc0ea4907891212fa482c14301a1240e2ad876a920308b4107821303a6126c2cc48ff8056005c0ec47678cae19543b348fd847a074a47dc55b0c491106374844091f308c40a182ee91ef04140838634829f1a440a748e18b3e16641c288e091eb15b431947f18fe212c2479c5390d9d21de297887691e3067445548ef8ad2177c31848ed8a62120c24f48eb8ace14c42cc48e9860e0c04167883891cf0674050828c91cb0e4c33286d691c70e2c1c088d891c3159c36e48df86460cfa3f1c5e10fc522862ef88a091bb19bc362832891b7179c0d384df090212fa46cc43508761eb246bc03111ab051406848d3806e13f40ec48d181a2032c0188840919f00ac0ea48cd8abe232e2a583649193017c37e8574918f0e143d648c58862230e19183d29183188c31386050c0e157c1b248bf84660bba40dc03707da206a45ec1a3033e210245dc689065503de214814101ed22e611785330f5922de2c284910a590a2613281ed031e06c40c185c305120a1405c82d700ca011412681dc916b0b14148812305fa090441c80b91169048e125829505f903062fa80eb0182048c1ea48b584ca0a0c14385c10be60a8c44ac1ed0385)) (q (ReplayFast.packedGroup 6 0x29de4e781d8838710e41e7417f82fe070a41dc55b123d05fe146817f0545070e14682a30436070a373c13f10750d6e37386ff085e0d6c2ba4969857625a253ac4290556216a539ca2f0d9a18c2538c5f3037e0b5c1464a5d89262972092c00b024929be04d800c94db0cb44f04a6b80f61692534c3090b4a299e1bf833e94cb0c7c531c19b096129860b2815500c9272628589c88fa7065c3e94a5f856608bc1754a5d837a134252dc8af1499011e023806494b3147c49d42198c96180c10c48c58142231252bc507091620244a985d494ab0dbc19f4a53949a12ba528c6131499293e1c98460949b0c6c1b24a4b891e1752524c31b0aba12ca523c08d013d04960de8124948b02840674a4391221d8a3e5c4ff09f61d6210cc2190f9528fe08780ce944f0674511c2b10505285e4f682a4838305f40e049f78b5a20424fac4690816110a4f3c52f0959251611982f091230ec44484943891615443fa431d8aba066c18e84b291a7065400c81e0916f008c1e0408180f602040f14415882a1752456c4910c22288a448c3f50ef1222648185510ee520ae2ad875e8fd7118c1b584668fcb182448186248edf08dc177476980de1672003c0070d36062a3a3c04d03b91c8e29d842b0c3d1c1615589448df7182447d46e3834e22b2365c285142e0a0a2d7c29102b60bf227bc5b511dd12561da800c88f305fc0e0436781420f3a1a5c6090c490b860d3811a854f0f1425f429f852217d405d87da84ff02841ed42778bea1e6a126c62905c107e613180a504f907de10a81c4823709fc2d88276820f16ec2d782788193266c47783231121020e33386d9072101f63b4873900121f940f681f900fa1b8c39b80090fca07b40fc8a43049a136438d826b00fa1b8c08384930192060c0c282010a5e046c158876901da1ccc0fb873b0e0a1e2439582330b3e0bbc1bf81291056020a0fbc2b10c52175c0fb865d0e5608cc177859f025221441bf845d0862085e23c873083ef175c2fc82b105c6221c3fd82ad10a218cc358840b0ace29041b7866c80fb09ac0f6824d092603240c1810709b207e400487e514861bec0fb807d042e0404090829f00ca090c04082a70242124c0c18185001602641a588b706ca0df4184831309ed0d2e14d82e10be604941d885d4854f1da439c40c9820e0ac412684d903f21c6c00487e503da290c0ce817d037a07ec11486fb0e661ca439584f50bba0bbc13f81d7019206ee04c8708820f093426c81f90e361da400487e503da002c12d8889054217dc307836701c20a9c0be81bb037a07ec10180650df6090c29780670e721cec394872b0e6e1d1c44382b7129a22fc3198107081626a2153c7690e7209ac0f6824d0926060c0c2825b054200243f2888909b207e438d8a430e6613d41a582010dc614bc39b809901fa1c24153872b0466234c4f3859e86971ccc27a80e10b82172c11482430e6e14dc04c8599092a158c1a586ca83f300243f2805903f2222226cc1b3144d09360f680090fca136444482a100b20384391871b10ae08fe126823e8e471cd426c825b0b9200243f2888909a61ccc26c825b0c1e1cec26c80090fca22243b4805903da0a840708739090213a439182430e6e27dc29b89428e4708040fd852f030a127a153c1ed0542038441c82a703da0a8407080090fca222402c825b0b82172c1358839060608040fd86e30fd60de40be83c1051a0fcc4f644d983f200243f281ed1486136410081fb0dc614bc0c289f489b31dbc00487e503da07e4521876902de08a403e82170df6040414f81210e46019426c8a3e8edf07e442b824d00fa085c3b78100947f019c39b871b05621ccc39c872b0e6a27f42ec84810e760bbc16d87290f1e1e143c181a704c6159413f8103147d27d639a873713ea1cca521c19305b2080a411c73704661c6a391c26b03da0a8c154812103f200243f282430dc5134e0c9855d1045125638487370e5a234c38d421d843a0bba16cc5490e4508760a3870883f307b400487e504d6016402a83650f8e1e2424a84d30c22048416c82e1043a08940fc852c8edf0484032476980121f9430488cd0c491b8e10085570dc51c8e2ae836489e31cdc450873489b31364278876909ca1daa278c4df09e21dba26cc7210e4a136439144f789ee1c7c390872509de290227bca4309ee13c427e875489ef1dac27b875894871cdc3998a418a6e129251fc68100be199c37e890b046615da422c035108928f630386248fcb039430987ef0fc928ee03680d0947308d411688d8946f180421a86310b22118251ac6b105591c16165870494670b1c1504a318b520ddc2d14a2f8c6a084c3184a2d80be1bf2269c61109a515062a084ac945714f4212861e8d2317e44f287fb0c3a14f420f87ac829b1a440a64a298fee1e3a513c26b0926063c42a4a258762030a511c1ef0a8a15ec2964a2189da1672475c5e311d5283e01889c4941700cc50541f1892a07c245cc237117122a62f888a8928713944a1490189e22402505c3ed10891e062f48780930317a44c0439b8bd20e6a4c2c5e5130927562e78a0e933f140c4ea428985260a22444c26b1111006e147801a906f08b44cf483189b220da07bc2ab01ed010e28980428ee3122c41841f184d607c23a3c7710e8d276e2fa8a0a8ab314244ed45478a8e156245bc60b116d) (ReplayFast.packedGroup 6 0x1cd2282c5050e69142628487348f2712d43c941c5896a07122c4c4b50b11071e25a81c689ab135439a44cf899e1cd2266c4cd0e69134626887348997132c39a4777896a1dda2bfc57f0e69131626287348987130c39a44c989921cd2248c4910e69122e2458734866712d4199458d896a163228bc4b50a2d0cc625a83308a07140c39a451b896a146a59ac2590a2216aa599c3030602092c14c4b3183a601b40ea489f806e227a55bc145156d2cbe3ff801709392a8e25c827c807b00f45514b2d8c1222d43f68a60965701ac1a24b2985360a64593c2c504ca0a8a592c38f046a167a591c38913ba278c21b842708ce1b9c09789a915fa1672417c141105d035e53080d70f890d4e20183529643012c14a81e4946703f45194b1f860e0c0412887c6962b0c0458a8306963b0a544aa4b1b855622e22fec5fd083e186258cc1330152032a086c2bd02192c5e3d383d2825702a409580ca962b0b241244b13860e0c0416786428bb70ecc1de85da95f72bec54f4b11822209ea1efc3df071611824e6c2d9123d176e2e78552805f13fc2ed81a7064a273457c8853098210e42dd8489090e041c13e8213015e00ba583c22d046a1a12559c3b9016e0f5a017c8450f5a1a041c08667005e0d124aac30705fe05943e3452b875a0eac4aa8a070a55297e13e8279021e02ca4d5c017156522e652f8723027a0ad4583413d935626d439187ad117204f24afc0d3011a257a587c5db0e5d13de2f084f68ad715ac0d284c0961b00d4585c23503ad271601989c48f7706143dd81e4959313ac56449bf834e0b8426f827d042626fa047c08f054929463088a50949f17ec52743a1874216a252cc5f90bae214431982eb0ff6164c52c4b098916202c3bc88090322125256ec437079d1c7e36587008a7f186c30e837315ba14fa2b2c5650e3d2c1e4da82eb05da04b445c4a3393b207a45194a4189da2902582c07d14292c0e1d98778960314bc1a54aff87960f2405888dc95fb18c431b820913112b0e2888ac295f7051c1f782ab0852245410489b50c3e18744d2846906da17ec08980750f592b562fc82ab15a226d456a861a95f3176c19284e7097d28fe0828a3e945b0dbc24e4577945a15da098c2b502612bde2a785aa95631524558482f885220ba44dc26911352bd628a8197062a220a570ca4d09612a365268ae0932f0cac546455385b212c22a3c997093d150e2a385530a861daa4ddc5e913752bce14d82868a5314a410f8588921b04144864af18a7a187a577c93509412bb6155873895772aec31847a58e6a0cb439743e387c61e92575c1391539260621b898095d30f04189c31306c927ee3f589fb08cd2b9e019834494b31fec42d837308162962572c409149922be30888ae872b19fc36b839495c7067408d4ae18a9e12aa56fc6130ba92b7628f871f890e12ea271c4e309ca1c7a4ddc0ad13752b6e0ce89f295b30c244c649bb937620f24b7c8b712dd2b5e1d583ca95ab14f44d64ad388160eac1e44a8d89360d0a4abc0ad12ae2a3408d4541891a1502568c23102792b062e586110c262aae52683c0952300bc555452b8a7a127224bc5f303720a320c0c52b0302125a4abc5e312ae20f2023c047069d2a2608188f70b6e09ea086c56d03462a42084c10d02121fdc13d47d38a0e1f4a52bc4d709c213b456849878bce261a26fc5e709bd04962f981249077064c41d486f8bc221ba4e6c5e51399286e2ef8a889327177c4c948ab8be6295a315c5e5143516b62d6862a89bf137c455412584ce0492371c5df0dc513762f284dc90cb141c43249438a06250a269c48f09a529c62fa8ac094bb099453848898be629721bdc4991111007e1bd801e88f3086c23c4ad18e661cd43e9c48b0fa52b3e27d81d6959b16642ce836d072104f609e82f09597254413d48678a0e219a3b7c1430edd239e47380ce8777184c00687ef07752b2601b81d6958f0e0c43d4ac58bf218ca43fc3630c2221fa561c5510b552b061dc80bf07a92afe01b84ff03b1293e29a8618917b254445e434186820d1c273832a8db719cc46c86db149d2af610784bc9577158c2d24ab98cf21b6a55bc9cf019d2ad60ce802503c12ace35f830e956312342564aaf8abe1892556c601086a18d2555c0351385264e2b489929553063c0d981e092b7256c4c64aa78ade149241ac4db10692a960a482ef00ea11a2551c19503c12a860cb87c2939b0f7c27583251399278e21b83df13c510461d58410952f0a8c54b82a88f53124c13587a8953f050454ec2ab05d90e1e46385750d9a1bfc1c38672953710dc1f08462951315a45444a99935226243194a97824203aa54ac26d0775261e0d384e909821e5c19189869157069c4554a93840e082c548c95704f12a3e0eb803b921600ea506c21104f125262e38a0c864308c409e82ee803f007c190417d89a2132c0be8948829b01cc0a6486f834e13a451482e1020e21ba53fc07114fd2a362b1819d099d2a2e2df862d09792a2625e85b311dd13de27b83ca94df0c8c410435380960c542898352944f0254537436789ce0c941b38a26950f043c1e54a85939e075a541c0990e292a0618a850f069929fe03a846682ff09940bf4a7d8dee15da53dc171097d289e1e485b50b7218d451384be8c5716cc31584bc94f315bc471489584ca0a8c142821b1129))) (q (q (ReplayFast.packedGroup 6 0xc8c25c84cf070e135c230805d0cfe017c54689890cea1a7c1b78347152200e400181ae80bb10dc2ee83e10fc6180431b85ff0f0202c43fb8279042216d41e484b9070e1184233819d0ac60c8c26784d7102e01744e7813f068e0dbc3684b9180e6118202ec05d086e0f843f18637171616d430085ff07920e1c19484610d861b1436e86f906e6167c2ba4b8f855a186a542c43717162a125c6c65902d20c125c5c43714fd2e26580859e929f08c44a74b77851e195c32d8b7702b2190c17f4b87851e09645c3865905fd2e1e32c8b7680d7032c03580cc8f6b19643da4955851e06e44aa4907815a02a433788410d8a241a565c951159609e4052819f0ccd21ce3348935030e098443948cf8312233a585c031161506de2c081b68b5f0b1440985af0d95284e28987cc90c317d43e0886114252e1628a839d06ad29f636e8a7c805308d401481d89707139c4bd4b8188620dfc2394b7f82c201922d0c4ab06ea16825bec7c705452d1e2238b4696f70564226847a96f30f9421b836696ef1f040b5865a904b093c4124b7588960f421b1c35f06c6158256ecadd15d52dce0d384e9015a1e5a5b8c5d710a1090e12185a696df05640b580648da31b442174355873a0d525b6c063074d2c4e28a8b1296d717b4225863e96d32c7c17f816b0f8d2d9e0d8889c95bb0aac4f28ad494a719640b5815915b915662a08a52881f0ec42f8832d081e14242ac46c78d8e1bb25a3c5eb168d2d562f883b116a92d961878b638d7e1b3a5b0c0ab0229267635e830e8cd70c941c4899d079a0f3c01683ad087219aa5afc563099501ae035814e93b70e6423e46e98862276c39446278cae189a17ac0ed013d05560aa82f484e716ec13984be882b16ec1398af88827104c20a44198832106c2ea444388861bac37486c50dba0c9c2b24b5d873e05ac23d4559873a0ffc222832d0ab20c4c1a64b5b873a11ca5acc39908e52d5e282848b0fe92d56196840e80ff11dc03f847296a7195c4604b13873a16aa586c5d70c612bfe239847d023a05ac56ec065049216042d44ab3880a05a423e49bf8bce26fa454c53711510d9e2ef83669347177c4d14a8d8bd22bfa544c1051511227e275889e821b178c08649cb86be2a32084c5e30211035614a80d482ab0a440aa49c587fe2ba2398c5e5139515ae272856a89fb13f458645e18bc22b721f6c3ed13890b3628a82cc87fb0ff4559465b851e2c4a302c3ff0c090f6628883d888af115c32d465f88ae197a203c457080d198622b8660874f115c1d343a588ae0e9222ac45708a911ee23d873088eb11d4398447788ee1cc2239c4730e6111f623e873082cf059c398416b82d61cc20a9c1530e61055e0ab873082b305643984445888a1cc20b4c1690e610fce1f9873087f70fec39843f987f21cc2202c4050e6111ae235873087470e8c398447188e21cc21cfc39f0e610e761ce8730889b1134398446f88de1cc2227c44f0e6111262248730888f111c398444b88961cc21ccc3990e610e5e1cb87308c9b1934398415d82ba1cc20b0c1610e6111b623687308cb31964398440188021cc2329c6530e61192632487308ca31944398416382c61cc232bc6570e610ffe1ff873096a31cc41ff86050c451cd628687348c0f195412c8b1c8c0b172c302860715d113462f8832d09a12d3e0cb8866924f13fc4934b4d815a0f3a166c2590599249e1f8892694df0e0421284688f131e24322408d8bea0234048828d14de0f5a5a5c3e713392d2619184d0858f2c7c0a889d910720b1c17f40d594c206d406a87c493e317c419680c2935714544f848a989da186c2d9849d093e1c8c4d586f2842b08540e048058a1a22a20b2c16510092136247800c859b0a544264155859a05541244ab3865a2aca5a3c57f0c752d1611782b305dd2d0e28584ce93f30fd43e84117851e18244fc82c510260c0412281168e6b100c39a4a238f8e0a92166c2f505fe0b3453042f585220c04183825d0f810a0e14a82f50c8602e414149a38ad2138419289a314452d0617e82a501c2190a4aac5f3143101f658f895502aa20e2005c00b03da01f259fc43708ae260405682bd057e0f3c1e58ab711ba0ea419a840707812cf62f9828c96771fbc30482a5119a096c3774a97876217c42ea407d80fa2a5a3b3c76711812ce6214861e920f0c9c4834b37887623dc231440f87ea0f42043c087081d288e19284e70ad218ac0508a2313252c2628585f30372134225ac5290545060625a81808a5312d4294473596121cd2433c8670e69255e4ab8734892f125c39a425784ae1cd23e9c7d30e692aa655487348f531ea439a4895896a22520bfc4b502fd05f60be873494db29b439a4a5d94ba1cd2092c1250e6927264e48734915722ac39a486590ca1cd2444c8890e6907de25a81f69287250c39a48ad915a1cd2278c4b509e1136626c8734915322a439a499f933e1cd23eac7d50e6915662ac87348ee31dc439a4805900a1cd24a3c9470e6921e643c8734836f06dc39a4757896a1d5a405c80b0e69206640c87348fa31f4439a41bf837e1cd20d9c1b30e6906f60de8734865b0cb439a45818b021cd22c3c5870e6916162c287348af715ec39a449389261cd20dcc1b90e6917ae2f587348be317c439a450b8a161cd2283c5070e69143628687348a3312d428c45f38be6) (ReplayFast.packedGroup 6 0xa061f289a283b7012c202835481e7285438a40db8512289a01fc03f1401035e1d1847c803b007406ac021012a063c00640238e6e1444399401d803a008c32d40b9886e286a011c0f301a9007600e8023036a298414980b901b601140ed87c105f902e601181b514c20a4c05c82810c860bf2011c2930506077402287c1055d0076200801d050606c4513401d86a6255420180d705260bf43e082d1008a115c0ee81e50362145c3db8023003a1c0c1d283770fe10d4e06b82c501f10ce63b0876513e61d7a194c02312a50abe06a82fc854f0fcc1d885ed16e9059e1b8836d067d055e0b3815700c9091624981b309a106ee1d187c682f70ffc1ce847c82ef10141ce8a8082970adc52c409981320ca44a586c30bfe1b7207cc2950029026631685bf096e0262077cb050e2d026629089630651005612c82fc8007005439c80990e5a0f842fc894b00060afc15e80ef01f2109420f82b7086e05dc233838b029505de00a873901321cb42fc894b00060afc15e80ef01f2109420f871502ee05140dd41778bf20af415f82b7029724443d686ad0a3e2e3a07cc003057a0afc15b843707c21774443846306b2118428f814b070202b456b87ac81df17e421b83e108521e5442586e7110e1184077851f070210443d640f3848a298204cc0150e720cd404c87330bf2000c15e82bf056e10dc1f085dd129603cc214841f084a1c5407c8b8b02f605dc29b84ed11c105de15e873702ee1b320bdc5dd07c210dc0018271096e136c153827509720f3a0bbc56304e215bc28482af04fa02b40dd40f9886e19fc33989a90f5a1b5c364856f07260ca423385e1015a052a079ca4f110e0d6429b853d0db5026624c83350132005439c85f9000610dc1f083c30bba0ccc0798353015a09c41e78aa3129503ce001843707c217743fb4099862a005439c83e10786177424585050fea14bc44384290e2a026459f87088123100c3bc401580060adc00a80910e6a000c15b872b0e421b44048c003056e0f842ee8091057e0af427b872101e60e3c5c58b888123000c3908015056e03e40c284d709ee024438d87b9067205dc0bd84f311321eea19cc003056e13dc390801501221c6c303873700060adc27b80f90e420054048871b09ae13e42768339030a1d541258b20867313dc00a87d30e3505ee3a7874d0fd21dc20bbc4ed0fa61d32048c70b0e0e287c38984ed0fa61c42047c091011d03e639084f700060af415f82b7086e0f842ee8177129616cc2da86010bfe0f2407c835902f60ca436186dd0fd60dbc1b9859b09461f920bdc4f309f21f9207cc8dd13120ce407c41778bba000c15f82bd09ee00540bd817709da13dc00a87210a9905de1f084370c2a15d437c86f70dfe1b1436f86d30ce60d6c0bb84f30fc905de1ac850106520f2442981770b720dcc1b784a286b71bfc33986f90d8a0e1c1c5899886b32e44231417b800617741f084370ace09c4290852309ee135c2b182af02f6147c1ac827d015e0ac41a5835b09e6240a1adc9030946198c0078b3a802b005427a84fb0fc90abe0ce827512fe133a0ecc48b095900562ee83e10e4213dc30a8003057a0afc15b8437002a03cc5428235071e09d42ce84610b3e0f2c28f8373075619b4372817681e710dc07988dd151a214c4ba85671352231c07cc7eb08c2109c0a540f3886e2c8c0a58994802b00540ec40df8a3e15d200ac3e1086e177439084f70c2a000c15e82bf056e03e454289cf04ea067c1e583cf0b6a0eb41d5894b002a1b0c37b83290aea1b9c1ef8a0906b20d6c00b8670802b273c34786ad0da6199c06f8017002a0abc50483290d8a1be42ba835902ee01cc23180f3085d05de2308467027e10ba07cc43704e20af415f82b7122219fc352880f01f20f2c1e480af04ea08f448581d70cce0cec0bb846108ce16fc0a58427131103e602f86fd0cfe1a9436986ad0d1e19bc21b85b5075a0eac4a5823d01be15d41ac85230e4a0f140eb89c3002e00541a382af01f10f161d6868f0756037c35686bd0cfa2a44008827d10e60f144e882af009e0cfc07cc0f908be03ca407c2bf057a19fc3528675056e23742f08275047a2a3a0ecc003057a0afc15b880f0cfe1a9447e8003057a0afc1f084370bba203c27b827507960f3c1d681d911b9203e21b83e1171629da0ecc003057a0afc15b83e1152207645c5876b8cfe2482392c14b085e118a390c4f700060af415f843707c2177405683cf156e237440e8437015a17741f083cf0646000c138827d033a13dc1e585b51296158c26784d7057a0afc55b805f0dfa1a7c46e83ab0b720adc0d781710e42278c4d483730f0e2382390c4d70aea147c24f87250e42142c3b547258a0e140c39244f7800610dc1f085dd09ee02b413883cb079e09f42da84b9129513de001843707c2177427b87f7834e13a425b82a704e316f413883ca854f0a9c13e44b7886e16e425b83c8854f0a9c54544b78b6612dc4a547358e3a287c39246d18da2287c38944f780060adc21b83e10e6a13dc384871b0da21caa27bc9f304ea13da39ac71b07860ccc384872b06a6181c407873686a71c2438d872d06a61cca368c6070e6d153639987090e361cd4304872d00ba13e439b405d8a9a1892001c981086e0f842ee87810fc618dc3fb80b1015e16d430085ff0ac609e41e4819d0422)) (q (ReplayFast.packedGroup 6 0x290c3ad46538ec222443ac46378d92235c33941078466069c0838b0b121619aa310c4df0e65181e564890b12cd08e624085690bc6266c3c18149064e1b2436286a911e6165c2cc838f047116de58089a68b6b1f0417f45a1864a11022a7c5030a9e16822d5c5f903320ae452c459387fe1de22bac6531231139632987e0893717d41e643ad87620ed424a832f13d20eb2249c59f0416165a220c5d91069109e06d872881a7256c1cc80d308e9106e2888aa08693144c0cb8b20822b13942b48389071e0e140a48115143618dc31881a50b6616d42ff898909761b741a48896822b13942b48389071e0e1421b843b12c2121c46c89650ad5042621d82bf12820424544811487f310ec1f588450ce50f261fa85ac86ef0e74559435b8cb2294c2d5821708920922040c493001901ee1d3808100c601ec3ee81c6869310e4543407380e62caa194c73309e61cb204cc4371296052431b85b70b6a02641e441058a7214c427d85d7071200dc1a3849b157e164c51c8235132a18dc0828afc8193107c51b85fc81831094492401387121b743d686c3065618e41a2806d00261954188409f89320fcc1d880c911de17d4424843112b622c41ba895f08e9023606383dd07de0fa41f8872f0e5a02344488733013e1cec19486570ca61cac39b834901820c8c4cd87a4869317d42f88729056e18b2194c3dd07de0fa439783f10e5a02344488733088226341848605018e18842978329018220b42f843298c0a1884297872f11221ccc220898d061220b43d240c1931a18141d883d10f56030c222835b065227143d7896e813f26342f6844b0c921e6c1a48472811b0fc439683e90e5e0fbc1cf872b011a1cec32883f90c16183440f8364811b0fa439783b107e21cb41ee808d0ef21cca046c39f0e560fa439783f10e5a0fbc1ee80c7011a1ce439b83ef07d21cbc1f8872d08820e7c1ee809f01821cdc2b4872b0496072439c85370bf2175c31486311142044c158841b051e17d450883768837181c39440c18bf2175c1d889f909b215d204fc7390a6e0fbc1f4872f07e21cb422085f90bae0e7c1d883dd018e1c6c06085f1065a0f4421884450c6a0ac42d6888b013e0e5c1b2409f865a251c44583650626207c1a7825b0032285404f40c18ad21b8c35b408d8882175c1d88659073a103c2138b7b090209245b486df05320b141818b6f03d21fb4150841b011a030236fc481104a14bc56c849c8883136c372439f873e110439d439f87d21cbc1f8872d07de0f7406385ed08961e6c3d2872d073e0ec4225835b0f790e7e2ec85ed08961e6c19188910e66136c24084bb0ac60e7c3078788873f05841cf847488830fc439683e90e5e1b7c38d88910e66110436b46e5881e186e276873688831ce42fc85d707e21cb41f483ef15da04e44548737073a145430d82f105da14bc29a853d04520aec2d289b50ac61b7422086308dbf1ce41f8872d07d21cbc448873315ba1b5e58287148da7175c21f86348da328bc1ac86808d97183c403466b834e179c3ce8797091221020d4c325141617944e080ad035206ac33546558a6e21722e9c8bd0d0109d613a8b0b119e21021dcc5f90b2e2e04318433982e6062a10dc42912f908661ac8a2f0db506062e985cb076e0ee4151825b001a07bc18e8364822f028455b40b98c1223ec08b8655003a0a3c16282650c12204c365819d043225543bb8b77164e060410d83390e7602e439b421b851e0b1413286091026045c10d85f5111e226c20c80ea86232d8c18843ab80660d1403980ce81570c9439883cf075602ac3d643cd87e61e6a0a4c435130504d609a81490d01022604483cc8d9b084c55e41ad841e06b20a9c15316fd06460c883ac8d7b000c394421b851e086c162826516811a9639480030e5d19d61c6859e8ce324744e144d189f615a4268462d89c215a42ee88a10b6e264c13d88c50c6d13460d384d08c0f0af42084601886223ba1fcc3f908962dac5ae87de89ef04cc15f84f6873704ec3704271873609c413e45e189ea17740d384df11b607e419386c31596199c4a88213030e09f459889068b5f256446845ad876227c2295c5b90a55166e32b8b508aeb2754402454d8a6e13b44d84523825a1eb2290c3ff0781147e1ff8b02820f1e0c0d582b3020d00ee01d8ace8a031fe406844f78152042421d811482df05bc42044d7861e004c06844d1943610c44c344cf8b2e082c3c3421187d613cc2ee800311b20af421a86330d9e08442b986c503f209e419582610cd2281c01683428953293c30c853d0da9070e07880ca8163123c13585d480730e242cb820b068a22340e880390cea19fc05881c2894f14bc25484a716be165a208c5990822165a0ddc2b110a210c40dd82168973092443544b78bba13a43ce445f89fe242217dc65906020bec17f442f8232019217dc1590491086e593826505f6276410d85ae884f19640b1817a882301d43c3426784ce292a1efc3f313190f161738826875f15cc0d282b9033216b431b42458a1a09121d6c48f14250e962fc89fe870f2c2c0a741cb83961662045c08b015a0eba1abc35707ea0cca1c0c65916de0c121bbc2fd05fe115c5b74373817e0dc61f987aa86b722dc523435584ca1c7c50c411f823e10721a9c4910a590abe20c841c83b714540ed42938612299a141c6a10da9) (q (ReplayFast.packedGroup 6 0xe241f5834686932b4c216836b14a90b1e2a8877084fb0ec44fc423d84960d2201ec0e70dde08fc01e80648417093c58942078cb20dda0e7c4db0bb215a44f981150292069451087f3046a073c2988539131628fc3d641d38716117c55f82070ed5059645a826502c900be163873b0c9e00bc2bf85eb0d9500c653f876a805f094c39d864f05c60fbc2c7802f041600c40e9420b8ac6069c0e4858f066a00dc5648519125a082c3b5810f8b5228c403383a680630fbc2ee84e9005e094c39d864f0b1e158c0d382e3047a1e3c13e82b1021e084c1818641058604a42188030847b069c2dd84bf047a24b40eb820b0c6e1dac19380ad141d08f60d385bb097e09842de81f9005607443498607015a0f2c1708113137d074e27481a70bba24fc0ea8b3103a600ac11e890713721a9a163c3ef04de072439d80c70aa20a64290864f04a6150c01784e9034e158c2d385a306fe143c50182c7006e117c1a381850612228c36542c7858e1c622a1c50310f115065b685a48a431cac57d86d68a1b0b143c844eb83262732268c4f50bc2069c46744b9814e032a25bc39915ed0e0612c8511051e006c1c044af83d207f2226c3f312b50fee3e3816b16290f5e35f866e8043154444184ab00421efa1e3c4eb12f507ae0f58064878b14442a04391862e14821bcc37907810e3e3c782e10142230c139437b82d222d21a0c60905450cee4dd832312ad0a9e21888b0844b08942c4424587ee0912113c1e9044d09161d88095116e0032020c5f107fa0cb42868245008200320bbc5690075053e2ff8928826b1964218844d097218d2041c08d0e1100c60188a7f11e901c632c8790807704d4395814f00e200bc0b4803b07f605dc041873a82ef01c4017803b07f6177425b89870b661e820a7c071005e00ec1fd86590ca21cdc268873a826b01c4017803b07f604d415b873b0896261a041c44b08ed00ee0bb84e9034e00ec0eb8233054e1caa01dc177005e01c406381a709d2177404184c1029e167419d803b15722b32041c4df010605dc11982a70ea21bec3a642a780e200bc0b48083045204d415883030cae1ce2057c7630e9620ac313408382ee069c27485dd0982020c05782a7064a1cba153c135034e13a42ee8797021e053c2608071018e00bc153822d0ce61b24114816905620c9c1e38a1b06060b9e328873a854f053c2cc859d0a760cec1c88ab90075053e11a8768815f177427481a703aa061425b847f09be00bc399814f01530c5428f8552810713a40d38071018e05dc09a85dd09821e5c08780a9096e12242d9802f0e96264405783c70c62020c43881d6810721c42cc859d121614ec037808281530acc119859d03ae01bc19d80a9007505de199802f00e2069c27485dd0c421cdc0bb814e8337026c3df418d82ae276a0a7c72f13221cb2017c02f07ba069c27485dd096e137c26087970b660c8c050814f130e10c4318818d0fae1db20c6c4b70b66177401783dd029e261c2188631034e13a43cb83eb0982028419187ab0bda22443ae414f805e0f84397413589d21e12054c6770cdd00be0d384e90bba1e5c25b84c10f0a043c24480a9056604d401780af078e053c119823105ce19fc4fd414f9216075c33489cf0cdd04d62748785015212dc24485bb034e1e5c08785dd0982137c03880c705660adc0d3814f05ce04d40e9890b0d2a06320a7c1a7029e1a1402f86730dda1a3434d86c9020e297c1938001067624f20a7c94f00de00d408386c7064d041e4fa84668153188425b85bb09d21e140d38797021e177403880c7015206140c9819b03a6041c583868d029e297c042800c829f043c0018870815302a431084b7091211fc2748785034e1e5c08785dd0982137c03880c70e6e053c00180af10e2074c4858692829f13a40e4814f041208d433986c9064e0cd41c4851b13ce165a0a7c9790b3a0c9c1c786c90cf200ea054c4e90f0a069c3cb810f0b1e041c0c280a9143e1caa083c1d3166208243b540a9820e1cac310855104a607f427487850562177403881e914c20c0c327873b00062814054872e820f18842a884e90f0a0ac425b85b30bba01c43a8825303fa041c181864f0eea000c31880a90ec5041e0f48a60815310c41fb898680e3069c27487970e1217745b9810707de13040fc80a9096e12243c28607041218dc193889f006e053c038883f002e19aa083c709054e041c0d384e90bba07e43cb84b709821e14244808d029f13a40d38607041202a40a783270d861b243338673005624c20a7c209015201c41e2876a80e301c44134107834e13a40838797096e2c2c1bd80a90b66121c1f880371592227c068822d029e19ac00b8347070616543d684230c310a9e38482a706820fc41bd4341854e13a438481a71616163c31081c906f612dc3cb8335006e2b2444f847f090e02a428d822d030a19bc33586c5002e0d041c184af15622b943d6437b89d2069c58585dd03f212dc26087970912181c19380a9045a1a22153c62109321c240e4826f0ca60cd444f8331030a0a9c30485750ec2146c1d883f301861f0c2a18445162e1ae2153c6210ca61d8c19a8331054e1dd41f983b10ee61c2444f81850c42069c27487850f2e261c15882b701421134222875107ae0dec32c85c711461e44519831b149a1d4c43f46538caa18242ba86528cab) (ReplayFast.packedGroup 6 0x3412f883d0e5e0b8c2e68195001e0c7c1ef805d0e0d0656135826d001a09bc12f883d0e5e244c13d80a104f2067417180c7052e1b7c0a382ef045223043238823032a00640ee4479806e0dda237c5eb0b0a182c23c84d488db0274006442f8afe193c31e441d85a20b9c182439183d20a8a0a7c265036a1c7c50840e9860e0bfc0af87c681bb057c17e400f8e720e44007870b09c9003e00782e30c12188c31486090c4a188c55780dd076603944ae846d0d71037655788ca801f0b8c39b85d706521cb439988c10c5218241a5857b155e14bc1b28409076625741ee840107e611b4384872f083a04e425c883101ba27b4074898f08260bbc0a7876f117e208c26c800d001e001c242849d06161eb443d8b6088270b8c15882b7085e1ca21c8c70b09ca1cdc30283ff0bae1ccc276834b0af62abc29783650766200c1c883090fde1274252847f0b7612040c2846f152e1ca439782b704f220f40ce8709012a215400643fd86d22d92040c09b08aa2d541fe85f10fde0204209470f814209f22d6c3f5008216b22aac6090aa91c2e30482e30aab230431285550c511c1e31488c08e0711242f6863a8dff11242f683cc8d8717bc36146f98e4e00ec3a246f7808a0b4e16a82d300c91bbe28a839d0cb21ec20aac65902a91bb62f782d10c7d1ba630681278c160d9208fc127023d1b9e17f830314c20a62310c6210c65115613e845516a91b962eb83eb161a28bc37388c88ccf0a540ad8306874314241d0446f8be6199a12bc6fb032e292455883650c261ce423784d90916095c163880b10121ca439b83bb056e17c4397832f1636255c368ca830e1111be39c819714922ac41b283b30c260b8c368873707b2154420d824f15ea0c7c25680b10e5a0cc400686ef08fe1b942b185a50b46197c237870e8dcb175c39c85f90b622b14318872f056e1ba2368c5f90766184c2eb856911420aec15c8631027a10c4368418383da060c35446df87620fcc2f684490c0622c236bc05502011b46072841c83e704040f982a08d9b0b6c44546cb813a12521f3c32507ce0d0a363c52f13a51b0e16d863c896b0b6c25a869a8d5307b400580e505511a9e1f3884e8d37183c16d86448d2b0c443d6802d11a9115609384548cc3158c32044918922161431d84d508920cba2f4c60f0c7d08962288224830717240c145af821a16ba112c63b044a18fa2d0c5450485149e2c1863c848f158c2d0857e82db0e740bd851508e6047422382470a4e0c4a01cc5e9007103b6076816c80b703b402d40eb81da03aa080c1010e2905860b0871482a3054438a405580aa1c5202bc0570e29027604e871481fb03f438a415f82be1c520adc15b0e29025e04b871481c3038438a40ff81fe1c52071c0e30e2918a6314866088af18a422b465f8c52197a32ec6290cb9115631484548b1b18a42c6458b8c52162a322c6450e7518ee31d873a8c7f18fc39d463d8c7a1cea320c6410e75113e227873a8b0b161439d42dd85ba1cea16fc2df0e750b5616a873a85a70b4c39d445188a21cea229c4530e75161e2c3873a85970b2c39d42d185a21cea2c1c5830e7515f62be873a8aff15fc39d42db85b61cea327c64f0e75191e323873a8c97192c39d45eb8bd61cea306c60d0e75182e305873a8bdb17b439d45ef8bde1cea301c3f50f3d179e301873a87e32cdc368410587e2041209ec2ab02790e3e2f3838e81a7100406941098bc6042208ac5df02291a4e2408b2e86cf0f941b342718bd209c2344c2bd152517961558b388b7b17942de4381803a0e022d8c5e5170513e61f78b18837f17cc0df43c78bca0f1a1bbc4f906ed14e60c985388a9f122c2a74355858a0d52139c5b104e519fe1f888268cf3184c54a43538c220d4a005c26b001512361278ac28037007400d43bf891a0efa20dc55108350ff62f883fc8b8b17d444d446b8b8a11ac4ae427187d202b413845cf806a253a0a9c1530e29111e223873a877b173c1de84b08c93192439d464d85562a0a030c3611395014e030823f00a606541024637832e09940f68b66894f0e2427c819710ca129c433460f8c1e1cea2c0c24f0a1600fa2bdc6090a83152c312435383de0d4a0e8c1d101a114b61db866689df193439d442f84ca10ba225c51f07fe0c54287880106ca272c2e7880c865b0fd41d8850916aa0cb43e884310142119c067837f10d11126225873a86af096432c863682d7173442141358bf2175c32c83a302d604d410b400789de001c25288ed140d0d461ab8350877f1524532435b8cb21f542c0857b16de29341ad83a300ca11241df8476842b08542a081c088f311e429646778f9e1c5202cc0590e2919ae1d9866784ca2b7a32bc5f912951956272875a81cb039438a4653851e2182328c1e916de2cca24bc7a7054912262448a7a86330c64531442f8be6125c57941bf850a0a1c0df842e831b10040c6463782d21e2a313c7c70f2118862f187288c0f0c240c28a408bff239403780d08bc30e2c10845bd864a24da2d9c3150a3e13aa2c4cb470e7505760ae871488231b3408984108aeb10a454143ad832e202a12bc2570a0e122c45588090759058e0b187148aa70a5438d45438cb22dbc3c844a78612237c25343fb856227f217dc65907f60bea29cc91f03da09ac5288b7d04a207f2290c2d914c90f2e1d788d886ef))))) (q (q (q (ReplayFast.packedGroup 6 0x2cca023c4870e7204c4395816d0e66011c07180c703921ca410b873709de01fc03c872f0e6e06ac3964217855604e4063808305e22bac10489b513ca14dc27687230a9a27dc09e86f3102a0d7400b88a9147e1a5c37e833d066e062c2cb84890af1038e395813102da017407141ab848e1442071c7290c1e0b6c07182a482631ce4395816d0e66011c0638131066a06ac15588a90e6e13bc03c4131811a06ac155813915d604c417882b3035604e406381c90e5a2c6c39b823b09de01fc01988470e5d06ae02e821682db1c2402384270e721cac54182ab02da13bc45c873682db1cac54182ab0e66011c58d873702da1cb40bd811f09020cc437f872f15f227944da85b1035629f20b6c40102d9014e029800c81db111c31f40478e361cac023809701da1cca03cc3ff073a01e4239418d889e11ea076c15709ea0a6c0c680ed0e6e13bc03f8b0f0e5217bc16d82650a220a142b188f10afd0636155818d023e2b444da89e50e121eb41598aea808f011c0ab42558e6e139439c4157890e1ce208fc42b15e1011e39580970e6603b439b84ef0e66100408f87290bde0c0428882dd0afe055c199804708d5047e15589e515a20cfc307811f045605ec01d8577031b04b415a8a9c82f7183c2f58589115a0b740c68364823f2b4417882eb025a0ac4159863d0aee00ec2f540ed855627944da8ad10a9a0a2c4a287231202148a03cc17b073a0474076844700f209542be83650626155c1be407f88921b7c1d883f316b214ac1b2860d023e11dc03f80ec8a57182c2be870284ab168412a83648a4f0b6c12d409d8e6e25c43964097812e0274284800c842f092410b806502c21b5c071c09d01c511ae27789db08fa11dc1d1844f08d60b7403244918bd6182c24845118c1e1b0a284c60f04d5038e307826b01c6003216ec60f05ba149a134c64f0a120e8451881d482d70a3c00e82c50982053c5b740c585a20b9c147801d0bde05645b781b50f8a0a140b582690dda112406244dd85ce0a3c105c24b16d105b6105804b02da2e12202c2911719011e1ce84050bde183c16d86c30c7e160c2be844f088e0c4c023430181761b7a143c5ef04ca0b6c1438285014206742de42d582c60b9c16a40fd82be054403281e901fa0a8216ac30706020b5441c44c184960a3c17e44bb8606113c41c44878bce1924311426b84d61aa20fac0e50dae04043e381f5054111761258666885f0b2c31f43e5888e1bb21d5c64b11810e464e181d707031a243b5436b8f5a1e340528a0e867f158c01d857e80d701ac47b80ca8653288c070806486431774452431188621982186c8e902a2057c41c85b485bf057c032429385fe0c041208b6e850f17bc16d8286842f183c16f82168493183c16e8390846316141a9421781c20a92103c72d09ca1ce42fc85d709ce0c94586843f087a261422084bb09822b140568733090e083c158872907021c6c01b892707ce0da418887ad00ea23fa0b3c641089e092422381670e5a0e742d385450377155c1b241678c82113c124844702ce182c1b281a1873221b20b3c64108921cbc1f28b0f086218f421785eb064a05540b4840108fa0a4c42441558e522d34384414d8e5a0ca4273857f0bd6153c05ac6e90c79029e0b1808902c61e42044c5d7037501ce1f98849079900d601a871b0342081c45087370e72176422e872d09ce0c9440b8ac50c6a158c2b7857301121ccc240862900e62a0c54e83570e55022628883d9049e15445344035806a081c39c4035806a1c240d0808909d217644fe86d310de205c56286350ade15cc21e814d0e5a0c94493803707ce0da443d86dd0d9e01d41d5868b11fe029c05a414d88961cda01ac1a10112126406382070e72228439b886f102e1ca40aa872b006a112c39640358bb213a431a843f087a2b142b9856f102e2284192853f055600d40a682ef046221ec0b3836b110d00d61a2833f006a21ec0b3836f110d081e3f184e509e102a60cd851f0152064c16c8a650f6d022604481a18af6020a044c73309021f8c27485d911421cdc2728739158a18d42b78573086210f431482070e5a0c9426e863903420c34503852b011216fa103c5d909ca1ce4562856f0ac61ccc24084e9073a0c84395865904a6169c297890f0ffe12744438207042e06241b78709025212e43c6432187fe0c8447c847502ba1c22314c43f087a21ec339853d145a12a22bdc7e30bb20f741f2872d09e20e7427287390c6a10c42bd872b08ea04a454e815c8af705a432c847a88bb0f0c199871b0fc6076c2784219966e08621eac92708c20cac21a896281bf0dfc22e8aba80bf2cdc1d887ab07aa10c43188a2f06b2017c36d86fd066a0cc406f442f85a217bc31e41d58bd60b4c374842e816b02d43348325034212240ea4407889e190a13cc4490c7d0656396840707120f0c083405d84ca1ca40ca85cd04f21cdc3118647056e01721efc327088109e61328729032a017415a82b705661fbc04e81390b9a2abc046862511821bec297854b0c921ccc1b2877f09da10243fe866f0ce61eb435f86f11272135c1c4891b020d06563f7819515da02720cac09d0e7206541328729056e09e41598131056217342e38b1b02721cdc17884ef0c7a18fc2b185830afe113c01d806500ce08ea13cc73915f602720cacaeb0139017630a826b04da) (ReplayFast.packedGroup 6 0x50c280419580721ccc24085b10ade17e42eb819910a202ac172892281f700e42eb83310bf20fcc2fa87ab04ee02842188445161a2144517856f056200e4384808d0e661cac39682bb01f6222c1b2805910ae03ca07dc13915da047c06789b501f505be16b822682b302fc5388413112504d609c80390e66136c5768a9d023e26d417889ad00ea2b9a08cc73706ae1cdc32c803904aa17e42eb811907fe1bbc42f8b5a8233095439b8709170e1ca404680390bae1cb408c8331026a1cbc0568325040e0f3c31789ba826b00e432c83f3026a1f1c32888811449046632c824f0072142c08c872f065e255c15885430ca206da08cc50b07e6113432c839915fd044603281e9054103d610f858c81d706cc3f3408f93ba1eb2043c5e31222214203bc76107921d62027c14f01cd011e0a28033071601da01ec3ef09ea280c09d87950852256441488d70196250413c853d07261b6433e868f009e021c07a40398e66065401c804704fa031c041808f085204ec01e84f512b22694218860f01d61cdc29b86e104f103ae327802f0dda1ca201ec195008e023c13e803905c61ccc38d803d02221cda049c2d10bde092c30787db04ca255440982fd023212d420b809301d5044609d84290dc2044201ec0390c9e0654023808f04fa031c0418733007a1cb44d284310c1e0b2c31f86410bda056201ec0390c9e092c023827d011e04ec0ca8429018e020c28a816f08d20dfc30782cb04b620942d489a505fe155c2a2858308620a3c1b2863f038e00f438042858f5a1a044ce8938811f00e428482cb0c1e023c23640ff81fe0a8206ec64f04a6037213ec7090072183c16582a284930b2c30781c90c9e094c19f86e70c7a171c12440fd859603f417e42698596048a07ec2cb01f906ee49a849e832b1ce41d5803882df15fc129826880cf094c033411d814202b413e872e81cf054416f40dd85fe0c1c0af82d280d30b2c30785ef051e2844409826501c20ca432180dc80cf193c30782cb05ba0c0c31f811d05bd00e603480e70e5601a40338039084e1ca42f3870900ba163c55785ef05b61b3412d87ed054a0d9420b84190d3612d426184c9007900e6395804702de01a403387330072179c5578141168a13b4384808d00ba0a141b283b30c4a06ec29787fd093a0c2440184f9123619cc39786f107ea065201cc4ed0bce031c557820b09020a141b28625076614bc3ff8693093a0c241e083dd07ee100c397872d10ba0c9401c42858bce1502105c4d9144d05be395804700d2179c03387330da201740a38aaf14ae0234312852f0a961ff41b28b45076606ec24e849f002e03cc0b780ca81f700cc3d640698e721cac14287390e56019c023820b0e1207245418427055605041788a9f041210a44b5823b00d203ea123c1130475082e39580470e661c2454184290556277a0f7c82f150504ce10281fd00aa015c3c98746822314dc2fe84ed07de26bc2a38a4f002e2d9413c8385028a04cc267859e80cf1c6c105806701cf179c15a40678566011c1f7873309ea082c0888147117e091c3bf890d0bce2abc1588233028e01741248341054a07bc1b283b301ce18940dd80650a5e1274033885d12020f5c26b424784160acc08885e7008e051c55788bf05620174312854b048e0d92088c2b3008e0fbc39984f50416179c077813b05d61d2c312852f119a11440888481093a0c2440183f504421d22088c74b16aa1d2401b838910362654067859f0926044411a88ba85d704ec1f784f50efe25643be84b9126a1894297890f093a19fc33142b384161cac2f387090da20acc15ac7370c8e188a159c0470bce08cc0a082ef05620a8e12d8a268417082c39c4293806e239c22f420b84161cac142c09715f6011a13cc5fd08d2293c1fe89ae84db0fbc2fe8547094a127c212848316c6135a105c20b0e35091e07282a484171ce43958709008e1ccc541842902820aac54f89b5149e0bc44d98a2b04561eb408580f6837711fc24085eb0ba901be03781d681db0b9c37684070839011e07685e7008e0b9c31141ab8c361cca0b3c5ed04f103b60b3804709ba03b20b6c37912b90566123872e81db0a140b3804705ce082c0d582950c1e0b9c3288b33054605642e380ed02d906ae173818d84960aca0b6c2e70c1e194415182a104da03aa0b3c04705ce059c175804705ce059c168844f107205b20b3c29302ce011c173818d059619042b186f9056906363a280c70862113c22488390ec60fa40568781056206aa0b3c71b008e0b9c0c6816703760bae30786ec8377011c173818d02ce17bc0dd8b6f05ba1cda0ddc2e705a212ea0b3c733008e0b9c14281670c82158c0dd8b6f0606094c3a1803b056b17ac2f441bb8ac6160c2c3803b0e85059e173844f088e20e41818b6f08e2059c3a18583048616840dd416789ea059a0d5c2e70c1e2da43288b28831b1ccc27a804705ce14dc0c682d1035605b630787ed02d906ae17381aa831b1ccc023818d0e510ace0b1830285170b2c0b482e705150a4e02382e70e1205a4165828b88020c0c41c844f08ed059e1738737067e059a0c6c4f504de0b9c29b82cb05260a640b48401122e0c0c2cf883906fe0632142c2cb008d085e16583031072113c2f441ab845220e42cc844f0cc105b65b783028263183c21740e384a621f203cc2e70596)) (q (ReplayFast.packedGroup 6 0x7c0c28abe805b00b406dc26b01e500b6308802c81131ccc0038071006a035c04180890e6e00e438484f50bf21fec499885b13ca24bc297853d085a1024205894d16e21ca415882bb11160e541b2805907320df4184831312da1cb206bc00b0e5501c601a8007001600e439980710e561fec08f853512662b444da873300721eb456a812d1539027e2b98ac4811300e401a80070e66002c0e4858f0a6e022404f83f308020ffc28e832f01e2035c44480f281af1854051c1590e55027e044800b007200d430a858f0cba1ccc29b85f9000e13d40e4872b046603c42cf837f08fa11cc094815d02c210c4177870905362534158805d037e1ca2044c0350e6614dc01c800b0ff601c6155872a806b002c06d80388017002c5418034801701c400587370cb200d40b4803901121e42038c00b00e2196401a8169080200a63c880d70f8d002e081859b01f600d4200800706f61ccc29b83350b1e00e404d8729110e10ac2118029030a289c005809e80531ccc27a8039021a14dc2eb8a4111da127c36e8b650b7600a434089111622021a005c35f06c200b4005409f83da027c10180a303f9040e01a80fb0802289c0f681030233172c1d9800a82071ccc1e08607003d028e128805a813f0d8c081856080e31d9c3b94035800e00d40388737013e0ffc162888b0a8600b43f64071806a028c38487370e5a001c33f8129058a01c2081c6110015033639984f50072175c1c0891d006e207405283908147001c01a809f83921cdc14c82fa806b00e407d85f9000e0b8c04f83ff01461c2404180cd006a1ca2078c73309ea00e42b487ff039627ca01ac2c5111600d407940cd800e00e42eb8177021a01ae08e806a81470b8c066826f066a1ccc29b80390bf21fec443842b08461c2439984f5121e03c401c85d701061adc0e18959026e15b42b3878d01460a12066c7090e6614dc27a8039121e1fec44380f1010616bc394409f81f61ccc29b80390bf2001c27a81190e12020c396809f025617cc01b85d7019a19fc05081030285054e11a8674828709bc17182c504ca1adc146856d033a0e1a095c0fb02321c2404182e30e5200e4003873309ea043429b890f0e5a00dc2fc85d700d61a9c05082750e5e21441f983b1054d046607d80070e6614dc01c87fb110e03c4384867f0e59007e1e0816d003e080a025c6550eb100d6016826a800f001c38d402d8b96184c5744007806a001c016804b02321cac213812196362a0a08cc0390096003c3a880950c0a026c0068a8300720d2c3f781ed04b60a242af82a9024208fc126885701d7018c02d404b852a012c01c8733144e03ac56d87e6805b00b40038035023200e42c786150cba1ccc29b84ed0bae0ffc3fd83b90ad2136439582ab01e5046601c802d01b7003c395402d82d600d439980db0a6e00e417180070ff6221c38480830e5200b408e84d9038603ca06dc0070b361ce2003c035000e046409580390e56036c394809f0c9a052a095c0390802003c3a8834b119a0ecc0b64119806a001c07d809f0415001e01a80390e66001c00785370ff60aac04f810189b203ca003c0070e5603ee5a9873881a707a452e82d713da0a82016c7330072175c27685370bf212042b489fd082223ba003c0350e121cac3968083013e05ac26c872901e61ccc29b84ed0072221c2fc881101e210ac21180cb01a204ac0528033005a001c0dd89a911d624d40b98524813f1cb439980390bf220c404f872e80e70a645b440358e361cdc01c8733049e175c0398401006a145402581db170a0c8c184831701a62aa43db40d38902136c3e481851042078201ac0fb00e61cdc12a81430c9a034c08080390bf2109c39782b70069040601c814b084d034e01c85d701a610c442882b70e51034e1d8840101a622c207dc0db00e7095401c81190e6e093c2728073066a0e7428a80fb02a61cac08081598e121cbc394839f056e0cea0a9c515073a0cd4127840f0e56040601c873309b612042eb85f90e52253415b8ac50ac615bc2d2852f0c321274349840b06de2d9207dc73700e614541ff839d02321c24127825509ca09bc07d81430e5e040426c80f3010600e4576813915d61e8c2d58413057608ec050806d019d050e08c872a820300e42eb85f90e66120426d8333069a0c243e4849d0a5e14d429e85a50ac62b1425e863102e210f414181ac81f71ccc20784db090217d41e1851507fe0e7419a80390e12175c12784e50e56017407d80390e662bb43fd89b513ca047c29786cf0b4a1b142b183de81f70404158888b01f60c8c25f819d051a234c05f800d031e060a080c0390bae17e456286350ac610c423a8153036a05ba07dc3ff13ae0d34222831280e7046412a873709ca03ec0398143026a1c22039c0730be2142c1d883f30072175c2fc84d90e561ca44a682b708622b1445885630142275457184cc80e700e4384833107620fcc2fc872b0e52253415b843115d601cc458801f0f4e257c08041438a160cbc01c87090e5e1cac39482b712ad03ee01c811904aa175c39b824f09ca03ec0dc8143065e2c245a185c90ba2158c56282b1142e2cf20a1c50b049e0fcc0dc80390bae17e439584d911a6056400640fb8e1203ec09ac72f0e66136c01c85d7090202342fc872b0e5a066419285b10ade04d41a488870c3a14f40ca862f0c52) (q (ReplayFast.packedGroup 6 0x175c2f98031004e1c240388617010a0b94044872f07ee29b405d872d07d6017a044c007153600e2042c0390bf2001c3f18b710e5e10c41d883f710c5009e01c800707de051c038861708c610d401382b9045625da038c0390e66001c49989b312d21a42018c00504de00c402bc4270e3500c6003804700721c2439985d70002014429b87370a7a14d4297865f0e3627240188563158a05244d68413002302841f64005800200e40028615001e03ba002c071007200040288007000a015c3844005800a01c4023800100a200e42eb88870e520adc008856f158901c6399800509b6000402885350a7a01c4077872900720ebc0038733056e236c51488d90b9e2592038c6d10e66000402885350a6e001401c85f9000e031c1f7804703321ca415b801109ee0874552823a808f000407740058072000402885f9000e00140778047110e01c42ba870880e300e400387290006253421889ef009d011e368800100a21ccc29e85350a6e00e42eb800701de17e40638729056e08743108aad1275001602380050e1200e40008051000e015e2ba8886800b011c00080510072001c32f85d7018e0fbc443841f084a00140a3871b0e520adc27b821d158a1a242b180570ede2a6202bc0c7000e00e439b824f0a16028c196810f0475001600080050e79011e00080510072001c32f87330a6e1cdc02386d080a300e40078750808f14bc00087330a6a14f4023871b0e6613cc01c85f9000e175c4e48563158a195c58681490d9e1b141958a0b042226b439e40478a5e1c6c018c0390bae001c4e485630cae2814016c431009d00ae44680d68003000430480da8003000439c40278e6600e42eb80070bf2186429e83ef166e293c46b87ac8003009c01686d1000e0fbc17180890da2001c1f780390bae1ccc171826f00e2073c39b82530bf2107c212808b0cca19ec0008851145e00ac028803116ca00dc51f87ad14fe011a018c007084a107c399848109ea1f240c281870f1a1274042852f040a07f402b81ed001900ae399800709ea0fbc015891d147e00c2000c26f000e00e421b845b0e5e17d4000408b800e109420f8733090200e42eb85f90a6a27942b78aa7158a083404540018072001c21d843707de19b4332835d0d1a1aec34f80010cfe00e400384370e5e10c439984810bae13d41f789650e5a0c3c25f86030f9206940e68a4480e300e42eb8733000e17e41f78071001618645278b370a7a02945868a2f06b22322052c0390e66001c27a83ef086210dc21a804f0d9e00dc1ea86c5132e074a038c0390bae1ccc00385f9083e1094038853513ca021c4288a2f01171ccc00384f507de0ab435580f10d6a00dc51f82c0810f00e40038431086e116c33f804e80e3001c212841f0072175c39985f90cda1b3c35886c500e229cc156881080e300e40038431086e11641958927009f1cbc5aa872c8003000401586f4805b009c36880c70e360a3c162804f0981009e39c8729000e1b4403883ef05c6009c0168011011100b639984db090200e42fc85d70a6a27942b78aa70ffe1a4c25e817903160ab434c86b08023001c212841f0e66120401c85f907de175c36786dd0d7e1b14043808b0b7e0984131866913d61ccc26d8039000e000c1f7832709ae09cc3e48011019d009e17186d100e200b401c80070e6617e41f785d7019a107c212802709e6001429a8a7308b6032c08e872c8117022c06540058e66009c2798007019a107c2128039000617e41f787fb055a1abc35886ad0d661afc34b866d0906001404384d701a2128a043c0070072051422d8086800b00e42eb8733061e128c0c5800502ea1a1c2df4027805a001c066841f084a00e439980030bf20fbc2eb80fb0a6a185c53986cf08b61afc362832b004e135c5058210804f1b54350869d000e00e42eb85f90e6629cc1f780a5004e16ec25080d180220342013c0390bae009c15e8a0d1589009e01c80070e6613dc1f78691004e0342052c039000e1ccc2fc85d7014a062c00281750d05029601c87330bae128457785bb090a02940fc81af057a09ea07dc039000e13dc00185d70ff60ab435786b10d5a03c4362866d0656282c34289110ae22b12078c7330d5e1ac435f866d090624e424f8017061d033600383ef011100b601c80070e6617e41f785d709da14dc40880c9018200b2038c7290072175c3688733000e13d41f782e3000601c40d384df09a2233c0fc845f0ade02240c3841f084a1e32038c2e30da201c401c800709ee000c1f780f311ae1cbc13580cd0c26115439640e18e6624d4331849c80cb05440af88390f8e01940f480ff0401035e003838907d61ccc1a2837706560c2c4b14089807217e400385d70e6618744438a4f055a14f435886ad011219b2038c733000e00e42fc84f50a6e2044060890f0bfa01c2020c71b0e5e01043964089886a0fc2038ca3500721ccc35181e70cd900d6128883901c21f1c0f9402d855a1ccc01c86af0d621a5c336848311da24e42b38525002e0ce2005c00b0071007e2b18242801717e44428732800f01c45418007006a00e439984f501ae072403885f90c2a002c384801f07ba0fcc1ff829b0e5e04d43968037011200b439482b7015a20f447c86d30236033c13182e90ce100b609280f2803f01c400380d70e120224016872d01e619fc08c81ed05d2) (ReplayFast.packedGroup 6 0x1544456872f14ca14e41b285f10775004e06381c905320b8c018873700260b54489872905c617e40868039007b1cb401b802d0d4e1cba016c3f3076222dc3f7802c80730234035401392261ca4046801300661cb401b881b071224b401c86a70079010616c83b514ca003201ec32b11761b140a286eb020d00e60d1822d159d00ce00085eb12261ca404680c70392122c4058505023a05f450783230f4a05544dd89bd0872083c161401389f602342fc80c9021a000c27b80c10e5e001c396881b002622ec299815280631ca4015800f0cb2029a015c0010916140c03085eb0afe193c0ea86e9099a132c31d806304ba0e840e0832f08a21562007c0010916140c03080030e5e0ec42f888ad06ca184c05880f28017002c007802b0062000417385eb09161ca438d808d1226141c404860f05961fbc0b3863f0baa1cbc21883a9114d00c600084290e360e6c1d6872c805700c4000848b0e521c6c046802b0a0e202436387fb03861fbc056802d0e5d00c6214802b8002122c38d85070d8e221a007c00b0e52003c0158163018e01e2015c5eb07de000438d83ad0021003e007802a805b000424583f315822a5a015c16300021c6c5a781f505b1009e000851f05b22d5a007c3ef0006003c39785f10023000438d84a70e59003e003872e80171cdc0008551169e1c6a003c8910001001624c8001800a001c01c800114ea003a002c72b001600140088b2d0e7100463998291000e00e42eb80010bf210a40b2829f0e5e0f8421b8b79110e0e9429a853d0431002e39580050016004401380390e661ca450f86e30e6d009e01c80070e52000c39783b10be21ea412240118016001400380390e66154c3948a1f0e360044001873704961cbc1fb820b047227cc3168335033a0ac428b81e301b2048a005c005000e00e400087330e7210a401383eb07c21cb43978729001613d444385350a7a00ac46d84df034e2594193857314521b2415f8673027e119403a806e80170004003842900161cdc129872d0aa61c6c06a89aa804f001439c8001000e10a400580390bf2175c39980270392221c5278b370a5e14f439487370062094c46d84df0ae600cc19a802d0a3204fc06f808e8067001c01c85d712ca0862018c7330002001c2148039110e14f42fc85d7166e293c27a872900061cbc1d883f70be2017c050802b0e5a1b94218843507a212a436e8323108a0fe448881a3023500ae00380810071009e0028001000e1ca439c80110852002c3998001000e10a401c88870a7a17e42eb85530212293c001872f0e361cdc013802b005a04a409f80f905622ab456285730f5900b63998001000e10a401c88870a7a175c52784210f2a11a436e838b11c6244404f402b8e66120400380390bae1cb410c82cd12ca2082013c3f7000e00e42eb858109b217c400680b700bd004639984f309b6001c01c86bd0081001639580050e12004400383ef0e6600e4000813b12b213d42108a1f0e6e1dfc0e78027121e00ac4ca80870dc100ae003800102761cb407084b901961c3c39740278e6600e4003800102760fbc0e7877f0bae14bc082872d004e10dc04c859108cd009e00380390e5e28f422a40118022001405c871a800b1c240088739000a00e4003800102761ce438d8429051e221c1f183550a5e1cbc13282c50362194c2e280528023009c00880390aaa001a013c7090072001c39980270022000409d83ef0056073c50f8743034e00b456481d108bd00b600380390e66000c268402b800e000450f8829000e0fbc01c85d70e66000409d842112b200ac3a1873f0efe0f243a08437013212e42338567126a1e342c88b65030e128a015c00707de00e43998001027610844ac84f5000613dc03b810d0efe00ac2988b25050900ae3d6836b033e2c2a013c709000e00e4008872909ee009c0158a1f0b6e1cda015c73309b600e40038003143e08e439b40278072001c39480030e5e1c6c1f780010276108450f85ad03561cdc39683890efe009c2cb89a90ace00aa013c0070072000c399852f0a62189406b85f7006623aa008c7390002001c21480390e66221c29a853d0e521c243998039000e0004214800b0bf204ec1f784690f2a10842f08007000204ec2ff40058e66001c0008429001600f2000c001000e00e42aa8a830e6600b426d8481008e009c0008051000e00e43848147110e107c2128693093a00c44f7802d0002014401c8005008e1c240038147004e0fbc443841f084a1ccc26d86930902127401883350662269c2fc8199002201c458684670ade0e2c4d64071866a0cc43998039000e0fbc21884370c5e1cbc22083b10bea0f6c19b8a44802300e438480510bf2001c3f1821d16e21cbc218843b076217d41ed8011047500c63998039000e0fbc5b284d70ade1aec22086570d820c9a016ca83008e009c000805100621c240038147044200e43848733000e13d40a383ef110e109420f826d005a062415d82b90826021c08b82848063040438d402d807217e400387e3005a2dc2013c00100a2011c01880270da100c6002826f00ae000402887330a6e1cdc01880470a6a14bc01c85f9000e197c38483ef028e0664038846308d20dfc471871b104a1cb2038c733000e00e41f781470c2e24544b48a3b0d2100c6023800100a21ccc29e85350a6e00e42fc8005000e)))) (q (q (ReplayFast.packedGroup 6 0x2a0c01ac03f006a001c45980030e721c6c394872d0e1200ec50189a50ae629e201ac299006a090412980e708ae2c7a01ac0e90026019401a403f800607242ef800705c61ce4394872d020e17e4273803f0b1e15a41c488a1019203044d384570b3a0afc15e853304521e1c0368b1d06ee0014384403f8e6e008c12c809d052a00fc5418429110e14bc06b80cb040a014c022805a813b000c39b82590046001c0838709013a280c1bf801301ae16940fe80df01e9027639b80918046022e0018259000e004c04080d7040a00e40fe80550f2601340f04085822a1672016c02d0005001e05b800680bf0dec37c400b818a0a3c0764007800e002c054402d8e3605dc394401996de0be425740078006001c199800b005a0ffc04e801101720ed417a8019069e0e5c08183648017002c20180110122026c06a808b0929010e00182d10bde183c44a40218022011c010400b8e72001c016800b05c61dec02187090093000c4d2872f086210dc132860f0dda17bc32784b480871dec35280488017002c016800700861dec3848003002204ec501872f0e520dfc056879906a1014600184290e361ca40bb83f507621c24041873700a204ec00988590b86017a016c02d00d300441ff80d90d960f02016ca83005900561628069051e053c073865b002a115a016c02d010a03ca04fc003022a1fca042c0110cee022a030c003102627b40bf404980061ca4384871b0e5e069c01d80ad04e2283c170843904260b0a016c02d0532000c39487090e36069c00387290d4a1cbc30780fd06420904128825f0651010e147809f0016092c06b804303be0184024800d036a170c05e402d8016004406b80cb010a00b4072836480df01bc1b24035963e00d417e87c700aa0a7436b40e38cb2038a014c6590051039607281f502be05443e38110800702dc001410f85ce085a086c71b0e121cb423c8736821313fc495410787d61cb2052c613014903a622b80e88003213400040a981520002002c0050d290416406800082070efc00041018896000207fc637000103ee18c800081f30ef400040f18a720002070cb350001037e1e280008043008400040db896e000206cc5b30001035e0cb800081ab2c0c00040af800a02ba069c19b000103462ad8000819b106c00040cb9492000205dc193000102e62c98000816f1bec00040b185b20002053c26700010296058800081470604000409f8322000204ec51f0001024604880008047001401140998bb60002047c89d0001022e27580008113001429f4087891a0002042cab1000102061ec800080f32bd40004077915e0002038c83b000101be18e800080d7134c00040618f9a0002021c0430001017e3fa800080a71f640004051800a1eca027c5490001011e287800080831574000403d8636000201cc31f000100ce2558000806312b4000402d89660002013c48f0001004e2a8800080230c54000400b8a260002001c00300221ce4000800b0be6122c33582d914ca02540068193037a134c0f8836480170004395870900ba17cc24580130cd61c6c005852105b21cdc4118b570e0a13ec396809d006e06140eb84b1033a294452d81830929004639c800302ca000400885f30916009a015c2e70c1a0f92013c00104ca183c335852700821752008c01100560004013872d0e12255438d85f309160b14445802d065e034c2c584d5033a117c0c2866b05b22b82016c001076214b41f98aaa80571c2404180110e6e00ac39683891406000413280f3032606f40c1402b800217cc2458b570cd60b62008c95500171c6c2f980010a06020c384848b12861544163872d0faa061401b84ff0612117c1a1819d1691000e39c800b0e121ca4015872b0006004401681210e6d00b6277817a802300c439685eb0e560fac008802d03de1cda016c0010bd6122c28185510afe0b1c030821509990046000872d07d607244cf80110e6d000e000872b056e000c2008a59013602541558ac104d60032015c02d006200ac200816905ce00cc01c80010bd6122c00782d914ca00f40c984950baa2034093403d8002122c25881d9149a11bc263849080670004283819704960a540f286f7060900ae00080310e5a17ac24580330e3600ac39b84fb07d60e2401e8a830002173421484610fde0b2c2188a6510ee191201ec0010bd6122c30782cb0baa096c1d9804080630004018880a806700040e4823d133e1cb439b83eb002100b63948003006600b401cc09b0fdd00ce00080318326289a016c001004e1ca4018803915061cb4489871b0e6e00b4397810d0f96100401984090766289c1e0853914a214bc12d888702a60ac421589c7153100ce000848b05b212c40ec8a4d0002122c532853906a6294424a84c50ba9000e000848b00061cbc04d87ef152e184c52884eb144d00c6000819704960a5440c81b3144d002e0058738801f183422383b3055d002e005800109161cac02e800f0bd6183c2ea83b50766148416c800d0462134c1b2400f818e1cac39480130e36052c155803d056e087400788228027000424585071012095c5a784d9001a17ac33c82d88017002c1718729002600c439b8033007b009c01e40338e52023421489a5073610c4396804f000600ca018c729039200ac018803980021964281855104a60d6c2d140318002122c28180610006) (ReplayFast.packedGroup 6 0x1c384865f00160a6c00b8afb00ba002402485f5076201dc079806b014a0d92004c0130011002e001858f0046004c043808101ae093c03c803d01be168c1d380630b19001e003873909ca001c39c870b002d001e0018709000e0404046872d09ce002c00c872f064a005c39482b71375006600185f907e6005c394894d0e360adc218838e8017000c0028709000e040439684e7052e002c3978015800602040298309004a0f9a005c00700060ec41f98101066203340614007800a185414b865f000e005c00a800b0d49005e002872a802b000c384872d0eae0fbc2fc81470e52253438d8a6f0076173c2b783ca8017001414b86150cbe001c00980510013011c01380f2800f000c2c7802300f2021c040824f06ea01ea002c005002a0a2c0018015000a002c01580090b1e001c05884dd0e36146c0018709000e1cb427080190bb20b9c19886ff0e5e0c942b2856b124e04241c68383061202ac01984310b921bb2005c0030012001c00280150032176417383310e5a1c2439486ff0e5e0c9405689bb02aa005c3154009800e001400a8009003a17bc00587590e2619fc094810e801717bc16882e7001500760038005002a0024173801b80061cb438487370e52069c50e833f15921cbc381822903421ba200cc00306621bfc386400b85ba150a004c0030e6e001400a82e7000e1cb438d808309ce008c12c80db0dd2002c004401785620c42004c0050012013200ac005002a005c00c800304aa15a40e48b5300bd006600b8015000a00640e4837b0059006600185f902d2176439b82530032007420240198006004c32c87290f22189c16480190075005e00180150392001400380170052163c28d8003000e1c2404684e90ad207242ec833105c62d4c3ad86f9003602bc2fa881d01420b14051817f07b617dc300401b800600dc2b483251696006c4d085650ad62b1a014c005000e012c5a987730e1219640e4867f0252143407140178006005400385f9002e00a4477843d087e000c1e1870d09d217643968709064a268449385650ad61a041c186dc8053000c003801707861c3400a80050e5a1c2439b8325124e0dfc0018659000e004c12985a70ac6081a00bc003002a07242fc801711de10c4003800506621cbc24d802c803f21d41b8401d8026196415882cf0f8218cc00cc3a3003d005e39780050e6e19643848083000e1cb400a81c904a600742fa801705622da400986590f2209940948019030a0a4a00bc0030bea001c2fc85d90662005c31a401d800a01ca00ac005002a05a45a9801d00061c6c0178738803b1cdc0b484010051005600e8015000615a400383c30e1a1cb438d87090c5602b4394828f050100560028007003a0f0c38680030e6e001c396871b09ce002400a402f87f6048a004c00304a6004c32c80230102021c06b85a301b60c241bf83a3068e009402981e1051e1e4c11181c703fe002402d401d80060014397801d0b1e1c6c5a987390bf200bc0b484f10562048a017c003000a2d4c39c85f9000e0cc445088ef056210c41f983cd04ee0f4c4a485c1092d0076001871b0e6e139401180070662004c06687b50ac61ce42fc8b0d002f10c41e640158cb2021c1d1802308ba06343e0808a800b00141d58017000a005401f802f000e22cc00e87390e5a1c241c48a02803b000c003802f002a163c28d8017000a000c2f782d10c1e19dc0bf888b04b6018403780bf0019005600b802f0b1e00141478093002e007400a4017800a0eac001802f000a001c17187390e5a1ca41f58389002e031c01a871b106e069c27e8a83085211a4097868505861a343c782e104c610540594035800e1cb41c483eb006a10a4234812904d100d6001824b01ae0a540ad812305a6011402a81dd0f2607ea00bc003005e1764003872d07120fac39484e10b1e00143848a0303521cbc01a871b021a20dc01b81a709fa227c49681d7002e21c42e94035800600142f6802f0b1e035c125803500860104058804f0dd20892021c003040a07f402a80590a520b4c05a4035800600142f6802f000e1cb41c484e10b1e0cc401a852f008202c42cb86e9076e11442b1864507b60bdc16987a70dad00d6001824b01ae17b40038133040a07f4179805500b214a4374864508a2114c0f58364805f00bc00283aa805f00140178035003a00fe1488042806b00bc00287370c9e1ca4124855300f900be00388b3000a00bc2f780350e721cdc384864f134a10c40984035800a00bc2f780670e6d00be00388b3000a00fc39c87370e121ca4501864f005e004c01a403f800a00fa026c0dd01220a6201fc7290e721cdc384802f01221c6a01ac37f01c21c6a00dc0030e6216e41e34005816e00d4026801b000e00fc00184e30b1e177c39c872d0e12020c38d810d0bf20e2406488ef0876030404f88370a66001201fc035007e0136001800705220cc44f0804980061cb45bc872e807f006c01a80070e5a1c2438d8737006e1ce438480830092004c01f40498006001c19889a50276012421880cf076217d413f4027804e02ec018403f81e203ca00dc01b000e00d400e88b3051e163c22b80070e721cb4384838914060c3200dc007006a007414787370046096400d800301ae0204029801301be00e4026858d14d500d605b8035007e1ce43528429110e14bc0788244807f)) (q (ReplayFast.packedGroup 4 0x2a0c214801702820aac17686e105e2187c11b822f0b2a14ec29980f704361034085884b0866110a004c0eb03fd00160038737000a00840834005800e001454180090e5610a40a082ab10662a742f284690f2a26cc30e89b70456044c1b685fb0f5900260038a83000a1cdc00482ab0852050454f82f108d201d410482470f29002638e80070046004c040802700721eda003c0070012055c384801700320aac09c808305e22bac104800b121a04f2005c0050006005c00c808315d60ac400480070e6e0404277814d0e5a01fc397800b0e360a6c143801a8013002400c801715f61c22005c003000a139c00582970029006604b8007800e1cdc00180190e12005c09c898f016e1ce409e82bb13f900660018005016e001c38487370e7217e400c829b11de10c400e806906621cb4016849b05021cba00ec00500061cdc2b484e107de03bc41180850e35006600180b70e7217e40038737002e25cc39480ff01e5001e0038009816e1ce2003c0050006001c2c787090bf200240808331011a1cb427380190536005c0cc871b006e0074397832506ce0f9c493843f06d224141ca401d8bea007a00cc7090012001c005c0030b1e008c080872d09ce0cc40098081019a035c1278027061200e4018800d08fe0dcc39783e7156a2be2004c0050c2a) (q (ReplayFast.packedGroup 3 0xc04a809b001a002c00b8009046613a40008a8315da1ce41788b1b0fde02ec0968729013204f41d78007000a100408285ef001e049c0534009800e000c5418017000a1cdc2728aed02020cc400584e9012a026c2ec8255001a1cb4004872913c21cbc192800700062a0c4da80130176022407c85f70bf20052004c0070006026c00587ef012a00340e48a8304de004c05d81ed00d6023c0e281f70011002e05b80071506005c00c8aed0e7222e40054019800e025404d87370e36008c0068013004d00562f780a68023001c068801101a603ec03887b6800b02dc00287388017015c0034005800e000c00285d909c2) (ReplayFast.packedGroup 0 0x1c00581c90012163c04a809b001a000400180d10022146c0134001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470868 : (runProg 6 (evenMask 217) (s2470868,get4 s2470868 0) p2470868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h58 h60 h64 h74 h90 h93 h94 h106 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470868 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u86 Z1126 86) u94 94),(R u106 Z2262 106),(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),Z1384,(R u57 Z2490 57),Z3384⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1655 u94 94),Z2670,Z3854⟩,⟨(R u65 Z856 65),Z2022,Z2839,(R u65 Z856 65)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u71 Z1172 71),Z2333,(R (R Z3205 u110 110) u122 122)⟩,⟨Z493,(R (R u93 Z1494 93) u94 94),(R (R Z2565 u58 58) u178 178),Z3506⟩,⟨(R u71 Z745 71),(R Z1761 u97 97),(R u37 Z2712 37),Z3993⟩,⟨Z921,Z2056,Z2906,Z921⟩⟩,⟨⟨Z182,(R u86 Z1210 86),(R Z2404 u39 39),Z3261⟩,⟨Z538,(R Z1574 u29 29),(R Z2619 u179 179),Z3642⟩,⟨Z774,(R Z1840 u164 164),Z2780,Z4042⟩,⟨(R Z964 u67 67),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 Z2935 121),(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1250 57),(R (R Z2456 u64 64) u176 176),(R Z3315 u124 124)⟩,⟨(R u93 Z628 93),Z1604,(R u60 Z2652 60),Z3706⟩,⟨Z799,(R u101 Z1892 101),Z2800,Z4143⟩,⟨Z1019,(R u60 Z2229 60),(R u57 Z3011 57),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),Z2276,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u1 Z401 1),Z1391,(R u57 Z2503 57),Z3390⟩,⟨(R u7 Z716 7),Z1712,Z2679,(R (R Z3942 u26 26) u90 90)⟩,⟨Z880,Z2028,(R Z2855 u103 103),Z880⟩⟩,⟨⟨Z153,Z1182,Z2345,Z3211⟩,⟨Z499,(R (R u93 Z1498 93) u94 94),Z2579,Z3551⟩,⟨Z758,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2742 101),(R (R Z4017 u26 26) u90 90)⟩,⟨Z932,Z2064,Z2910,Z932⟩⟩,⟨⟨Z186,Z1217,Z2412,Z3293⟩,⟨Z551,(R u93 Z1582 93),Z2633,Z3651⟩,⟨Z778,Z1845,(R u86 Z2786 86),Z4067⟩,⟨Z970,(R Z2191 u171 171),(R u121 Z2939 121),Z970⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1277 121),(R (R Z2461 u64 64) u176 176),Z3321⟩,⟨(R u93 Z644 93),Z1620,(R u60 Z2656 60),Z3752⟩,⟨Z803,(R u37 Z1906 37),Z2811,Z4153⟩,⟨(R u93 (R u86 Z1051 86) 93),(R u60 Z2233 60),(R u57 Z3015 57),(R u93 (R u86 Z1051 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R Z2299 u173 173),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1426,(R u121 Z2525 121),Z3469⟩,⟨(R u7 Z723 7),(R (R Z1737 u33 33) u42 42),Z2686,Z3954⟩,⟨Z894,(R Z2033 u39 39),Z2862,Z894⟩⟩,⟨⟨Z158,Z1199,Z2382,(R (R Z3232 u64 64) u191 191)⟩,⟨Z512,Z1553,(R Z2592 u122 122),Z3602⟩,⟨Z764,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2754,(R (R Z4027 u26 26) u90 90)⟩,⟨Z945,(R u121 (R u106 Z2093 106) 121),(R u57 Z2922 57),Z945⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u86 Z1222 86),Z2420,Z3300⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1586,Z2644,Z3666⟩,⟨Z787,Z1867,(R u86 Z2792 86),Z4077⟩,⟨Z982,Z2217,(R u121 Z2943 121),Z982⟩⟩,⟨⟨(R u7 Z342 7),Z1353,Z2470,Z3327⟩,⟨Z668,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2660,Z3757⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2821,Z4161⟩,⟨(R u93 Z1067 93),(R u60 Z2243 60),(R u121 Z3039 121),(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u71 Z1165 71),(R u101 Z2320 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z479 74) 106),(R (R Z1444 u90 90) u124 124),Z2541,Z3493⟩,⟨(R u71 Z736 71),Z1754,(R Z2697 u124 124),Z3968⟩,⟨Z906,Z2051,(R (R Z2881 u64 64) u184 184),Z906⟩⟩,⟨⟨(R Z162 u3 3),(R Z1203 u22 22),Z2389,(R (R Z3236 u64 64) u191 191)⟩,⟨Z525,Z1562,Z2613,Z3613⟩,⟨Z770,Z1824,Z2765,(R (R Z4032 u26 26) u90 90)⟩,⟨Z952,(R u121 Z2106 121),(R u57 Z2926 57),Z952⟩⟩,⟨⟨(R u86 Z293 86),Z1226,Z2437,Z3310⟩,⟨(R u74 Z583 74),(R u93 Z1591 93),Z2648,Z3690⟩,⟨Z794,(R u37 Z1876 37),Z2796,Z4110⟩,⟨(R (R Z996 u28 28) u148 148),Z2221,(R u60 (R u57 Z3001 57) 60),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1363 u28 28) u155 155),(R Z2485 u110 110),Z3359⟩,⟨(R (R Z677 u10 10) u142 142),Z1649,(R u60 Z2664 60),Z3821⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R Z2832 u39 39),(R u1 Z823 1)⟩,⟨(R u86 Z1121 86),Z2254,(R u57 Z3106 57),(R u86 Z1121 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R u86 Z1127 86) u94 94),(R u106 Z2264 106),(R u121 Z3132 121)⟩,⟨Z386,Z1388,(R u57 Z2493 57),Z3385⟩,⟨(R u7 Z710 7),(R Z1656 u94 94),Z2674,Z3866⟩,⟨Z859,Z2023,Z2841,Z859⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u71 Z1174 71),Z2339,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z494,(R (R u93 Z1495 93) u94 94),(R (R Z2566 u58 58) u178 178),Z3522⟩,⟨(R u71 Z746 71),Z1765,(R u37 Z2716 37),Z3994⟩,⟨Z922,Z2057,Z2907,Z922⟩⟩,⟨⟨Z183,(R u86 Z1212 86),(R Z2408 u39 39),Z3262⟩,⟨(R Z540 u67 67),(R Z1577 u29 29),Z2621,Z3644⟩,⟨Z775,(R Z1842 u164 164),Z2781,Z4046⟩,⟨(R Z966 u67 67),Z2170,(R u121 Z2936 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),(R (R Z2458 u64 64) u176 176),Z3317⟩,⟨(R u93 Z631 93),Z1606,Z2653,Z3743⟩,⟨Z800,(R u101 Z1901 101),Z2806,Z4145⟩,⟨Z1021,Z2230,(R u57 Z3012 57),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨(R u1 Z402 1),Z1392,(R u121 Z2516 121),Z3424⟩,⟨(R u7 Z719 7),Z1724,Z2680,Z3945⟩,⟨(R (R Z885 u22 22) u26 26),Z2029,(R Z2856 u103 103),(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z155,Z1187,Z2349,Z3225⟩,⟨Z500,Z1516,(R Z2588 u122 122),Z3598⟩,⟨Z759,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2745 101),(R (R Z4019 u26 26) u90 90)⟩,⟨Z935,(R u57 Z2076 57),Z2911,Z935⟩⟩,⟨⟨Z187,(R u86 Z1219 86),Z2414,Z3294⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u93 Z1583 93),Z2641,Z3661⟩,⟨Z779,Z1852,(R u86 Z2788 86),Z4071⟩,⟨Z971,(R Z2193 u171 171),(R u121 Z2940 121),Z971⟩⟩,⟨⟨(R u7 Z339 7),(R u121 (R u93 Z1279 93) 121),Z2466,Z3322⟩,⟨(R Z647 u69 69),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2657,Z3753⟩,⟨Z804,(R u37 Z1907 37),Z2813,Z4154⟩,⟨(R u86 Z1053 86),(R u60 Z2240 60),(R u121 Z3036 121),(R u86 Z1053 86)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),(R u101 Z2313 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u65 Z424 65),Z1428,(R u121 Z2529 121),Z3488⟩,⟨(R u7 Z725 7),(R u106 Z1749 106),Z2689,Z3956⟩,⟨(R u86 Z897 86),(R Z2034 u39 39),Z2863,(R u86 Z897 86)⟩⟩,⟨⟨Z159,Z1200,Z2383,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z515 u3 3),Z1558,(R Z2593 u122 122),Z3604⟩,⟨Z765,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2755,(R (R Z4028 u26 26) u90 90)⟩,⟨Z947,(R u121 (R u106 Z2096 106) 121),(R u57 Z2923 57),Z947⟩⟩,⟨⟨(R u86 Z285 86),(R u86 Z1223 86),Z2427,Z3304⟩,⟨(R u74 Z573 74),Z1588,Z2645,Z3668⟩,⟨Z788,Z1868,Z2793,Z4106⟩,⟨(R (R Z992 u28 28) u148 148),Z2218,(R u121 Z2944 121),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z343 7),Z1355,(R Z2482 u110 110),Z3328⟩,⟨(R (R Z673 u10 10) u142 142),Z1639,(R u60 Z2661 60),Z3795⟩,⟨(R u1 Z817 1),(R u37 Z1913 37),Z2824,Z4163⟩,⟨(R u86 Z1105 86),(R u106 Z2250 106),(R u121 Z3040 121),(R u86 Z1105 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1167 71),(R u101 Z2322 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z481 74) 106),(R (R Z1446 u90 90) u124 124),Z2560,Z3495⟩,⟨(R u71 Z739 71),(R u106 Z1755 106),(R Z2698 u124 124),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u86 Z909 86),Z2053,(R (R Z2883 u64 64) u184 184),(R u86 Z909 86)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1205 u22 22),Z2392,Z3258⟩,⟨Z529,Z1563,(R Z2615 u179 179),Z3632⟩,⟨Z771,Z1825,Z2767,(R (R Z4033 u26 26) u90 90)⟩,⟨Z956,(R u121 Z2109 121),(R u57 Z2927 57),Z956⟩⟩,⟨⟨(R Z295 u69 69),Z1227,Z2439,(R Z3311 u124 124)⟩,⟨Z597,(R u93 Z1592 93),(R u60 Z2649 60),Z3696⟩,⟨Z796,(R u37 Z1885 37),(R u86 Z2797 86),Z4112⟩,⟨Z1002,Z2222,(R u60 (R u57 Z3002 57) 60),Z1002⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1364 u28 28) u155 155),Z2486,Z3372⟩,⟨(R (R Z678 u10 10) u142 142),Z1652,(R u60 Z2665 60),Z3823⟩,⟨(R Z833 u145 145),(R u101 Z1938 101),Z2833,(R Z833 u145 145)⟩,⟨(R (R u86 Z1123 86) u94 94),Z2256,(R u57 Z3110 57),(R (R u86 Z1123 86) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u86 Z1128 86) u94 94),Z2267,(R u121 Z3136 121)⟩,⟨Z387,Z1389,(R u57 Z2497 57),Z3386⟩,⟨(R u7 Z713 7),Z1657,Z2676,Z3868⟩,⟨Z864,Z2025,Z2843,Z864⟩⟩,⟨⟨Z141,(R u71 Z1175 71),Z2343,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z496,(R (R u93 Z1496 93) u94 94),(R (R Z2567 u58 58) u178 178),Z3545⟩,⟨(R u71 Z748 71),Z1773,(R Z2722 u181 181),Z3995⟩,⟨Z924,(R Z2058 u103 103),Z2908,Z924⟩⟩,⟨⟨Z184,Z1213,Z2409,Z3263⟩,⟨(R Z541 u67 67),(R u93 Z1580 93),Z2625,Z3645⟩,⟨Z776,(R Z1843 u164 164),(R u86 Z2783 86),Z4048⟩,⟨(R Z968 u67 67),Z2185,(R u121 Z2937 121),(R Z968 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 (R u93 Z1274 93) 121),(R (R Z2459 u64 64) u176 176),Z3318⟩,⟨(R u93 Z635 93),Z1609,Z2654,Z3746⟩,⟨Z801,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2807,Z4146⟩,⟨Z1022,(R u60 Z2231 60),(R u57 Z3013 57),Z1022⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1143 7),(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1393,(R u121 Z2519 121),Z3427⟩,⟨(R u7 Z720 7),Z1728,Z2683,Z3948⟩,⟨(R (R Z889 u22 22) u26 26),Z2030,(R Z2858 u103 103),(R (R Z889 u22 22) u26 26)⟩⟩,⟨⟨Z156,Z1189,(R Z2351 u42 42),Z3226⟩,⟨Z503,(R (R (R Z1521 u22 22) u26 26) u29 29),(R Z2589 u122 122),Z3599⟩,⟨Z761,Z1799,Z2748,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z938 u3 3),(R u57 Z2080 57),(R u57 Z2919 57),(R Z938 u3 3)⟩⟩,⟨⟨(R Z189 u67 67),(R u86 Z1220 86),Z2415,Z3298⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1584,Z2642,Z3663⟩,⟨Z780,Z1865,Z2790,Z4073⟩,⟨Z973,(R Z2194 u171 171),(R u121 Z2941 121),Z973⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u93 Z1280 93) 121),Z2467,Z3324⟩,⟨Z652,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3754⟩,⟨Z805,(R u37 Z1908 37),Z2815,Z4157⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2241,(R u121 Z3037 121),(R u93 (R u86 Z1054 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1161 71),(R u101 Z2316 101),Z3158⟩,⟨(R u106 (R u74 Z470 74) 106),Z1437,(R u121 Z2532 121),Z3489⟩,⟨(R Z728 u143 143),(R u106 Z1752 106),Z2692,(R (R Z3962 u26 26) u90 90)⟩,⟨(R u86 Z902 86),(R Z2035 u39 39),Z2875,(R u86 Z902 86)⟩⟩,⟨⟨Z160,Z1201,Z2385,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z519 u3 3),Z1559,Z2594,Z3606⟩,⟨Z768,Z1818,Z2758,(R (R Z4029 u26 26) u90 90)⟩,⟨Z948,(R u121 (R u106 Z2100 106) 121),(R u57 Z2924 57),Z948⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1224 86),(R Z2432 u103 103),Z3305⟩,⟨Z577,Z1589,Z2646,Z3670⟩,⟨Z790,Z1869,(R u86 Z2794 86),Z4108⟩,⟨(R (R Z994 u28 28) u148 148),Z2219,(R (R u121 Z2945 121) u122 122),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),Z1358,(R Z2483 u110 110),Z3351⟩,⟨(R (R Z674 u10 10) u142 142),Z1641,(R u60 Z2662 60),Z3816⟩,⟨(R u1 Z819 1),(R u101 Z1932 101),(R Z2829 u39 39),Z4167⟩,⟨(R u86 Z1112 86),(R u106 Z2251 106),(R u121 Z3041 121),(R u86 Z1112 86)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u71 Z1169 71),(R Z2325 u110 110),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z484 74) 106),(R u93 Z1487 93),(R (R Z2562 u58 58) u178 178),Z3496⟩,⟨(R u71 Z740 71),Z1757,(R Z2699 u124 124),Z3984⟩,⟨Z917,Z2054,(R (R Z2884 u64 64) u184 184),Z917⟩⟩,⟨⟨Z179,(R Z1206 u22 22),Z2394,Z3259⟩,⟨Z531,Z1571,(R Z2616 u179 179),Z3633⟩,⟨Z772,Z1831,Z2770,Z4035⟩,⟨Z958,(R u106 (R u74 Z2152 74) 106),(R u57 Z2928 57),Z958⟩⟩,⟨⟨(R u7 Z304 7),Z1228,Z2444,(R Z3312 u124 124)⟩,⟨Z599,(R u93 Z1594 93),Z2650,Z3701⟩,⟨Z797,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u86 Z2798 86),Z4113⟩,⟨Z1017,Z2223,(R u60 (R u57 Z3003 57) 60),Z1017⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1365 u28 28) u155 155),(R Z2487 u110 110),Z3373⟩,⟨(R u74 Z679 74),(R Z1653 u94 94),Z2666,Z3824⟩,⟨(R u65 Z840 65),(R Z1957 u110 110),Z2834,(R u65 Z840 65)⟩,⟨(R (R u86 Z1124 86) u94 94),Z2258,(R u57 Z3111 57),(R (R u86 Z1124 86) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1135 7),(R Z2274 u124 124),(R u121 Z3137 121)⟩,⟨(R u1 Z398 1),Z1390,(R u57 Z2499 57),Z3388⟩,⟨(R u7 Z714 7),(R Z1658 u94 94),Z2677,Z3940⟩,⟨Z868,Z2026,Z2850,Z868⟩⟩,⟨⟨Z152,Z1177,Z2344,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z497,(R (R u93 Z1497 93) u94 94),Z2573,Z3546⟩,⟨(R u71 Z749 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2729 101),Z3997⟩,⟨Z926,(R Z2059 u103 103),Z2909,Z926⟩⟩,⟨⟨Z185,Z1215,Z2411,Z3292⟩,⟨Z546,(R u93 Z1581 93),Z2630,Z3647⟩,⟨Z777,(R Z1844 u164 164),Z2784,Z4049⟩,⟨(R Z969 u67 67),Z2188,(R u121 Z2938 121),(R Z969 u67 67)⟩⟩,⟨⟨Z334,(R u121 Z1276 121),(R (R Z2460 u64 64) u176 176),Z3319⟩,⟨(R u93 Z641 93),Z1614,(R u60 Z2655 60),Z3749⟩,⟨Z802,Z1905,Z2808,Z4149⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2232,(R u57 Z3014 57),(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1146 7),(R u37 Z2291 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1425,(R u121 Z2523 121),Z3443⟩,⟨(R u7 Z722 7),(R (R Z1734 u33 33) u42 42),Z2685,Z3952⟩,⟨(R u86 Z891 86),Z2031,Z2859,(R u86 Z891 86)⟩⟩,⟨⟨Z157,Z1191,(R Z2354 u42 42),Z3231⟩,⟨Z509,(R (R (R Z1522 u22 22) u26 26) u29 29),(R Z2591 u122 122),Z3601⟩,⟨Z762,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753,(R (R Z4026 u26 26) u90 90)⟩,⟨(R Z940 u3 3),(R (R Z2086 u33 33) u42 42),(R u57 Z2920 57),(R Z940 u3 3)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u86 Z1221 86),Z2418,Z3299⟩,⟨(R (R Z571 u28 28) u140 140),Z1585,Z2643,Z3665⟩,⟨Z782,Z1866,Z2791,Z4075⟩,⟨Z976,(R Z2195 u171 171),(R u121 Z2942 121),Z976⟩⟩,⟨⟨(R u7 Z341 7),Z1341,Z2469,Z3325⟩,⟨Z655,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2659,Z3756⟩,⟨Z811,(R u37 Z1910 37),Z2817,Z4158⟩,⟨(R u93 (R u86 Z1058 86) 93),(R u60 Z2242 60),(R u121 Z3038 121),(R u93 (R u86 Z1058 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1163 71),(R u101 Z2317 101),Z3178⟩,⟨(R u106 (R u74 Z473 74) 106),(R (R Z1443 u90 90) u124 124),(R Z2537 u97 97),Z3491⟩,⟨(R u71 Z733 71),(R u106 Z1753 106),(R Z2694 u124 124),Z3965⟩,⟨(R u86 Z903 86),Z2048,(R (R Z2880 u64 64) u184 184),(R u86 Z903 86)⟩⟩,⟨⟨Z161,Z1202,Z2388,(R (R Z3235 u64 64) u191 191)⟩,⟨Z523,Z1560,Z2606,Z3610⟩,⟨Z769,Z1822,Z2764,(R (R Z4030 u26 26) u90 90)⟩,⟨Z950,(R u121 Z2102 121),(R u57 Z2925 57),Z950⟩⟩,⟨⟨(R u86 Z290 86),Z1225,Z2435,Z3306⟩,⟨Z579,(R u93 Z1590 93),Z2647,Z3689⟩,⟨Z791,Z1870,(R u86 Z2795 86),Z4109⟩,⟨(R (R Z995 u28 28) u148 148),Z2220,(R u60 (R u57 Z3000 57) 60),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1362 u28 28) u155 155),(R Z2484 u110 110),Z3353⟩,⟨(R (R Z675 u10 10) u142 142),Z1642,Z2663,Z3820⟩,⟨(R u1 Z821 1),(R u101 Z1934 101),(R Z2830 u39 39),(R u1 Z821 1)⟩,⟨(R u86 Z1115 86),(R u106 Z2253 106),Z3105,(R u86 Z1115 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1171 71),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u74 Z487 74) u90 90),(R u93 Z1489 93),(R (R Z2563 u58 58) u178 178),Z3505⟩,⟨(R u71 Z742 71),(R u106 Z1758 106),(R u37 Z2703 37),Z3987⟩,⟨Z919,Z2055,(R (R Z2885 u64 64) u184 184),Z919⟩⟩,⟨⟨Z181,(R u86 Z1209 86),Z2401,Z3260⟩,⟨Z535,Z1572,(R Z2618 u179 179),Z3635⟩,⟨Z773,(R Z1839 u164 164),(R Z2776 u22 22),Z4038⟩,⟨Z961,(R u106 (R u74 Z2158 74) 106),(R (R (R u57 Z2929 57) u58 58) u185 185),Z961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1235,Z2450,(R Z3313 u124 124)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1595 93),Z2651,Z3703⟩,⟨Z798,(R u101 Z1891 101),(R u86 Z2799 86),Z4141⟩,⟨Z1018,Z2228,(R u57 Z3010 57),Z1018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1366 u28 28) u155 155),Z2488,Z3382⟩,⟨Z680,(R Z1654 u94 94),(R u60 Z2667 60),Z3825⟩,⟨(R u65 Z849 65),Z2011,Z2837,(R u65 Z849 65)⟩,⟨(R u86 Z1125 86),(R u106 Z2260 106),(R u57 Z3116 57),(R u86 Z1125 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470868 ok2470868)
