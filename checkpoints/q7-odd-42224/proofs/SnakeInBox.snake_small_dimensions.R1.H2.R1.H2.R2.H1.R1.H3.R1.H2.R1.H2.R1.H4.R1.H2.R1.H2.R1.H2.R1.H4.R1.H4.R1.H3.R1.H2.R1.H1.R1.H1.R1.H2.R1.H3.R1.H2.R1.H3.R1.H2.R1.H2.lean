import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2470728 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469572636) (lf 286725) (lf 286725)) (lf 15235080355) (lf 3837319124235667931144) (lf 16980484331)) (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 128105521160329) (lf 16443449493) (lf 1859763)) (node (lf 47832447049751) (lf 409636) (lf 53332690034719) (lf 140204578693311)) (node (lf 846764701413179532) (lf 106115691372703) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 6778298373) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 5436088337) (lf 138553766936676) (lf 5436088337) (lf 5436088337)) (lf 26391097933836) (lf 119311441649815) (lf 7986667575)) (node (lf 7896026205551422750854) (lf 135801968320663) (lf 140202699612375) (lf 141304224555201)) (node (lf 12819095703) (lf 4362584096) (lf 127008828350631) (lf 3342685))) (node (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (lf 10846928735012546469922) (lf 1695823) (lf 17248886993)) (node (lf 3422740499) (lf 16040452267) (lf 53332287234073) (lf 16980599003)) (node (lf 119307817394327) (lf 12819341467) (lf 141302345490641) (lf 3178765)) (node (lf 53330676293657) (lf 9445602264933595545776) (lf 7047258185) (lf 10470088732))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 22542605918217) (lf 14027432081) (lf 811059)) (node (lf 10182728842672787832836) (lf 12953460905) (lf 14967070875) (lf 1153060609606975724)) (node (lf 14698127515) (lf 1564735) (lf 15369789603) (lf 3326231)) (node (lf 123708011454621) (lf 13758931077) (lf 16040960235) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 876621) (lf 16980484301)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 8560118005452542083208) (lf 1098997070428668052) (lf 2072821)) (node (lf 87421443301523) (lf 1499191) (lf 69825364451415) (lf 9445881521099733975230)) (node (lf 6375612447) (lf 12819292335) (lf 9003074085041038983332) (lf 3244363))) (node (node (node (lf 4630683653) (lf 139649252048936) (lf 4630683653) (lf 4630683653)) (lf 92370051022980) (lf 6241755205) (lf 140203773452463)) (node (node (lf 14026940557) (lf 139654889193596) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 18143619768329) (lf 9076626847213796245654) (lf 8265145767599913156766) (lf 3187075)) (node (lf 35736342749213) (lf 106115691421873) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 909391) (lf 1153052362330144944)) (node (lf 10403094675) (lf 1450033) (lf 14564384921) (lf 2089211)) (node (lf 6789122479188201341064) (lf 16845889691) (lf 1013431976446263456) (lf 3211535)) (node (lf 87046201075363972919820304) (lf 9445602263833815416992) (lf 15638257893) (lf 1597575))) (node (node (node (lf 756688309476966532) (lf 14362001480) (lf 756688309476966532) (lf 756688309476966532)) (lf 468400752277372964) (lf 6107619411) (lf 2056437)) (node (lf 86321931657349) (lf 1466419) (lf 68725987057755) (lf 1139548161054703804)) (node (lf 981871590655615122) (lf 69823350956079) (lf 8634112179769926238370) (lf 3211559)) (node (lf 123708011454609) (lf 56630687899719) (lf 16040943787) (lf 10201194520)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 6778298403) (lf 1679555) (lf 69826438324327)) (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 1342130966160039970) (lf 52232641470487) (lf 974951)) (node (lf 118208171548823) (lf 279253416822489110) (lf 105785658228184424664121374) (lf 17249067261)) (node (lf 6375858207) (lf 17114325151) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 7315496973) (lf 16040960209)) (node (lf 11879587985) (lf 4228243495) (lf 1777753) (lf 2056315)) (node (lf 396330512580509704) (lf 106115288719513) (lf 1843297) (lf 3260675)) (node (lf 53330676293663) (lf 106115557171377) (lf 9076870067985174806694) (lf 3244399))) (node (node (node (lf 40133852274697) (lf 138551351017536) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1958095) (lf 1153051262549885104)) (node (lf 7748434236364146507923) (lf 4362477609) (lf 1794139) (lf 68727732019293)) (node (lf 7969822190145161576584) (lf 1126004373065121946) (lf 1859683) (lf 3326223)) (node (lf 106113677910169) (lf 1859779) (lf 128108541542568) (lf 14362402902))) (node (node (node (lf 86321394720901) (lf 16912449608) (lf 86321394720901) (lf 86321394720901)) (lf 92919941079177) (lf 1794259) (lf 2056439)) (node (lf 702645114753925252) (lf 3691405347) (lf 53332555702301) (lf 69826438225983)) (node (lf 144131132739452940) (lf 11732417495893667069982) (lf 486445941139456068) (lf 3195179)) (node (lf 2617548835) (lf 1035941177349128326) (lf 68726792478821) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 11274879016) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 1925327) (lf 16040943847)) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (lf 128654538793122) (lf 4353854988144777773078) (lf 8523800663)) (node (lf 118209782210711) (lf 531458844581478422) (lf 123710025195679) (lf 17249067201)) (node (lf 14966595743) (lf 1581121) (lf 4353927054535982596134) (lf 3293523))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 15906480325) (lf 16040730801)) (node (lf 1204243) (lf 12819243183) (lf 5973401673) (lf 8523833451)) (node (lf 84122774184073) (lf 105565532897432) (lf 436900846807679008) (lf 3178761)) (node (lf 53328528777233) (lf 141300197695665) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 9740205143287027277828) (lf 14362894422) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8486285992611741450374) (lf 53331750363153) (lf 1007715)) (node (lf 15944596496389) (lf 106114751783081) (lf 6376087635) (lf 68727664902236)) (node (lf 10671595675) (lf 16980123837) (lf 7181492323) (lf 3326229)) (node (lf 106113677893785) (lf 1459208065542299652) (lf 7315742763) (lf 16912539772))) (node (node (node (lf 112160656171140) (lf 15033172047) (lf 112160656171140) (lf 112160656171140)) (lf 128104447402121) (lf 14698569875) (lf 2056419)) (node (lf 30238650343447) (lf 12282388627) (lf 12839492372788972978204) (lf 572024230268092478)) (node (lf 720662262378037388) (lf 12953575599) (lf 486445941139210276) (lf 3178821)) (node (lf 11208532131) (lf 40136939708425) (lf 8389501029) (lf 92369446043676))))) (node (node (node (node (node (lf 141839281831940) (lf 10469629980) (lf 141839281831940) (lf 141839281831940)) (lf 15235113123) (lf 3837319128084159971336) (lf 139104127639781)) (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 134154915823812) (lf 1728691)) (node (lf 10256632915856673923090) (lf 409620) (lf 69825498701911) (lf 140203773386943)) (node (lf 1302559) (lf 140200686117047) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 1409392645) (lf 125355600674856) (lf 1409392645) (lf 1409392645)) (lf 6778298373) (lf 5436448837) (lf 17114718383)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 59376849469476) (lf 122609976533143) (lf 17114783975)) (node (lf 1253401) (lf 7010591510958326464662) (lf 140202699612319) (lf 17248821441)) (node (lf 14966841503) (lf 35738289045536) (lf 135805726941351) (lf 3211615))) (node (node (node (lf 1368199) (lf 12885491776) (lf 1368199) (lf 1368199)) (lf 10847144907794660253730) (lf 663631) (lf 17248886961)) (node (lf 5570224147) (lf 12819226791) (lf 6510288921) (lf 2072827)) (node (lf 119307280507017) (lf 12685041835) (lf 141302345490593) (lf 3195149)) (node (lf 53330676293649) (lf 9445602264933595545760) (lf 7047258153) (lf 11275395112))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 57727112241189) (lf 15101206673) (lf 679987)) (node (lf 86321931657363) (lf 11879653521) (lf 14698569883) (lf 9445872513900345131196)) (node (lf 10671579283) (lf 35738356211759) (lf 15772475619) (lf 3277083)) (node (lf 106113677861009) (lf 15369543813) (lf 16846266603) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 876635) (lf 139104127590605)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 8560118009301034123400) (lf 134154513055892) (lf 2007269)) (node (lf 100615582834835) (lf 34638307680279) (lf 52232909938719) (lf 9445881521099197104318)) (node (lf 4228112411) (lf 12819292319) (lf 1892455) (lf 3260747))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 125355601207458) (lf 7315497029) (lf 9372022478413690945710)) (node (lf 10805715081) (lf 4228259887) (lf 9076770979996205891734) (lf 16577781943)) (node (lf 48930482233367) (lf 9076653869361651826838) (lf 9371954918371161129118) (lf 3195139)) (node (lf 53328528793629) (lf 106115691421857) (lf 8781695141208057757862) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 123158187999296) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 1712335) (lf 1071986469257216176)) (node (lf 12013707411) (lf 3288719401) (lf 123709622509721) (lf 2056427)) (node (lf 7969714099905612644488) (lf 855787295240175770) (lf 1153045214564909216) (lf 3244303)) (node (lf 88521357631641) (lf 1614019) (lf 128108608659625) (lf 1105992))) (node (node (node (lf 1155085) (lf 15033172040) (lf 1155085) (lf 1155085)) (lf 468396903785332744) (lf 5839151123) (lf 2007267)) (node (lf 10537345173) (lf 450611) (lf 53332555816989) (lf 1153060609204256956)) (node (lf 1286173) (lf 69823350956063) (lf 1876069) (lf 3227943)) (node (lf 8265006124671624773776) (lf 1468229558850879559) (lf 16846250155) (lf 13892780056)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 335909) (lf 1794253) (lf 69826438291503)) (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452195) (lf 47834326425623) (lf 974935)) (node (lf 118209782161559) (lf 531458844581576742) (lf 105785658223678075989245982) (lf 141304359002337)) (node (lf 10805829787) (lf 140200551833775) (lf 61029808365607) (lf 3211601))) (node (node (node (lf 10000375941) (lf 13893025846) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 3984911095072614285324) (lf 16040960177)) (node (lf 14027071633) (lf 7449468967) (lf 53332287348809) (lf 8523849851)) (node (lf 396334361072549896) (lf 101717107875993) (lf 53332690051105) (lf 3285391)) (node (lf 35736342732825) (lf 141300197728441) (lf 1908841) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1712209) (lf 1007735)) (node (lf 1220629) (lf 3288670225) (lf 6376104027) (lf 68727664902236)) (node (lf 7969822190145161560200) (lf 1126003272882405530) (lf 6913040483) (lf 3178773)) (node (lf 123705863954585) (lf 1613893) (lf 1925227) (lf 15033491552))) (node (node (node (lf 112710479126669) (lf 17046683720) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402149) (lf 1728659) (lf 2023651)) (node (lf 1237015) (lf 3691405331) (lf 68725987057693) (lf 572024230805094494)) (node (lf 414348759850500108) (lf 11732696719620923834398) (lf 486445941139456036) (lf 3244351)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 7315742821) (lf 126454038577176)))) (node (node (node (node (lf 872488965) (lf 11274936360) (lf 872488965) (lf 872488965)) (lf 6778331173) (lf 1794243) (lf 17114718443)) (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 3288686629) (lf 4353827965996922093590) (lf 8523800631)) (node (lf 6715326495144419672198) (lf 135802505339063) (lf 140202833862871) (lf 141304358772929)) (node (lf 10671579287) (lf 35738356162593) (lf 4353900032388126785574) (lf 3178845))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 13758931085) (lf 17248919785)) (node (lf 1543675923) (lf 16040468655) (lf 48934106505241) (lf 8523833435)) (node (lf 101715094462613) (lf 101717040758936) (lf 436899747296051232) (lf 3211529)) (node (lf 53330676293661) (lf 141300197695649) (lf 7047274569) (lf 3187075))) (node (node (node (lf 9740205152083120300036) (lf 15033983072) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 1007699)) (node (lf 1946361877) (lf 11879702697) (lf 8255168603) (lf 8389492828)) (node (lf 120407194837147) (lf 16980091037) (lf 6913024035) (lf 3211543)) (node (lf 123705863938201) (lf 1459221259681832964) (lf 7449960547) (lf 17046757502))) (node (node (node (lf 253969) (lf 15034081376) (lf 253969) (lf 253969)) (lf 97318121808009) (lf 14564352197) (lf 2056403)) (node (lf 47830836387863) (lf 1466531) (lf 1826911) (lf 572022031244836926)) (node (lf 846764701413228692) (lf 12953575583) (lf 130307497681093) (lf 3227973)) (node (lf 11476967587) (lf 44535120437257) (lf 7315693645) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 3837319128084159954952) (lf 16980484325)) (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 118761350267028) (lf 9224480056518695862450)) (node (lf 10256777031044749778962) (lf 3355738132) (lf 53332690001951) (lf 9445881521099734106334)) (node (lf 2214846487) (lf 140200686117039) (lf 9003056068993060733092) (lf 3162443))) (node (node (node (lf 2483134469) (lf 126455112319016) (lf 2483134469) (lf 2483134469)) (lf 125905424130211) (lf 6241787981) (lf 140203773485287)) (node (node (lf 9731940489) (lf 138553901154406) (lf 9731940489) (lf 9731940489)) (lf 59376849469452) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 18143619768341) (lf 9076653869361651925158) (lf 140202699579551) (lf 1157564759124213952)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 131407143297191) (lf 3244383))) (node (node (node (lf 1630343) (lf 12885549120) (lf 1630343) (lf 1630343)) (lf 10847144912193109418018) (lf 647239) (lf 15638077617)) (node (lf 5570256915) (lf 16040452263) (lf 5973286937) (lf 17114816747)) (node (lf 101715094446217) (lf 12819259547) (lf 123709622460577) (lf 3244301)) (node (lf 87045020344130017658339344) (lf 9445602264933595480224) (lf 57731139051561) (lf 12214919222))) (node (node (node (lf 684626317392527492) (lf 647240) (lf 684626317392527492) (lf 684626317392527492)) (lf 26940786647049) (lf 1008921229322190992) (lf 549504032302579762)) (node (lf 10268876947) (lf 12953460881) (lf 16846119067) (lf 1153060609606975676)) (node (lf 120407194820755) (lf 35738356211743) (lf 15504007331) (lf 3178785)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 15906726059) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 303139) (lf 1486246157188972620) (lf 1135037413930598604)) (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 8560118009301034107016) (lf 134154915709076) (lf 2023543)) (node (lf 118207768879251) (lf 30239992635415) (lf 69825364418591) (lf 9445881518900173848766)) (node (lf 4228112407) (lf 17114325175) (lf 61029942616135) (lf 3293515))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 125355399856260) (lf 7315628109) (lf 16040960233)) (node (lf 11879456905) (lf 7449485359) (lf 9076798002144061472918) (lf 16577650871)) (node (lf 18143619751945) (lf 9076653868811560468630) (lf 9371954918370892693662) (lf 3227907)) (node (lf 35736342749209) (lf 141300197744829) (lf 9076843046387410583718) (lf 3162479))) (node (node (node (lf 40134925950981) (lf 125357211287616) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 1695943) (lf 1153052362329948336)) (node (lf 10403111059) (lf 4362477615) (lf 15101272217) (lf 2056411)) (node (lf 7969822190145161576596) (lf 1126004373065187498) (lf 1153045214564843680) (lf 3260687)) (node (lf 106113677910173) (lf 1630403) (lf 15638257833) (lf 1105999))) (node (node (node (lf 5167620109) (lf 15301640264) (lf 5167620109) (lf 5167620109)) (lf 468400752277372936) (lf 1522266157846519826) (lf 2007251)) (node (lf 10268876933) (lf 417827) (lf 68725718605853) (lf 2089087)) (node (lf 51129505521685) (lf 69823216672815) (lf 59930162520101) (lf 3309863)) (node (lf 8265006124671624741008) (lf 1468229559387799623) (lf 9224444023324234498218) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 2751766533) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 15772016811) (lf 52232641372183) (lf 974903)) (node (lf 100615985488019) (lf 531458844581576726) (lf 123710025195735) (lf 141304359002305)) (node (lf 10805829783) (lf 140200551833759) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 14027432133) (lf 17248936169)) (node (lf 14027202705) (lf 7449600047) (lf 6510288983) (lf 8389615723)) (node (lf 396334361072533512) (lf 106115288604825) (lf 436900847076180048) (lf 3326211)) (node (lf 53328528777241) (lf 141300197728433) (lf 7047274597) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 1597512) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 53331750395977) (lf 974947)) (node (lf 1677893651) (lf 4362477585) (lf 6241869907) (lf 8389607532)) (node (lf 1270064574955216914) (lf 1126004372394033306) (lf 7181475939) (lf 3195157)) (node (lf 123708011454623) (lf 55530505183301) (lf 7449976939) (lf 15301927012))) (node (node (node (lf 112710479093893) (lf 14362001487) (lf 112710479093893) (lf 112710479093893)) (lf 97318121824393) (lf 14698602707) (lf 2023635)) (node (lf 30238247673875) (lf 1499315) (lf 68725718491165) (lf 572024230805094462)) (node (lf 88521223397525) (lf 11732696719070564040734) (lf 468429893160960036) (lf 3277119)) (node (lf 3422871587) (lf 44535120453701) (lf 8389501035) (lf 138548666662936)))) (node (node (node (node (lf 1409359877) (lf 13892911144) (lf 1409359877) (lf 1409359877)) (lf 303109) (lf 1925315) (lf 16040943791)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 3288637453) (lf 4353854988144777674774) (lf 7986798679)) (node (lf 7895918115861830975622) (lf 105015642841255) (lf 123710025162911) (lf 17249050849)) (node (lf 12819095707) (lf 35738289045536) (lf 4353927054535982366758) (lf 3195229))) (node (node (node (lf 7231862348606289805445) (lf 138550679928886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 15906480269) (lf 17248919761)) (node (lf 3422724115) (lf 11745452199) (lf 5973401625) (lf 17114833147)) (node (lf 119307280507029) (lf 105565532782744) (lf 123710025179345) (lf 3227913)) (node (lf 35736342700049) (lf 141300197630113) (lf 7047274537) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 15302418532) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 12396644407632502292496) (lf 1007667)) (node (lf 1677893637) (lf 12953460911) (lf 14967070931) (lf 141304224768237)) (node (lf 10537361555) (lf 139101174472861) (lf 15504023779) (lf 3227927)) (node (lf 106113677893777) (lf 1459221259950268420) (lf 8255299691) (lf 85772107743256))) (node (node (node (lf 385041) (lf 15301640271) (lf 385041) (lf 385041)) (lf 128104984289445) (lf 14161584277) (lf 2056371)) (node (lf 47832447000599) (lf 1466515) (lf 53332690034775) (lf 141304358756543)) (node (lf 846764701413228684) (lf 17114341567) (lf 130307766132933) (lf 3342661)) (node (lf 11476983971) (lf 3837319128084159971396) (lf 8389501005) (lf 105563585773596))))) (node (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 647245) (lf 15906676941)) (node (node (lf 1695889) (lf 16913129596) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 134154915823764) (lf 16980549861)) (node (lf 10256777044239291965458) (lf 294932) (lf 69825498701855) (lf 9445881521099734106302)) (node (lf 4228128799) (lf 140200686117023) (lf 9003074083391570215076) (lf 3195211))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 7315529805) (lf 140203773485231)) (node (node (lf 10805715085) (lf 139653412798566) (lf 10805715085) (lf 10805715085)) (lf 59376849420300) (lf 8191327264458147414166) (lf 17114783927)) (node (lf 13745439023113) (lf 9076653869361651925142) (lf 9371954918371161194702) (lf 3162371)) (node (lf 1318945) (lf 4362469408) (lf 9076870068535266394310) (lf 3277151))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 778319) (lf 1153052362330144976)) (node (lf 10134659219) (lf 16040583343) (lf 15101272279) (lf 17114816731)) (node (lf 119307280490633) (lf 12819194011) (lf 1153045214564909264) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 9445602264933327044768) (lf 7047028777) (lf 12886007872))) (node (node (node (lf 756683911430455428) (lf 1695816) (lf 756683911430455428) (lf 756683911430455428)) (lf 216195324652584968) (lf 1728595) (lf 2023669)) (node (lf 10537312403) (lf 864788446912512144) (lf 1126021967331868826) (lf 1153060609606910140)) (node (lf 14698111123) (lf 69823350956087) (lf 15772442787) (lf 3244321)) (node (lf 123708011454617) (lf 1630279) (lf 16846282987) (lf 10201137176)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 6778298403) (lf 1695949) (lf 1957999)) (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 1761367) (lf 1040503)) (node (lf 100615985504407) (lf 34638307581975) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (lf 6375596055) (lf 17114325167) (lf 61029942616103) (lf 3342667))) (node (node (node (lf 11074084997) (lf 12214403126) (lf 11074084997) (lf 11074084997)) (lf 125355601207428) (lf 6241755149) (lf 17248936173)) (node (lf 14026940553) (lf 4228243499) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (lf 396334361072549908) (lf 106115288719529) (lf 9371950412022486253726) (lf 3252619)) (node (lf 53328528793625) (lf 141300197744817) (lf 9076870068535266164902) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 1827023) (lf 1153052362061512880)) (node (lf 12013723795) (lf 35737416622121) (lf 123159866687640) (lf 2072701)) (node (lf 7969822186296669536392) (lf 1126004373065187482) (lf 1153045214162190496) (lf 3293455)) (node (lf 123705863954589) (lf 1728707) (lf 15638241449) (lf 1695879))) (node (node (node (lf 9887797112474236461060) (lf 15435874376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 468400752277356552) (lf 1761491) (lf 2007219)) (node (lf 10537312389) (lf 417811) (lf 68725987057741) (lf 69827243663423)) (node (lf 51129505521677) (lf 69823216672799) (lf 59930162274341) (lf 3326247)) (node (lf 1335331) (lf 963883583311200390) (lf 1941613) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778331173) (lf 1794255) (lf 13503584176538449985582)) (node (node (lf 2214731789) (lf 125359358771296) (lf 2214731789) (lf 2214731789)) (lf 15771984035) (lf 4353854988144777773126) (lf 8523800679)) (node (lf 118209782145171) (lf 531454995955236886) (lf 140202833862875) (lf 17249067233)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 4353927054535982596166) (lf 3227987))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 15906513101) (lf 16040927409)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 53332287348761) (lf 8389615707)) (node (lf 88520954929301) (lf 105565532897448) (lf 436900847076180000) (lf 3350935)) (node (lf 35736342732817) (lf 106115288670369) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 9740061028098951421956) (lf 1597519) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 6715398561535624495238) (lf 53331750395921) (lf 974899)) (node (lf 1946329107) (lf 35737416572945) (lf 8255152219) (lf 8389607516)) (node (lf 87421711769747) (lf 12953559197) (lf 6778806307) (lf 3227925)) (node (lf 88521223381137) (lf 55530236715013) (lf 7315742819) (lf 15436144742))) (node (node (node (lf 112159850864772) (lf 14362992726) (lf 112159850864772) (lf 112159850864772)) (lf 101716168335497) (lf 14430134419) (lf 2023603)) (node (lf 47830433718291) (lf 12282388643) (lf 12839366271999406604316) (lf 572024230804963390)) (node (lf 86322065875085) (lf 12953575607) (lf 486444291670442020) (lf 3350935)) (node (lf 3422904355) (lf 48933166964805) (lf 68726792429645) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 827429) (lf 1925339) (lf 17114718439)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (lf 7315267621) (lf 122610110881991) (lf 7986798647)) (node (lf 7896026205551489900678) (lf 105015642742935) (lf 140202833862815) (lf 17249050817)) (node (lf 14966579355) (lf 4362584112) (lf 131407277777063) (lf 3277149))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 1062963875027648652) (lf 17248919729)) (node (lf 5570207763) (lf 12819226795) (lf 6510288969) (lf 16980599019)) (node (lf 88520954929289) (lf 12819341491) (lf 141302345490649) (lf 3326217)) (node (lf 53328528744465) (lf 7121298999747529801888) (lf 57731273269289) (lf 10201653272))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 15101206733) (lf 811091)) (node (lf 1946329093) (lf 106114751733905) (lf 16846151899) (lf 141304224653501)) (node (lf 120407060603027) (lf 138551351550108) (lf 15772459235) (lf 3277079)) (node (lf 123705863938193) (lf 15369609413) (lf 7449960491) (lf 92369177608216))) (node (node (node (lf 1216014783430770704) (lf 15302516836) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 128104447385737) (lf 14564237461) (lf 1859795)) (node (lf 47832446984211) (lf 3422855189) (lf 69825498701915) (lf 140204578824415)) (node (lf 846763051944411276) (lf 106115691372719) (lf 9003074085041039229124) (lf 3211591)) (node (lf 12013854883) (lf 3246987285079943315464) (lf 15906726117) (lf 13087506460))))))
set_option maxRecDepth 524288 in
private def p2470728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd463d9874c86970d4433e834a93f71a3c4fd4a7d8a0628ea53dc2eb11c129e63498695106929de1b083c494eb0df41e24a73834e0f12538c335079129be17588dc94db081c50b495b864e0c94087895a94d7173c2c14a69849a0c924f6c68f13d9299e079849894cb0e041bf809294c70d5c3fd46d98db20c02530c21f0426208a52fc37d0e15297633d870491e323c42e385bb104923c6478881894b7084c50b492985be24a252cc393072a024a52bc3e909351c3603180b68e171c34338870a94ab1144225864e8b130bd41ab834e8b071624335858294a7262c1804a51931623a2527c6570605293635986d6949715745194a4985c20f1a523c98b06052916461814a948703cc27d84a8948315742af862a947f17a414c49a78cce19ac4d34a3d88d213f424b4a3b8d661bda393c7bb0e4e000a51cc65f092d1dee3dc877a946f19741814a3581e6126a39ec7b90e7928ce351861f0b4d28c63388667145f1824370492d865e24b2516c4ab095a11d42954a2b8916121423784ce945313cc36b478f8f1e1032513c23106592896175831694470c9c13b832c94431164201492f86520c9c161892e943f1b2c117448d86c20cb2242c4850cda123250ec0f3025d286e33883248db3197436c4a198ab2156c4624a1785d60c0207ac0f901ea1cba50ac21b1191284e10d88a2942303f4350831493e30fa42cd44c1898227c23a4c74900fd283e2a98596941b0b441d34a0b843e2472504c8c30915281e1288324940b06ec1d34a038876161a500c2d104dd27fe2e4858093fb045c19449fb8d2a20fa3c4c789081927e60d983a093ef044c25549f5846209a24f9c113064d27c60da89ef80aa04d24f6c691114d27ae0898333064d27a62e5858093cf069c1d3413f827e0a0a4f2c2490649278e10a826e8f171e7c399c40d0e661e2a4f0c23b0b35277e02a84c50261277634386790dc123ce0e988f293b7044c19448e18d3e23824ecc5cb0509275e2b986590da927562dc823b04d1274e342835508e2066c0b449d1847616fc135422f85ea0ddc1a7422b8456002411749cf83c60b7c19a83c686eb01fc1ba89cd8e9a1ecc3ba49cb8332272605880928ea7000c07087270f761d4a4e3c3df09052716238848a93871a2c11383e30b09270608884a8937f0df438349bd8c32158c2d349bb8e46079c2a749b9834e0e824dbc2eb062908b61168286936b0bac47349b386ce1bda4d8c2db012526be1b383a0935b1acc36949ab81a6232a4d4c5ff0abe15fa4d3c2510b59269607684889347187c12885a8934319e4383494b8d7a252a4cfc2e505ba024a3c2c0b10576024a394c7290f0a10324cec5530ae5266e3de872a93330d3c270870e932f1acc36a49658dce1b94300860912c926562ea85db0ae1264e0cf84e10a551bee200809d07f91be637d86530df1264632b865d0ded263e31182db0c9d1bae0ec81db10951b9e37386690dd5263630886f29317197436b498982b20e2c1a7498781ce122a4c2c15d1235260e3c3840c93031a9c19348d7871e235a4bfc605109925f628d86a50e1125ee04d83a692f303ac4bbc68912eb11bc243497383b6052a4b8c6c30d9222a24b7c2f502b20e2c4a1493586f224d24acc5030ded065e1a78353032e25624b6c35b0dc925ae1c6832692d309341c483228bb303ac0a5429185420a9c2ec829092cf19fc24349658d8210824b1c35d0dc925861c283870125257e14581f9051925761bb832692b709340494959857e024a4abc55d0afd2556302858092a710e4370495184a20a224a7c01d060d253635e86e09297187c38349498d920d524a3c6b30bf21b524a2c5a50e1d250e19389418ce20d3a49fc24905ee0ca249ec249050524ee1c186a70e0d24e634a893785d60c4a49ac37b012524b6126892d06fe24ce33b832a9263092417b832285730ae4497c197012524b61bf832292570b64126828a92530b640494927851a0a2c0fc822c924b11c424349238d121b92490c1e70295247e35284a88ee31ef43b8491d8aa616d42ba491b88e6034248cc7131095245e42681e7112d24561708648922720642e7886c9223067c0b4490f80fe10343a487bd0f0d243633f847b0b09242e1b3839e921311bc25549078aba172c2d449058336033408d49038a0614da480c1b3074d23fe0ce84e691fb12f443448fb88de129247cc6310a9923de0728473090d23d61808207051923ce0f2809291e316f443748bf870622fa477c2e103a20f1a3c1c07f00b61d1c3dd87388ea31e0c39bc07f0e6e1d42476c4f30a6d23ae103830091d3084c18048e7843e0c02472c1fd04b5238e0ea81e90125238611d8312917f0cd41c382e10126018c45f48df85c6018c14548dd84360c0246dc1c107412366231854c91af0e4404948d583760e82469c4790d0923462a988cf842e15ca466c5cf05c60a3405786508e5f000c03f872b0f7a1d22396c0030e5e1cb2465c2eb060523261758304918f154c10f8572918b000c206872d0f721e22461c0d3060523062f786d4917f0a2c14681f904b522f623182e30c9d1cd600187370e6922ee0ef81cf012522e62e68251051522de0fd8299083b107400b48b58d4203f425b849a916704042828365116312643318314915f13ac27e8536915b22b444684b910d522b625a84bf10d122ae41a84b5106d) (ReplayFast.packedGroup 6 0x225c38b88a28f171e2c27b4981870626025b0c0550805155e093826a8417155c1054b5f88ea1a125aec6a70e11278e02489e295470f14551899e8ea30c4c3a8831496b706f43984b598ac2161a5abc2a3054210c40374b55835a0e825a9c1b5025d2d4644380150016004c3ff4b4f81b60c0a5a6c6870c0a1b82581c60516052d2e169826e969318245804b0390fe182400a800b16052d1e302880a968b0b241e24b4383820e9a5a0c36f06da1d2259fcabf0f11082e1058572967b06bc59dc18d025d2ce610d8306944f0d845134b3780aa09aa59ac7150e42227248cc91910a52cce388871d11392cc61e783d10d092cbe22184470a712cb6164826896571c7c3888852820f266c0834b29830e062437b41c98eca0722593c449088e1bca592c81d16492a161188a84964b002c00a80130f392c8e2b982690aa208c42d44b218d7e180c3744b1f846203cc1964b01908e2c0257cc00b15f12c761f3860f0b4d2c6e109830696330da41b58730962f116c3948790962b07040d98808962720cc00a800b00261f02588c95910692c3e22c8455160d256634c8958961b1cc43c083ea96171a7c11d85b91613154c2cd4b0789fe141c4874b05809e06fc09a4b0380261eb2580c0150026002c3de4aff80fe1ed430a4afd80d60a9a57dc2d1073d2be600a80130f651d4611b87508a1f1e9c2874751846603d21f6c4450ea20fb257bc21704dd2bd644b85c310412bce0cd80cd02412bc6334867b090d2bbe43c872e95db118c38b854e95d7118c38b865095d308c418b80f3029609dc0a64ae78d6628ec1d0839f0dae0624269850f013e1cdc3d54ae58eee1cba4b3c66b12cd2b8e072810b10c205244b4806301252b8635681690232067c2544ad595aa21ea56fc867097e21ea56ec7f70986227256dc01709861f9256cc6cd09cd2b5e44e84b511292b5625a887695a720bc26287e095a31fdc567c4c510e523f656788fd0fcd2b3e25c84c50fd92b3656587ef098a21aa565c4c3159312fc3f34ac7894e12a435483f0958b1a2c2af868492930bd41c6894895870bf417d841a958305843668588957f0bb4177872c94fb1b3442c834e94eb0bd41c689838d920d324a0c05f016d239633b8940917f1a2c2c3486385fa246a430c2fd08e604240b180d090bf24d404981590695217636d86d509da13d435a878890b70bec1a945af8cde1a0c24545ab8b5619cc2d7485982ce106a42bc36106fa29f444548558cde1a0c17d88418796122a416c385117d205e38c8a74802f1f4c00b47ff8fb2205a3f2c7bf0fc91f063e287fe8f7b1f1c3de47bb8fa21eea3dcc7d70f711ece3e087b28f5b1f543d647a98fb61ea23cec7c30f391e663e587988f9f1b0455f44218f9e10823bbc7cd0eed0f3602283cc8f93010c47243f3889a0fca1f7c44d07dd0fc622683f087db11141f643eb888a0faa210c7c90841005600a84208017002c21040138026108200bc85b002d205e43080168fcb1f9400b47ff905a005a3dec841002d1eee42c80168f73217c00b47b38ffe005a3d6c85d002d1ea643180168f3b205c00b479990aa005a3bbc857002d106e20d8016879b0f3400b43cf879e005a208c411002d0f2e1e5801687a30f4400b476f8eee1dba3b0c7770ec11d663bb87588e7f1ddc39f446d8f5211b2206c7a9081901fe3d4807e80071ecc001474b8f721d2a3b5c7b90ed51d763dc875c8eaf1ee43ab47818f721e023cbc7bd13051cae3de872a8f1b1ef43ce47558f7a1d523a1c7bd0e851d1e3dd87468e9f1eec3d6446d8f3211b23a5c79708d910363c6840c80ff1d3c03f47478e8e01fa398c74b00fd000e398800292b70ccc4ad48b38d4222ca3c3c4490f0d25961e5896493331b344cc48d18b7223424a1c2f5128523be19a88ee8b130ddc2c44abf88e2139a4cec5b5133925a617a896892570cbc49546178892185a22dc44308b5185622486148a27111c289450f888e143a288c4470a211176221845c948311445204ab9871a2ae23c2c4510f09272e22789ca947f1a244e24067807e019a032c03f00c911962258464823b010408e41218082048208dc0410235047e020811e91cb0af447242598086096212bc04304ad096e021825a8a57113c29543e587960f922b4c3d10ad114be227852e8a53113c294452d889e14b2293c44f0a4d0fce1e683f287df0f341f7462b88a218aa1f8c3cd07e101a601f806885830b0451f4993889e264a482c04112092af61c18719078d2aee28d854a86a30d4403f499b8006266c3ad4ab98d4e1b243874ab785de0bb410c872c8e9b1d341b84ab58ce6199c2c3472b8e56000a559c23b04d52ac64cb883e955f034c4644aad8c1e166215cc0b105712aae33c85a8955319842b94aa7822e0c9a4a2c94506592a9633083049547147c2a686390e152a86365834c8f0f103430a87870f7a1eba54fc10f12dd2a763568119064d2a6e33e8708953300643964a978226129a54ac2f50082010c1914a938cfe19ec2f64a918c361c1a547c7df04361fc2546c6690b0d29d61ab8a8914e92a2e2868509121d2a26364837d06ae0b7438c899f02b20d2c1a7867705f628fc38347658eca01fa543c0f313bd2a1630785b0950701fc0e287658e8e1eec3b244ad8c4a1c1a253c4a70cea12b2540c231062529fe023814a939b0dcc3a6c9cd00fd)) (q (ReplayFast.packedGroup 6 0x33ce17a832499e31ab46544bbf8b962efa017c92b049a0b64678802f05090fbe02283ee99e30214032892a953b299454e809299df02b4032828899db0bd41268389064933ae1ae86e699d30b7c02f828c99cf0f041e182d9189533962b2824b0b512c262db8b0899c70f942454ce188ee045c2574cdf88b2070c29d4cdd88b214e24f8c5b70aa627c266dcc8d182933661ea83d71189335e28189590cb6125a0d0c32903420c9266ac6b30de5334e324864f086e02cc2324cd18d920e343834ccf87920f041c28c4a979b081c5e64cc787c6331a666c04100860ca2665c24d07260c92664c285005e0a2a4f2c2f713c9331e4e180ef0cfe122a662cb710935330e106872c995303346544a1f85ea0ddc1ab8327064a09341248cbd05be024c42f819b143e0a62660c69706d2184c37a4cbf844e0a3265ec35718960efa65dc2f705f21ef215fc2bf053132e601f8043051532de2298534996b0ddc1e04cb3870a32c63118706995f13ec5334cad8a0e1bda655c451089e1c12654c19b0239012e06e804b0269329e2638486994b145c36387088ac7158c30c85b099470bdc12983289943019c0a84c9f8526081264ec14d005a054264dc00904b1326617b83cc815b0a14056828895f31acc51449fd85f227f2499c55d044e08941e685ac900b201457c432392660c8a64bc3e90d32140c2cb86590de526ce34789b2992b11bc2638689175127260c989c899271b0c3668b5096bf1b1c3528b5e94bb113422784510d4a2974257447988f203242734c918426204a647c21b05de03541824c8d8d6a17c436a4c8b8bf2322610f8bf8990f2afc1804c8589d613fc29b4c838cf6122a195c33505be0b645328093021e0caa640c1130d5a13244844c7f89e631f606d8a46982f13b460b4bf7860e0c0406b80df0cba0bb44c5872d0daa13b427a8bf698f7087c2fc830118f3197436a4c778c3624ea63ac3d317de1212552c483090e0f4c0698aa50ae90f66393877907b131ce62e857292a30ccc4a84c718666043c0a84c6f866622e2636c153032a053a635c33304a20a2c0a9814f032a26c2634c2ab0a7614dc05181910e61319e3b5873098cb1a243704c63957e316a630c2ad0552166262fc2510d560ccc192494b8e221a8c4a54c5d8cc2237262ac21104462afc62a4c5b81ae0c0a62cc3010cc215d262bc2110e59315618180d70e55314e2e4855d0d0e15fa628c6090dd1312e0ee8c4a989f18642b185a8989b196c24c4c4b839a024a4b2c68712c931260ec8a70804300841ee4a4b8b92292a623c51b0e2e1c12611cc39188e1b5c36d86b50bfa308a623c4e909de3032622c61f0d461c140d187069887027404c853898832dc424b415b82b6139a61fc2eb169d30f61068bfa987707c41804c3786c60d9439b8c3709d213bc3c78c398d6a17d436a4c378dae1b6c35a86b70bfa243a61ac78903e21cb2619c2eb142130c6277890e985f0fa424e4c2d846e08cc3974c2b97be0c0a614c69f01fa12ec1f48317184f198c24d4c2586ce1a6c49b4c1185d630441cf4c23982e3032610c0eb0909307e579817a983b0764075814c983719d42444c1989d2305e35b86d6982b1b5c36a842d182713a43c44c118626097c1804c0f86c2069c1df4c0d873e0e9c5db83631817070c4874c0985ae301e0e183a6980b141427e890e96ef2ddc30b4c0381b60c1a600c30706022ffe06e8abe97fb04741964bfb8e921cc43958abf01aa0c0a5fccaa906012a6e0ca819915352fde2f8878897eb086c2bc4bf385de1caa5f8c20717df034c1834bed86d20dac4874beb87a6122a55bc307156e0c0a5f4c02d006e0a225f3c2310b392f9622a890e97c702ec08146fd822627dc25386830dfa0c9a5f0c75d02052f7e069848697bb00a43a94bdb8a0614141ba4a9b95360c9a5ecc2f70d56094c1964bd78dca18ec37449a18d46187c38b89a10b612f56109826e97a7129c2558a2d0d06068c54e47418e8e1d040374bcf8d722f3a5e8c46f09052f3e35d890e979b0b241414bcb8cbe165a5e4c0fd096e28445e3c6630931130606d84c08577194432382bb14812f161f4859697871cd43be4bc183ba0b7c1e449e187d227824b2c6050dc6259433c857e977f15742d64bbd81e613ec5634bbb8d862d324aac5cf12a92ee61aa834d06ae05a25dbc365020b06c41d04003862e0c4c001818d0ebe04125dac0d3034e054a5d8c2bd17612ece17e815d069d2ebe34d8bae976307f414c49b185c626c25d7c2eb06ce0c524aec2f512b9046e0ca811a975b1334341866f175703ac2434ba989062e9e2438ba580720f925d1c45f0a9d036602480d902692e8632e86f496fb17cc5be4b9f88d211ac4624b9d852e08125cdc2f705f20f2a5ccc7890a161cc25cbc0fb01ee1cba178c2f105e61caa5cac0fd063127862df89e10cc223824f0c69f13c12e4e35284cd1723146c47d4b8f8d961c5c1c686a715212e36335867f0911189e313870697171a6428186f2963b1a6424b8b1d0de52e262fc88ce970f0b1412b4b858bb619925c1c66d0afd2e0603b818096ff183c3794b7d8aaa233a5bdc185031e14da5bcc4d314752dde15982ad04d12dd6156878696e718442cb4b718cbe166a5b7c2cf06d20e7a5b6c6ab0aca094c2d44b6b856a243a5b4c5d5132d2d9e104872a96cb0b5c0de83a696c7) (ReplayFast.packedGroup 6 0x1b5416886b311162ae41d3839f05460a9436d8833012e061c1b1821502de10bc3a04d4985a2084c1514d478bde350c69e4d458b9e0b8452a4d438bde350638c8d2c9a7b34b452fc44f08a2297a69acab91a5934ce20b8419081e079c0ec887b09e62012696c9971115339e39081e10a992ac61ad8ab097830d5c5e0893519cd349e0d08ced0125333e1648b108633086c44f43118632195c1884c838d56094c5ec813b06492ece33086550625290e52186f69337266c5f14b1186c20e7a558c6c3124529f650a883a94571acc4ac4a2181fa349a4c1cb11106d23860298a20886f16fc11d83e90d4212e4470859b0b3a197c3788496869305ec0bf80a700ed0d1e2398986868b0e9c1d0830706020b5c58c827781be2afa0bbc37d130501ae36186e4805b20cc01681dd0f8a24d403540758cfa32ca035c02d03c2076441987c5039a267c0ee8c4b00d623940ba883f02ee0f0438f883d00ea05fc63d8839028a0f7c01a807682ef1f14419802d189601ac0e6899f06960a4c16081dd1a6a07641dd81770d861b3441e8b13015216cc645833b0b9e20e20bbc7c51066065c5d982e90f820c0c069817f006a16ba0bac6c9196502a632784370c9101ae054802d02ee0eec373883d03c207640ba806a82ef00b40ba87c5106607344cf81e103b20f0438f883d00d71f1463d8839028a0f7c1f1806a828b1a2c51540a9805a05843e28833189607344cf80a91626181c3048437107220f40a28ccf128e20fa0a2c3bb191616cc2da864f0c4220ea054c5ef0d962a843008677107a32cc558406b90aa05da016c02d190620fa016c06b005a0604039817b015220f438f8d3d1a8102a6376806b028a27ec0544145805a05ec035818100e620dc69687c510aa05140bbc16116261b2c699414586c205841a38349028a2c4a016c06b05ca1f144198a7d107a00b466783c9107e1c8c03ac8370d66034c418807481530b9439188d9078a13ec1b08a3a805b29f441e80d31062320c41f86b3005a1c8c41b807586060c1c61c80a8805b29f441e8c83107e01ac17283c506c201d40be80c902c20d1c1a48345005a11842318b13106e05163598959106a251c36a88390bde157c2f6860f0d1611bc37a868d0d0902a660a821d157d00b606982e5016e0a540a2802d10721f0419d8561044a09dc1024075990601ac172883f14fa20f4069808502ee02a414a883900ea216e2f7899680eb193432885c90b9e18ac03a829710b5320e3e28833102d29f6069871f0dce1814501c2951071217e075833a80eb01d43e080e9067501d6071833a80d701ac03a87c5106624d4153883910be0f145018a7d01ce1f040748037007229ac19d4a7d8f8a17fc3038b1301de29f2501c009140617fc303807716262a360b0817c9407158417d87c51066280c0bb815902c2024c149834d0cd21b2c58983df087e19042bf4a038ac20bec004817d06960d3c03b81fb0cd2280a42fc935133e0b740ac885f02fa00cc03b8415087610f414c82fb0ac207ec546834e854f034c14ac21f060d01ae03a87c5106624d414a83bf078605f41a582c905c20b7438f863f0c8601ac0198077102620f420a843b053207ec2c188390bf2085c1534295926a05644cf83be80eb0a540c08075087605ec3e28833126a05640ae80930f820bec149834d0cd2320a14ac18100ee34fc0bd82951a830584589429590661f140498181006a24d436582950b5e0d3269fc15902f534f630086e69a6f1c6430d870a999f1c646678d37039a267a69dc6f7056a1bca69cc07f0f6934de1e483c305ca2582548c6c5152134d649a8295069534ce5d9834d052e1f0242dc6cb10b534c62ff85809a5f1b340b0834e954317945504d2d83ba01c40c04d2b8c022c4a5c4c5b9171134a63598c8d132e1b5c2fb84e9121d349e02a813297ff0c1c1808bff19b5349610c82090e59348e30385ff16a1348619883268ecb146c265854a838f1d940e34d1f9322238257bc5c515ed34760b08ad8970719fc5c14d1b8d86319268ac33500c60522571c00d15c52a6e3538a9a82cf00340b34b9d88de34522b3c5671739346602180450b55345e22684510b5531a65978c6898d717346354aa38e462a8a587c447161d335e34c8cd697b7111c5ed4c05888e3012458c6a111612f263508bc8972b1a845ca4b99888e2e62545c44715152cf62618b3c95c70ccc5714b07888e2c1a5e5c69d1795287e1978a1e90bf0d5c42f492f999a24ba499c5cb1265331e3458cc6805f0cbc0174a9b872a2a6a53ecac314f9215617e885482cf1b340b34d158d12329a659c7191965332e3538cca988f1a9462349f78d5a27da4ffc55d13fd25563438954973b0bec5ce4ce1899a34024fec6ad13f9314e3568ce0966b18146294b218d0e2c8248ccb3512312186072886099271b2c64943f3808a0fca1f8c04507e1340e445800b1a05344e63681209a2302ac0334d0f803a1d4a686c0fd096e2d4a5b3c3030602037c5b34d0b847630a2684c053009a1cba683c08300c604840a84d0587ae088c2ba4d039116005400987a89a0319d43338baa99ff009c0704cfd8aa616dc2b9419b86aa066c5dc43798346137429542bf86f20d4c0fd829882cf059c17e8011000e107c53e82bf06a52f2e5e5849a99f719cc333858099f31b0c3744cf784a21aac5df4cf586ee))) (q (q (ReplayFast.packedGroup 6 0x333e2d984410b9e2074433821311d20b44506839f04d209bc0e181b1056232ae0268abf0e61303e1758a1711d2087c607475580921d5443d85b318f621fc2e7881d10ce084c1688adf1863013413747558b6611043aa8c7b111621fc2e7881d10ce2dbc10988e905a20bb4177839f04de0dac6844c0f90fe173c40e4b3d81ba04d400f8306872f113422784c7072d2c160148abe94bf086c5ff4a5d889e11441b0836711161c5c38548578d1e297438b888a8eab025c225844f08a21c5c3268ccf0e151b760e18736809316cc04b844b08a2211c024881d0b9e0b8443f864d0e3e322c44340498092296c41944938926166a321c75501c1012642385b30612190c3f5842f10ae21ec52f88770d261b74445850300921c7c44386df145634ec58280d50a0616cc59e807b009e06fc1b885390ee6028c692826e967b2cf40d780fb026601544334b3d88821d32582c441160a2cf43a64b3f84262b7c510c0dd060d01263f580970896114432682c9144201241098adf04d2221c11886c306b20ddc17a822f0dc632a4333832c8dbb113c22887190db9297e2d988470c861fac42b887b0d5a211c226844f08de12bc079886714be221c4ef80dd15bf110452888e9187213a42778b3e94bf015404b844b08a21c7c3268a2185922f52217c44d089e12c425e842e90af112c04b84510e46193432187eb0b660b24433805517a9190e225844f0c861c8c0f3854c8c8716cc3218a21110e215c56a88769443112c04b84510c9a0b24198821304d208c4361835919ea199c371485790ae222c43d8331082e10642078a2b149a0d8469984f315be0f0a321ca2110f60cc420b8419081e190c38c871f1116221c56a887714be29342798adf86ae201252fc6b312b20d8452f8d33077d2b5619886ad0226257252fc50312b2303c29b4a21889a113c2588ad482df0ddc1e140978bde025c0b7863b144218144438a5f1a7a211a52fc2d11a8d28860b7809710fe2884423821714bd2976226844f08a21a3434786910d2a1a4c4458883106621dc3858c3114ba19e418f85b094bf21fc31d85b30bde113422882d1133a220c13488cf046215442d886a30d5634b252ac68d0d1e32ac4454a2190fe05bc31d85b3012e17bc22084170832112c227840f14aa288442b888b11a2220c4338a5f19ce325440288770a8e153425c84cd034e1fac02a8af70266036410582cb05a62e5a52fc21710ce1a3c355844d08a221ec56f8b7d119e15e42a8865f07aa16c4118826904d60b2c169805507f22c1c3f58497190221da510c87f1066297c4458d2d1a8228844334d418d2a085c2d9844d089e114443d899d1106233c2bc886715be154433086590cbe16c46a0823110ee0c5c23780f3095d34b644588330d2a085c2d98d2d0d52219c43b84b9119e15e432c865f144221ec6a0c50312b2126424b830f07f209aa696c2171a9529562f7809702de21fc52a88869443112c22785470a9a131c26684b1034e21dc51087ea94ab16cc0ff4857889e114436e41ff8436275a0b7c09702de17bc226845114aa21fc2e18d411a5a1c64391871f111621ec4438d4d1106086c04786ab0b4e15442b9408f9a2e1a3c12e844d082e0244047845104ae004410081ff0b4e19c43548bb910ae21da6a6c87f04363532696c87f0bde112c228864f0592085c6968d4d110534b643f82170b8634b26a6c99d10fd350604b8a55108e21fc2e185ef042e0b444ce88831a5b27d468b4a55812e09742f78091010e18144438d41108e0b9c52a8d2d05a2110438b887b0daa1b7c61188329a83265c6a0888a95ab2a5c56a4d45843609aa6a1c3e910ed350638c8a5e8dbf113c22886b31572222a36ec3830e1510be43b83978d5a23ea14dc0bb062d025e40e85ef08821064227840f08a2025c118829b085e211c1cb88870c1a1b744cb86d518721b6c44586b70e2e21ec55c84ef1066303449b82d5186d1b76226868f0d22222c5258882872f025c14d842f02de17bc20b841916061c4436e86df11161a3c118839704a2087c6a543979116211c048808f10660e5c1b3831305d20d32588c2d5121d10be38c888b0e3e216c443429b8896114414d884705c23514327887f0b9a10ba14dc0970bde105c20c8b1110fe2c0c69185cf05352c462f78419081e15ac3068b11111632ac351842f885e220a588c21f133a220c2e6825114aa20cc164890a812f2c4420c840f012e183214dcd4d14a9025e4438d41108e350c2f7844f08a2265c36a888b0cba1ac4387830106c22ae41cf88330536025a6a0c5ef1a8235126a1cd4f1aa6350c4234d539a9e17bc22086db132e1b5461c888b0d6e1c5c35286a710f622b443b8833116613bc6118d518f2e0b3416a87489a9f173c2f78d4514aa211c6a6c2c91a8f113c228839f132e0d84385888a96232c444418417083210bc5814cab8d7a1c446554c318d4e32aa0b7c417083205bc5818bb10bde30c440e82171a8e345c6a54d47903a17bc6a34d4b933a220a6a3c5b31a6b31744674c31885e220c588c5cd1a2d10be2f78215843e26720b7c28f0bde1064227840f08a2221c3068d47108e025c69a8832812f025c40e85cf0882112c228816f05920b3416a864f132e1b6c36a8c3911161adc38b887b176e30c20b7c90b11162c44220844f08a21c2c38b8c2310f5025e220844f08a2) (ReplayFast.packedGroup 6 0x33c26a9c00b002600543dd4d4f8026002c00a80169a8f351c4524d4d8b8e170c4364d4b801608a26a3c89918fe20326a1c5c3191535061f183df0842004c00a83ca9a7b1c6430f893a9a67004c00a800b0f7134b632b88e892c71c544b14cf185ee20743d44a138ac21a121f6c61f188d0cfe19f8a130d260fb440f851b0d2a204c34888250d1a11bc2638c230e2e187c38588f308c6151a4b5c2f512d5312e423840087db0cfc50983ed0a361a3423784c711f60fc430f8add988e19a42dc43ed8d261a4432b8add07de292c448433f8ca6195c19f83ed1036209c4108c4b10460c0c06e80d5197b2ffc62b8cda98971a4c40f846f0d2a204c348882514261a3452fc68b0aba25821f6c65707da297c46e884c94bf0fb419f865714be237444b4a5f8ca6195c26181c1197a293c06e8a5f00aa0e9c16b82cf07420c040998b2f1895297e436886514bd32f632b88dd11410fb634a86930d220cfc509868d0d160fb444c8837197a22321f6c68b0d2a1a4c3488a130d1a0fb44278849105632f62ae846f12c31b244b043ed89861a2c3498691038232f4437889108de0fb265ec55d19e211bc0e084c30d161a5434683ed10e231fc65e868516be1b1452780d309160f8c1ef80131a2f00543cc43ed8d261a4432b85c700aa0e9c18182d7059e034c24583a102660f4c0c683ed080132f6345882f10020bdc17c879907c603bc245433f94260cfc40a882103821a4468b8824867f195c19f8cbd0d220c641804cbd94262a7635e8cbc867f284c19f8d2d109621ac57a8055153934b650986930d121af4347868d1a4e2124595861f0e0a14844a68b498c022d22693c1c11a2f2e044a5496185ea1a1219fc55d0d121af43468cf108de1a1438885c912960cfc4b04cf187de292a65ec711169931ae06d880c98cf034c4bb4add91ba223a509c68f10521a3c56e8693112a195c23784c70b720c043458a1295bb1a3c42988890246195c44e8add038221cc02a813300960e9c1808b6507420b3c625c209031a2fea611c041008a12aa60fc8f30e121c1c2928c1d8c46024a5e9c65711b92f060c68132974b034c4234b8186c20e8259fc2ab17f529561038a5495c708c41b0832295bf057c2734aa383f2095a54ec21314012a2630f85a892fb0d844be45c5900e1a7440645b98cae30aa2dbc5b9103216dc41245b98b8a16e44374a6588e22c9252ec2fd002d29663d5851294ab17bc2c04a2d98d20e82024c0491781287e0248d269253012449449f3809232f24e4c04913910cae024832a93d7012450f49d980922a724d8c04917a5267e0248c6a92cb01246254961809225924adc049136124d60248aa28017012400540138092004a497c04915c5005602480149217012453242b980920ae2479c04914b1235e02488d691c701244b048bb80922a2240bc049102d222e024895a910f01244974883809228b243fc049133d21ee02488f290ef012447141978092065a433c049126920b6024882c812701240494857809222ea423c3d3090920ce49989d8903b120c01c84868fd7120c243895317491cbe05780b505151b7e26f868488eb11d468e457981e6257227bc537084a14e2228c0f3089f0bd4194444d8d5a0bd44f5444b86b21b92220c32f19e910be06a80dd0e6910662378c2a882f0fa424b440f83e21cba1dcc3d30af10e5e27a86da857f0afc1a742e7864a33c4191427b866207641df427784ee0c1a04bcc670489023e23983ce810f03cc24e4049810e1fac13d888708a2112c04b80490c96023c43d82e7108e0b8459f881c85cf0b245a1408f810e1fac13d888708a2112c04b80490c8e192c16484410e46215c38b884711161acc1738a4d074e06cc0de81ad073e242c4cb8369106617f404742e7885e2972047c7370f421edc29884f7072e102c26a84d310ee219c379849707d21852043c4510896025c02486470c96021c39184cd108e0b24225844f074e069c2a4408784f6221c228844b012e0124323864b10f6021c41982e7108e0b841da83bd07721c6440e888b089a199c33a84170832103c0478a5109e621fc243444d90f61134047c8330832132443b886705d610dc4418d171762023a226c4170832103c2268a5109e620140758c1f18391136226844f11f50b9e43d82c90882308a043c44f08a2021c1da8a548123042c194408793e634b444386df10f6105c20c840f0dae13cc402881d0122021c20782e715be0ef400c8b809a5b113c22882e114ab2ae439249f390f6221c20b8419081e034c52384f310ff03ac402427b8092025c22584510c96191c38f871d10f6211c164827b16861faa144c6590b3109ee228844b012e191c388888b0e3e211c38e864b14aa27cc361887b05921104048808708320e9c0e1839f06c20d9c1b48b1910661dac17a834d05ce0a645d8833303f60a2443388330122021c20c845105ce0a6412e833304f607bc5b689e519f6090444186ad10fe350c58449f390f6211c16484170832103c1ad8a0510091d5635689f280931d544438049012e1c7468d4a5d906629741cf4d0986ce2352667c6890dd12aa6051890e809301243aa888714aa2aa2607c0590e7a1cc2554c87b0b6611042278451181e20cc667887f043e0c04183865d0cc22aa42ba85fb0be62ae4014888b157e1e2427f86f719cf2c64603c2d5180d)) (q (ReplayFast.packedGroup 6 0x22e24a5cd3b0f0e1bca071c0e301d21eea4a2c21305a22dbc1cf83a706d6070c64387308fd70bd408589848e03013455f46558d5609541c4832c8c5318144ff41198aca311a018c6910d2a046441d80310fe6293c15cc3f11901046634a80310d1a0ae469681190c5229e43f088130f8a132c28d861f0b9a1c5c1f68963117a1c2c33d82c31382024a329c6890fd518a634682b90232194c314825112c5194e08c8d2d05721a4c018868d0fbe207c089851b0996251208cc6950ca6195408c88388cab1a54329894b105e35d441e41198d2a194c4a58d2d1026046441e46538ca6094431482b90d1a187c2e685ab0b5219e4340838d0e1e128c19646538c52252c6968827104234b440d80310fbe19543298657103212fc38088230b8232041f383011a0a1b5466d856f0e7a35de20086fb00ad1c0669682b900621c043ef462985720e3401886930fda34b440f833305721a346bf8a95021e18a4693c0631171149629287089297252c01886950fc229e432b8c678992319a380c68d0e01252e15c838d12960ae2380c4c90e012f4e00580151a4d27ee1e986fa928b247c25386830cf60e344a2405d81d201740eb814a8e0311bc4d2868b0aba044c64084a919321a143808d7d17b235da4d2c68b13490ae63478693112a00c43fb89fb0d1a0ae45e988288573044c3ed833304a2173415c8d8297a71a3c6c28bd31145361634780310fee1a4c44a89fb02261f6c34685c91b0234b44144d818666094415c8d809b0727f419482f70f5136065df8c99065135fe1998251064526961f189a4867f1b1c19f4d7d8d16121a256c6c50959149629280929af71b1c290870e9aef03941e64d73895e1b042954d5d83c607440494d5788a610126aac6c70a421c126a3c24f012511d629084749a7b13244bc4d2780261f92088c14d02a60444031809299e3315c3984cc98016004c00a87ac9173256c45c462984a20ccc60f80930d0218a456f4cbd8c8e02d605a8648988f094c2d64c1f999a23cc4454be9844e01c401e4bdf958a35025bac3610c1e13ec3854add83ae054a15cc061066609441918329068e2fa415c81489557018464e814f057200dc1414a27873e289c13344418baa2dd219fc5210e1100c619f803113da293c28d868d098e0fc447d433f888227ec018833f0d1a29e455589638c3e258a555ca790a361a3426388fb08de169456e49638b9a258a220c4410c3e0cfc2208251155619ac5ef80310cd2311a5efc68d0c3e2b7e1f785b09557110419f8251183e00c432b830308de131c5ef4a5f8b9a187c2d549639556311a220c4410d1e22a43478693112a1f6c19f825100621a34263846f10e6258c2e5855d19e21a2c6ae85a90bce2b1c28a8d5692c735d4451444188820e344a544418d1e1a4c44a80311aaa2e72116c8eb050500c632b80310d2235dc0188691067e08b434a883b065e110409189631a8e0b8455e85cf197200bc4b249eb865e27ac0218cf492c71a2c32b86bd12c6349a527c6910d262242018c6951ae608b4220833f149e00c408c8a55907235d441741198b96157434586530cae0c0452a86d480630cfc32b868d04a20e0c1978323064a010408c892906060c040698207050616bc0188b9a949f1a5411684410cae293c41e86bd0d12258c5a787fa949f1a3419f8441045a09441c1832f064a19f469e43478d0209442d68cc9193108b6220868d0d221a4c34a822d068e213c424882b08de210c52f85eb9aea2132250c60f19a10d1e11686cf0d2a1a4c3488441067e194c3468347107622644408d47112211bc1f88a4f01a6037406a8cbd113e1a2c2e78cc709421ee412482f70ac2089410285850d0a2d7c2f58d4089431a2c237868d05f2314c290848b1a821b145624347845a1a54220833f0ca61a346b984a1106e20c463f87fb149e034c06e80d5197a20e4345861f0b9a11bc2ae8a4b198e16a412587c11af60d1c2438d41093e1b1c56f4d7b8d8a0bf456244a18882187c19f85cd1ae608b434682510b5216ac33586810aba12846bcc86b112e35d62e08c8a8b73011c20044a188de1a340e085b90942357a6b9c4411aea0cfa60fc5cd0c3e35ca116c6950d261a44220833f0d1a307c42788491056214423782510d7a1a246b585cd0c3e313c68c8b6d045935ae2e5855d138635ac3424c1f8d22110432b8c1f114a1c445dd8d7791ce227a693cb4f1019307e2208695183e20dc693883c983f0cfc2208d7508de173430f8d190d1a09445b68c4f0b5216ac33586790aba08b444d81c1149e034c1d0848706c2127c387422d8e22307c38282e30a42193c05480af001608b26bac5cd0c3e29e41288d7387de16aa6b8c7110dc9319e63383029adf10a41fe4d6d871a0bd41964d6b84a232645df4d6987a628fa6b3c24d012535963638d639a8216126b0c35b069d11064f689fb067e3584346825108813586347889d1ac2228c32b88e69ac31a3c4f6855d0d1a0cfc4fd82510b962efc42981c1138632646ae8d5f97020cb26aec68f0d262254237868d13da157434589fb067e09445df85cb1386326434285a90bce045c49985851ab71b346a04c9985f2326219fc68f1a5a20a419f869510261a4441286c91a79356638a86890895355e2638d4117a135560698a4e99e31a3c349889513da15744fd868d0d1611bc263868505f2) (ReplayFast.packedGroup 6 0x126265cc25d012a02c43a3828d0e721e442d980571972116a678c869100e223c22c8c5b19e224726d3c3331b2a0ccc4b4803f00c2018c049838b12621e646d387ba9b5325144b7c33301d6367c4b74da787d2335a65cc3e9080121061e7884092df1a244b486c306b61b944b786e9012618fc31d8cb89b3f018c0eb81489b3333b40494d67952a359c1914d95937205225b3c5330741251603e84b102462d9c4a28853102a212c427885115f213244248d951085362e69d85370a6a2ca40508a82928b2d9c03e8945113a226443c882111361acc6608d9f1b15360e1cf83a105ae071a516c99302f525165b3807d128a12c46c18829115220440dd84f3140a316c6518a2c9b0736646c14be197c22c624a2cb6700fa12c41848123128a20a4412881b104e041435984c9103e20642818b8b07d2184424e8da1982a1d745864945896205ac03e8309024613244a28889114e22542de876710e60fa424b849b11c21414586875f06a20b3c11c839f18630ad42ce494580fa2d9c26488f1128a11244408875192e21924a2c123061212c403e816b1289302e621826e928b302c43782d1042630c44a24c0b820a2dbc6058a4d09d213bc5f24d958a063682605c8930a061d9c6ca4be59872302c5064b6780fa12c4184812316ce211442988151096213c2de8be50ffa1324424850310860fa464b875b093a125c309865b08d625640c683510ebe040a5f2cb671096214c40a84b100fa213c2de88450992212428180eb0d12210c1f48c97093a28f424b88e10c22184c233865b091625641e9818d17ca0ff26d2c6870c0a1ba26ccc12311e236625b3c07d16ce227443c88211b3e368e4048d8998b6328c5b78d889b3f227441088990b7a21e4091816b1b270b4457d8213141a2dbc1b5826f1b2302640e34b6796ce0c24444882900fa339e45385bd05a22bec1098a0d04d206c40e1823906e92dae6c98d9096cf0bd4264807d0962339c5b3882510361fe440f81bb0a0623c440c875b192e04141d088af09ee18445b54b6799ce132403e83091b0e12c42818d9f06d6048c6d181bb140a2cbc16b8b669b4712c42818123101a20046d0c3e90ece125a6cfc50312b2335c37c86b90d762c5c0dd8d9d901a366e1f488009b0f21d440381bb18b628141d08ca31b0d3666168821311d22814687c30704de0bb41778d0e99cf132403e84b10612048c6a488251036206440f83e90a06339c24e4d498d121b0c1ad86e90bde2bec1b0834d051e352258bc445074a13dc58b82cf07d21e1a6cac49919cf0414586875f0eba339c6ca4d9785aa0e9a6cac1050df20e8430981c306a12c5e1d284f70a720b5c58b4d93865a07f41a64d91865a0d3415e82589b1f0b1c56f4d8d982e30e4506878f035206dc39b4cf39092140c12886ab08a3261432d845109312f8e0dd862987420d84679407d8c5201f24c2c50304a21aac4ac86f306c2183c192868115bd18a6355825106660bd42278ccd130901f635584b10612048c314884510a62054425807d0ffa2be462d88511946132434488491086140c2e3875b16ce06ac64284f70a721e2417a86c30d722e2c4ac818d0932127423383f50d0a26542ae884c96cf316c65181c51a761cc23adc1b919b9071662d865d0cb60c0c5b384990eb62f8a03ec6291096214c40a84b1108a0c24091816b09922124421850300fa14dc27b853908b21d9c24c8c4d031a07144ac4c4d961a1d6c3af878d06a234ec35986bb09f11d9e331846b06060c0410c82090ea5071632e88e880fb171c2818845038a01f40c28c4d165101f603e8a82838b027c0298bd480fb01f469d81c50cba196c3b383030602126405d8d248f431e843db84f90816185257ec6890d8605ec3748161169118a62588629113a21e44108b6f15fa362e4048c5b194636266c283a70742361e16b8b189b0b06a40db87309947349413b4c5b85de316a57ec0eb1042048c506816b113a2dbc43585c710f2069c57e889b0d66265c59485ef038e0b5c02980a104de1014103821b07a6225c2ae88be95fb1b0c1ad86890dd2060416882130bde2bf2082c36b02092c365f1810301820c0a317c445161918a6184862f0c5212c46518889105221cc40888a9037623b42798a050742064466f82cf06e9328e6518d83904e2be43fc4ca38b162dbc380880f09921acc5268997100e2e2c27484ef0baa1e1a314c62f0246328c6c1881b0ff21a240dd83a707420b5458c8277040e18a4530427784ee0c026c1c2d1042623a41d3830705da0bbc0dd88010b8e30c43a94ca390522044380c1bb141918be3178ca3111220a443988a90b8e294461c82d1042623a413784e909de1c043c44ca38962162c2648ca31b06209a651c6ab0b160b4447483a70cba198c6518a4d187213a427785331295328e5b788711126328c2818a669b071acc5268997103e140c5c58bd789d213bc591c5d5129518be1ad8d83105221cc2e3868900d620a435586c30dd22f5c16882130bde18bc3028b231145360e17a86c3131232ac696c6c309921a2429686e90c02182459281610f9d32ae361816b16de0b4410988e9074e0e7c183865d0362070c1b08b27069a0a3c6a482a10862008c3a04ca3910a0bd41688213141a23a451381b1038632aa623c6ab19452cb61188b2c938306c429b46e38d861b8a4c2c1a10286)))) (q (q (q (ReplayFast.packedGroup 6 0x224c5facaf9100d2dee6c38345101e200c6db4b39931a1fe253fc6c30d120d6c6108da50dd20f4c44785ef17e9116e0dd8b2f13190de63568113029e053405588868277048c09d881506f203ac07680e50ffa1ef422d877595f2214222dc0d3108a0c2422d8b7b1091116e17b86ad08de36bc2b08b3910990de609d8a7f00f7214457c88510d6621142c5807d0612048c3fe83791092140c25a8a2b171634ec6c5861109de13a439487330f221dd41b8807b1652063429c849d07d2116a6afc947109929fe09d8975902a211403e830902461a244ba884914fe343e3fe8b7b896a140c62d8ca30ee6071469d895917160dc430881ab190a343a0e2c4b50a06196c35c86bb038a12643c484f116f529fe34486c306b61ba46d285ef11a221321ecc42b07b104ee17a8a7f10363524069813b01d603b407287f90f3a06ec4c6881f0d5a11bc6af8daf104e36e62798a469b5f1b0c34486849abf08046af4d4994fe206c2c5807d1a921fe44c6881f022636ba4c6c1bb0a0612d41d38105074214e427b88af1319352653f881b00fa29944138db71a92207a6dbc6b30a0612d452684ef09d2330466a81050c22243c0e183a71b6b028c29c4a658d860d6c3448c210dd2121c300843914c929fe53f8c6381a62c6a53fc12314fe044c63188ad01e6361c281849d0932111432d846908d62e2c3088767194606ec687c4f70f11318e0b585bd02460b441098d0f11d10d160dd83a1074e0b5c57c8885068a2c6410c8c63194536ce25f88009b6328ec1d081bb101d36be35683f1121135262c5837894ff01f453f4cb98cce326e33a848694ff16f41688213141a29fc1374a2785a2084c5068a2714ff069c53f4c9985ea35225e6c2d70e612dae17a8b6a93ef06ec5c0499b88a614ea4a2c683193227da441c6870b090de608986ad07e227dc44184a70d06023404181cb06f2052c1968c9b00cd051e3d7861680fb051c429889d00fa25142648895114e12c443987950962229c43983e90b760ccc079810f0286126c331865f0b3608c447587db12b60a0a3cac3e90b760ccc18481230f2a20440dd8c5b07420d8419182310b36198432f855b0606125c24d80df0a0a266a3cac7db0f2918fe23580bb0935051e31f884b00fa22644a28333028e03cc089810f02862f32630c3a1073e027c16681c6979b223425887d310d616ec1f4849b0cc6197c2cd823112b608b20a3c899099231840a3888d09620ccc12e830910d616ec1f480eb01da03945718809002e2f9c67f8249179a0e7a630c88d096221e4199825d061221ac2dd83e91972202462d8ae30a12143467f8be707420e7c0d381b70292011c2018401084600ac50c859b18c236a60f88aee97cf0d843788be70645369e1c5893099ff316c183830101be197433082ed1982166c66ec72b0ed2090265cc7d30f2930be11889f08c7f18fc617850309922122617c63f00fa213c2588cb901e6044c4248c2f108532e631f807d109e251419984b10992212442185bb07d22b8e24b865b0cbe1bdc571859a81d301840748d9f0292072c0494795866603ac6cf89690fd632e41c580928c7f01f425881230c7e1e5407981130eae140c44988910d661b54526842d0a660e9c66082d518722c1a3abcaa902d61d5c4528bd78d66293466a8bd7132d1d5e66e8499093a198c32d846b088a0fa437988710c22305418083030eae33fa66ec875112621a43598a4d19aa330408284ef09d218444878b0f838633723cac63f128a01f425884c90eba140c587889301d6293429983a106c21fac65c475d9b522aa43ae88a515f220323aec33312d20c240918795020a33c4586875d1b4e034c181865d0cc62e2c59384970c220fa460a88709b4f0bd41998da706c224c454a83270cce21040308149034e2cbc29c83a701462c626d4c33301d6367c4b487eb19720d841c5809314761f6265cc2f50666367c4988a950646359c19381cb02b219c40a4835500c210745d8463f928a0ccc03e8cb901e6044c085813d0282050c258863f1552111c281889110d2201c2dd81bb18b6281416483a10de22a6416a8b18953309dc1038283046209242cc87bb0ab62a62554caa9110221bc448880d0376316c24c83a10eb6198c58c83030602037c6614aa999e2126424e865b08d211146ce86f70de633040dd836b0c220e9c29c84f7155133c6434880703761d6c08283a106d233c231fc6890d860d6c3728da50dd205ec30486010c7e18ec0b0800b124d26361b480a3179e26344874cb9928a01f465c8da9161f140c27f8447066612c4264889110d2201c2dd81bb18b60e841b083690de20c8c11885990cc215641818b0f01be14ec2788a1899732514199807d096232e4440886f05ea25bc40681bb0eb60e8458c836104ee0c9c103867312aa087c44f4cb9928a36a426484b1066625a43ca8cb901a603b46d6836112620c8c3cc87bb04620fa42dd8c409b5b264418147958612048c00680b9125e21840d38093165e025429c84f707420dac1b48cf10e6e2c643ca875d08b6040c6174cf189ee2cbc4038bcf0e6e321437986110f1d32e617a868906660c240918da706c20dac1b48931152a0c9c33a8841003201840a481a7165e14e427b848b07a60f8c1f0803b19e232e40f5819903261f3c1d3800b0146174c1a887370f1e1d7c2348dab961a) (ReplayFast.packedGroup 6 0x3ac446848507a621ac2dd83e90b72114231dc6551159116e62d83090b760fa42d08cff0a12114402384010806108c0158a190b2e166c3088c3488a316841f485bb08a203cc24d8bcb0cc61bc41818bb5074111465f3832193720542043c05d066601f422d808700ba0ccc03e83210d5618ec03d84510d560ccc075898901e622b44bb82510d56224c52686290a66259c66a87578c1e2b7a190c08700ba0c844d88757096a361a3abc1231b0e140c3ae80f30ead26c603e8d0100ba0ccc03e863b1312043c4d880631b3126c64c4810f01d60ccc0a981d71b3126260758333029e05346cf8061110e19bc3418b9b09110c86190805c810f0174199807d010e116e3e3845b00f6212425a8cf288b70174199884f0642116c424498581da1ef222dc503096a1684421432186662ce2043c32108b6021a4bbc5030932196c4c2445b80fa017419986ab0c7601ec228c45108b51dd62b28d8e88a312d4228445b84a21aac1998be3100d1146281807d00ba0ccc355863b00f60944228432180fa017404383330d5618ec03d832106661aac31d807b04a219ac3378adf03420c941638d2701250c8612886ab066603ac5d589670d062b7c0d08325058e024c0318adc80f709443558333022601ec4fe8d7f127e2aac1e640878d120c843ba805d08b612d42818087110220340dd8539074e0e840518b19043e09da043c503096a0ccc2da8087088a0fa44c688008afb0d846d6445b86421dd42be86ad0cea017403e8891100e06ec2da83a106c20e9c2a98333115a33c4378859904620c8c22d8139090d116e2a9859904620b24141820715490c863ba857d00ba01f435688ad0d5a0c24091832111022244437880d0a061d6c0dd8aa918b604145f083a086430ccc190850308b620046ce85bb010d0c8635686750cee19cc199888f100e26940dd8a0507420b241b08a9512ee018c4c4810b021e0c843dd8093044a327a4c4c3331262359c43087ba92ef19d44d286ad066625dc08583210f76089414149778666053c498897581ca1eea3bac57d0cea01f45d5475f807e053a2bec05d066618ec03e83f100f61d7c02e83330afa01f41f8807b01d61dd44b7c467090d1dd603e8c2107a6017445687750a061264079896e8eeb282c448457d8afa0174199863b00fa0fc403d875f8ebe0ccc17a8503115a2aa4079832706c2335c46a8d9c8ebf0ccc434889110ea201c45685bb140a06ec62d82c9074233c417a83610de2222c193809500c6042c54c8b188cab0ccc4ba463b8082010c227457d80ba0ccc03e83f100f615f4447889f10da140c25a85a18b760fa4043457d80fa01741ad85cf06660bd467686c3199a2624049895b00c6075c4af828d02a2089c0858b30810f021c571434588ce125a100c99106010716361835b184215f4374407b822626c202ec05d1096208443c81231b12364c2e3886a80bb080403d8815109e01743fe8775108a01f41848123068a212425a8503027623a40e287730cc6264469d83710873063424c43458d120bd4355846f1b5e210c2ae85c7109a086c552405d909e211403e812302d60d1442886b300ba212428184b51b1613a4277818390a21acc61c894a80bb03ac3f582f50d561f1c422830902262424237865507ce12a442184fb097e171c37b8d3b11c20d843a68bd903060f3402e8092868b03ac17a86ab0f8e1a24361835b18422bf437489890dca121c0eb8439012611c458082550c76313a100c34500f6209410080eb01da03943fc879d03760bdc5c08c82868b080403d85a105ea0d1407580ed01ca203c3af87b3149a320c1b08b671b6116862d0820100f601f4075875f12ee12d45bd81bb144d2dee07280ed01d60bd43d98c8314cb0d8457d497792ee201a3afc8811b1220322d0c20100f601f424786ad022603ac07680e5121211bc4a283cd1b5e15944bb880c8403080403d85a1103e140c3af8bd7104d1d7e10085a1103e12d4281881b00fa0c24091868914ca1fe40dd8539020a0e841d380a306d20d44243875f08ce36aa2d0c20100f6209403e85a1104e11bc243868b18f6208a2d0c07d12f21fe40dd83a106c21682586c75f1619080603d8201037601f41a28977096a289e5978d8892ef06ec1d0836112ee168443a8d888b431aac17a8113065a242423785a11b5d25de4408d8884030bd403d807d0402140c25a8977101a1aac5134977840201ec03e8c9902460c244bb86ab05ea12d42818a27944e23a40798bc692ef12d42818881114a1d9e359899719aa04143b385d51b421262100c07b00fa08044068803100e1aac0898977101e04145b7890908de0f9c24388010d1612fc2e388e11a52202a100c07d04022dec43a889317cb265c526810516de13a42168be496f70bd403e86ad0226289a53fcc5d0ae908064bc835b0d8629fc2e18da5111d01ee03d884b104216f443c81231b12364a09dcc5b194501ee100881500f604ec42488450612048c0758d0e827704ec2c58b3980fa25d6356811307e226c203dc20100f625d4100cd4901d604ec03e82011672361c5bd8dba967303ac17a86ad022611bc19384a906c213ec6d842019a92039407680eb01a604ec1008dbd1b7e206c59c4dbf98c635226decb1b103d0806361868905ea1ab4089846f089e333459882011b5d2e262a98b889b77209c40d8db69b0f)) (q (ReplayFast.packedGroup 6 0x192c42c89cb09cd26362e089949307140c49b89b712b21be408082b3179d220e0b9805d1056075c42484b50a060bac422812306060c04013888306de0db44c187fd0eb6316c513874893070d6c57e48ab8b760fa424e8497061e2dc2441c0270a0624dc4db86f903e203fc08082b30ea61cac3ad8748810f075c1f78173108601744158849096a140c175884500fa048c33f84670cea11ec24b849907d203fc080884f06060c040138207010e0db4441884d04221d4c3ad87629107172c44141d780ba05cc41582eb18cd05ce0b9805d03ae01740b98983115620f42378af90ff603ac6be8a54930713240ebc12303ae20c441e88350d6629342818db709de13a45c58b23132d25e65d38bd082e705cc455c12303af0d9c1758303184a2ebc46a8a170176075a0b9c07d00ba048c542817312f220d445589830a060dac1b48a35105d25e64bc87fb037611bc418868907420e9c1b5836905aa1cc43b18487103a09dc41c80e50f82081c507417380ba2a14418807d0246280c41a88ab1306140c1b0836b06d22a640dd898d02e60e9c41d867f08ce19d4552822d0c5e125a552c50309ee20c43ad8bcf0b9a2c7254cc6c30d121fec5d586e90d0611c43048aa11625280e02e8a8508de05ca3b1c7490e62315413b41738d121b0c2438da501a6280a0aac53b18d2028c13b83510ec6055414e8172950b017434481230962132441a882f0a061b0c082898306d228d43748da50bde20e4521c5c1191128d6418835b0ff6316c3ad87490e6209dc10e8a27841a1caa4c1c105106a140c41889830df20e7c32d82ad045a12641a88b0c943301840a74a0f8ac225524f0c35b0ff927062da8a0e937307c412149b18a0e27024d7c449088e1be24b7c20d043a1d4a31dc35b0c751e56113879491a71cac60387488f2b08943e04775957e0834180475d8c02353a03ec07d0f2919560728984896712cc2df83e918810ee652189b680fb01f402e83b88047008c3a944578aca0bec6d743a58c2a1e1c3db84570e6d071618a8bbd147501f603e805d11a6071432a8775024620c441e89af106a22ac6048af908ce140c4d841c591a6017403e896f1026207c1b38503096a26cc32d8c25092e1be411883e70b2a183c41285ab0eba12d440d8689038a1fe41d2881892df01f44b7868900ba20c46c487fb06b62eac3418caa91a7017403e88d31372204c41386b306ce29345b389b2937311bc3ba89af906220f43598af90ff603ac6be88390b86086c62e86d50be230541808307160a15d2469c05d00fa25e446988131a121fe2469c05d00fa25e43ba88311b121fea11bc2fd11a5021e4c886f9150a0c4a03ec23700fa21e44108da3109501f62648237096201740438845105620543fe88491086140c3ad807d06de0db409d873080fb140c3ad88b112b2264437c807d02020c4c15984f1179d021e264823700ba021c0dd89b9135e204a1d2c50306ce06ec4d9865d062622cc1d2875b09ee0aa45e749b980ba132411b80870eea20c46c4408789621fec3fc880710020d9c28189e11166335c4ac89910df21ae435d8087062501f637b8d1f13221be429a86b90d760c4c22a807c8dbb06c436e4237846e1e523b3c30300520f7211bc05d046e0ee640a8a5b105508de264805d077208dc32ac813103e209c2818654846f05ac26487750ecd021e11b808703862c5a3b3c4b1024620c441a883d0a061d9a4d8ca4d09de12640828c4c877303ac1dc835b1a5a072c69f43b980ba03ac4b783b893131a246d28b210cf61b044bbcd41091525be1b38afa806b00d41f243b98d1220bc2e3835b0d861ba46d285ef0c12180441c8b13042e0ee451f47959096017441b88210eeb0d9c608475d94c2285a32ac6b3136518ee0b0817a8b7316b42d381f9170d0ca605081c6845b027c6da408793661be435c844915fd01f611b878680f71994377859880bb0174043833310a6227403d8811037601f43558251074e0b241d083611afe2794192810b0f520ba4030822c80fb0174429807d010e01ec408889d114e06ec199887307e212fc640889507d20e841b085b9065219bc333868b064a30bc45145b98666034c07280ed06061ea43318a3512610ca625f83e90f2a03cc4b7849a80f70174429807d010e1f6c19486ab04a201ec43983ef177e228c2e085b88c5331ec45445b9984212361e9845b843e3162194c16b113a229c32a889515ae21cc09185bb07d21e54079849b0cc6197c23583030602166c0ebc02703e21d4a043c05d1052214c03e832908b620440eb8047010e03ac44e8c8110e60f9c25f85c71895116e380889c83af017403e81d7010d095617682ef00520f62043c07d00ba05ac091887307de171c04388a30436317418083071a0a023e17682ef0ea5021e07587db0d16021c242848707c6023a0ebc0eb0d56214c3ed811308de052c0d381cb03ae024c12a8487074219bc246432980ba0ca4429445186020c1c17682ef17b90ca61848829113a222467340878d56172408c405d80ba01f404384510fa601ec19482510d56212c19983ef177e225c31481a7054e054a194c2510d561f4c199806100c60ca4085810f002e024c3ba89e486531aac623832905f2005a228c08700ba01f431d884b00ba0ccc12e807d08a2202444c887910d60fc422d8c811119114644c83330caa) (ReplayFast.packedGroup 6 0x270c20d4d6b9ad6201a4bbc2fd12ed2a9e17c8aa69577131c55d4beb81a62faa6b6c58307c601925f4cd4117d1297e1288a5e9ad7367424e4d65844a0a126b0c0f3136d355634586791ac90fb652583ed07dd35463c486b7182934c655f8d309a930c04600865d0f1213a436b4d2d8d1611c40b089611a5a252269fcc390daa1b6c32e84ef0f1234c618180d5189934b62b082c09a57083450b4d1d8bf233f610f8cfc98af285c1068c569723131c5c84c57942e08745fd45238446315a0adc52302b505fe28b8d1c814f05fc053817a9a4f137c2974d2595da23ca658c09311ae32c2479c6a711e633c2691c1df11b1215e311863110ae153268bc6a117c1345636487050e12188c46b885711b1343e1c683248f07026c16887829a13232c41e45698ad21a12680c4210026289a67fc21704d133ce0e08b2e9677061c59d4cf18e2e1c24383851f183924462708910804b0a94151802500dd339e2f48bb0999b17f436d4cab8bee1b6a651cb270d66221264fcb19141e365a64cc71d00d5091e123820499070acc37a4c6787d2091262fc6c11779315610e8306989b1dd43964c4b955a1922623c00d000a1f9253fc21b14fd310617a8c358b6a170c2e0886f18be206207ac313062a08fc11e80f492071a2422b8bdc896f12dc4814bc98a062f22617c4571b5e30b617e83cc8883265c526842d09a61102613c583184b13446a04c2189d2303260fc997149a30e4608c42d0f1530362fe85f50f1d2b163658ac4980f1d1c3c8845c97d3181c2bf4be78d9a1a125f0c0fd17c12f8e6008d2501aa2ada5f0cc2714212f762438483103a039c1e54bd788d212625e6c4d308d2125a5e3c55f1a612ef638e8b4c976b0f8c5da41b785ae06da5dac0ed09092eae2ae85c913fe15fc08c8ba780760f2a5d0c20d11892e1e33d8b818d961b346a084828833013420c4b7b8c1234aa5b8c487090a11c46a04b6781ce03bc3f24b5b8b7616d44364b319126044c3fa4adf8d560944196469b8d362e845084a278016005459849db84a21aac19986790cfa276c56f409f87420e7c04f8a2683af08740eb477f859a1dfa59cc68b16712c8e3558b22943f0bd450f4b218d4e2c820aac2ab02a90ee601883b8874b11241d244b38d3a12ca194c44306512aae0028aaa96731aac6b54b238b96360250fcccd143d1bf635686fc81d300140744b218666307a1a3c677068d017e02f8be892c71a944b14a2580622892546c35b15191fae07387ea93e31a744f84b1f8d7a35c258bc6c31ac12436345890c92c31a9c4b04b1183c634524dbc031136d12a635684a8961b09744784b058d4a35ea57fc6a51aa92bf63538d6c92d71a9c4b544ad8d4612b208cc6ab02312bbe3028d22806b10ec01a4ae780c60a0a571c2ef060506de0db83a695bb0bc418a4a07975e0e844658a07142d2b5e1568ae695531aac1924a0394061bda552cb1f02652a6635689da950b004c0058d1694ab1afc3608804946b0b243244a278312071a507c1ad16b5281e0c281c494072dbc1d081891b052776031815293971a1c38e85cf0c0a27742bf49838de22f2a4bbc0c906a924de3558a068bb7176c3c344a988ee045c25448d380aa171c13748ab865a1aac35688909107182437347d3856216623dbc6c312d91dfe61c8b108ebb310c099474b957e1d2c332452d8136007c5fd41cb8d7613fc37b407d976e3544606405d80fa214c02e883f039622a4175889d11120c0c29684ef09d22edc50b81c50eaf0d8c2f5463b8cf61b3436589768bd72edc61c8b11181914b64448a170dae1b6c35a86b70a59071601389b701760712296c29f0bfa303220cc0531859103e1758c2a839701f4429805d107e072c408840f06c60d9444e82eb11120c0c62d80df03ae285a207c8d51139072e03e868901d61b0c1ad86e90c12180468180870c7605843e784c9039614b20ebc20d11a507161cf83a1126e027c154840e83070e9c09d8bcc82e71dfc1f5407d80fa060c44d884b00ba20dc0b981d711320bac35983670fa626dc51d81c5111a124433285510832199c2c9c6751855071623781c483af21e4359836703ae26dc51d8cc109222b9a20cc367184a1bd4118875683af0bac1b38665184a164c37a418380fa212c02e883702e6060c40482eb06ce285c4db8c25073e0e8418180bb03e20aa40d4809f01be2bba0c1c6c30d1203ac1ad80870dd218243ae417385d60d9c264888d136e309407f810106060e7c1d08a17004e0aa404f8da880fb01740b9882b00fa214435988450246075c28184b515f2362c27784e910a212d451585030306210a0ebc1d705d62124421885108321a2c2f541d790a21acc42281230962132457c88491086140c6c58a2b09de13a40c1c8ab030501f60b9807d1085021e344892480fb01740b9882b13060db41b781d7109212d43db80870a061a24422807d110622ac0d3884f09ee14e422c8967090e17345e784670cea2c724c1c17303ae212425a87b700ba20ac2818845126e26dc4ac86f90202196c35c86bb0566125c2ca83a50a72069c44188428f6f01744d5882a810f021c0eb83ef02e6210c02e882b109212d428186890f8e211403e8883034e13dc29c845308b2122c1e9898306de0db44558737179e213c36187b71716173430a860f131a174c2d5884d12fe3504125824f07c6))) (q (q (ReplayFast.packedGroup 6 0x22041b5836912f620340188be510760bd41b086eb0fae1e8444886ad16fe22943618689162e0d6c0ae81610dd231443008a2696ff1acc532ccdb0a462ffa4bdc0db03661d8c4bd813494431c7455847a18062140c08281c111b60e9c27b84b706d208b46898d290e6e1d8c3d048e18a4630022adc6910b760fa453244a18b8e1a4c11d83e9096623d451e859d0a0a19842ad855917660c5c15a80ff11c10aa6250884b1b42213442882a9097e210a154c84b0d16084c018884514a213bc2748a1706020c1c61c882b05da0bbc3cb88c50ed2006406e801d00521f8c02e87eb0f7a210c2b085c708022584135826f08de0aa46338848894312846538b7f04322882653c20905da0c025bfc4a10a6221440b588430b8e084c18082e9142e20ac12e8123067a00c442284c500aa234c13582d3055208c45fd8b6707da214c5268b79183d1d962378ca68c771a2c31d46eb81aa2b8a250c7e3042612842e3884289433684426853110a200c40b588450942214c3598c1f142e0c1c4cb84d11056034c2f784cd0fd62bc46c1848512ce1ef46a08297149a134c5bf85ec894314c437587170eca210c42483ef1496213c1f480310602285c330882b0b2e1a9c2504da198f621426cec4d50cc927a62ae89e89b3317e436d4ce9844e33a21a3c5cd068e24da6cbc477021a12aa470c8e1121e1d2422a872b009a100a6c9c3c90782078c4334d8f80ce242c6c78150994332746504d8f821e21fc1e34d8b83c60f222bec57d0fe5046e09b80c70235189e36286269b0f198418149b988420054005801307960f3c241426184c226e24f0c30701b627826c1c0ef07c612126adc61f19a1343606d8d0c893f127c1f749c587a627125bac8d719621c240cf834e94cb03f468b8bcb16ea1272481c36112710326064834e91571b2c6ad457d8afa29946c388ab173a23f2455cc630fbd15f66c38d830d5612c43df88fd08de240c3df84b11b0e1a2453288fd08de20746c18d3917362e743f384b904a2162c2be801101e115f606987e5018e12a445584fb0af9361e6c187f505ea1aac6c3868b128e1fc26c3c4b118f61fc42ae8b870d0a11bc47e44418d661a3c51d86f508820e7a6c1c7e1140f0d9c34787e9140d343e281849c94cb162c122c7ef0fd2091415dca4d09d213bc35981050d1e30e43bf894b0a660e9a122c7ef048a1f743f387f50d121b0c1ad8da50dd21fc42f782bb04bf17045fc42458fde1fa43f381bb15f223541d382bb05aa09dc58c42018fd21f7c6c482010fbe171c3f342018fbe09143f48b6f04021fa410982d1141a25541374201873e027c12f8200848b091453287f2848b0e643ef87e90b16360c6048d0f06c20e7c12f82450601360e1cc833d0fd208c46878aa90fc1343e0188be586ce281a554c2f5155129961cc833d0fbe1fa4118823b0fc20bd46c487dd14ca0b9c58b8be50fe909163f182ed0cba1a3c3f486f5056609143b6807f16520e825b3c6a71a1d25560c38d9092a72d9c24546e386b21b8a15dc21f0fe2360c3fa8531040e1bb434389550c0a173c33986790cfe1a042b08583043a08346c3871f05c20aec324895308ca02145204d87897e1efc3f487e317be0f8c42c84e71b4a1f9427d835b01721f7439688d50eb62c626c1c2130fbd360661c8d7f8db613bc3c44d238d8e145c69188f29a930a5c1a64d478b9a2a263518a889307260c24e4d39898e2f42306c413083e1832698c499092e04043174d138de61be41558bce987b30e460a49a38d4e17344d14c378382130c29b8191165e14ec36d86d7084e1ad44874c318b9a28ca5e0c5f913ad2d56689814e8ebf01043af45438e1e150c3834ad789861fca2b4c6c709cd137e29484df083e15a253cc6b300621bd41cf88db15ad26862e7828c92fb07946ae805c91eb1a4c1f485bb0b350fb60c38bc086a30d441f688310dda2e8438b883687db0d44091871707d91e0e2248d390c2d0d461a88783107a226c0e0888505d60e9c18182cd01aa1e9c0eb8a168f070d44376878310622e8441b47a786ca2d523c1c35102460fb656683ec82570e8409589b687db0fb455d88db074221e46118a0e87db2aec1b283ed037a070443c8c5687db0e9c16a83ed165e30da1f6c8790f4d0d461a88885107a0bac4b1889307da06b40de830301ba30cc50b836318790fb644984bd0d2a03f444283a7026604bc1d082d5059a00741b083650e621d243c182f1062e0fbc11889a1114a0fa411e849b08d61cb21a8c97d0732048c19c8a790dda0d44418883518f61b2441c85cf11ea20bc1f6883b0b760fa46118a0f059a0e7c1588c30984734c410e8c0091eb12f41d383a105920b541668375031a06440998499008e198c47a435194f214c43768c23035a06f46a380fd097a2aec1a84d4790ea2aec62b4c2394f214c43768c2301fa12f41d382d5059a0e841b2835186a21114223849c984721d43d3c3a705aa0b341d0836518ad0d461a887370f4e308c36b86d5181a11a426984989847196c35b851109312aee1b182cd073d25f64be81a7157525f64be83a092c7131c28d846f123e1a946118b911576151c0ca83f108c6351c4b14ba1898607041d382d5059a236c61c83750382064459d84f70a6e352406e80d509d22e826bec6070ca125f6364897c9af725ac6548b8f053225226b8c68105f2) (ReplayFast.packedGroup 6 0x1f5c1098307142e0c04069883b0cc61d94353896b112223f46578d1484cb1fcc06d81b3060e0e9c132897b026932fe02488250fe632fc65a880c997f06ac44c87230fae272258bc04916ea229458b882496eb2dd44124cb58426300a5bac6890356226438e87f304260c1c06d8b74809306ac44c87b7114a012442787f311c2229c38b896306a20bd41c686a7199627946bd4c558fe606ac44c87d70632173c47088a711e60b8c4608aea8f6f1edc0d5871d11311ede0d588990d121fcc3db86c3101a2ef461ec0db052a227a5bac7b7101929f61ac806a809329f43f987d716ea036c0244b75860629f4175883b06ee2924175883b0fe606ac44c87d7034e21dc4968ced01e61ab444884bd025d29f60d5872311310126024880c94cb23cc0ef8d2493db1a9c35e83830e2a1c2249ec37705ea0d322f4c4f30db5137e112893c828335740a0892c869305841a442bb8e2a24ea0d5c2bb109e137c0d5871f0b6f31ec45241ab8bd206ac26f85b719162ac445249c986ae1b640ee896510ce336a36cc3c30db20f224a1c3c506ee0cea36cc2e510cd17a615d884f101a17a41ac88a509be17e427984df0356209410d86d88bd3203415d884f0fae17a4172894316ea229c4f68a6492870aec42787d710fe0dec16e84df035620941e189c91aba06543f9894301b629f22f4c80d0bd2229c5bacaf916ea1a244524b7595f201ac45245e98576213c1be83c114ca0df4364866f0cce05dc1a78cb30e0e1c242f4891100220a62532c6c9101a299437288a494cb06ac41284df0576213c63f87f3066229bc41d49ed8d9219bc3338b748a4b0cd46c942b98d4a238c29241ab835620ec17588e709bd06ae15d884f09be22040d587f305721c7c38c88a5114e1acc3758a64932b0ddc1e342b98576213c15c880d03561fcc15d884f065e0b8463f88af11490ae619789ec83570aec42783770576213c3eb80750356229a03ac32f05c21c6455e86a7139e357403a8b208357137c43785c1097e30f440682bb109e0cbc18482e10062220415c889103561acc452871f115f0d6465a41ab8a061d6c4ac8b8b1a761d340d5818d0a7222bc27b8d0f12960fd44ca4c3d8576213c1708bdb86ae0ddc13d496d80c232fa45dc2491ac9137e26f880d113e25b445d4b6988de1324243496d8576213c4b688a503b21f5c5ed84c916d12f6e15d884f12da229407581d90d161f5c243846f16d322445b48817114d2da635989591716293415a84ef09d22da43c349ed8fae012245dc7f30576213c44f84df101a25b44528881098627b427488bb0bde308c6c048bb8576213c26f880d113e25b445287f306ae220445d871917b522ee15d884f113e137c406896d114a1fcc261888111762f6e4538bb38d6629ca3a5c0310e9529ce6118c3c9403037462a48bb901a0aec427837d0576213c3eb88ba93db0aec42787d7149a1b5c36d88a71a2617bc38c8357117722ec539496d8c0a1c7c67544df913e137c43747a1907630fc3f944df8f42137c41285cf0576213c25f896d114a263e30286870dc525b615d884f0fae2be42798c7f114e1fcc19a898e8f430aec427871f0e32229457c88a689bf1a2c47482bb109e197451488a50c0a1b8a15dc3990a6200c444084df0dda01744f687f30a5a236c3d08b3f101a227c06982bb114a0d6c4c442bb89be220415d44df9b0622044538bb309be1fcc59f80db101a1fcc45388810d922e844b644df9b0620ec26f86c9140225b645286890e2225b2500cda1060e0c04176816b02460bbc3a9801d0fd60e343538c7b113e2f6c41288f1140136863f5838d0d4e084c10f8825113e2f6e19985cf13ca331c3dc44df901a281446a82ab03762ecc6c184df05a2209226fc6c910760bd41b086a70a6200c459082b906660254041889112d627945ed80f311da126445284670d121c445a684df0e112cfe18182ed060e0704097813507420e9c0c6809b003e2cfa6c1cd83006222045f24d83914e360c3888da1156220326d0cbb705d6220446a836318b6075c1804d83976e22946c1880d140a235444088a5101a06ec5d984f318b6305c0aa4d83976e2aec5368d831b2326d444f4d8385d600c4440868b142e084c10688250b9e2f1c663830303ae02e405d87b9062e158412185850b021dac6a085ef09a23602694c71112991b4e35b84e90da529ce1e289650c461924326870b09f6114c3228a730a71266e0c8849881f303e40978b3b031222c24c7c2e1105a1c6447789cf078e024c0d3899b131d344e359837d114d336e16e83c098cf0f241e1838112512b9e19982f704922b9c5904c3585ea30d444f4c21838a0c0a56bc6bf0c0231924f6c9ed1132017456b43198632209436488ab0b9e229c334867910b615fa5f5c6c70d8a34ca18cc31917d60c1c069863a97d70c6435886d50bde19a433c82071156161a18cc89f0b860c6433d866914fe2fac1834bff8bfe181c0054bb3897e21ba5bfc6d718421b520c3c39f04d209bc0c382b11b212c5e44f85c306322f02389c7130f6d14b60d980db13f20c0c1d3836b06d20bb4183852d02692386470844092f7131443748e186d2265c47083691102300464f48e19102308c507829f074d1e861b4836b0dd600c4440897b101a1e8444c8a21114a1acc4cb8a4d191a17dc3c584d30de6185447087b08f43)) (q (ReplayFast.packedGroup 6 0x1417a804100860cb41bb87bd0632311c1b0826511b6005a132c26514421f6218cc04100862bf43ed800f001a001417a832d06ee1ef4347844f007e1f3402e83330f8613346c487b303b61762132c04100862bf43ed800f001a001417a832d06ee1ef43478361089e1f3435982650246017419985310f86362450142658082010c57e87db001e003400282f5065a0ddc3de87d106c20c643d984410082010c57e87db05ea0cb41b086b30d1e1bd430886f70a1225643e6816b149a30444cb41ab8f8a01040218afd0fb6003c002800d0d561ab43e881ab06c20ddc18d87bd06421f641328a2b002d09963ec8049001e0014006839104ca1eca18cc00f06310e460b585310d661f4434687cd149a1bdc37a89970a1218446084321801e0034002868d0cce0c843d9835b1932003c00680050f7a005c02e88db188d0c86007800d000a1ef4132805d063109960078265063327e46234265807e0104266832083571f1435687d10d56012434686710cce01040218afd0fb6003c002800d152a06ac1328319065e1f0c1c887b301b60f843ec872108950f862de87cd149a2adc1818c1709ea19843c48611178a1f2a1c8c08903561f1418c86ad0082010c57e8ac10a5e1aac0248a95065e1f0c2de87d104ca12f43e581e107d2015420184530e46153218cc6ad0fa2099435580490d1a19c4020804315fa1f6c17a800f001a00143de84bd0f9a0c6429687b2863312f4298816b06321f644cb8a4d085a1f2c3e685bb07d22f343c5855916e50c66045800f06b6333c1a68aa10531099654a804100862bf43ed87cd001e001400687bf06620ccc3de87c31b1233843d941ab8f8a2a54346804100862bf40d587bf066201720d5c7c50082010c57e87db001e001400680170f9a06ac5d987d8835709943e286ad0fa219c433a86670356003c002800d002e12d43e687bd090e034c59f426582461f1435684ce83570d6438f86e482ff170c639404984ca06ac44c804902fe213c0f387d70e4626ec23183190722034c07688cb10760cc46c7439180620c644128049035622640bf884f03ce1c8c47882650a9613ec43789bb08c612141e98a7f113e1a2c5da8b69090e019c4488467029612e45334319809206ac44c817f109e079c39182651376118c3eb833505c2219c1e34281866a0d646c983c305be219a0b7c33102dd099602481ab099a22620bfc265114a05fc4538281128e227a140c31903562264024826502fe229c07584cd15e212145d68ce1114a1acc0b5803111021f5c345828107be1d9424388f7112211c451385ff052e2a4c30786f30a12307a0bfc1ab1132012418c81db0fae1b241f0843f113e173c0bf8495011a020c1c8851f02b233c40d2867719f604241aa8227116d05fe0d588990e2e1b243eb85ff0c0e34cc0bf85170cea215c38244958e2e256c5758c1d0c9110fe13285b687c3209410982d10356012418c816b024622045868187074d0c661cc826506be0c621d8cc8d182e232c50b80df01ae366410884f511890d2e36487070e120ec4160834d06960bf448843b180220bec488834e86330f8441d8d91076201240d58899099a099445287d706321a2c14088f705f615841a6843f069d0f861d88049035622642668265114a1f5c17a83e106321a2c140834d069e23dc2b0843f83f60a4c488887b0a961524320863d0b010f8613288a50092227c10f85f9186a275a1d8c7d706c20ec445388d70356226402481e5099a2bb21d8c26508822292140c04903562264266868b176a23dc3dc42658356226438e81ab11321b0c6328689009213345178bbd0c0234cc0adc4710ca5012602487b7114901263f9815b101a012461e407381b60a52024c7f302b6203406d8073109e012419c833d146e31520adc073109e012419c833d0fe606ac44c87d702b6227c18c85cf11c2229c38b88f31a460b8c5758b8f0c0e34ca0adc21f0bf2275c2e0886e80e706ac44c807303c220343d081ab113201cc0f0880d00920cbc4128cb50fe501ce0d588990e4601240ad8073065e0b8441d8265078901ce14088910fe606ac44c872310de131403988a7110220944788b7500aa229435986d5076213ec284854d08a6100c24a89df01b6307a1d8c073114e1acc3f980311a761bcc2ea861518461ec2140c15b0fe606ac44c872310de13141f880490fae131c237854f0a96114c28e887f078a099441d832f0d5a209447884ab00aa03cc0988ba5080909963f988cb01b609920adc1ab11321c8c3eb815b098e153c231886682b722441b087f318660ddc41d407386fa06ac44c87230fe61f5c03981a710ee07a40f08623101a1c2c06d851b112212f409780fd0d9223cc41d407383562264391886f00e617bc0ad8517076234cc2ff8280876317bc30382819486227a0adc8f90e1501ce02481ab11321f5c49a83b10e46056c46c851f00e62fac699861b12761c1c326883b0cce19d429e840e80e706ac44c872300921fcc3eb845f0ca219343118093050201cc40680db119625ec1834281887e02dc1f0828100d123660d588990e4634dc2a6845f1a65056e3f981ab11321f5c23886c70a2e329438588d90d4e188c41d80931196056c635497b9076084c197882484cb0d5c4064049962e1a2c0248825035622645ba8cbf109e2294132880d0fe6238445387170062) (q (ReplayFast.packedGroup 6 0x94402444218d4601221f9c6a900910fc62c5882c87c3173402443b18b9601221b9c58b0ba10c8635580488633162c3e442598b16096212dc58b04b507b62d88048837f16ac02441ab8b5201220b4c5ad0091022e2d380488113187c02440878b460122040c55d009101162c583f28087162c31540418b160fc201fc5c90091003e2c586ae801b0b842e78650800b06ac34a87cd001e0014006804305d6020401f830317ca034c3d488e70faa01043438712808306ac17588e90f860c243ec8351010e1efa01fc04303560bac0408005001a003c3d9830301a61a543e68be50f52036c3df84cd007e01040a581a707420d8404480450d92121c341867506aa0b042a1408983561f34344868b0fb20ec43ea40818f8e0014006800f008606ac175830302d21ecc1ab81e101a6022c044808102f606040b08087188e06fc26387d118660d8403b88e7082a10ec3ea82990b5e18ec5dc41bf801e034c002800d02d21ecc1ab81e103020204242843b00ed021e266808682d3034c01f804101b61efc266892081f306141d04087807e01044b94045811200340b4404383560bac1808207008a03e4021803f11d21f0c19a82e1050501160d5869506320bac04380f909921f443e5800f000a003400b804500861f343de805d11660c0c18081c506c626d447481d70faa1f0c31f83e90fae1a8c5df40f983560bac0df80f90fa20c640078c47000a003400b87cd08de1f2c02583210606036c3d9835b03d90c860d5800506420dcc30086090c0a10843ea83e5043e2abc51f43738d1203e43e8846f011201140208d290dd219c46b94321837e003c62380f90fa21f2c18c804b08de001400680170f9a07b63ec81ed06421b4453943218632011400780050082003429b8a4d09f61ea435284ae83db1f343698d3e83d7015455941bf801e311c0df812503d506fe0078c47035606fc09688ca837f0c640078005001a005c62381ab0d2a0c5418b82b1035e06fc09880dd01aa30ec57240f9810e123c267409d837e1d72043c32101f20c640078087188e00140068017008a010404e87d1094e13ec29b81a7038206d43e387b303da1a941ab8a2c83db01140208908813b03e40d58319001e021c6238005001a005c07e81ed038212dc09985370a7613f404e81ab001e001400687a9186634341b187b3186e1f64132c68906b62c7a0f6c00f010e311c0d580fd01f21a5418c8005001a005c1758c33062e0ac40f68265009208f41f0846b06e606440d7853686e71f344e68373037e1dcc0978133003a1cb21f0c1ab116a0fa43e54265801e00140068017010e311c07c81ed0f52187c35180450086259c2d841ed83561a5418c8c3301fa0bac18b82b10a06343c1b784b70a6a12640df865b08d22e2c30785950fae0e943178d1907ea26342e487d482d324940b440f983561a5418c800f010e311c002800d002e09943e880f901a60f84578843d193607b221ec7d1186606aa0f6c00f000a003400b8087188e06ac34a831904ca1f441f080f901a624940078005001a005c0438c4703561a5418c82650fa20f8407c80d3010207b421f844b06b60604374843d00ed112e0078005001a036c3d9443f801e001400680170356021c6238695063209943e880fd01f2034c044852906c20f843e687d909de13a421f87570f7907b60d58695001e021c623831904ca0224002800d002e1f441f080f901a603f404081ed011214a41b087d1001e00140068017087f003c002800d090e119c24c850307761ea21f0c1ab0d1626d43ea43bb8e321c22132c04500820994333866d095509960228041094e13ec0d5808912122f4435486a507a601243ed852b1326107c1dd8a3b13221bdc37c87d906261964132858f0bde18142b887d4877719c433b808b001e0d8414c835481f306ac34a800f000a003407e80f9026204bc04c8533093222c4331846b062e0ac4464801f03e22b921c8c667090d0c864d581aa810f003c002800d002e06ac34a803f0082021c3ed805d06421ecc07581d902950c8601f804115f21f64344835903d6034c3af814b077601aa0f5c8cb0355021e0d582eb060600fc02080d302961d7c0d582eb0112020404381eb066a23a43e1408783560bac1808207007e0104069814b034e1d7c043800f000a0034184804303b21ef419b83a707420b241b082870d920e44364867506410e46243866706431c2431a870e810f06ac34a831905d60c843e88123001e00140068017011200fc3e6804109f614a423883030602034c013814b010e121c0d387d90d1613dc47687d5042232343a98b9f017702ec24c4321835601140208320863306ac022800f000a010400684b10632005c56d84b50fa20c864848667063726ac5b44319801e0c6462384c50f950c660d58695008a1f340078005001a0c643de8be50f522e4c3e884b90f950c660d582eb096200fc02081e71489099636186e903561f340078005001a0d645f287bc83571f14021804105ea2bf43ed81ab065a0d841bb826506321f64007800d000a1ef424780450f9a003c6408a79188d0c66132804100862bf4007800d000a0bd419683770f7a0d840448081008a0c64623890908de131c25781ed0a56104c03b8a8d063509960208043001e003400282f5065a0ddc3de83610632311c132831b93f21eca132c00f001a) (ReplayFast.packedGroup 6 0x296c49088b7126a102441082eb06ce212c1818a6d06911de63138a5b124222dc49a84090fde2084184825f0d9e22741a8884b0e321fbc2ad886a8813208434585cf0ad60bac12f80310246230c446886b0b760fa450b8207043a0834181863f189a1cac3a987270f621cec3bc8d7707a61d9c2c2840909ea15445268597126f0ad430b48c385d6230a49ac92105d62b3445688c38d16230c5b448b794b62084490825f116e22743598a170daa081c2f7868b0b1d22de04085cf09fa285c103868b13862f1c2c288b707de2d7c6a047878ac20f42313c2eb006221e418a8937142e081c10e862710960e840c28c208c4f097c01882eb12721e1c4da8897046221e417085cf050a0a1c19a87ef186603d444680950c4e22744cb85ef1ad9189e38c86a50fa2189c15c86c51aa9189e3118aff0c4e188c0548d4e8f0f08c412f8935113a1acc0188c830f0d24d617589350d4700fc04086a28f0f00c43598a3b0dea30e4526899709a610b43c3434981a61fbc06d880906ae173c3458bc7198e25ec209834892f735040a2497388420224383496581021a124adc10f19412386470895783a21f224a8c6050b1d24ee264837892670224382469b81fa1a541b38be10d360c441f3860f0462165444dc3e1037d097e44d825f126524de52d8820926b239c44b48af865e1c7c17088ae9267212c494c71f0d1229f2488c3e1122124864da88968c3b187404949118e3e0b84300843d0c91242e03181508d0719d4341884f03c60dfc3e5432b866a09244f2832b06fe1f5c4af884f014a02bc3864907909e0542132c0411901097e44d825f04ca17bc302889715ea29845fc426590421a241328d29113923ce3538cd084cb084c1cc80310dda01743f78c030d86241a12fc3990062226c12f88f31012099444e805d0fde242c56689110d86333a485c5ef0c0a085444b48f387321a24018890b00ba1bb44908897043e16d44798d2892171fbc06d890b12420a5444b4921953a2272485c7ef10f2242a12fc25f113523c602e8acc84bf0e64018825f124222b456683f300ba1c4435e88f09243097c1cc8689006234a444e805d048a33e4488c8790a5a0d6c404425f8bde181412f889692172b34296425f843e097c435490790120d6c66748f985d620dc1c6844c91e302241f088f091e717bc5fc48f18e0e32f43ea48e38f8e0d3a46cc8d91082074414048e182de0f041bf884e91b30d6429248d78fae0f1a03ac38300e91b8e1988abc80df17bc371405980b201bc3a1873a875f0cd41d788411173043c19148b785f6297245ac3bf069e056442048a7864233d2452c3330c31227e1d38213030d226607481c5821e024a07cc0f90389224611d82eb00620c5c53d818d13aa3514155809b181d091e17d8293048d222e16f870c9103119c245487f88de0fcc3424005800a319a140c00505010506002814090f700144e446d9800a1b62292c0050a490ae600282b880eb001403a4877800a25f2437c005174d219e0028d9290b300146584857800a35c242ac00517b918960028624909f00146ae4111800a04422e4c0050b9116b600285ac90830014494483b800a27ca195c005065520ce00289d88b4700142d1482d800a2592412c0051735205e002895a901b001442c47f3800a2b0a3edc00510a90f2e00283ca87a300141e8441b800a106a20ec00508390f3e00283ce8823001420847d9800a2b1a3ebc00512151f5600288d68fa3001447147cd800a205a3e5c00511151e1600287848f93001443f4197800a065a3e3c00510cd0fc600283f08127001404947c58bde17a23e1ca171196217410e80d718991efe3448d388f6f092c0df402d905600b43fd45078a0e2ca429b47a181b62d4a3b2c005054e1f941cc841108361074376868f00ba1a243d042a7854e1d943ff42a7854e13143cc42a7800a0a9c3db88410d1631ec3d647b782461ddc0698b3f0f6e005a3dcc00510811d961cc8764854f0e6415387658d121d92153c7ff054e1a2c4a387ac854f1ffc00283d10796265c2f7884101a60c1c10388bf054e1eb23dbc7a901e2001436480d3079e0f4418182eb0f8225842408a648f4313344dc4765800a1ef43b2875d079e0f443bb87a10a5a1ea44b088cb0f811e863d98ab10f421c7400b47a18eba1ef43b28777167d1d9600280d310811d7e1f0832104a205a2153c005054e21023aec00507960f3c258868909051d5e31183850e15012655480488e27356c02446d198620122357c9e900910d1e1a380488d57268c02446a99a8e0122351ca8900911a3652f80488b17162c6b5466d985e012231ecc6f009118d64de80488c572b7c024462597560122310cce50091187e4ed80488c3324dc02445d999ee012222bc457009117462c58b6a8b7316e402445cd8b16293a2e5c9070091172645c80488b8b162c2e244ad895a01222dbc957009116c659c80488233046402445ad964601222d5c833009116a65df80488ac7158c02445a7926601222d2cbd90091168e4cf80488b3f313c024458f93fe01222b2cb35009115764a880488a87311402444fd9496012227bcb1d009112de5b68048895f162c47844ab934e0122253ca330091093e1278048892b1694024424b84960122129c2530091113e31080488897167c024443f8c4a012221ec619009110ee2b2804884a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc40180eb09161a2c46e887c906f111c22184c9106e221429a84f3090a20ee0758802906f13243448bd0868b111c22284430062328c1a28017164e14d4597865d0cb61fbc24b88031a7a21d21a2c689088e111426687bf10ea0d1424147778062110c22286e90fd2112425884bf0972005c43a83f308de20844448ca30d1223dc40e84570eed2086224887508de0fcc28d87d901e6044c41889b706c2146c38b825e8dd3171c374480997860f723f7c16d060511262238445088600c422486610cbe154c3f7801710ca16ec29984bf10ea0ff41e9887d0d1611bc50447ef88921fbc444865f088e00c402088650a6621d43528b908fdf00c42248659164d112601884490b7621923bac4c319e51dce1b389ae8dd313145b045338972105a224c4450892165a17fcb2f18d213bc6094245898607041d388db048a308c63442458382130c59784ef18463542051c53b0a6e028c6024155991a35fa083c45509de14ea02ec03100ba005c0aa87e310a60914180853310a2211400f81070ff9091612280d30a660554428803100ba1f8c33082ff13c21b0c6d28ccf109a17bc5a48d690aed0916299815510a2005c018805d108a1f8c429801f0ffa0c1c083c6c306b6369410f884c803f1bac26180310f42036c0da8303026a0c1c465865d05da007c12281070a0625646218d3b0e99091659d8cac82ab005c0aa81c109862cbc12287731022036c59f4245802e055426181c1165e14cc374824511511ba60aa87730d12005c26181c1165e0e8459f836101a61b0c1ad89890dd2314445186011a06239c1748d2e8ee7005c0aa8767898607045978245820a236c1d382ab048a327a3a5c6f10a6d09160e084c3074e0b545978b3f01ba1dd45fd41558a6600c402e87f50fee091434486c302aa1f741ad86e91b4a17bc10a87f082ab00c402e80170fd21fdc3b382450376321462d88d5140a04140aa82ab09e20b544878731179e18442ac8277171608743a54767806223c2299c03100ba1d9c3b987f70fd2005c01887ef149a0e9c27484ef0a66070c51d8c3917d91fbe3f480170eff293427484ef020a1dfa3b9c01709861d9c0e08b2f1766005c261876703822cbc1d388db05561dcc5d082d518ad1dce00b84c30ece07045978bb717411d9e018805d10a6211400b8bb30fc51bee48e86a993a20fe458545ad80220024078450d8436211c48e44f784362fda15cc667183504fe427824d027e24b20cbccb30571029e053819702f50dc6199834881f30bac0188a17060603e418a4349821625aa048c2f9012105d638c817506e20d2a15bc43b04961aa212fc4a50e160104044414583c62772066c2b71545005e12f8145113a005c4a38896802f0d2406681450ad620dc44e803100ba005c27b83310642257227bc837113a00c402e8ad510d620dc198825f024600c443c888d115a16840dbc5090b7630e44cb85fd0f121dec60687610a1a307c0db8c5b020506de1f480311796126c3098663036e2a2a00bc33104be00c443c80f30226223400b894710d622b42dd83e90b4214245e5849b0c22184c4cb86630bfa1e24545877b036f1d9c37d40178226042c190888d04be1acc43c88ad07de251c44b80810bb2208410983010daa00fc33182ed05de17d42fe811909ee005c2848019118905160668349106e097c0a281b70b5a2084109886b07de171c27e8bc1112d16b60db85ad112e0fbc2ec45ad84be17e410f85ad13ad189e1f7868c8b5b170443541b78226189c44b85ad10d620842e381b68c4f044c43585c1036f06dc4b545898bf2087c2da89d6828b03341a4883710d616ec0db81450b121c64425458984be21ac2dd8d1d112e06dc09188790c4e20842e78773040e0874132868b111a22b45e383e90b1217bc2c183d31a8235dc268873f18191dce43585bb036e00c4180866311f225ac44688ad01e6295a313c21305a227d431341b7824621e41988333109620841688213113e2bec09d8a0d036e09a415881a90e6105161a48837019a051439ac11312d5051643585bb04be22341f48d1d112e051410382131042173c34585890bde1604466868116411626018825f0daa19642c4859a828b00c418082e90cc205142cd462791d20ba45b345898462107617a8b66881331e4474414584622d9a066cacd069220dc066814510410dc641687cc828b1fbc1b8884b0426097c6a1889711d20c1c17480d301b60ddc31d88090b122b041ab814502ba25ec1a683e3052e10721b8c21310f20b441d38afb18460c1c507812d04cf0ac413340cd84be35e43f78349106e097c01888790b9e308c3b980cd113a1acc5268997187217f43c48c1709a6202451d8d3b06c2327c4258371065e0b841f6883b008e24aa066c5cf0fde0d2441b825f10f21a9c066884b05ea102431380d30ef21cd44bd47798d16173c2ff855f158a2f1c2bf8473044a21ba39ac38d0d1611c46968487160a133a313c68b0dd60c0c183865d05da081c10e86d50e6a2f1c2f78c271819102612f8c2310f2202458a80db10ba0e9c14f8306819b173c1a48837065e0b8438c8abd11762a6c0178cd301260b046748949002e03344b5434984be1b3c184862706c2296c41089210b9e22dc49a84090fde0d2444e877906a2223442586a50d160bac50b8303040e034c5e38d55077614844bd43498c4e) (ReplayFast.packedGroup 6 0x10a43cd4781814214d21f5c503096a256437c865b0d72125c1f587810f6218524ddc52503ce0f1a116c503045926be1b380f8934f01743704903865e111c002890303aa268e42083c0933f0cbc170899f0a4a0f024cfc5251205026609780990261143e399850e922b149448a48a7865e0944453499384320374464498f85fa238c0b18092816f02dc049498d80ba2ac24c4c21f0bf2275c2e0887284f70ddc117827b05cd175e35a86d50bae17544a4497d8d8601745a648338d5a1f5c53488328a8b14942a2497b85661e0a0a3c757028d00ae0158029060d25e610e8c4c92c70b3c4adc363073d255617b82f90f5125262dd8bc4926b077c04949338afe10d432342c58b0219241628a4086f7145c44b40f5839a0dec1e24095812a03d2490c2d111a5243e25c85030b41240e3eb81e9000923e63118092872b0e5428f8708894b146c25248f18d1e28ea470c1d503d2024a46dc36702551e6e27c87290f3523360428464918b0d5c0f083c48a8b118c2a288d691871a9428d87088a4700c4291856d05de199405f83028b970c842e540a78d9a058405348bd810210f45e389a90bfe1b2c2f6800703f621ba45bc08312b522b6270852a8d3f14940f481d50d3d227e3458bc71ac52276454805d196a2ac44084897884224ca448c77b0e491f0647b87c0911b08e460241558e5a1c8a04cc099039101360268154911701346a8401f809a007a3bfc04d0efd13de02684f681f3013407c41b7809a06da444c04d113d2216026889090fb01345bf452d809a14b20c3c04d030d21e60268bb28f8701343e14877809a2cfa250c04d0941025e026809690eb01346c0486b809a2552432c04d1819217602688c49097013460f4845809a301a07ac04d01e920ee0268bec8833013420c4837809a283a04fc04d013d1d8e026876283af01340eb407d809a01f22f5c04d0bd5060e0268182906301346304821809a363240dc04d179d20260268d888dbb013436e474d809a1d32401c04d15051fbe0268d84838f01340e347e9809a33623e8c04d17ed1f360268c148f7f01345fd4741809a1d023cbc04d173d1e3e02689cc8f1701345cb41c9809a07223a8c04d0ea11e260268b188eef01345a04775809a243a3b9c04d0f151036026840c8e5301343944733809a1cca3abc04d0f2d1d26026878e8e6f013439b4747809a1d2203fc04d00fd1cc602687468e4b01343c44723809a1cc21bac04d06e91c860fc82588453117c2a74007800e004411445cb84a2172a38ecb010026005400587648dbf2fc4245468d802a352a0b7c68d02dd0c36330830d0b351396330830d11e9137626e86de89c7138c27286848e3711bc4bc471788be151a355c4630fa102ce2a580b30a8d013602688648d3f024c3e4844f0c9d03d634f80f48b431a5c2d045c58d4234c22adc4bb0ab5162e2e2858a8d471a7429941eb8b7e07aa34cc41317d104fe19a813e82eb0df40ba468d8662238220bc69d082d19ae34c8d0e828b0cd40a241e383c6222a002c32f000918ae38c87568a93021443b405d8e3e0172298c5310e49133e29884ce88cb14c4232452b8a6214aa294c5310a51149e2988526802f152400b454d8a9a005a2a5c54b002d151e2a380168a9f153c00b41e583ca005a0f4c1e9002d073e0e7801683a7074c00b41d583aa005a28ac515002d079e0f38016898f131c00b44cb8996005a29ec53d002d15162a2801688c7118c00b451d8a3a005a2a0c541002d147e28f80168a33146400b45178a2e005a28dc51b002d117e22f80168a871c5c00b41db83b6005a0efc1df002d14fe29f80168a4b1c8c00b44cd899a005a251c71d002d112638d801683c3078400b44478e42005a222c5c30436111202ec7110e3a0172222c6e10bde31ca221c0170e42263a203c3590e3e0d161708524860b0b841e2404d880e005c026881b08920f84182888901121c5c45e834507de129c0df8679049e150c04943458e2e258a182c449009a206c2038017060a12c426284b90fd221d41a2872303ce2e8c221891109463252221c03119450d160188ca3108a11bc22483f30d1223dc40e84570ec90c16026881b080e005c2248447088a00c46518305108a1dcc4188b27135e196c1b0849710ea0bd4226862b022e28843df8b9d007203c2182c0310892013440d8407002e328c223844508862444251887d0b82100c1fe83d3068a1efc3f48875092e127410f8663024e0c12251c9cb18be3502203c04d103600c429884bf080e1bb402e82e1194626bc597871f06c2069c1ac83c4880f2224026881b0892101c2e0887d0102128c355883105d61a2c475858e880f101c1e984bf088a110c1fe44a3911211240448407009a206c04084fd0d4617fc35583ef046220c46a089031609101e44484bf009a206c20384490112111c22280310cc60bac24b883110ea09443468ab909462bf2203c4bf165e069c22384430a6a1124026881b07c2222422280310fde200c3e688450eea1fa441b887507de125c25384670cd620ea026c4450886171c37487e90eee100c1fe804d00620f4c2038447088a0d14444884b002e133441084970cc611ac180821b04122022425c031088e111441b8875092e119c331884b110a1a2441dc447088614d459787ef1076122a425c445088e00c441b8875092e198c23384430a6a)) (q (ReplayFast.packedGroup 6 0xccc1828841075222e21a9c10f063e273c049413f81960d4c02288a7066604fc18283c704921f5c18f836f162104fe02280cb000a0d4c453833310820ea40878931064609d41b781488197032c09f4353808a0bd45908383139d011645382f506a60ebc126884f090201141ed8249076a10ac221889489030ccc089890b1065110e19989810dfa042c1ff442b876a0d4c1d7824d07b6092417a84430902042c2154481866626044394443876a229c1a983af049a0f6c427824904620bd4199843701e6260464e80e50f5110de25c83e90b76107e3488cc4876b229c3488353075e09341ed82310666107c1da80f3021e04e4420828d0b6610dc1f484b9198910de1d7824d076a0d4c1ed810b049210ae0768798876b0d4c1d7824d07b6213c1248333193a0ed40728798876b0ccc20f83b5114d107e1a983af049a0f6c427824905ea0ccc20f8151193a018c4198974883f0d4c1d7824d07b60924085811307ff03b43dd43db909e0ccc0a281c502990ebe17a8333075e0a0c03187d70f960c8c09c835319710f3e1da871f10e10ed6487852486df03b41b6435386a605041bb809c86db010464083da86a70bd419983ad0eaa0ed445381410962048c1b683cf0216043c0a18283051a08c412682491376024c371871f0c821c341b7807106a60ffc20f886d128e21ca20fc9f1121e228a1ffcbf511290f3e17a833313020eb44988755114e13341e780ed07b703941b743cf899a0eb419982f5130224c44968755114e05040a48b1100c20dbc430809286df1eec3cc890f0f510db61d683b505ea0ccc2e7828511760a344b6824d00c6024c3e586730cce161443083ca86a703cc3488b3110e20fa447a865f09350c3e07687fe807300e4412430586660a0c09f806311ad0b4e06d852d12020b164fc88cb059a0b5459d837482ab302450688e915f6084c58d826f04d206c417682ef003a0ac40aa42bf898e0a0623786a50949098e1838c39043a2172121c1e50407074c04941fd88e60f3a0bec1e5012503d616a82cd0e45029e1188a24814b1cb43f7400f8a4a078405282e10132003c07a87c70cde118c2a6854f0a5e120405340a58a4a21ec0f080a50f92056442f817a814b149443d81e1078a1f1c231854f099a0cea007c52503c20b8404c80f50f8e118c2a6852f1a4e107c0b0817b02fa039c07780a508361fcc15f8353040607f426e8287001e0f8203dc2eb00f60c0204cc525060901ee03d87dd00d603f425e8baf136e0dbc1b6809901ba1ff451281f1085e1df43df824314de013c131880b0266110c0508801101e101435986d508560f72121c07b0fba03f451281f1136e0dbc1b6806b097a2ebc04c80dd0f7e090c09980511001090e34a806b00f61f7407e84bd136e28941b7836d175e026406e81f1085e1df406a872b0ed2090c14087bf025a02846cd83ff10010a066cd849d09361bc432f8bcb129216d41ed41c991a6015416582d3039204ca03dc06b00f61fe4140880f058a26bc3fe42c5866a1bb44cb85ef05d60c0410389b51016173c29282e1050a1a2c162428180f61fe4091840700d61ff41b38baf020220c205dc447050101ee175806b0d2a1334187868b0176203c359807b0cca119c61540bb8d1615ac36180ba80f7196403584cd00f61a5437a86f306ce13ec3fe81e70a4a152a03dc2eb00f610dc400407b80f60c3e537880a84c30d9c22040bb968e269a03dc06b099a123c1f7868b0102183c175803f0b26022a035c695096a140c000836706de0db4175807b024601ac66a8af904c213bc27480ba837311ac07f849881770c041818997004e17543a4875901c202fc05d406b85d612d4035800106da0dbc1b3850310a206e42c6835706060c0440780d701be083439687230eb621c20dcc06b00020d9c428807b05d61a5425a884f0602124c0dc887107d223d4187866a8927081c24982dd066a0f8412782848b1b01ac000836710a201ec175836106020274249c213104d098621488030a6d027619a849680f7027457c86950a063354175848f135601ec2c684cf04c2124a2c6c07b0fcd098634588e70fe101ee4d58695096a140c04e8cd50c1e000424780fd00f6289424c849d07d208c423383e7099e163204ec695096a01ac000836d06de140c24787f501fa02745128499093a01fc11884670cb60f9c3b68b8b0c1e1654267858d01a6232413081308b1b121c4b3866703d90aa615487fc80f7140c07e809d093a140c185836d06de18bc0dc858d0b2a01ea2c8c3f50a69124e34a84b50a06000418586ef06da124c27484ef090e119c35185db0cc9125e17083be892700041b6836f06ce140c25a8695135a14dc21485350baa200c22a80fd17ae1dd2065c2d9109d032606580c888531e0429b4419810216021f5c503096a08b460543a589f214da185c6630616126203dc07b062d06e6281865f0372125a03dc49300f506e632c8591171501ae000836705d61a244be81b906b21c7c03541b991ce2132000cbc90a0612d434a88b112b21be44c8810101fe196c35d86b90c1e0c4c24b823105660f9c2ca81bf074a16cc29a81b90e6201fc2e2881b0e721db421484050832015c00082428373140c34a84b512b21aec37c86b9116204044c883130566196c24b8595074a14d429c82310c1e0f9c0df85b314560fac62181b9080a) (ReplayFast.packedGroup 6 0x201c01e807101c5042e085811901d22c8402f816301d22c84041881700c60ccc493416380c6020c1998019102e0a34103814380be223c07480451092048c0198295011f023c18041198c4e03a2085c05f111e0ba447340e38666226202fc0e9008a212417a838d114a017c019880680bf03a41b886a706660e344f287bb01c60bd459083e300bd03a6199810b100e046444787eb01d2043c0a187bb049208942b082470126173c05641438b9e331a09ec5c110d10466085880710d21704645898d1125042e02288490666046444783ef0bb2058c2668a05059203a4085814309be1eec2e7896c8233011442488950232133409cc1bb074e2354082836905aa1d8a08cc139008a212408c81630b4504660228849066601841f78163064209441f0875f012204641e8413981d2043c17a8333019603ac09e81390492201c5b385c9008a058c42440e9808a2124199896b12d22254347817d019624c41c5809300c615240a880e9099905f6199896902fa13340a7814d00c6080a0bec045109203a6074817d100d03a619989690fd603ac6cf80e90126369c3dd417d866625ac44a8a0515f2235444983611262032c0be892f029201843b2417d86660c8c361896b112a0174164868f05ea15246b3819306aa339c5d884150bca0596232864c82c70ccc0b2810b01ca24bc0a780ab02c5059644a803106660594087817d0f76032c0308153034e15241d3809305920934676828310de0ae20bec33302fa0e9c1d082c905aa0b341b58763111e173c45d417d83de069c0be80d306060c1c32e82ef043a3304052417d8666054c0be8063012505f61998cb919d90596199816512620d841d081a702a2018c13a41658f76032c50c403386661cd4138813f006609c40be86a7026e04fc34883330606034c180820702ca281425f81bb11aa09fc16483610d62196414182310b32183c387870709f623b40e9416582fa0ccc2668c6d02c909fe138830301a60c04103817d0d4e0ccc4b5838d0d92043c0b28a0514520b24449828d0d1209fc383862d1a5100ce0be86a70d220ccc174865d0cc22c841c68b6713ca08c43dd85990d920e3435383330c1e1c3c47980330376150a019c3a7059209fc0f2853f0a82054c019894084ff28a40e9c05d11250596266816482fb018403181d30f750596199881702ca1eec030828302a609340be427592d20e2c049416385f2058a138c0e505f209c4085833302c725a40b1809301a20e2c33a832684e3042c199806306921a442a480e5029104de3488137008a210c08582f90666039413888730d4e2c84193806306c23652138c2f901ca042c48d83330dda24bc2a4816382c625a404941d385ee2c820d0c2f716cd059617b8ae705c62c820a0c54318c904de09b825d122604fc0b24137827e0ccc13a8271028204dc0d08817021e074c18241a1851a257c1d74137827e04dc0d042758d22018c171828d12be0a2c10387990462089c4368553133a16242f7887100ba312a138c333028209c408781d3099a0532138c1410666205c049824d050a0a2c103813710da095648e84cd108d050609f8141034321b40b2c21f052a116c1808255133905060228843066601d43cc896d0592205c16d8a05021e03a4400413f808a0ccc2d985bb0b6a210c4368075026e04fc3cc896d0592205c08780ed13ce052209fc5bb0b6a21b408582f90b6604dc348833301ca246c0a48193102e0a2c126809306e2152209bc07506660184031879905f2042c09b82710646039448d819d0712024a09bc06100ea1e6408582f900c60ccc072891b026e288c6b3867302ca227a09bc063066604dc0ce8285049a024a09bc10b05f20ccc40b82750342067433a80e501a101d619982491176205c087838b0645011603a813f0272011409b827f065619d40a18390826f011403a8333027e04e40a1810b04e221bc15c8cf480eb04dc1b6892b008a229c19982650282089c01b835301e6043c4208093051608c418f89cf00ea0dbc44a888f128e1c7c449436f886e21b41e7887286db011419981f912be210413ec381117105061708141099a0ccc145823107b6229c13287bb0f320ccc21b80f306a601d41b6414187b6229c132892b109e0ccc0a08c7101e621044af828b0f321eec118843682830ccc1b74137876a0114139833307b60eac1ff81370f521a9c67a4137914e0114112807511461294022827304fa0ccc1bb8cf512620f1c3338675028204dc24343ff87560f6c453804119020ed402283ff0f7608944478947080e224a1ffc3ff099a079c022827d066626ec292842b8fae118c2a743ff914e0ccc48743ab876a0114199803706a60ffc4538045044e01d401b803b04e60ccc21588a3094a05bc249868302820eac24382b90cde0c92252c71f1a3a22a2249c04504fa0ccc4ca44818566185a221ccc512f62f2a215c8a7008a089c0208c810666048c487888f128e101c59843ff83ce13340a943b5808a0f6c1ff8799044e0ed21ffc045044a0ed21edc10b01ca0d4a1dac86d00ea0ed443943cf928e0f3a1dac947080e21c21d7c0370f310dbe496890686a70ccc496884f029104fe022833304e2018c3eb8322819703941ff40458666032c1a9813f008a0c162668150808b0c1406580450666018c13a88d686a70c14126804506a50c1602280cb000a))) (q (q (ReplayFast.packedGroup 6 0x90466e81710ed202f405f83890ead013634885c1097e154c0f88147009903162a985c10d2212fc23b83d700a60b3416a87230ed61d1c01281bb141a07d40f987370f560f543ba85f3133a083c14e82410e5a124c1b385130a720fd42cb8389017e03140b841f58aa6170434884bf00a60b5416687370f5600940dd8a0d08ee2c244f8859907ea0e8c29c86f10a25014e5028024809b0fd42cb40258d22170401282cd0aa60ad41cf402588ee0f542a985c10d2212fc01285970b320fd41fc8291009a1da4060853b03e2014c27c879f0e6617cc4ce820f048203041d38bb705aa1d1a029c5f913ae17ac1078240809b1a442e084bf08ee154c012859707ea166402683d707aa014c178876d03ee19940fa8bf283e307c429d41f783ee11b405f829485e312fc34885c10aa611dc1ea804d004a165c1fa805307f20a442cc83d703e619940fb87570be633f2029c78d00a61d5c35a86b909f214ec29a81b10dba2962148c2d115ed07de26c84d50a6907ce0fa82f10481014e26d84d70a69009623b83d707aa170434884bf004a085c5be82d104d22bdc2ca823500a60fec20e8539036203043a087710521009634884bf08ee0f541eb802508160e8c0d881c301821e0c3a0877109fe1aec37b839b043e154c14882a103ee07cc3328b0909aa16421d1c4770742051e25f86910b820e8c2058553074a1dac0a387830de21bbc1b385370a7213541fa8665161207d413941478d22170425f85530a02051c29b853909ae13541fa866503ea2c221d2c7b10f12185a1d1ccdf08b207c62698538828f06441b2853907ea09ca060c1b103861d1a012c4bf08ee0f5406081470be612fc34885c10aa611dc1ea80c1028e177c308804d07ae267410783a30e861e3427c8cdf004a0e940d881f10a6d0e9666f872b0c221cdc39187ab0ed6144c29b853507360fd413982f115ba030c1c443a3897e1da43d183a30a262c3c3a343a38d2212fc0d88bb704e60fd429c81f183220e820a3c7570e660e8c3d7879f05aa185c27c89b10ee903062fc89470da630e40a3404d88ee0f542a985c10d2212fc1f489f10b2e28f415980c1171217e42f5899d009a083c3b5827281831a442e084bf13e2154c1f48597056628f423b83d503e22df406041f18eae1ccc3a487af0f3e1b7430b84f90e96335a060c6910b8212fc4f8855307d2165c1598a3d08ee0f5c1ea80c105aa124c0f8899d0be61ccc3a48c050f3e1b741d244938d2212fc1f48597056628f415288b300fa1d1c39582f108d60e22152c69107d2165c159827319ba1db4235807f0936063c29940c18d22170425f89f10aa60fa42cb82b3147a11dc1eb83d5074617cc2ef899d054a083c2498cdd08d60e24060849a892722cc1d381c30e810e8e3ab87330e921ebc3cf86dd0c2e13e41d18cdf107511de2a985c1043e15d215ac2b50fa510762a98b090b2e0acc58386170f061ebc280875688231a9c352883487ff21d436a8c4d0cba0fc610e8300839f073c49a43db87b61b0c34589a687b715ac4bf40b5816a11920a7c14d1a22053a1ecc21f03c909ee197827b06ee0bd445a43cf80ba31921dac48b076a12121dec6ad05c50ed623784ce862f1b2c17d8d48824311cc237812086172e541858316876713841d7c19f0a510c7e395831e87571acc4cb85f10bee0c0452685230ada3674392439188de131c24343898bba2e121c0c36506290de61cd80f8862308ec1b38d1f062213ec07987d886e310fc38741499ac205221b7c56105f61a121b6c081007e1612007c357001d0d4e27d86a286931ad435b872485e70074013826a85370bcc14d432b8f9229da191c71907e20b844e788ef11f2192218fc7770ea10c763e483c4860b171c59b42bd8a4a0f0c1e081d50f9109ee49e82f5077a20b415e827a85cf33b40a142e385ee284a0cdc447124505de17a86a7070605dc1aa819b177225740cf83b30e110ae638c862b11c21532156c7190d8a31da146c6891a510a0e13c861684ff131c5e8419d8d92067213cc2b5055a0e7a139c59704e6166a13ac72b0b2e166c3b4827385660902123c8ab0afd080e2e7867508e22e0c3bc8d4083db1a2c23786ad098e1a142b08854815b1bac66e82ed187502461998321076209440488a1f0b4e02b20f2c30118b22fe417682ef00560f620e9c3e9179506862a188c2833b150c4b9417d8d0e25920b1c0e701de10420adc6c102b5050e29288e1078d046608b810b898e2422074c2e711c9038e51f860c8197182c3018012807b02241f781ec80671dbc3a4401980321324065803d034e0d841d08032819700f400c81130666054464e8063128a2a6412680cb04a1017e01e801902260ccc265805f128a2a64126825100e2032e04981a300822a5a038c06303ca054202fc019099600f435681130666327455581e5063a221a01ec44d003100ce00c83330d5a044c49f80450066261400c80e500670ccc3568113127e011401e87bd05f227f45538251008200ca01ec2f502260ccc030814900621ab4443896b0a9100ce19983790996044c23b80d118a606744b588ac803303a4199841d003209441e9805f1416223a00cc33301d21a9c08583e10066024401e80190f7500f619981a101d10066085805f111e0f8400c821f028500ce074804510920934124827904e6032c13880330f76) (ReplayFast.packedGroup 6 0x12ac4d3446d90e61704263821f18ea3162235c39905d6298c01644398f8e07a436c438182be05e2080c101070110c6217886705ca1f1a215c1e7116e1f2421589ba82cb104c3068164885f0f0c4ab88668853006441a441d90de15fa208c20f00f90a2e2df8bc484b7096c145440b91261acc44a42a7802a0a9a201c5cf178d0a9e009800b054e1f921fcc1fd090d013e0278b4a87ef17f41a4cc4d0691098e1768262812b0d8404a87c687eb131c48f427b86ae09ec33889ea81ab0bac1808c190606083406a842f10ca0ffa0e8c335011a074408843d7899211bc5e888f7103a0f2a070c75901c10e8e11d83a314290ebe415801910290cae29284fb0a3a0cac37b421990a21af45a48c6480070bac0018209060105460a880c702a5000e17583011196086400143a384360bcc44240038536000a1cbc999075e1c3a04fc09f0fc506a60d489290fc506a604f87f70e2206a45dd87f08353027c3fb81a90fcd0ca635e84a3169a1fc415d85ef0c1218045e98517042a225a15dc4a30d7a3192100c5b5004a0f620d4c3290fea0aec0d48201004a1f8a194cd1d03510aee35381a9071a1b2438388c30c1e1fb4156c3e900d1080635e81a913da0ab415d860f04022f4c29087ed153a0fa403487f08403182414641a98d4e1c4a09cc03f0c0e24ca081c5430a36225a04fc1030fea027c376805d15621f7409c897d0fe1061e30086090e39040e04f80c3817e1acc3bf887d0dba0e9a05fc6b319820da4220409f86221fd435980bf0fc20d9c4d98abb0742097c0d4809e817f0c443fa8201128e1fc434589970bfa17bc35986d7017e1f7c5b788211096134c26a80c308de11cc3f683ef0c4a105c3f340c386221fd41008afb16de28344cb85fd104221ac1b583290fba0b444a387f10d1617bc3f385c7080a061c1e9820716b2254a05fc2f506120c443fa8201132e17f42f789470fe230e4359868f0dae080c2e787e70712131c05f83ef0bb206dc1f488f1082e12745e6836b0186040c3b0886487131a2c24184871856034c17782ed060e081c10e8bc7184a2172188c6c306221fc418ac4a316990c462518c650bde087c5fc82a58b821f9a100c57d04022b244be87f10d860a9410a42018afa1a3c18a87df0b7a0c4434587f1043608040f2839714fd0c463fa89970afa0c5418883890fbe1fc42de868f0ade08040f2839787ee2c221c4c7f1151e2472188c57d062a1f7c258838907c60f7c3f388fd008212fc23783110fc2209435688fb0a2a2b145e9438989622f4447e43158fea251c3f8857d140e1f8418a88fd0d1612c45e843158b9e1a2c25883e307be1f9c47e8041097e1ab447d89090a2a045c5e987e5044a2f1a178c6ad02e10b6623783ee827304e43fb42a58bde128c63241f38b3a07cc2cb41bf8fe61a1205bc68919c501a634889c08043100c01083fc806f0204345847100d20f8c2c28037091501a6366852508261fcc43f83ef001e06fc03c844f0c6618c4470854f0a9a133428c8069016d0a8e292869f0ca2153428c87c8853b167c21e83f307de06fa148c0150016004c1e641b188760f4202cc2d1074e06c4604839f14b60dd200dc05905a22d0c604839f140a0ac4157821304d2171c00d405985a20e9c0d88c0904261c8c4a78c8680370a84151801b08620162057c64f015211943978085015e096e4af825a85131a4414442818a0a10e212fc39f05aa30e44188737182e21941cb874884833064110cabb0bd6083e2778ccc83ef34ec214874683eb1b244df41f38ab222320c7c335031e213c1c282d90781063e1e183c9070e21020c5c89107b9051e0288403014204ca02bc0250aa6170416882cd028e0884107829f0ae2154c2e0869113e20fa425c83d5054a015c2018845031611740c8818f15ba1e4a02bc5c10aa612e44f882a507d21a442cb8057031607cc1c484e5093507ce331846b09221cb418a83650e45062e1f484b90d2214cc24e846b01ef1cb4080872280af0f541f484b90d221e5c02b8b990d45015e39e872d00ae03dc24d4147923a051c1eb83d5059a0b441f484b90aa61a442e08597133a100c2f9818b00ae07c454582830f061ebc28580bc83e30fa420b849d08d203ec3ba418b8be60f5439d873d017a2e642348416828f00941ea845d0f221d3c3c982cd07d2154c34885c10b2e267442285f3017a185c28586bb06d61bda097c553025e013450689f10972170410f8a1706020e9c17682d5054904be0128553141a01341d383a105aa051c262812f031622544a3889309462ac4296880683170d8401286c9031626d4208418b8a861c2438385170c36354c0c5860918c9062e68e889282e3131c47d412f898a00942e089b51aea0104263818b02e2128c097418b8ce22bc448480d3143905c623784c70ad6194c097c83d0d5a2424079812f01a612342424147808205c40c5814703e226d441a41f189960a020a3c9b5028e20fa0c5c3610fc21fb405f836708de1fdc352851b0a86097a0b8c0c500be1fb405f86ad11f6146c3fb81478f12087c64340c5903e32043ef40bf898e1fb205ec5f30bf61d5a026c5c11a090096012804d11a9014e00c8c81103d013602982cd004a06ec34885c1097e283423b83d707aa154c02680c5020a2edc0c8818b0a720fd45848597017a26742f987570f5e24da05ec20f053a)) (q (ReplayFast.packedGroup 6 0x114c22c800d0ff2061430786170e160acc27d84b2830b07cc51c828a80f7002403d88110e3213f42ad84a10fba1fe42e7832281c71bac50081348013038c40581851022251c40780090d8608542f783ce830b0614071880b042a00220c2c0e3101617bc2fc828d101d05f636b8157979a1dcc2128d6e825b140c35140e3825a038c3fe868b001225f44078c390186204412287dd00461fe40ab85cf0d8a157c2ff861b0bda100c4d4820703f621bc50b82710ff5008e168802282af1ff4071897d101e30e412287dd06be04b43fc815709921ff440084bf018620443648009100e09046cd87fb05ea1a9c1c68a75069e2ec41cb8afd0c1e03cc5e5412d825a0022098c97d101d038e00480e3025b16ec40040e392fa0d7c3fe813101c60e7c1b0817d184606f441b8789157604b20bec13101c61ff43ee8889099a1fe40abc5cf0d162ed447b87b30ac201d411287fb02ae227a0b4c1c702cf308c391413192fa0d7c3fe868b141a0e841d387f906c204c42e780f518461f742668bb511ee1ecc2b0831700ea1a6400a87fb02af26ac492413186c20d941b5812d8ff620442a186a70695038e3fe82d10ff225f4407800906f20e6c3fd80a7035a06140c487dd00be099440084b90b15029e16680f51846097a011cca7002100260048023043e202c04082130ff20ec44e187b3040e029c3578b47113e0d7c0b34023814e0c04183866101a604b440786c300460174370880b0bde18243008577100a0f4c0714023825a203c361830105d2008c0be81fd07c61592096c30701a60c0432e82e9014e008c63d86d5101617bc040863b0d0a00fc2c784730839029e344868b101e01de63d880a80470c8403b401184262c6c4748a0d04de0074177812d0ea5002601181fb0ffa00243fc82fb087600441158afb14b61a2c01f88bd06c21fec34c85a506421a3436689d280471ff400487f905f610ec0f78213163623a41688afb14b60bbc1b087fb04a60814024828f067a0a840918022801310ec3fe80a70ff61d7c004848f07dd00261f087fd014e1fec25b860f08761d7c19082b710220024018880708de19b440780c31096293435984d30de5029e15b89af102101fe359868f017e29341b5883b00fe134c3da86150de501de03b87fa810f25cc25686c7100901de21083f3102201ec403406585021d1a025c6a70729011e466864a801f11b4454800f008e10dc4144047808e003c0da88110382214c23688a9034e035441f835704f60012007c46d1152003c01bc9891145003e091800f107e00dc429845d009632d4408404b808e069c345887302462b4401b88530a4a01542e3804b112a1a4c0b5849111d2084c09286630392062424c4037801e20fc0918ad110e61a2c23688a9008e06f40d6803710520154032827f112a318c245867f08e211cc03b87a917fe161c103892080ef171c02a81ef05a22bec61c826d13c60ac404b87830f16074a032c8730b8e0f4c2008c6307ce21cc2e3868b072222541f4803f01020c840b4823105a209b201bc04703662044007883f0d1611b445485cf198e01941038225060e07f442a80d3098e122c1e9803680cb003c41f85cf008e06cc4088cc712aa1a2c23688a9080601942c2867f0ac2261c1e84065836620441e98d41006e1b340f6403782462b4401881ad037a21cc44a83ef0bb216ec1f485d7080204a4221400f8246011c184800f10a606f40d681b3102200dc41485cf198e0ce450b88cb040e04940538cee806f214c50b89930412258c3df400f8612048c56888730d16011c0d38525001e20a402a85c70096225407e8d0b026200fc040847701a61a64681847109160f4c1f1840508a6153415185190f921fcc01b864f010e1372025c4c704fe153c1e98d56801f149434a812315a221cc345804705c2173c097800f142e081c10e88cb0dd6100c62680d3025a049468187a5072226dc268889507da0fa4288849c801f30fc40885250612011c0d381230096118c2a784c7001d012e2e78cc70a4a0b84097868b00ca01dc14387a903fa21540738381098e122c0bc815700950a1e112824b050d0e0607383808923232c58d883f08bb20a41bb802e8143028422e44778bfe00fc23b843d146911b6023898d102206d40d989190d86214c5a688a308da21ca23bc58f040e234c4394047959e011c23b88a90dd62cf460c813485ff30e462682fe88ef011c567898d1022036c23b887710a511de4c6881108ee20a406d88cb091b22bc41f4477808e227421bcc190dd62c6c205c0dd026b0ffc61c8c4d07ee1f32097c45f1af9012e2e785250a5e35042a685ff08c6187448a40478096214c292812f11461a2c02380d301b620440f08357072205ec007815906ee1f2446240478096214c09788a310e62c6c41482e1008d00be17085cf065e00bc0a14047959e232c183883f040e27bc09a8829008e0cbc4d0404b825e228c3458873159e048c1d382d105aa0b3441483a1009611dc3d38b3b086e20fc05680d30bde181430385ff11520a9c36a83910c7611c432c840b11ea16c223bc3751a561efa21bc8290d161e9c0c68b3b107e02b406982f504060e4431d8895086e16c2097c873025e214c236c5c1043e35d45fc88a912e20d642f78cce825f11b41f788730b82087c4da8c8b141a2fe441f812f115225c441485ef07c2) (ReplayFast.packedGroup 6 0x2ce2668689137100f60f682bb0bde00f428b8b0301563222058c9b516f500f601e84a305721aac05840ab8c122c0c2e08a84807b1af40a080ab043e00f42f7899d0157182430280ab03da128c66485170a8e02cc0c9403d8c1207b435e84a30842225c081851716922c0c00a800b00260f441e684a7007a1b442d981a0815707b40558517057618245a484cd054d0686592823105a233fa055c4a30156118c0c9c7d501631af4384870b0cce18c44a640ab83da1af425181f503421c2438586750c4607cc05580930162090c0c98a3109ce0a9a058c4a30a9902ae251854d0d7a07d425187090e16188c3538667112e073c12180b101562d344a68009065218b419c825b196a071a0f9c60f0d7a128c44b85cd03e6213442485531292210a0fac6bd09461b3c0fd81f5043107ee266828d0d7a128c0f68609054e07d649183410f9d07ce35e831483db180415d41e197aa209a0edc2411141074e50b883c83930aa440a41c7902626d441141c587d233120dac7c91375069e1bd800e832f01ac40f418583b600220a8c06302a2341a0bbc48502eb03ac0044149801207f442a4083847a1efa007c00f0105004610482331192155c512400f802220a452d800e804b034c1c84011801e232c06982eb0602081c008802511461a2c266840316e1041e1ad800880230044454802512fa228a051c063029100ce5588008804b26d4007401198f6003c60c80110442214a008c8a3001e0bac0188301040e173c181802718320cd4170828504620a6c09a400f804a22a4019817510a60044414883f001e1fdc00c84b510e605dc0048a290376281446a84f30d6a041c15580a282ef20fc0088829001e1fdc00c848f07de05dc45185d904e20044414883f0b9e01d466387a882ef00943144175802220fc4148045010500960088829107e22bc012885300660044414883f001e26343fb80090666281446a82c906c20d1a012c97d114621cc0198175004a214a0bac011091a20a202fc5d905b216c201bc0db13f2240459d82ab06e900ce0198b33006e2eec01940379146003c3fb829501a6087c0088829107e0ccc266825502a60c846764033810600dc41f80111052017c454803110e612e41818a470cba198417686d5085a0a544518091027e0fa42eb8273179a00ca01bc8a9006e20fc008882901a60ccc266868b02a6326c67641538486054c0a680630389020e00787f680ef086c2e1845118b10046041807705a223a417680110b8e21ca098c98d0011020e03b883f10a6003c3fb833100120d5c5ed8a9f0f9101de04180771145020e41f808312fa22a2090c03f1179020e12e800f0fee020c429833114a213cc29284cd0855020e04182cf074e29440b68b1a810704ec3f78a0c80cf019c0418120810f078400440778c521a2402e80698d861112010c46f05d6131c61540098012021c0108076801301a44088021101600241ac8947101d021e004880f0e3e1a243728009101e1c7c4418a5480d3008440581310112183c04388071b3601a2098c0090e32008440588f3136a1fea043c00906fa1b24010880b00121c644b986a5152205d4402819708c20b9404387f911a217bc1b98650810f04c404341758d4a0cfa043c00905c21c6404483e1015205d4043413180121a9438c817502ee04c437f8d59101e00842c4880a826304c400441778d4a07d4004417586fa0022098c6c90775008601081308193111c632407b898e12a2010c0c902ee01ec01880210012149436a89970cba1ac4408818506060c040ba837d1186087410686a7100e1d4c3fd855b100103260bb803100420024292818501921b5c4c583f107ed032601880210bfa17d40bb807b0d1600243b984d109a613540d388010d46201c23784c7072230ac5c380c905d211ac570834e834f00241b0837d147620420c4c52508720af20c2c00905de1bac47487dd068a1fe20bbc07b006200840bb8811030a0f4c40080410b760afc4038d9b0bae12e40ab83fd08021b6c36b8a47084e007431f8348830b00c4010800902ee2044224807b0d1630e4364837d1186201c0c286d50db61974181830101a6081c242848b096224344008d9b0b66055a0c2c031004200240bb881108921b241be88c3100e30e403d85ef0bfa06144c5830111d2081c53587f8830b06143b9417780f600c4010868b149a05dc13f88071096061626984d50d4620020bbc801132e17bc52686b300f600c4010868b0012212c45584d109a613546a086f30d46157c30788070bda11bc263834318561a14356846a80f701ec40886b3006200843458009149a265c42585ef09a2134c379803f0c1e16dc48a88bd1a8101ee018802100120df40ce40219b66306461c807b0bfa1c94010880702ee20442378c390d1621e43ee84c916d20e2406985cf156e1fe20bbc021100e1b2400486a519661c64237868b06fa0dbc548870905320f5c29087dd1a82035424587fb12ee05da03dc021100e11bc60c868b132e1b5440886b10d4a0dbc1eb87dd0dd60ffa010cc391832123c40083ef0042265c36a86db10221964277840d0f6a13f447a84811291008624783ef100230e460c868b001217bc2fe8725081a1dec3da807b0ff6008435985031296168420b833108ce198c2678c2a8043123c1f788010ad6002440883830e3213f42dd8d9b0042)))) (q (q (q (ReplayFast.packedGroup 6 0x2d64465856b016e106c0778037801214b4480803705ae244a05bc00b08f2039c28b80090a5a003a02dc0330062002c18382070606197436a85ef009602dc2638869119620bc33182e90d1618ec245805b07c619cc2b08bdf079620344318caf15b102de33f847b117d012e01883030cba1b542f788cb105e0c1c103866100661a2c5c3804b12ce121424389250b020f7c1f18a850b6607f414b85670bda08c455682528097002c019868b170e0c0c32e86d50bde232c4178307040e0ba4025881d0906016c339856117be21541e5800908f214b4053c517001d016e345856b0b02258400780a71225012e33f847d117d00ce1cc804b18f6016c01980b7098a21c205bc04b11ce198414a80d30732016c019821f18f602dc44984c7090a0f4c2ba80bf8b8221c205bc04b052a03744738abf016e0e7c1d081ad01e902de025829501ba31ec1cc805b0066239c55f82ed0cc626d441e803106c202dc1d381bd024a1e2424c800f12e213ec2a18b5c816f0b5416680f50f16266a02dc04b0986239c176829501ba070437583a1074e0b4416a821f0366065439383ed03221ce402d85390b820fec22d404b8366002402581c109860e9c1d086eb10ee037417f898d1141012e1cc804b00662282025c0310366308c61c804b001e02fc3598a4d109620dc26983a707421bcc16a83a480971bb4018804b0962308c3d88c39098e223c43681b30a860a0c05b8421033a1c4c1b08c33107102de5ad894907d219640be404b836600241cc8033114202dc168882303be003c5b186c900960d420efc0b7059a0b5409940b7873e06cc0048c23074e06f441b87891576003c5b188390d92012e02580b70d4e21620d9c1df001606cc06d82c5074d077e0d980db07420e9c18386eb06d608740c741c781de039c3ff41c381be035c42e419b8d16105434c419586020bb455f872b0e8a03d41d3839f038603041578b5683272edc50b81d712b6063e66180f4814b009c106836301ae02920c6c2d1111105a65db81d7142d040e27e810307dd059e364800e811f023c18341338266308c3c44133874227e40d68168814f02fc5b28be3106e1e241d0409b8a86003a03fc09b037a00941f780a709fa003c03f8996814f06b409980a7073d04ce06d8123004a23f409281bd0266308c3c4800f0b7606b40de8031024623f40b4802304f20d8c15882b5051207142a886d5103e20d44b085ef05ea080a099c361024a06b40de80db004a034c01888690c76308c0b4878906c6003c41785430d4e2a4438484fb0a2e12646a08880813700c4091802511fa0fbc06e83a707420aac0c681330136059c3d3836b0322003c27e8c23187228341d280ad031e16ec434805b09321cfc32d846910ca1b520c7c0310b320a2433086d5053e0c020c6c3a1074e0aac0c682d502cd002e262800a8283146c00740eb86ae002205dc399122e000405d88a08003063c000800915f20b8429281408003063c0ec86b3008a20e419a82e1092e31241b085250002223c23784c901d60ee43338b68831f003c38c818e830319f450d416181b604c205ac0b50c8d052e23884cd090d04ae579814a8237060400441158fae0ea42318650819b045c23784e309ba034423f84a88167149434585b707c61064040844f087a23846a084710546118c31c80930a32152c26684c708fe0fbc0598321104a189408a84e301a102ce2dc833b0ce202cc0a14047819a011c55140f19182163a065c89300d620f2063cac1001101fe22085fd0bea01fa03dc47105ea2f9a01cc6b3171500862e38015807a21c2005c01510e2002c007812300722b4c34a88fd09860bac03d868b004101ee1d5886c8017048c01c8ad3001623f423784c301e21a9428d82bf07ea210c02089050ad22a14362837106c204aa01cc039024623f423784b100f621b43458b81077900e606380388193058400440c78d1621b403dc01518f621c201cc12311fa1ab4005846f098612c438d8391103a120c01c879900f6145454286cb17bd0056005812311fa11bc26184b10d121c6c1c8881d09061b0c00a882f0d5a20941de8bdf0eba145423c40158986048c47e84b100161a2438d898d0d8611bc40e8391002a1d7406387d90a36145400780cb0192236c42140158d120e4409185ac8017048c47e846f098612c400587d9023621c43448391103a120c06384350eba005c00a86ad02e2010422b411b801612c409188fd08de130c08d886d0e2e150c4a38ace823f0cbc419400b8986104c08f800b10e1047e261812311fa146c00784b108de046c4a3886c82371a2c4e340f189861124091837d0d92230c47e40b788c6077c2a740b38a3223fa01ec00b0d8200cc1ac819a8067128c5dd8d1b0bde00cc4268a43108500ce01e800f0166133418884a3096214b401940b38946002c5dd815a815726d44154015832a046c1c8811e802718843db83f307dd002e01e800f0016128c009871d0c12346a009c4a315ad002e00a800b09462eec6a688190b82208a005c01509462eec5ad84a31776263417080150b66244405586510192117c33d800b002602cc07880b6802b064c00a41a199220c020c9c6010d7e03220a0c1e714e102c62aa85f30ae5005600a835909461b9a00acb03028202c4304800b002a004c1e683d1160617bc3af8d351649050658185ef118d) (ReplayFast.packedGroup 6 0x41408f8300820b0bac082411f843e2282082c8a7107902b645080ad017f26d441e40ad9142154c682825d00ae214418480450fea002c05688930d5a01143fa832f06ee0bd408f895d19da0b7c07981430f42077407583be815b154c4f881330c2602b202bc1051142008c3fa80bf135e20f40c3882700320ccc02b813d0aa621c40a986f10265015e01187f5017e26bc41e8187104e00641cf815b00ae21c20c3c02304363174404808f1a0a07920adc321073e0b241998251143e018c31e413d86c20d9c41e82f51149046e08d8176820b00f4082886d0d860e64011809f00ba049446a880906c20d9c411883906660bd400c890f0c3104963448124820b00f4344805d0d860414092c1070dc904161cc805d043e1b0c011809f0d120414370805d0bde061c0ad84c9027a2fe2082c1bb074e041446a812506d21d8a151c8d50079046e01a811a8043089441380211012058a0f1c33100b606d2034c069102901e603c87c708c6078a150ca5b107107de0c981f704590a360a08195047905c60a0819502e109e60c9827884b7209c52d883c80870b1c021825b00c607ee10181fb0125069e04d8291034e06cc146429b81360a6a14fc2a716010a6e0c9823c852f1f5c1bf83a908c6010c3274295832607b411b4291836619e40d6819d051b0a44045428b83e608b2036c5fb09e201b41ea843285131a2438f806f17f1094e00f88d90fe10926170833503b20f22123c03d10a106c6421865501da0c2412e83af091e039419983ef0492091c0d8875e8493195412480ed19760ccc0c981c50649091e184825d075e243c01e80751abe21420bfc089113501de23784c702821f62034c295007632d43f1404784360c1c06d8161055100ee12e806910a205fc03b82a904a606cc044824705160a3401f80810d16022c0d5819b0b1e15fc1f78047007632ec43f424780d2214403b87c5055101de0bf806910a2026c35988c100d221440bf809b02460a6c12380771099091e040803f04ba1a2c0cd858f17e2052c0908b0082ff01a4428817f048e0a5427b884d007e0a2414b829b8d6604ec60b86d709ea30e4392429991ee1ef214bc1b3011208f411681a70442050414b86468513020401f819b05122be4044429788c6117c1f7809316020b0c2b1429580d20aa2146c4f71099091e0bf828b0cf619a433c828f051a213401f8246851f13340ba8486851b01a427b885085171ac4034885114520aa20bfc28b0bc617bc12e828d1602181c530817f10990a360348851132e06b2145c5ef00d221440ff884d0c0e17fc580828b0bd20aa2145c06910a2265c0d341ff80d221442e181fe80d301743448bbb00d22132144c03f01690a1e465882a850705d45b44257840a071412b427d87d212ec200427b81ce03bc3de4279838a08b2139c3b3046d09c60e288a4834b0e2c0ac81a484db077c11641798c1e0ab4044416b9aea210a03cc16b00f100260bc800882f705ec00441cd839a0022077c0ef001107760ee800883b30764004425586ba0022073c0e7001105660ac800882bf057c004415d82ba0022129c6ed0a610916376852a84871bb429340438dda010a007c70f001d08f6382800e846f1c24007422d8e0e003a115c70b001d088628f800e843311240074209887e003a102c38f001d080e1c3800e83f70e1400741f78726003a0fac521001d07ce1be800e83db0e0c00741df8c46003a0e7c61b001d0226044800e838f1c0c00741c5871a003a0e0c719001d06f6388800e83731c5400741b38842003a0d6c6c7001d0676362800e832b1a9400741938d4e003a0c6c6bd001d05f628381f682c7008c0c641538972168201bc6a1006d033617c80cc827f1a3c379401f8046007a08ac3ad022904e634e81c4805f0114017405785aa015a099c69d12910406350810082530ccc0a94127810204e2092c4b50459040e35986f481f7195c18640f585ee215a05bc6cd046d020e09f84ae80eb173c03a407f8d4206e202dc33104f901463438950809719d4333853d175100de25e80fd0615000e01880028067073c004402380a2016c0b58037009600cc345807f091616bc33f847115de080c2bf88270b66008a03fc05100b6012c01b80330d16034c0e383071636158410388270b9e1612028c03700660f4c1ef8c93006601fc02d816b006e012c00580510206003c0418893016e209c0108022816f017c34d883c80a3012c01b803300fe21c402d800b0b76020c44983e90802015402840838d1611bc263802510aa232c1de883c80a3012c01b887100a200c450086eb0b76020c094812701f60c1c181818f041a19841ce82b50f7d020e025803710e200c450085bb001607145e5849b0566198c0568a1106ca020a03fc05b006e012c00580330d16048c0e08767074e003c16888270dd6280443b819301a620f435382f50ef20ed46a0892508ea133a02dc00b05a60022025c97d006500de01b800b0dd630642058876806f00c4019868b006e01fc181830711961974330820701e216ec02583a7073e06f40d682b502660dd2025c0330d1601fc181865d060e0a7c36a403780661a2c03f800b00661a2c2b58303060e232c32e82070daa17bc025805b08fe2d642c185870abe02dc5428163006d02de0058307040e00cc181865d0daa17bc345804b00b611fc2c386790b06)) (q (ReplayFast.packedGroup 6 0xd6128817e804f056c01a8001004e05be0bd87d10422088c60b8c8d10ba070c5714165982e070a0adc027000205940b784f702b505be000816f007a060441e8009112606dc0eac03d02f305e443841b7813600120c0ca6f000105ee27a8caa82df009c27b800082cb009c0b2800080b3064c0b38005038a01641aa416d833a073c1464165843601a40b28c030fc5059610d8bef099a1432013c02702ca205401187de82cb009c00081651a86056a0b2c247000217e40ff415b804604ae18887f4806b00f44134027830a026c266854f0a9608a4231822100960514049400582ce09e2000c001000a22840138af9006a04ac01380051142000463f87f105c207040f989cf11de024c0ef8145045606540b28528806b04ac00288a10002009c279884d004606ec3f88035003212d462d8a47074e235406f82fe806b213401a8026828b059c102826c827313cc60c8c5b148e037c09a412b800a22840008823004e04762798a50814b316c18184f509da098a013c027000a22840008a4d18b613d42768c390e4a25e413b4083865e0864041815b1082088404cc1670529020e0f68219065e01140c981d511c20934496832503020be414a81410239009e05281930132009c426832f03da0b84173402790da029404c80051142008c3f88019066612e4013808301e50406110854c814b20e4052884d01320b84465884d0432026400080d301b61fc419a8917099a0f1c0a281fa814b00040c780a48133000441180990202064c0f6811b196a1fc208dc331036a043c4ae4113866226ea080c839000230fc3f88839099a02641cc89171196034c0bd40999046000400288a1109a2984024c2d1074e2c6c0b68a528013044c03b40018002001445080090092026408d884d008a040208dc0990012001406188a081330124000809901d6267a04cc0051142002402480010612213401187f100320ccc0ba84cd0236123c4b383ef10da1d7c0db81528093002400288a101320124080c8790fe101260048005114202640ba810100020cc4530882310da3534474899705d20bb41778c190bfa17d449d885d111e0ddc18382f3121e08c402441018132002400288a10186213204cca611046000404c80870a4a04043f88d4d10da01540758377168a09ba080c52502550266411884d1a9a058a004c0010326026400481ed065e059c17a8ced01d6099c0ee82df077d002604c800900020014450884d00461fc400c8333096a009c4368b5b01e7064c17a81c502020c940798231027105a617a82708133002400288a11046298404c87f114a213bc6008c391115026604c884d038204ae000812981d605ba04cca611046006c004c001001208640f6816701d60aec11740098002213401187f1030a05d42668af116c6152c11480a702523322000c009000a228441c800101aa1fc2004c009000a228401880010fe2008c426812b010e03ac5268997013210b42fa836116f21dca000c00910720014450812b02d203ac0004169935e2132095c12b1071002641c8005114200243f880d50fe20bac0b4812a83b70b841f080a282f708642a7854b04522bc4231804b014e33240fd82ae82ef021c0f980eb013105a6011884d010e0864011884d0606034c0f980eb02f60f140ac88408257296c41140a38432097a030c087043207cc07583c2801320e4051884d001200d641c800503b500260ba8185099a05dc150882316c608a42a5803507ca050400480610255028e0ba81d90382296c411833505c20f1c1b080a303f5046e00c84b910d902ee26681750235001602e8005109a00f43678057031a008c3f880bb1072064c0b481bb05ea071413c8237141a208c199844d13ca0ecc160835482d3001442686cf00ae063409240bb800a213401e86cf00ae063409280bb059a05a20c7c0f91196285c1b280d701be063a0b4cc5b02d102ee01e8005109a1b3c02b818d140a0492052c3a701f2232c0528a16800b1c7c16380bb05ae094c163825505a620e4197800503ba07343eb89a285a70bac16a82d30fe10b5e16382d705aa1fc40c682eb12462d3c12a42d7915e20e216ac8d9058d02ee1ac82c70176240c3f8883905d60b4e0b08302858f208c16387f10d8632d409242c786b2208c52d816f10710b160f982368587029c14a42bf8f92362a0e3c1c70a990af60e0822b044206d215dc159010e0c7215cc167045608b40ca83b284cf238c0ac809284bf022432780a908c60ad20fbc1dd012504a60e782788203064c0e2832680b3339c192402780461fc40d9808900b20c0c18080d3004e081c53083e10c42097c266809b020220e430f81f70251040602c83010606009c1038a6107c206cc044862104be026c0b3828d0202223a12fcc3900461fc460c813501721eb4030855d082220e202cc0230fe2022417482eb1072059c13c81c5114a026c4118a6100372bec168801b04ce0162080c02305d62aec12081010136097c1b0822c834b043c0d242b783da064c11642b5836602240fd8291030d0ace01187f480db115403642b1828208da157c1cf04590ab6044822c8557008c42442a980aa2bda153c2e503820f1a0c3c089038208b20adc1ed04320f1a0a1c045065e1fd42bc87a0827b008c42840e985ea09340748cec823f0d841bb8c33107904162648892815b21c402b8851015a) (ReplayFast.packedGroup 6 0x16e00080810762270c345828f00b619d40fe83ef049616a202dc00107e6132419a817503b207440a681111082043412785aa80af00040d98081007e066c0448635034d013e0008081007e066c0d9808903820ad414881ab011608f40428aa307de07d444f404d8ad60002025caf91125007e57c801e808f03bc07387e48077028406c403781fe03da008c2ed03850026307810280030004004894700760044000803700e604aa01dc0010012251c01b800900ae091c01d81e70a4a1334114854f0a96118c02580470fae046a023c03d04b500ee02282e1066a00f441e89bb06c21f1c038807e806f004401b8af9001100de0048011006e00ec494801f803e1fd201dc01f013d00de00880370012000410f868f007600042e0892910e100de00480110002087c34780370077079425f806d18b60c0418382770162197417680df0e4a1cac27f84eb02f900de00085b50b860542008c0090022251c00040118012000402b80ad0022091c01b812b010e097401e852510e20aa416480eb1286062201bc00900ae02b40088247030a03ac05d40118076011c02680090d1e00042e18057043e24a43fa84c3191e013c0758011005a0c8417a837700b6234c1828037059606bc04b874d0e8e082c0e580bc80b7041c00040118d1e0bac0088993063d011e00480570002011c04f403b807600042e1821f00b6016623588e880770134004805700750136000821f00b20564000821f001223442fd85c30aa62df402e87f50986013c08388d3060a015402682cb046a23a458387bf07da2642083c5c307b101762e1821f05110166000821f0012170c02b812300b201740a2805b866207640758377077e0b243e482690462016a02ec001001223442f7805710a2017408340ad815a002402b817b026224a40a288a7104d04c6004805702622142056c0010b6a002410f8159133a17bc0b080ad104d058612a871f0dcd0566004800100ae21444ce805d0bde041e08386e682a3002402b881507c205ec415825106420ccc46f8a1e828b20f412a802c811f0ddc1648098811b0f141a781590f9101be0e0806e80b3086c2e18144806b0164047808d056e00d411541258cee04920a2c6fb074500a60e681f6801300240d9802903820224092c1670515028e235830080c7095449140358cfa06b43aa85288013018c01480090002028c01a410f85c202a201ac5890fea059c03980eb01521f2401a8159045d02a60e081f302ce03ac05483c50cee23940ee834d0572099c14982c0814700a40008063014601cc0d489b50fc1028e10f80a3017f058418340a384aa0e640d480a28157059c0f980eb051608dc1e183c103321e12054c1c102ce07cc0758145078a08dc0cc81f681271f9c61f882e80df024c217406380520024000806f0152085c12e8b8910e224743548063107902a62da80a91916209a054c045038202a44da8125107902a6075824880df02a4000802903721a2403788d081530004014818d037226d405580a9102502ae20380288153023c15b409384060afc0fd406383260704031408f83be0162031c14500b30cc40f68193109e0a9c0878092806b11ac4734029811e000401a8151005200240478001006a0494428818d037a016405f81b307c2022411e81a3102e0604054846500c618f40554059805200240478001031a06f410f8a171056064c199826505ea0714139805882a301cc3f141258bf217a2047c02900120004092808f02a104960048001006a06f40c682a306c2080405f4035806a06340de8124806b00040b5803502a331ec159410580461f82070cabb0bd500d6004816b0052023c0004019905e00d42478018811f31ec10089b502d220f2014c08f102a00a40c68009000206f4092820113ee02fe0d982ac811f0004014818d0d1206f4222403780aa2a941824029806e04f401440378052008c014800918fe0722014c029104e00043ef8037038a31046454037936a204a014c03700521fd400480010062086c2e18c5d03ca12fc68288dd060e3164047866301a60f4c0dd8a0511aa0b3c0c18281020a1212014c0090002170c10d89d70be217dc46e830718b23064177898b00521d2427980e0806f00040e4816f10a1002601b800906b200dc0048219031a248a01bc009006e020c0008151017d01c62658d6100e101fe41e8893186601fc0954173832a0ac20a8c037001200042fc815080ff07a4266807e82a308540ed40a3936a00b204cc08701d60f1203fc33502a100de0048219014600dc04c825a806f028c0048001036a209c27d8141112600dc41e821902f2001201bc5c30d2612f45be821701fa01fc01b849d093208cc11d865f08d2233c2ba80bd0fd205ca051c009043200042fc81b702f6204c0f6821f014608ac4ce8088814708843e48bf90b6616d405141b5801208640bd81d5025620f40f381ed066206d41e341d5800207546a187de83ab05ec00481b7026e204a0dac1b5057a088431c854c821f043c02d825905ee34820dbcd43000105fe0d9819d041208b209bc1ed0326046a013c1670589002601e817f0046000400487f5054a322a004c027000205ec04d8009107a04dc00c4009991617044178009006904de0ea8004806b0fbc09b8034830302241f0864e82ff00f40b5c85102d600020bdc9b50001056e3498695075d))) (q (q (ReplayFast.packedGroup 6 0x3c003812315f220f4413806b0476000a007c07900ee01fc23588e90506003a03cc07700f22be443887f50982209a03cc25b005b03ac1cc802d0132033a03bc07700f201fc57c883d0636032a03cc07701d60b8404281d9066a0e64016809d06c224e41188a6d050901de00f808508d601e4075807680f301fc3fa8301132e081c10e820d060617bc3a980bb0172028c0ee4077873200b423580d50606001c05180d301ba01b43ed8183012a03dc1a6834f0632057406487ff16a204442b3407198b6098c181406f81a636e2031c0eb00d202a40b3806303be18cc172898f0d0219bc17d80bb10de02f2034c0eb00de0704092806280cf0cc403781d915aa0ddc0638243077e06943e44063815207040f9816700bf0edc046402986ee03ac19780e90052125a02ec167000e03ac1178ca90ba1015e33c8681012e3402028c37701d6023201fc4470d86018a018c3350a4a0b8409789bb035201e2009c07f050500460bd807f090e2d54033814e800f072c003400f832e204a003c01102ce06cc003807f0102022401f808b0356004c018847103ca014412b849f001d004e040808b00fe0514310801307dd014603f8471016e07940b7841a809f029c2a54013985a21fa008c08100220c84009805d006301fc040803f033601da009c091000f00c4009807f000e01443f1804f0fbe00fc02b801b8426006a027c031009e004a028c32103da0704044803f030e049c14840078062004c011800700d2013e0b3805e800f013c03f8013114e00c403881ed043205fc0b580510206001a028c68d0315001e009803100e207b410c817f02d601fc4538321010202f40588207000e0c04174827f060e034c245867b052a0adc110844b17f9013e03f803101320142018c1cb002602fc01887f50166027a018c0bf002600c403f802310a2229c1908081016900c60118321016601a412881b707c200c40cf805f02c2179c42d832100fe020405e804f07dd02ce42d86b300fe229c040803f016603c405e84b7000e21ba05fc013064201fc04080bf013e229c02e803f033604845e940bf804602fc04c8850817f004c190807f0102229c05ac03f0336017403bc1210d1a06d2039c2f908de01dc08b8c5300e60342051c0d901de01b203bc07f0836039c066806c809f03340b54013809e004c02dc1bd02b1004e02780130fea008c42880a300261fd40118851009e01fc028c1b301020704044803f024e0a4405a823d011607440fa83ee809f016c0288207009e081c05f405180a2016a027ca170fc1004e3678011002601dc53681050fc220ac0278207060e036c0bb40578102066c044809b00ae069c0b683ee80ef004c0088077020a028c415407780260044071833900ee01a401180cf94b61f7a03bc1b3010201fc1f0814519de046c12580f703fa0f2c02b83ef092a01dc14880cf0d09038e00980110147076c027401380261f8404ccc1901c500860fe807f035a249420d84cf02be07d427340138022020450b8a5b01aa087460c87df026a0f840a280b90fca022400940118022008441e89af10a1008602d80110132008441581e9040e028c0ba80e502f2012440940a380fe052c266808100fe00fc0cd8b1303460a7406c81f90f810086536802107c20984034409980220264061882a8133016c0088af900d601fc14189af1091016e008809f004620ac428806914da00c603f885b0331004604c8011107a016c018820703a500c641e89ab107a00c41f08a5b104d00c603f814b0062079c26682eb010206bc08d80d902d617844748827066a2ba4009814d050a1ffc084884080b701ac44989ab00fe2da2008c09900fe028c08f81e9040e016c4cb85fd0bea004202dc05b08d6068208fcaf9132e11ac2f788eb0319028e53681e88133028c41e82eb0fea047c5a7883d0302149404c883c8303081c01f8081033601fc035889308de0fcc46480d3192621fc0dd82fd10de01b208fc0a3107a0bac3fa8b4f107a020401f81b500fe046c0c0852501330bac474882705c21fd441e82eb00fe0c0c0128893023e02620c0c0d908e2020403f806b11260fcc0c081be814707a410380a3142e300c3f041e980fe265c2f7818c83cb1b340dd401186020c1c60b8010804301fc35988c1035d0006010800083bb1e1c00040f181e200020cdc19b000107561de8000816702cc00041d195de0002006c00d00010736201800080bf017c000412f825e0002017c02f0001049e0938000839725f400041c585c600020ddc36f000101d603a800081230244000418b86da0002026c04d031506e61ed8000836f172c00041b5913e00020d7c419000104860908000835325b400041a393520002028c0510001067e2ec800083331abc00040818102000201fc03f000106362c78000830718ec0004181915600020becbdf000103d607a800082f72ed400041798f2a00020b7c9a5000105ae6a0800082d32e0c00041618b4e00020accbbb0001054655a8000828b270c00041318bfe000208dc585000104461128000821b089c0004107809a0f72081c607000103fe2bd800081ef0f7c00040d987c6000205ec57f000102ee2c080008163161c00040ad8b060002050c5610001025e2af8000810b173c000407f8d160002039c19f048901c610c81ad058501b6000868b07690176000868b00f5) (ReplayFast.packedGroup 6 0xc00481930fc6002c03f8085004a040c098829f035a11c407a81c50d0a09ec07f848a804b000c0038843008205c442483e90b76026c01283d307fa114c32882db102e00cc080402580fe05a436f80ac800b001c1f485bb0d22001200fc00300121f8c001809910a22cac0ac400f80120cf407940098006027c01a80030052027c013802d067a008c00180070016007c2dd8041102a015400782ab07d2054c13e86e90a120024425400f8d5a0094007402d8006027c01380290006001c0058697003e16ec0428997149a30e42fe803705560fa45e6802d02ad00de003804100fe1ab423782f1098e0e4408c881d0a2a2fc40ee81b48053000c04f8029006b00bc0118003037100be001813c8053001c001809f004e002c00f85bb0d2e00a415583e90046293461c882b187e055a014c003013e009c0118025050d009e0018879013d007e0018023108500262118c39182e1ca402687910075001607e8c291a2e12740a3823f03221e3a001c0030012001409b8003000a002400381e7043200a4257801f105e204c6488027106a00bc02c4027843205040ca8026805f001c47484cd0452013c330813b162604cc3d885d316ed007e01481f3000e12bc52d881903ce0864348804102e21334114804f103e2c941f484b90262073c0ce8a170456007c1168207043a083427d823f02a212744fd80368053079c10c8085066a00a4524401f800e16ec34883e90972107c07d831311ea0d8432f8353045500160018009043200bc00f8035000e010465a88e90fce198400281710c1e04cc3f640358012007c0f68003005e097410c816702e600fa00fc02f14b6007c474402f800e000c0048219005e20643ef8035032600e440f8043008b036c1818661000a183c0994043832600e401fc19303da017201cc2190282009a01ac02f0fbe000c0048813067630fc030402f8012000c041800705c2000c0048219010a04bc0188041005e05dc0b880070d2216ec01a87e1106a1bac06d83e906060c1c33082ed043a09d201ac0070b76285c61f88cb040e087410687ed01a6035c03f83e90e56073439d8bd3138a35da018c007008205c447e402985c20864014402f800600240498176805307ec23181c70c9d00260018009005200bc003803d042616f452d883d06ee044c59681e2805f00a4004800304260c0418382ed132e17f42fa81650a4a04a42354029801200a4001812b196a001c001812b002a015412e85bd007e1494075818903c2023c19d40298012000c109840914b60c0418385f50bfa0ba417680d3003e0594014402580fe0092014c0870a4a060c028401f8fc232d4235400f950e042a004c003001e007c0038691007a0024413808505c2011419a8029137620f423583610602081c54082848013001c29281e70d220024257881909720fa45268bcd132e17bc01788130662054c27d854b0a9a114c231854507fa1f5c16e864507a6078c39080ac8013149404282e1066a26ec1b080070d22265c2f780090c91007e003800f091e23f43488003007a007c41388190fbe1acc4cb83e90dae17d42fe8bcd0ee600b606d8070803f001c001803d091e23f4348808505c200b400f812b002a20f407e85bb07d20bac4c18a10803f001c29286910d66265c5268c390bde17f4324860f0de61424017801f0ee500be4cb85fd1872293450b88cb041a070c3b9401f800e1f8441780db1b0e04ca007c003007a1494007801f000e01042658013005201fc640846f081e204a014c0850061003e0018525007a003c00fc893103e0214170801e801f000c01e800f0052209c3ef8c7d01b60292014c003010a0b840168003007a00a40018034805b1494017802d133d00d6292801e801f001c0018525007a1a44043800f104e1acc263854b01d60caa007c0870a4a0214007402d800e0a5c0988114803f001c34886b30dae265c61c842d0bde1924307813f0dea134c0c8850e801f01fc263846f103a152c03985150142003608881b4800724a4001800d001e001c0f68331008a070401a400f801a000c00f800f0272096a007c00703820cd404282e1001e02bc0ef884e803f070403480a901d610c431b8062801f001c0e08335010a0b841e380af039e010a006c0031596003c0c9802d001a1fd465a8143003d00360e084f31452294436d86b1003e17bc14a800d09f632da016c003001e07040c981ed02ce02a407582f500be02aa007c00f027200a63fa8c3f1079003e003800f000600a43fa883d021e209c10981ea8053043c016401f904e31fc3ef4003925200a4001801f000e0cc40208c810072243c0258056807300e4438405781d6019a01cc007095e1a5c40c8869042629344cb8039096a13a427785f50c260c043ab866314560fac032401f803e001c0148697095e2b2c007805700da1fd4413889304260fa42818c9707d61ba4309861108aa07c2036c00700da21e447487ed0cc604b202bc00700061ab42378029095e003c03f805705ee075403c87f5104e0154109826b06ee060c118832d01a62a1a03cc06d04260c1c069818280db21e43ef405780da318c02b4077814601ce03f814880db028c02b80e70f39015e00386ad08de01fc02080a300da1ee407b882500e6045c629805709c20342014c003008a007c00180450051003e43880990fcd000e494807700f2)) (q (ReplayFast.packedGroup 5 0x20640078813018a001400684cd02f6001400684cd00fe23dc00b81ef0f71003e0018309066e003c009401b800a003403f84cd0036044408683f8803300740698b1b00310076006803d000e00140018851003216f40208843003a20ac6408849194e005e002800707d212e4006807f02961334242848707a605ac23383fd0ba61a8c22984fb0016005c5268509030a13d40e18070803b000c00c825d0612004619b8005001a133403f88f707220042009c005001a133403f8013051e11cc0084019800a000c40a80190006205400e801b810a006a00ec003000a0034266807f102a0444086829880370014006807f029613340e681b502d62e32007c7c3119617d42fe8d2b02c90036006801b0e02001c004800d00360b442de8213074e23a458d826904de0bbc11c801d0c860302006c1cb000a001c006801b001e209c02088710b7612fc502818f004100360e58005000e003c00f84bf003616ec0208827010a0034010c83d00a60ccc48780f2801b0014003800f097e05d434889af01f2285c4658bb7001a0d8c44981d707d218fa00fc1cb10e1006e001800f0396214200cc9ab036220aa007c005001e01bc0ba400f801e047400180070b7a097436781c905a20552007c00f000a12fc25a807f16d221a2007c01b001e00240038041183230e400c84af1032083c03e888b102600841f480c48033001c61c8c19010a003400c85bb041e007c1f4888b00431dec39e80210056041a010c009080235dc10e894e803f00140708428803300141208018801b001c002804100fe065423784c902de365c492848903ba00341e5401b8006003c40a80851832001c0018005102a210c2dd815b003621241f4801f10560ccc079401f942e232c10e863f0269006e0038003000a010403f848f032a11bc26483af02de365c4928a1703ba081c0da400f8186000c00380050d6601fc40a884314520a0c424806b0a0620ac19981528013048c002c01b000a316c60b8c39001213d4038872501be3132004cc5b0dae291c36d80df07ed0016003800f0d2200140048023008200c43f381710b761fb41f48c3902ae262c52383010c7e25ba007c00f0037007c004805a801f04e40028009001e008400d87de80430014007807f0012021401084cf00ee09040508111020a06d40c9807a804311bc004819500fe059c0dd804708de01fc004819502ce06ec24580a30fb600840be401f805e1fd2007c0230009002e0e7819d0535001600380030fc6002400f809b0082002c421817110920014415800f008a001a007c003000e00243f1801f0016210c0208171109200144158025000e000c2dd800e804b) (q (ReplayFast.packedGroup 2 0x39407681dd01a601fc181865d0daa0c1c2f7820701750006006803d000a001c00680090b7a097403f814b0032133447b817b0722121424387b902d6119c001821305a2003c00a88930d4613ec134800b046200042b3400f800e084c2de804902c5000e00180108013003401e80070012010400d8827095e) (ReplayFast.packedGroup 1 0x18c630001000e006803d000a00040ba80d30006209c0528a468007001400080e501a6000c18780751a11000e00280850002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470728 : (runProg 6 (evenMask 217) (s2470728,get4 s2470728 0) p2470728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h30 h33 h58 h60 h64 h90 h93 h100 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470728 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3968 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z853 65),(R Z1842 u164 164),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1016,(R u106 Z2159 106),(R u121 Z2943 121)⟩,⟨Z512,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2386,Z3253⟩,⟨(R Z704 u110 110),Z1585,Z2589,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z883 22),(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z343 7),Z4156,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),Z2205,(R u57 Z3015 57)⟩,⟨Z545,Z1387,Z2420,Z3306⟩,⟨(R u71 Z748 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2636,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4066,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z938 u3 3),Z1958,(R u120 Z2902 120)⟩,⟨(R u1 Z401 1),(R u71 Z1171 71),Z2241,(R u121 Z3137 121)⟩,⟨Z579,(R u93 Z1476 93),Z2469,Z3372⟩,⟨Z777,Z1654,(R u60 Z2661 60),Z3898⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,Z973,(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨(R Z462 u42 42),(R u120 Z1226 120),(R u101 Z2317 101),(R Z3205 u110 110)⟩,⟨(R u93 Z635 93),Z1553,(R u121 Z2523 121),Z3430⟩,⟨Z800,(R u106 Z1756 106),(R u101 Z2729 101),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z866 26),(R u37 Z1876 37),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1020,(R u106 Z2167 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z520,Z1341,Z2394,Z3260⟩,⟨(R u7 Z714 7),(R u93 Z1590 93),Z2593,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z911 u86 86) u90 90),(R u37 Z1910 37),Z2850⟩,⟨⟨(R u71 Z364 71),Z4167,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),Z2219,(R u121 Z3039 121)⟩,⟨Z551,Z1391,Z2430,Z3318⟩,⟨Z761,Z1634,Z2642,Z3756⟩⟩,⟨⟨⟨Z155,Z4071,Z155,Z155⟩,Z945,(R u37 (R u7 Z1974 7) 37),(R u120 Z2907 120)⟩,⟨(R u65 Z418 65),Z1182,(R u106 Z2253 106),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z593,(R u93 Z1489 93),(R Z2483 u110 110),Z3384⟩,⟨Z782,Z1658,(R u120 Z2674 120),Z3914⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4106 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨Z477,Z1235,Z2332,(R Z3209 u110 110)⟩,⟨(R Z647 u69 69),Z1562,Z2537,Z3500⟩,⟨Z804,Z1773,(R u101 Z2742 101),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z873 26),(R u101 Z1890 101),Z2817⟩,⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1049 u5 5) u29 29),Z2183,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z526,(R (R Z1362 u28 28) u155 155),Z2406,(R u120 Z3292 120)⟩,⟨(R u7 Z725 7),(R u93 Z1595 93),Z2606,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z1915 37),(R u120 Z2888 120)⟩,⟨(R u71 Z368 71),(R u7 Z1146 7),Z2223,Z3105⟩,⟨(R (R Z570 u28 28) u140 140),Z1426,Z2435,Z3323⟩,⟨Z768,Z1643,Z2646,Z3821⟩⟩,⟨⟨⟨Z159,Z4077,Z159,Z159⟩,Z952,(R u101 (R u71 Z2000 71) 101),(R u120 Z2911 120)⟩,⟨Z436,(R u22 Z1193 22),Z2276,Z3166⟩,⟨Z597,(R u93 Z1497 93),Z2488,Z3390⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R (R Z2697 u100 100) u124 124),Z3924⟩⟩,⟨⟨⟨Z284,(R Z4112 u100 100),Z284,Z284⟩,Z999,(R u121 (R u106 Z2096 106) 121),(R u121 Z2935 121)⟩,⟨(R Z487 u90 90),(R u57 Z1250 57),Z2344,Z3231⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1574 u29 29),(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨(R u1 Z814 1),(R Z1814 u100 100),Z2758,Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3987 u100 100),Z35,Z35⟩,(R u26 Z878 26),(R u101 Z1896 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z339 7),Z4148,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1072 u69 69) u86 86),(R Z2193 u171 171),(R u57 Z3011 57)⟩,⟨Z538,(R (R Z1366 u28 28) u155 155),Z2412,(R u120 Z3299 120)⟩,⟨(R u71 Z740 71),Z1606,(R Z2616 u179 179),Z3704⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1937 101),(R u120 Z2895 120)⟩,⟨Z387,(R u71 Z1163 71),(R u60 Z2231 60),(R u57 Z3116 57)⟩,⟨Z574,(R (R Z1443 u90 90) u124 124),(R (R Z2460 u64 64) u176 176),Z3351⟩,⟨Z773,Z1650,Z2651,Z3854⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4088,(R Z163 u3 3),(R Z163 u3 3)⟩,Z966,Z2029,(R u57 Z2923 57)⟩,⟨Z451,Z1213,(R u37 Z2287 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u93 Z628 93),(R u93 Z1530 93),(R u57 Z2499 57),Z3420⟩,⟨Z796,(R (R Z1734 u33 33) u42 42),(R u37 Z2710 37),Z3936⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4118,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1006,(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨Z499,(R u121 Z1277 121),(R Z2354 u42 42),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z700 u110 110),(R u93 Z1581 93),(R (R Z2567 u58 58) u178 178),Z3632⟩,⟨(R u65 Z840 65),Z1822,(R u22 Z2771 22),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3969,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z856 65),(R Z1843 u164 164),Z2784⟩,⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1017,(R (R u106 Z2164 106) u110 110),(R u121 Z2944 121)⟩,⟨(R Z514 u3 3),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2388,Z3257⟩,⟨Z705,Z1586,Z2590,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3993,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z884 26),(R u37 Z1906 37),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),Z2214,(R u121 Z3036 121)⟩,⟨Z546,Z1388,Z2424,(R u120 Z3310 120)⟩,⟨(R u71 Z751 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2638,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4067 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u3 3),(R u37 (R u7 Z1962 7) 37),(R u120 Z2903 120)⟩,⟨(R u1 Z402 1),(R u71 Z1172 71),(R u60 Z2242 60),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z581,(R u93 Z1478 93),Z2471,Z3373⟩,⟨Z778,Z1655,(R u60 Z2662 60),Z3900⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z974,(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨Z467,(R u120 Z1227 120),(R u101 Z2320 101),Z3206⟩,⟨(R u93 Z637 93),Z1558,(R u121 Z2525 121),Z3446⟩,⟨Z801,(R u106 Z1758 106),(R u101 Z2734 101),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R u37 Z1885 37),Z2796⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1021,(R (R u106 Z2168 106) u110 110),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z522,Z1353,Z2395,Z3261⟩,⟨(R u7 Z719 7),(R u93 Z1591 93),Z2594,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z912 u86 86) u90 90),(R u37 Z1911 37),Z2858⟩,⟨(R u71 Z365 71),(R u7 Z1137 7),Z2220,(R u121 Z3040 121)⟩,⟨Z553,Z1392,Z2432,Z3319⟩,⟨Z762,Z1635,Z2643,Z3757⟩⟩,⟨⟨⟨Z156,Z4072,Z156,Z156⟩,Z947,(R u101 (R u71 Z1988 71) 101),(R u120 Z2908 120)⟩,⟨(R u65 Z421 65),(R u22 Z1183 22),Z2256,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z594,(R u93 Z1494 93),(R Z2484 u110 110),Z3385⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2677,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4107 u100 100),Z247,Z247⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨(R u106 Z479 106),(R u57 (R u26 Z1239 26) 57),Z2333,(R Z3210 u110 110)⟩,⟨Z652,Z1563,Z2541,Z3501⟩,⟨Z808,(R (R Z1788 u3 3) u33 33),(R u101 Z2746 101),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 (R u22 Z875 22) 26),(R u101 Z1891 101),Z2824⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u93 Z1060 93),Z2185,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z529,(R (R Z1363 u28 28) u155 155),Z2408,Z3293⟩,⟨(R u71 Z733 71),Z1597,Z2607,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,(R Z1931 u166 166),(R u120 Z2889 120)⟩,⟨(R u71 Z369 71),(R u7 Z1148 7),Z2228,(R u57 Z3106 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1428,Z2439,Z3324⟩,⟨Z770,Z1645,Z2647,Z3823⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,Z958,Z2011,(R u57 Z2919 57)⟩,⟨Z440,(R u22 Z1194 22),(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z598,(R u93 Z1498 93),(R u57 Z2490 57),Z3412⟩,⟨Z791,Z1712,Z2700,Z3926⟩⟩,⟨⟨⟨Z288,(R Z4113 u100 100),Z288,Z288⟩,Z1000,(R u121 (R u106 Z2100 106) 121),(R u121 Z2936 121)⟩,⟨Z493,(R u57 Z1251 57),Z2345,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1577 u29 29),(R (R Z2563 u58 58) u178 178),Z3609⟩,⟨(R u1 Z823 1),Z1817,(R u22 Z2760 22),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3988,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z879 26),(R u101 Z1898 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u22 Z1077 22),(R Z2194 u171 171),(R u57 Z3012 57)⟩,⟨Z540,Z1374,Z2414,Z3300⟩,⟨(R u71 Z742 71),Z1614,(R Z2618 u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1938 101),(R u120 Z2896 120)⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),Z2232,(R u57 Z3117 57)⟩,⟨Z575,(R (R Z1444 u90 90) u124 124),(R (R Z2461 u64 64) u176 176),Z3352⟩,⟨Z774,Z1651,(R u60 Z2655 60),Z3866⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4090,(R Z164 u3 3),(R Z164 u3 3)⟩,Z969,(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨(R u26 Z452 26),(R u120 Z1215 120),(R u37 Z2290 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z629,(R u93 Z1536 93),(R u57 Z2503 57),Z3424⟩,⟨Z797,(R (R Z1736 u33 33) u42 42),(R u37 Z2712 37),Z3938⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1008,(R u106 Z2145 106),(R u121 Z2940 121)⟩,⟨Z500,(R u121 (R u93 Z1279 93) 121),Z2382,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z701 u110 110),(R u93 Z1582 93),Z2573,Z3635⟩,⟨(R u65 Z843 65),Z1831,(R u22 Z2772 22),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,(R Z1844 u164 164),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1018,(R (R u106 Z2165 106) u110 110),(R u121 Z2945 121)⟩,⟨(R Z515 u3 3),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2389,Z3258⟩,⟨(R u7 Z710 7),Z1588,Z2591,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,(R u37 Z1907 37),Z2843⟩,⟨⟨(R u71 Z361 71),Z4160,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),Z2217,(R u121 Z3037 121)⟩,⟨Z547,Z1389,Z2427,(R Z3313 u124 124)⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u3 3),(R u37 (R u7 Z1971 7) 37),(R u120 Z2904 120)⟩,⟨(R u1 Z405 1),(R u71 Z1174 71),(R u60 Z2243 60),(R u121 Z3142 121)⟩,⟨Z586,(R u93 Z1485 93),Z2479,Z3375⟩,⟨Z779,Z1656,Z2663,Z3906⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4103 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z982,(R Z2059 u100 100),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u106 Z470 106),(R u120 Z1228 120),(R u101 Z2322 101),(R Z3207 u110 110)⟩,⟨Z638,Z1559,(R u121 Z2529 121),Z3469⟩,⟨Z802,(R Z1761 u100 100),(R u101 Z2736 101),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 (R u22 Z869 22) 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2804 u86 86)⟩,⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1022,(R (R u106 Z2169 106) u110 110),Z2999⟩,⟨Z523,Z1355,Z2401,Z3262⟩,⟨(R u7 Z722 7),(R u93 Z1592 93),Z2600,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z915 u86 86) u90 90),(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨(R u71 Z366 71),(R u7 Z1139 7),Z2221,(R u121 Z3041 121)⟩,⟨Z557,Z1393,Z2433,Z3321⟩,⟨Z764,Z1636,Z2644,Z3818⟩⟩,⟨⟨⟨Z157,Z4073,Z157,Z157⟩,Z948,(R u101 (R u71 Z1997 71) 101),(R u120 Z2909 120)⟩,⟨(R u65 Z424 65),(R u22 Z1184 22),(R u106 Z2262 106),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z595,(R u93 Z1495 93),(R Z2485 u110 110),Z3386⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),Z3919⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4108 u100 100),(R u22 Z267 22),(R u22 Z267 22)⟩,(R (R Z995 u28 28) u148 148),(R (R Z2086 u33 33) u42 42),(R u121 Z2933 121)⟩,⟨(R u106 Z481 106),(R u57 (R u26 Z1244 26) 57),Z2339,Z3211⟩,⟨Z665,Z1571,Z2548,Z3505⟩,⟨Z809,(R (R Z1791 u3 3) u33 33),Z2748,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z876 22),(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,(R u93 Z1064 93),Z2188,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z531,(R (R Z1364 u28 28) u155 155),Z2409,Z3294⟩,⟨(R u71 Z736 71),Z1598,Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1932 101),(R u120 Z2890 120)⟩,⟨(R u71 Z370 71),(R u7 Z1149 7),(R u60 Z2229 60),(R u57 Z3110 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1437,(R (R Z2456 u64 64) u176 176),Z3327⟩,⟨Z771,Z1647,(R u60 Z2649 60),Z3824⟩⟩,⟨⟨⟨Z161,(R Z4080 u100 100),Z161,Z161⟩,Z961,Z2022,(R u57 Z2920 57)⟩,⟨(R u26 Z443 26),(R u22 Z1196 22),(R u37 Z2281 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1499 93),(R u57 Z2493 57),Z3413⟩,⟨Z794,Z1724,(R u37 Z2703 37),Z3928⟩⟩,⟨⟨⟨Z291,Z4116,Z291,Z291⟩,Z1002,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨Z496,(R u121 (R u93 Z1274 93) 121),Z2349,(R (R Z3233 u64 64) u191 191)⟩,⟨Z679,(R Z1579 u29 29),(R (R Z2565 u58 58) u178 178),Z3610⟩,⟨(R u1 Z825 1),Z1819,(R u22 Z2762 22),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3989,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 (R u22 Z881 22) 26),(R u101 Z1899 101),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u22 Z1088 22),(R Z2195 u171 171),(R u57 Z3013 57)⟩,⟨Z541,Z1378,Z2415,(R u120 Z3304 120)⟩,⟨(R u71 Z745 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2619 u179 179),Z3743⟩⟩,⟨⟨⟨Z87,Z4048,Z87,Z87⟩,Z932,(R u101 Z1941 101),(R u120 Z2899 120)⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),(R u60 Z2233 60),(R u121 Z3132 121)⟩,⟨Z576,(R (R Z1446 u90 90) u124 124),Z2466,Z3353⟩,⟨Z775,Z1652,(R u60 Z2656 60),Z3868⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,Z970,(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨(R u26 Z454 26),(R u120 Z1217 120),(R u101 Z2313 101),Z3186⟩,⟨(R u93 Z631 93),Z1542,(R u121 Z2516 121),Z3425⟩,⟨Z798,(R (R Z1737 u33 33) u42 42),(R u37 Z2714 37),Z3939⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4120,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1009,(R u106 Z2152 106),(R u121 Z2941 121)⟩,⟨Z503,(R u121 (R u93 Z1280 93) 121),Z2383,Z3247⟩,⟨(R Z702 u110 110),(R u93 Z1583 93),Z2579,Z3641⟩,⟨(R u65 Z849 65),(R Z1839 u164 164),(R u22 Z2773 22),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z322 71),Z4129,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,(R (R u106 Z2166 106) u110 110),(R u121 Z2977 121)⟩,⟨(R Z519 u3 3),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2392,Z3259⟩,⟨(R u7 Z713 7),Z1589,Z2592,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R u37 Z1908 37),Z2847⟩,⟨⟨(R u71 Z362 71),Z4161,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2218,(R u121 Z3038 121)⟩,⟨Z548,Z1390,Z2429,Z3317⟩,⟨Z758,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2641,Z3754⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,Z944,(R u37 (R u7 Z1973 7) 37),(R u120 Z2906 120)⟩,⟨(R u65 Z415 65),(R u71 Z1175 71),(R u106 Z2250 106),(R u121 Z3143 121)⟩,⟨Z587,(R u93 Z1487 93),(R Z2482 u110 110),Z3382⟩,⟨Z780,Z1657,(R u60 Z2667 60),Z3910⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4104 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z991 u28 28) u148 148),Z2064,(R u121 Z2930 121)⟩,⟨(R u106 Z473 106),(R Z1229 u86 86),(R Z2325 u110 110),(R Z3208 u110 110)⟩,⟨(R u93 Z644 93),Z1560,(R u121 Z2532 121),Z3471⟩,⟨Z803,Z1765,(R u101 Z2740 101),(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z871 22),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u71 Z331 71),Z4141,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,Z2170,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z525,Z1358,Z2404,Z3263⟩,⟨(R u7 Z723 7),(R u93 Z1594 93),Z2601,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4038 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z916 u86 86) u90 90),(R u37 Z1914 37),(R u120 Z2887 120)⟩,⟨(R u71 Z367 71),(R u7 Z1143 7),Z2222,(R Z3050 u124 124)⟩,⟨(R (R Z569 u28 28) u140 140),Z1425,Z2434,Z3322⟩,⟨Z765,Z1641,Z2645,Z3820⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z950,(R u101 (R u71 Z1999 71) 101),(R u120 Z2910 120)⟩,⟨(R u65 Z427 65),Z1187,(R (R Z2274 u100 100) u124 124),Z3158⟩,⟨Z596,(R u93 Z1496 93),(R Z2487 u110 110),Z3388⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R u120 Z2686 120),Z3920⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4109 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z996 u28 28) u148 148),(R u121 (R u106 Z2093 106) 121),(R u121 Z2934 121)⟩,⟨(R u106 Z484 106),(R u57 (R u26 Z1245 26) 57),Z2343,Z3226⟩,⟨Z667,Z1572,Z2560,Z3506⟩,⟨Z811,(R Z1813 u100 100),Z2753,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z877 22),(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z336 7),Z4147,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1067 93),(R Z2191 u171 171),(R u57 Z3010 57)⟩,⟨Z535,(R (R Z1365 u28 28) u155 155),Z2411,(R u120 Z3298 120)⟩,⟨(R u71 Z739 71),Z1604,(R Z2615 u179 179),Z3701⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1934 101),(R u120 Z2892 120)⟩,⟨Z386,(R u71 Z1161 71),Z2230,(R u57 Z3111 57)⟩,⟨Z573,(R (R Z1442 u90 90) u124 124),(R (R Z2458 u64 64) u176 176),Z3328⟩,⟨Z772,Z1649,Z2650,Z3825⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4083,(R Z162 u3 3),(R Z162 u3 3)⟩,Z964,Z2026,(R u57 Z2922 57)⟩,⟨(R u26 Z446 26),Z1199,(R u37 Z2284 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z626,(R u93 Z1529 93),(R u57 Z2497 57),Z3415⟩,⟨Z795,Z1728,(R u37 Z2706 37),Z3930⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4117,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1004,(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨Z497,(R u121 Z1276 121),(R Z2351 u42 42),(R (R Z3234 u64 64) u191 191)⟩,⟨Z683,(R u93 Z1580 93),(R (R Z2566 u58 58) u178 178),Z3613⟩,⟨(R u1 Z828 1),Z1820,Z2770,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3991,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 (R u22 Z882 22) 26),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z342 7),Z4153,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u22 Z1089 22),Z2201,(R u57 Z3014 57)⟩,⟨Z544,Z1384,Z2418,(R u120 Z3305 120)⟩,⟨(R u71 Z746 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2627,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,(R Z1957 u110 110),(R u120 Z2900 120)⟩,⟨(R u1 Z396 1),(R u71 Z1169 71),(R u60 Z2240 60),(R u121 Z3136 121)⟩,⟨Z577,(R u93 Z1474 93),Z2467,Z3359⟩,⟨Z776,Z1653,Z2657,Z3896⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,Z971,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨(R u26 Z457 26),Z1225,(R u101 Z2316 101),Z3199⟩,⟨Z632,(R (R Z1552 u86 86) u90 90),(R u121 Z2519 121),Z3427⟩,⟨Z799,(R u106 Z1755 106),(R u37 Z2716 37),Z3940⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4121,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1012,(R u106 Z2158 106),(R u121 Z2942 121)⟩,⟨Z509,(R u26 Z1296 26),Z2385,Z3251⟩,⟨(R Z703 u110 110),Z1584,Z2588,Z3644⟩,⟨(R u65 Z851 65),(R Z1840 u164 164),(R u120 Z2780 120),Z3967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470728 ok2470728)
