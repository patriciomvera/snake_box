import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (lf 15235080355) (lf 1614019) (lf 128108608413863)) (node (node (lf 7379454317793297612932) (lf 13892812828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104447402121) (lf 5436448837) (lf 68727060930605)) (node (node (lf 10268876947) (lf 647235) (lf 10268876947) (lf 10268876947)) (lf 62126769446959) (lf 4353854988144777773126) (lf 1007715)) (node (lf 6936696433977169445004) (lf 105565532782744) (lf 123710025195735) (lf 141304291655872))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 6778363941) (lf 125907840311429) (lf 57731273269289)) (node (node (lf 647185) (lf 117659019165736) (lf 647185) (lf 647185)) (lf 11745452195) (lf 778319) (lf 1080994218402152652)) (node (node (lf 118208171548823) (lf 13422420040) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 48934106505241) (lf 1728691)) (node (lf 12819095703) (lf 69823350956079) (lf 436900846807679008) (lf 3195149))) (node (node (node (lf 11074183301) (lf 1695879) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 48933703852041) (lf 128108608430249)) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (lf 130304812916909) (lf 101553901350691461298487312) (lf 140203907735783)) (node (node (lf 84122774184073) (lf 17046683727) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320592) (lf 1008925627905540248) (lf 17114816731)) (node (lf 35736342700049) (lf 17114325167) (lf 15772459235) (lf 3244321))) (node (node (node (lf 9740061028098951421956) (lf 10201194520) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1384489) (lf 630851) (lf 16846266603)) (node (node (lf 10134659219) (lf 1491068) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 1728659) (lf 508966138500743216)) (node (node (lf 10671595675) (lf 139653278580836) (lf 10671595675) (lf 10671595675)) (lf 105015777091735) (lf 1843357) (lf 572022031244836926)) (node (lf 106113677861009) (lf 141300197728441) (lf 134706081112293) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (lf 2751766563) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 9887797112474236461060) (lf 126454307012636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123428) (lf 7315496973) (lf 59930162339885)) (node (node (lf 10268876933) (lf 15033172035) (lf 10268876933) (lf 10268876933)) (lf 35737416605713) (lf 122610110881991) (lf 811059)) (node (lf 6375612447) (lf 855787295240175770) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 12027664488512367419458) (lf 7047258185)) (node (node (lf 1216014783430770704) (lf 131952670539816) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1417261) (lf 1827023) (lf 62129856929895)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 6510288921) (lf 974951)) (node (lf 1318945) (lf 12953575607) (lf 15101321377) (lf 3244303))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 3837319128084159971336) (lf 132506789159081)) (node (node (lf 11879456905) (lf 139649520484396) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 101715094462601) (lf 126458199326806) (lf 101715094462601) (lf 101715094462601)) (lf 1499315) (lf 1827035) (lf 8389607532)) (node (lf 87045020344130017658339344) (lf 9371810785588483047582) (lf 15772442787) (lf 3227943))) (node (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 109964048269376) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 1777875) (lf 132507192074417)) (node (node (lf 14698143899) (lf 16107143280) (lf 14698143899) (lf 14698143899)) (lf 7010591510958326464662) (lf 53332690034775) (lf 140204578693311)) (node (lf 8264866511433774596240) (lf 141300197630113) (lf 8707908163813707907236) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (lf 6778298403) (lf 11953940561512599404548) (lf 7047274597)) (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446953) (lf 972895731106496662) (lf 2007267)) (node (lf 6375858207) (lf 1126003272882405530) (lf 8265145767599913156766) (lf 3326211))) (node (node (node (lf 4630814725) (lf 11275395112) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 7896134315035445444742) (lf 7584161833)) (node (node (lf 927837191354318982) (lf 105564659515436) (lf 927837191354318982) (lf 927837191354318982)) (lf 486415151055323172) (lf 62127843418185) (lf 69826438324327)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 14564384921) (lf 7986798679)) (node (lf 53328528793625) (lf 106115691372719) (lf 1859683) (lf 3178773))) (node (node (node (lf 22541129293829) (lf 85772107743256) (lf 22541129293829) (lf 22541129293829)) (lf 127005875314855) (lf 128107668906121) (lf 1925227)) (node (node (lf 14027202705) (lf 13423263816) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 8855446076609906966728) (lf 9372022478413690945710)) (node (node (lf 119309428007049) (lf 125359358771296) (lf 119309428007049) (lf 119309428007049)) (lf 1466515) (lf 14967070931) (lf 1024108)) (node (lf 106113677910173) (lf 4362584096) (lf 486445941139456068) (lf 3178801))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372936) (lf 1679555) (lf 62129722712109)) (node (node (lf 1677893651) (lf 123158187999296) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 1777861) (lf 9445818464107210014896)) (node (lf 18143888187405) (lf 855785096552431766) (lf 53332690001951) (lf 1153061709118423230)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 1892455) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 15369576645) (lf 62129454243913)) (node (node (lf 918820095555379332) (lf 13087604776) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361732267) (lf 1941709) (lf 132507057823949)) (node (node (lf 87421443301523) (lf 1015875) (lf 87421443301523) (lf 87421443301523)) (lf 91882494582086001678942224) (lf 53332287348809) (lf 2056403)) (node (lf 14966595743) (lf 12684992669) (lf 53332689952801) (lf 3227913))) (node (node (node (lf 13221568645) (lf 1105987) (lf 13221568645) (lf 13221568645)) (lf 1026913085091496068) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 5435957257) (lf 11543371820) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 62127843385361) (lf 110621361574202983892762670)) (node (node (lf 396330512580509704) (lf 16107044943) (lf 396330512580509704) (lf 396330512580509704)) (lf 132503030800529) (lf 15101272265) (lf 8389615707)) (node (lf 53328528777241) (lf 140200686117023) (lf 7181492323) (lf 3227927))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 1812111379) (lf 15033876576) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 5839151123) (lf 62129722499121)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3355738132) (lf 16846119067) (lf 572024230805094494)) (node (lf 88521223381137) (lf 106115691421873) (lf 130307766132963) (lf 3244351))) (node (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1925315) (lf 68727060930661)) (node (node (lf 1677893637) (lf 12885917760) (lf 1677893637) (lf 1677893637)) (lf 26941189365801) (lf 1613973) (lf 9445818463007429755056)) (node (lf 17594132365324) (lf 101717107875993) (lf 69825364418591) (lf 141304358904001)) (node (lf 12013838499) (lf 565315) (lf 4353927054535982596134) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 548869) (lf 548869)) (lf 15235113123) (lf 1630403) (lf 1071984270166999238)) (node (node (lf 7379454317793767399558) (lf 117658213859356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 101716705222821) (lf 7315529805) (lf 62129722466349)) (node (node (lf 10537312403) (lf 1597519) (lf 10537312403) (lf 10537312403)) (lf 35737416605737) (lf 4353854988144777773078) (lf 1007699)) (node (lf 1302559) (lf 12819194011) (lf 140202833862875) (lf 141303352131776))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (lf 55528357404677) (lf 15369543813) (lf 7584161893)) (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 15772016811) (lf 909391) (lf 1080994218401956012)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 5973401625) (lf 1126034062429536434)) (node (lf 14966579351) (lf 69823350956063) (lf 53332220182560) (lf 3244301))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 1324083581899038754) (lf 3837319128084159971396) (lf 132506789388489)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (lf 103915460010125) (lf 114912724066449) (lf 140203907735727)) (node (node (lf 101715094462613) (lf 17047347326) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 1794139) (lf 2089211)) (node (lf 53328528744465) (lf 17114325151) (lf 15369789603) (lf 3178789))) (node (node (node (lf 9740205143287027277828) (lf 117657945423896) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786663461) (lf 745549) (lf 15906726059)) (node (node (lf 10403094675) (lf 17047142526) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14698602707) (lf 132507192107241)) (node (node (lf 10537361555) (lf 131956831289446) (lf 10537361555) (lf 10537361555)) (lf 105015642841255) (lf 1679517) (lf 141304358985951)) (node (lf 123705863905425) (lf 141300197728433) (lf 130307766132933) (lf 3195205)))) (node (node (node (node (lf 1161964990027153412) (lf 3277151) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 55528088969251) (lf 55530505183301) (lf 1071983720075411622)) (node (node (lf 9887797121270329483268) (lf 131951865233436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 486432745389064204) (lf 68726792233005)) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (lf 62126769446957) (lf 122610110881943) (lf 679987)) (node (lf 4228112411) (lf 1126004373065187498) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (lf 125905424130211) (lf 12027736546106405347394) (lf 7047258153)) (node (node (lf 1302673) (lf 11275305000) (lf 1302673) (lf 1302673)) (lf 26941055082509) (lf 1958095) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318390276241) (lf 5973286937) (lf 974935)) (node (lf 35736342749213) (lf 12953575599) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 3837319128084159954952) (lf 1080992019110461640)) (node (node (lf 14026940553) (lf 12886392896) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 119307280507017) (lf 131955757547606) (lf 119307280507017) (lf 119307280507017)) (lf 12282388643) (lf 1794259) (lf 8389607532)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 1876069) (lf 3309863))) (node (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 216195324652584968) (lf 745539) (lf 1941613)) (node (node (lf 12013756563) (lf 12885549120) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 1728709) (lf 141303419314385)) (node (node (lf 14698111123) (lf 139654083887216) (lf 14698111123) (lf 14698111123)) (lf 855785096552530086) (lf 69825498701915) (lf 140203773386943)) (node (lf 8265006124671624773776) (lf 7121298999747529801888) (lf 9003056068993060733092) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 3020234789) (lf 13758963909) (lf 57731273498697)) (node (node (lf 112711552868493) (lf 12215189544) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 14027432077) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 62125695639569) (lf 999917878962077846) (lf 2007251)) (node (lf 10805829787) (lf 1126004372394033306) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 2508919334607006007301) (lf 11543830572) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125905424130181) (lf 8486430125394151096454) (lf 62129453998121)) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (lf 486415151055273996) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 18143619751945) (lf 15033172047) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833297) (lf 123709622509769) (lf 2056315)) (node (lf 53330676293663) (lf 106115691372703) (lf 6913040483) (lf 3195157))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360931) (lf 8560262142083443769540) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 1491023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3355738132) (lf 16846151899) (lf 2089087)) (node (lf 106113677910169) (lf 35738289045536) (lf 486445941139456036) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277356552) (lf 1794253) (lf 68726792478821)) (node (node (lf 1946329107) (lf 125357211287616) (lf 1946329107) (lf 1946329107)) (lf 16040452263) (lf 2007257) (lf 8892402629997261095088)) (node (lf 144131132739452940) (lf 855784546461073558) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 3422871587) (lf 9445602264933327044768) (lf 61029808365607) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (lf 6778331173) (lf 13490495621) (lf 62129454243881)) (node (node (lf 918828892453707908) (lf 109962437656616) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611234467) (lf 1679501) (lf 132507057823917)) (node (node (lf 100615582834835) (lf 1597564) (lf 100615582834835) (lf 100615582834835)) (lf 91882494649641645491191824) (lf 6510288983) (lf 2056371)) (node (lf 10671579287) (lf 106115557073053) (lf 53332622901328) (lf 3293449))) (node (node (node (lf 10000375941) (lf 1597575) (lf 10000375941) (lf 10000375941)) (lf 1026915284114751620) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 3288604689) (lf 13892943916) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 396334361072549896) (lf 16107823216) (lf 396334361072549896) (lf 396334361072549896)) (lf 132504104607889) (lf 15101272217) (lf 8523833451)) (node (lf 35736342732817) (lf 12819292335) (lf 6913024035) (lf 3277079))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 8255299691)) (node (node (lf 3422724115) (lf 15302312036) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 12470404365078690807826) (lf 508967238281003088)) (node (node (lf 7969822190145161576584) (lf 126459138850916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3355738132) (lf 1843419) (lf 572024230805094462)) (node (lf 106113677893785) (lf 141300197744829) (lf 128108474425541) (lf 3277119))) (node (node (node (lf 6198790635083801870468) (lf 13087506460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824393) (lf 1925339) (lf 62129722662989)) (node (node (lf 1946329093) (lf 139650862661696) (lf 1946329093) (lf 1946329093)) (lf 35737416622125) (lf 1098997070428668052) (lf 1007735)) (node (lf 88521223397517) (lf 106115288604825) (lf 105784551419033653416149022) (lf 141304358772929)) (node (lf 15235063971) (lf 581699) (lf 4353900032388126785574) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3293523) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 1728707) (lf 1071984270166999206)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 128105521160357) (lf 5436448781) (lf 68726792429645)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 4353827965996922093590) (lf 1007667)) (node (lf 2214846487) (lf 16845889691) (lf 140202833862871) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 6778298373) (lf 1630279) (lf 62129454227529)) (node (node (lf 647199) (lf 125355600674856) (lf 647199) (lf 647199)) (lf 15771984035) (lf 1712335) (lf 1067481769849749676)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849705) (lf 6510288969) (lf 2007269)) (node (lf 14966841503) (lf 1432179870104141854) (lf 15101321425) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324114368627269666) (lf 3837283095438648967176) (lf 132506789388457)) (node (node (lf 14026940557) (lf 131952938975276) (lf 14026940557) (lf 14026940557)) (lf 130304812884133) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 88520954929289) (lf 123159664394326) (lf 88520954929289) (lf 88520954929289)) (lf 417827) (lf 6376087635) (lf 2056427)) (node (lf 53330676293657) (lf 140200551833775) (lf 15772475619) (lf 3227941))) (node (node (node (lf 9740205152083120300036) (lf 123155503644696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 22542605918217) (lf 876621) (lf 16846282987)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 14430134419) (lf 141303419363565)) (node (node (lf 14698127515) (lf 15436054630) (lf 14698127515) (lf 14698127515)) (lf 105015642841239) (lf 123159933714588) (lf 141304358756543)) (node (lf 123708011454617) (lf 106115288670369) (lf 9003074085041039229124) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 3020202019) (lf 55530236715013) (lf 1908841)) (node (node (lf 86321394720901) (lf 10469998620) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 702645114753925252) (lf 15301640259) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672337) (lf 999917878962176198) (lf 549504032302579762)) (node (lf 4228112407) (lf 1126004373065187482) (lf 140202699612319) (lf 3252619))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 12027736550504854511682) (lf 57731139051561)) (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 1712209) (lf 62129856897071)) (node (node (lf 7895918115861830975622) (lf 13422788680) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833321) (lf 15101272279) (lf 8523800679)) (node (lf 53328528793629) (lf 12953575583) (lf 17248821457) (lf 3293455))) (node (node (node (lf 1630343) (lf 1106044) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 114912455614601) (lf 1049465172316979368)) (node (node (lf 11879587985) (lf 1491011) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 132505178546321) (lf 9372026984762365821102)) (node (node (lf 101715094446217) (lf 14362312790) (lf 101715094446217) (lf 101715094446217)) (lf 12282388627) (lf 2056411) (lf 1024122)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 59930430971941) (lf 3326247))) (node (node (node (lf 92919001325701) (lf 10201563160) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372964) (lf 876635) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 13893107776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 1728661) (lf 132506789224625)) (node (node (lf 981871590655615122) (lf 17046683772) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530070) (lf 53332690034719) (lf 1153061709118554334)) (node (lf 1335331) (lf 9445602264933595545776) (lf 9003074083391570215076) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 24741763391493) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 95118293049477) (lf 105564391079976) (lf 95118293049477) (lf 95118293049477)) (lf 1342130966160039970) (lf 1679557) (lf 132507057873069)) (node (node (lf 1252017190694215698) (lf 16107044931) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 62126769446929) (lf 999917328870719638) (lf 2007219)) (node (lf 10805829783) (lf 12953559213) (lf 9371950412022486253726) (lf 3178761))) (node (node (node (lf 10000343173) (lf 1491079) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 8486466157489704943750) (lf 7047028777)) (node (node (lf 2214731785) (lf 13087637548) (lf 2214731785) (lf 2214731785)) (lf 97318390292645) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 144128933447761928) (lf 15301640271) (lf 144128933447761928) (lf 144128933447761928)) (lf 106114751733905) (lf 123709622509721) (lf 8523849851)) (node (lf 18143888220177) (lf 140200686117047) (lf 7181475939) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 127005338427555) (lf 7969930299079227113608) (lf 7315742819)) (node (node (lf 1204243) (lf 1695926) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 1728595) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 409636) (lf 14967070875) (lf 69827243663423)) (node (lf 123705863954585) (lf 4362469408) (lf 468429893160960036) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 12215091228) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 1925325) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 126456722931776) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 1777813) (lf 9445818464107209818288)) (node (lf 17594132414484) (lf 106115288719529) (lf 69825364451415) (lf 1148555359906676926)) (node (lf 11208532131) (lf 9445602263833815416992) (lf 61029808136231) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 55528088969221) (lf 125907571875973) (lf 7047274569)) (node (node (lf 253969) (lf 11274936360) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 663631) (lf 132507057627309)) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 53332287348761) (lf 1859795)) (node (lf 12819095707) (lf 105565801250972) (lf 53332622901280) (lf 3326217))) (node (node (node (lf 11074117765) (lf 13422878792) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 44535120453641) (lf 132506789404873)) (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 101553310987325458780586000) (lf 140203907735787)) (node (node (lf 396334361072533512) (lf 1015887) (lf 396334361072533512) (lf 396334361072533512)) (lf 7084346957107568115856) (lf 14564270233) (lf 8523833435)) (node (lf 53328528777233) (lf 12819292319) (lf 106993846205060452603936802) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 5570207763) (lf 15436529766) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 1761491) (lf 508967238281003056)) (node (node (lf 7969822190145161560200) (lf 131956697071716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 294932) (lf 1794205) (lf 572024230804963390)) (node (lf 106113677893777) (lf 141300197744817) (lf 128108474425509) (lf 3326271))) (node (node (node (lf 7379382255801213173892) (lf 109961632350236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104984289447) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 10182728842672787832836) (lf 13422362691) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622121) (lf 1761367) (lf 974947)) (node (lf 10805813403) (lf 105565532897432) (lf 105785658228184424664121374) (lf 141303419248833)) (node (lf 11476983971) (lf 680003) (lf 4353927054535982366758) (lf 3211601))))) (node (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (lf 1351717) (lf 1859779) (lf 1044962122311188646)) (node (node (lf 42334217805837) (lf 125354795368476) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 7315497029) (lf 68726792429613)) (node (node (lf 10537345173) (lf 14362894422) (lf 10537345173) (lf 10537345173)) (lf 62125695672361) (lf 4353854988144777674774) (lf 811091)) (node (lf 4228128799) (lf 12013887643) (lf 123710025162911) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 56630687899719) (lf 62129454227497)) (node (node (lf 647215) (lf 126455112319016) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 1695943) (lf 1957999)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607919) (lf 53332287234073) (lf 1040503)) (node (lf 8191210140627843104918) (lf 1432213954964602910) (lf 17248821471) (lf 3211535))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 3837319124235667931144) (lf 128108474212521)) (node (node (lf 10805715081) (lf 11543740460) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 132505178579089) (lf 140203773485231)) (node (node (lf 119307817394327) (lf 125358687682646) (lf 119307817394327) (lf 119307817394327)) (lf 417811) (lf 8255168603) (lf 2056411)) (node (lf 53330676293649) (lf 140200551833759) (lf 15504007331) (lf 3211559))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 745551) (lf 16040943787)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 14698569875) (lf 132507192107185)) (node (node (lf 10671579283) (lf 139653412798566) (lf 10671579283) (lf 10671579283)) (lf 105015642742935) (lf 1826911) (lf 140204578824415)) (node (lf 123708011454609) (lf 141300197695665) (lf 9003074085041039229092) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 11953832472922519257092) (lf 62129454243941)) (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123400) (lf 1712333) (lf 110016824881924623630434348)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 999917878962176150) (lf 2056437)) (node (lf 6375596055) (lf 1126004373065121946) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 127008023060679) (lf 7584161865)) (node (node (lf 1433759) (lf 12215222316) (lf 1433759) (lf 1433759)) (lf 216197523944275980) (lf 53331750395977) (lf 69826572574767)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 14564384969) (lf 8523800663)) (node (lf 35736342749209) (lf 17114341567) (lf 9445746397715736690848) (lf 3326223))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 128107132035269) (lf 1080992019110232232)) (node (node (lf 14027071633) (lf 1597622) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 132506252353681) (lf 9372026984762097385646)) (node (node (lf 119307280490633) (lf 139652339056726) (lf 119307280490633) (lf 119307280490633)) (lf 1466531) (lf 1794203) (lf 8389607532)) (node (lf 88521357631641) (lf 4362584112) (lf 59930162274341) (lf 3195179))) (node (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 468396903785332744) (lf 12175328519692063703106) (lf 68727060930667)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14161584277) (lf 9445818464107210014928)) (node (lf 1286173) (lf 828762948696850582) (lf 69825498701911) (lf 1153061709118554302)) (node (lf 2617548835) (lf 9445602264933595545760) (lf 9003074085041038983332) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 55528357437477) (lf 112713432342661) (lf 7584161895)) (node (node (lf 112711552966797) (lf 11274838056) (lf 112711552966797) (lf 112711552966797)) (lf 11745468587) (lf 13758931085) (lf 130307900350637)) (node (node (lf 1252047977422446610) (lf 16107724912) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 91880723694654925561987088) (lf 1777753) (lf 2056419)) (node (lf 12819112095) (lf 12953559197) (lf 1843297) (lf 3211529))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 1646665) (lf 132506789404901)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (lf 103915728511147) (lf 53331750363153) (lf 110621361578709332567638062)) (node (node (lf 396334361072549908) (lf 15435874383) (lf 396334361072549908) (lf 396334361072549908)) (lf 132504104607913) (lf 119311441666201) (lf 8389615723)) (node (lf 35736342732825) (lf 140200686117039) (lf 6778806307) (lf 3211543))) (node (node (node (lf 40134925950981) (lf 12215058456) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 1543675923) (lf 14362787926) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 6107619411) (lf 62129856946225)) (node (node (lf 7969822190145161576596) (lf 15033401440) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 409620) (lf 14698569883) (lf 69826438225983)) (node (lf 123708011454623) (lf 106115691421881) (lf 486445941139210276) (lf 3326257))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 1794243) (lf 68726792478765)) (node (node (lf 1946361877) (lf 131954281152576) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 14564237461) (lf 9445818464106941382832)) (node (lf 17594132414476) (lf 106115288719513) (lf 52232909938719) (lf 141304358904033)) (node (lf 11476967587) (lf 1597507) (lf 4353927054535982596166) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201989) (lf 15369609413) (lf 7047274537)) (node (node (lf 385041) (lf 13892911144) (lf 385041) (lf 385041)) (lf 15772000427) (lf 647239) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 17047249022) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 5973401673) (lf 1859763)) (node (lf 14966579355) (lf 1564735) (lf 53332622835744) (lf 3178765))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 44535120437257) (lf 132506789404841)) (node (node (lf 5436219409) (lf 123156845821996) (lf 5436219409) (lf 5436219409)) (lf 130304007577765) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 1695868) (lf 88520954929301) (lf 88520954929301)) (lf 8855234388183685070992) (lf 123709622395033) (lf 17114816747)) (node (lf 53330676293661) (lf 17114325175) (lf 15504023779) (lf 3178785))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 647245) (lf 15906726115)) (node (node (lf 3422740499) (lf 16107618416) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 1794259) (lf 508967238012370992)) (node (node (lf 1270064574955216914) (lf 15301836900) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 101717107957927) (lf 1843405) (lf 572024230268092478)) (node (lf 123708011454621) (lf 106115557171361) (lf 130307497681093) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 10469629980) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 1679437) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 52232641372183) (lf 974899)) (node (lf 10805813389) (lf 101717040758936) (lf 105785658223678075989245982) (lf 141304291786976)) (node (lf 12013854883) (lf 811075) (lf 4353927053985891008550) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe325a5c72b11ad269626689a49693081c5874b47812206025a2c69d0de92cbe1ca83f096472c8c5974b43873e0fc25a0c395167f0ebc1f84b3d8c7a1b0437b4b3b8436294a59cc1a907e1267e2d481e7133e28743618772966f19e43a84b358cd617a250ac36d06d6047c50a4b338c8a17a2598c24d06d52cbe37b86f90932197423e454b8a9615242864a9d8e4e2a7224ac495091e114a596c3b3076202c2595c39710e92ca65648354964f088410988a4964b084c44949b5936a18d430e88a6964710042018452936b26d444d49eb866a27aa590c7730ee212ac38d866506d609443654b1f878a0f1c0584b1d8246056a58dc4270a092c6603980d2962f12ac25286f6962b088458745ef86920e5c1c645e98bde1c442f44b138d0e1a044ae4b11896a1b82587ca3b06a92c3651d89a69617190c2f24b098d021d42583c6ff06ad2c1639a874c960716fc56f4b01866e0fca57fca3b06ad2bf608785670a1d2bee34d82d295f316fc2e086d095ef199c1534af584520a6c1644af385360812578c33915df01dc1474a5d8e222972576c4d70ad21402575c7350eb92ba6414878500152b9e38385008fcb209c3f24ae58352168a571c079051d2b8608785048f33209c3cc4adf8d82180a4fac37513e92b76288851309c6164a56dc49b01311fe63fc846e95b3086c313827295af19ac3a84ad5847a0dca13fc36d04fe0dca569c4b70891065e1b7836d05e2065a568c74514ed2b3e39084fa959b03dc09e4acb840e0a1a564c7050e9d2b1e03c8458958b16e42dd89889587109c2fd47d1865e0c7c0584317862e1f440544aa18a4e2a82560c30b07a91e9e3d380a886a7086c1a94abf884e2af62d985f695770c0c1ea4ab98442277a55bc25106d52ad60df83d4956718dc2f34ab1896a168a557c12706dd1fce3f9846e955b06dc1e84aab8b661742554c1230a212a9e11e826c954b048c1b64aa3873e0daa550c1b9153f017c09e4a9d8e52259a54dc12315330de41b64a97840e0d6254ac63b0bcd2a4e0d483d4828b05141434a918c921be2547c72912ce29544714a8d84920daa3fac41f0bd9085610a82728f1f11bc3c787f4951708f42fd4a89812e0b4a543c05f0a5604e24dbc1d5136d2a1631984b508912a0e091836e950316fc21786390c0d29fe31d828894fb174c53dc7010e9529e60cd816c94ef0d241d4838c94eb078419a837b07e529ce05483a70fb71eac41087da94e319e43a547b1801603f43c288290f6129be2df84190c7217aa536c7250466108c2f54a6b875e1dba534c6bb0b8a180a533c11f016129960d483d094c70c940584a618d26297e2e085e494bb09443034a5b821213ea52cc06f0836116252bc33b064e02c23f7c0cd05d202c23c3c7870fde11ba52ac1231409294e2d985d294a320ac3c44a4f89761b82526c4350c8210c2525c38d0aaa1dd2524c735111d291e39a874a948b194c32c85d09487067c2aa85928ec3111c05c84428ebf1d8437d875e94831bfc382875c947f1b0c19286f6947b19ac1674a3b8e0a1d3251cca2f016205841de838c945f0a5c5174a378832179251ac6ab0db50d6e1a1835a9467058c4ed4a318fe211ba517c3bb071528b62c48770932b0f044ca4a2b8b0a1dc2514c29b0721289e3a1896c944b0d24511c3bd06d927de1d589f6944315bc3ae4a1f877e0db232bc24d07760da2159c2af0566195c14a4a1d876e0ee40584a1b851e07d41484a1987520db250bc24906dd285612680b094270cb41188290942308ac1464a0f8b7e1792506c3c706d9282e128828c941300941ae4a078e860e4a502c42f0a21280e39a86870e95280639284190bd527fe124834b06dd27f6124828693f70ed43b749f9803e1004201845893ef0eb405849f5849a27ce1d8837093e309241a5836893df0b9c0cbc197016127b6191824d051d27ae19180b093d30a4414781f50475279e1d7838c93bb1c9438e85c313ba13ea4f2c6230ba9278e4f18329065a23da4f1c8b1066e23124f0c53d020205623e7c82b0f9d277e2d986110ba92776080801e93b7138407649d9866e1bc24ebc89b124e191449549d5866e1bda4e9c19f02d9274635686a9139f02a423787a710561fc24e6c47b0ac9272e26e8510939306fc2ce49c78b7e18ec30249c58ade16724e1c1b707a9270626e850e937f1a6c19982d3018a1be24dec523124526ee26e850c93730d541038290936f078c05849b58c3e24a24c2c3b5130926ce19b81d307e526c6027813a935f02a403287a510521e524d6c0cb051526ae04882d28f5f1fb43c9c0a90f261eba4d4c20706a9269e1098354934b024406949a384420d524d0c1fd04bd267e0eb81e7016126161bd83b9066e02c40398984933b1a6c2f3499b867201cc147499984360d524cbc1c507a126561e180b0932706fc1e844e789ce1c8a4c8c5b3131f085c2e9498d8c8a0ce414880cb0df11e3600580a90f1220ac3d3478b80161e343c5498b8442174a4c4c00b08de1e2c41387f2930f19ac3a54985851e0a440fa825e93070bdc1e74981899e0ce437b479180161e4c3c8497f81520c643e8c7a510521f424bec39b03be0fc24bdc63f04a20a3a23cc479003d25e625985a292ef25dc28d8525124525de4a2851f124925d628d852910c525ce4b8895b0c2e25724b8c6230c22258a4b7c30b079d) (ReplayFast.packedGroup 6 0x4c4184bd1803600744084bcf86060f3a5e6c05f15092f2e00e801b1051202e02f8527150915ee405857a9793127c3d7842c978f0c2c370433f81560cfa5e2c21704e52f0e36286029783254431588a2977f0e6404882c8829b0a2c0a68288977b2424499878c97770c0433789ce93570e644d54bb98d8a17143344b7786560c745bb4bb7869208a4124836f06d6047c1dd80b100e60cac1434bb58202046c08c81530cae01cc0584bb387520e541bb83eb0fa2047c5d14bb186520dec1f54baf85362e1400e4b7186a22dc400d4ba190de14a44ac4b3f92b2146c4a74b2390de14ac49749bd964626f442f4b238a3e14ac4314ab1951e21942958924951f14a4292885e949b1c9451cc5c10e45281e1a483bf140d28c61a8834f08ed0af603a84cd01a50aee15e82bb008917be0b287470bdd279e1a283470f1526863a3816914ed26163a3887b0719020e21187250bd2242c022871d0106114427d491f86920efc48dc7430715245e03480d292271d0c4f3490f872a0c7c19788fe8f5b15ac2b787f90f1e1eb43c885b70e19242e39285ec920f0d444ed4903914a19e4454411986a2138408c816701d923fe4fb80b102c20e2244cc54f0e8e2264473c34f0721233e387871909f522d6438821b110d22663a3847710f60d441c8487b82d611da01fc03f01311f0e574878b0f861fcc342822684730b3c16486950d360074009823890bb23b414f801311da0a6c14f801b1061212e1db8984908f1de45914843873228e2420c525156120fe29b8a8e803f212c00f483d908a239a41cc84d119d20b6416885c906720d445a4831906e2262417c84310f520ae424882a905320bc4144827908e209a40dc84f103520564188814902320cc408480d907a2032253c4a7149911f6420847c8fbf20fc3ef4403809a100a1fbc83907ed20ee02589a0886b129c21a4431894e10c2219c4a7086510b624f842c8857127c2154429893e10a2216c3fb085910ae1fd842a88530fec214447d907611f200ec01d08f9004e009847c8037006c23e401f922e007a473c90b003d233e48d801e90bb217400f48b5919e007a44cc8e7003d21ee483801e9057244c00f482990f6007a413c90f003d206e48f801e902b226400f4811916a007a406c8ff003d1f7e481801e88ef11dc00f44038806007a1fbc3f7003d1016202801e88e311c400f44018802007a203c407003d1f763ef87dc8faf1f7c3eb47cd8fbe1f323cec7df0f39136e40684da88df203423740a9901a02a23cdc80d0f351f2641387c88f8b209c3e247b9904e1ee23dac8270f691fae41387ea900b20ac518478990561e22401c82b10291f8e41587e28f6720ac3d947a190561e823d2c8290f491fde414881a8b7b20442de44db900a136a3d6c80309b511be3fb846e81531eb405447a58f4a02a23d4c7a9015128b61d78a2c96472e8459f4a1586f2285258bcb17164528e61a48a3896bf0cc45af499f8efa267a35ac4a30d692b161ff8ac4951f1c9c5474a4b8e8e292a4eec40713b9264630a8990941b0f1c5064ba386920db24d9c37b13652e861988ba28bdf0ea42f74af18c922bc252cc53d14b1294e3088a52949b100c5264a2f869228ba32bc3490cad284e3228a1293db0dd44f644db87fa136a2dec3ff0b791ade25186b6897f127425f46b989461ae22bfc4a10afd15ee250857a8afb12842be441187f21042207c3f9081d12f624e84bc898312742604af989562be2537c3bf17411fbe25587ee89a71c94537407f808e01fa03dc04700f501f6023807c8107011c04144a5894a134a268c4a509a104b6024812c825f0124097412b809204aa4d0c2eb13410976025825c8d9712ac365425b8096096a12fc04b04bd164e25485928d9b12ac36646cf89561b3a2cac4a90b2916462548590886b100c21a4431880610c2368c4ab0da110ce20184328103011c0404af785de2bda521c4a914852eb61da877907e52eae35585b30bf12ea637d874c974f0ed45d2c77b07e52b1e217860294a310bc56347ab8f5602a2005c00b14a21eda5d1c77916812e863a18774973f0d1c1a282190f151f6e3ad86dd05fe1d6436e819106260e963ed83a48f131e240054b9d80d20a1a5cdc6ab0eb52e661ff870c972f18ac318895c972b0a7416549ef8312166a066c0cd13dd2e4e2e1820497231c242e94b8f824e0db23c2c00b044e1e1441487c2971b174c384835897170cac0584b8986660c840584b8785360e2a5c2c7450715269603a89a48fe30a7410246b588de1ad43f8882b10390e0e1c182c8944b047c5124b8382520db2506c589141a2e0638d877096ff15342a4877096432c843b8824d16fb1c6c1b54b7b8e360db25bcc1230a252dde058836986920124025836896eb0d241cc8b7096e70d245b8c745053e0e2a5b7c6bd0edd2db6429821b10cd2dae24784990de92da610d895c96cf1a6c2f44b3f872e2d7c59f4201840207fc3914b6586fe0fd25b1c5790aea273a5b0c5670b352d7e3a183af072e0c9c3bc8a5702c20e241c6834f15ee1dba57dcafb12a12d6e5ad80a896bb02a40e48b5b8f4a20a43df4b598d3608c42f44b578d8a1dba516c77b0e8628b25aac42f0a252d4e3c387e09043013c0aa47db8fb602a23d5c8210f550e3e1bf83ea87130e3c38d838896a31c9c4714b4f843623025a6c54d0a9e)) (q (ReplayFast.packedGroup 6 0x95c1b74d8780fe056a6c2c157006a056a6c1c01104b936061a584029aff0a24064828c97170b9c5c54aaf869a2aba5e5c5bf046608ac2018606910322045e54d7d884e1cbc2b785f70e021d626bdc641085e1822293c05f0a4e04f26bcc747186535de17682f1040935d600d8013021935ce10d834701e20d626b8c7370ce61d2a6b7c6871adb08846824d6b8d0e35a611086231a09359e4f383549acb12d42cd45b78b6a16da6b1c6ab0bf1358607b8b069abf047c1b84d5d823627826adc1230a62272a6acc0f715fd355e35e89fa881f2ba43f0840e9aab19e45234a0b86f2282a6a9c379023e056a6a8c37912f5353e0ae819502b135361bc8251051e05740ac819514c5352e16c85a30b3a02fc0c887a89a931f243d44d4793ce35026a2c2db05ae17e26a1c709133134de108822513ce34da6a0c0f306ad34fe1aa8d3d8e12175269cc21b1a7134ee108878a9a73088418c4d3786ae03cc3c44d2f83ba34ba69ac6bb0b8a2b1a699c6bb0b8a1812544c32d151134c638185029a5f07440584d2d816e02e43704d2b8b62242a694c02908212c0e31b8b02990f10bc6434d278b0a1ddc3b64a378e4a28da692c6c10eda06943b74d23817202d42d04d2198c61402506c11f1419347e19686f09a3b07bc1aa4d1b8e6e19dc3a54bbb862a19fc5dd4d19884e141a403c8070af9345e0e1813a9a2b16fc2e1825e9a271ce43a64d11861e071c1ea4d0f8352054a2b4c5710ad2273a686cc650d6d342e07b835c9a130d741aa80f913cd341e3d387a90f12279c07883569a0b2e441aa4b3b8cf22cea5c0c19503322e02668c1dd03a22cb46684d0394f61742680c20716cd33fe067845499fb189c67dc21b04d933e61a3878899ef081c1ae4cf5840e33ce077835c99e315d439786ab0eb133be1d083a3139d338630d8ce099d719bc6754ced86022eec4e78ceb8e6e1d2a5cfc35d173e0d5a674c03500820a32673c1b90b39339611e85fc8973017425c8cdc99c71864670c6ad0dbd337e06b811499bb1864213844899b7048c55485130e421d941b64bab8c1e2eaa55fc72f0d562afa66cc02f0f61335e2b7857114e5335638e8aa897032e041b64cd38696095c1b94cd18fa20fb2667c4b50b4133365cd87010bed332e10982729993159c2d04cc78a26144456e8721034a2e0a662c4270bf9330e3d2879f011132f639d8cbc980b19b46024cc1881a279a65fc6ab17361d7c39d8bdc997b1cf44e74cbb85ee0a1a65cc7070bed32de2e28722996b042427d803902b132ce39e87589963106c52d4caf8e16140a656c0f715412fce10d8bf28b3f06fc2cf4cab884e17da3f3c7910fcd32a625a86330dbd329e33e86dc994b077419a83f499470c1c5eb4ca1884601042f44c9f845a08d423c4c9d8b7e181a64dc53d09f532661c9838b072e05b264bc1b307a132563f48428991b0bac6464c93844a0d62648cc8f10722e1e1a78b86991f0d440b1838c991b07f41534a638672298a50cc3491431322e21487eb0fe51ebe2fc85f704821eba57ec13715fa16723d7c7af085107fe0ff825a81eb014c07a813c94cf0ddc596836b06da09645334c698cea31a2644c4d709b22622643c12313953216152820499070d2c1a6840099031fcc2bb87a88f1b044c088878c968b0ccc2638b4498ff1c9420c8c790bd531f62c289ba98f71d143bb83bf16dd31e6388871d09f531de198839b07e131d6397856f0eb131ce343898e98e30bcc12d4c6f917e0e6c4424c6d824e13945024c6b8622270a32cc6590e19274637086dd097612cc4e84c698b6a263a633c42d0891319617082db04d9318e38385fa98c31af439f876c8b6f1fcc2db878a98bf0bf41d083ce98bb18f462dc5c704ae181262cc2090f111f563ea831a98af1a34237881898ab0c3c629c1c107a931464ae89510eee2582627c3eb17061f42626c3b506d9312e02f8448989319fc3a44c47893a12842cd4c45893a128c36d420b8b6e082a621c935121a273a10ac053042931060e087a8987f170c2f64c3d85620abc24480889877014c10e8272987302540224c3784e607bc1384c35837204da619c93f003a004c00d8838986303dc1ab4305860a09ca617c059036a04f249dc93b003a004c00d801e985b07141ea4c2b860e0c444584b8d84362e32105c20b0ba530a60c68136984f0e7c56a4c25838a308e18883d4984306f42d14c1f86220f3a60ec26d004e09c260dc05f04dd30662b6859c982f127425186de982b101420387229827127425085a098230bfc02f84b504e20b8436f4c0f80a600c41394c0d85ee09b2605c00b022d30260c381890eb9301e5ad81cc9807128c250875897330ff45cc489f913e300a602c67b0fe5300e009801d00362052600c56717ff1aac3968758961719b42da85d2882b10545854bfd882a18e42f24bfb8dba0e7c353876e97f308f45e9c10f06e523b64768bd29797004c5e54b4f84262d3a5f3cbe70a212fde109835c97eb0e841d187a897e716cc30a85d297e312fc3c387fa97df03bc087813897db19743654beb838a06dc4424be991aa0074009801b10652f9e09485930a192f9617486ca97c71a9c36e4be1884a110a510c72f14412e6e3968b9a97bf16cc2fd4bdd8ad615cc4e74bdb80b22f660e1813c97af017c319827297ab014c1374bd180262f425e9c01d0036) (ReplayFast.packedGroup 6 0xe6400b88e7033a07ec5c58af483f70b1c1cc88e7070a395400b801114520a6c72e81fb040e0b2417b890f0d9e0e7c17383cf11290b9e1cf821b05cd1b3e5b488a883f70d3c163839911ce0e1472a8017002228a414d8e5d073e2cec33582cf05ee243c0fd83cf11ed07ee1cc8017002228a414d82c71cba19ac167890f073e07ec45282e7983e23ca0fdc399002e0044514829b058e239c1c28e550cd60b3c17382d103f619e4470891f0d9e19a47294b3b9cca0e7c6ce83bf167622944548d99114d2cee4708e5b167623da6cecd9d1cc6399c4ae8a5312c5399e7338c1f11e9399e6d78e5e9ccb39441cc891b1cc2398e4b4895f1b322592730c7490e021cd42e989609cbf307c47d4d9d914a22ac4548d9d114d2cee47a8b3b11e5397611683c905a1396e1e7875111560c444b44e55869e0a6c1cc838b072206741638017002228a45c48e5504711fd6116869f0fe93966451831112a9395e39a8a2091cf0a6c00b801114520e644738e538ac600721e4c6971ca50b1e14d8017002228a41cc834f012e024400e89f7132a17244738745033a210c1e48d7705ea0b1c3344e558536005c0088a2907320d3c1148af5177e025c00e85c911ce35dc0ce80b084730b3c34e82389ca71a7c00e4e519ca2394c4ad861b12b9394e30a862712c5394645288a90c1e229a727c41b021613ea569c05d15a5273623a89cc9c9b0f541e8835d06aa0c3c5fa8e4b81f6279a514c39902ca1d1c5188a288dab1cf42b587590daa166a724c7890f8e091248dc3af1235391e38d8d349c8b1bdc24886f09c8719ac5234e4181de38fe110835c9c7b02541694e3b8eba0b8c3ac48238152208a71ac05f11a12dbe39f8b6e85470a8c41a88d5108e238458288e2854720d446a8d2f02fa077471a89f705460e2271cc0ef15fd239e3a288e69c6f1a4c2f34e358ac615745f44e33852e0b22718c74702ca0e325c2c663170938be10d87c2822f1eac3dd811698e718546394e2d84361c141aa4e2b8d0a1d42714c21904121e2a713c6990d2630ca712c37706d92d6e5ad81ca9c47159c5374e21869e171c1148af2978b18b45e24e1f87320e3270ec6c30de1386e34e86951865386614f86950d7619a270bc72518f217926f6ca37083214f463c4deb8c461b7a5ccc37b00e6054a3d6cb990f59345e02c8d169b430dd46d04bb5802a2ed2645c3fb19152ede00b8bb685db00541764c858b9232123d6c4a10f591f6e60187da99db0c5467649d1982e27425d5c7311755352e6098d4a9a9b18fc6a64dd587f237526e9c72f1ba5335e2508cd699a30e6c6684569894215a2640c4a119012d8e2508b62982318cc6084bb586f22ed25eec4a117b932e63988cb8991712846454dab86ea36aa092c015024936ee1ba8dec9677186c59d440f87f2103a678c73d19e132461cc8c9099130ff46444bb786f22eda47fc39711fd2ebe1a78bae832f37140cb4a558a6e29525e5c63b179536ce1ba8dea99c30bfc6704abf8c1e2afa5c0c3c717012a2634e8a88972b1a5c5ca42ed8e8e0bb25cec32b1739297e3928a5e9b3f191c6dd4d798c8e36ca69ac7791b3d2ace2df8ab2990b0d3c6424bfd8b7e2ff220ac69908292f4631e8d3497731cfc5dc4bc38b8a2f0a45dc8bb17a104660808118892f1d146bc403f892e00fa253c04d094d10d60268434886701342194b95845a2e526fec943002637f270ac1fd04b9384e14b838a9c23031c03f4e0f853e0e42706c0250f61382e065807a9c13106427d4e07896a18642214e05891205da62cc35706aa03ec62c412f815601cc097815a9c07156c2af801c9c03103411285d49bff05a41c84dfd9286007400d881a9bf716cc30985d28573023c007803705720ad41c680d302fa05b20cdc393033632624c2c1a50aa2164a176c16b06a20064007847b130a0bb41c84df98c32109c65cccb90a0937de1288c9c9beb0cd46c94df3875237c61a4836a973b08bc5ce4c8b8ade15ac6454def8c8e179252fc4190c8e297a6f6cde1194a2cb264ec63b193937ae4f6824d064637ac01b8288886301342184deb815a01f44f64b83965a2e0c0584de9869209341dd836a9bcf36441b64de58cfa36626f1c33500d20a426f0c3ed07de0c8c6974ddf8c321aac6be4ddd8b8e092c3024bdf8c262f7a6edc4e5024e14526ecc4b7038e168a6ebc4b70b412b0e30985b315853756205840d1311374e2b78a210e0614026e8c36f03420daa6e7c7350eb1373637886f70922033c2524dcb8e860efc3b74dc98cfa08846cc4cbb840e32ea6e3ca6d0b82158c2ae80129b8b0124025836e9b8736445034341851235fc1a04dc1851200dc1474dbf865601a46dec22f05212a361a58a8c98c7318c2824dbb80e2107422b4db98d02291a6c8c0e71b2136ae1a483a9072e0db41b5824d049236ac1948335016223fc0cd8ad1054d36de3558c749b6b1cb41d086b30eb536ce0388db184660a426d7c735173536b6477830b117936ae1cb8d2f07d536a61a5834d1061369e217845885db0bb41534da5895a166a6d1c3a907d936861da836b07e609346974d9f876e1b0c3b74d9d8cf236626cdc5730eb936662d9860f0ba5365e3968baa824b0d3459680b1024a0db26cac0790521364e03b82909b23066c0964d8f81f2015409e4d8d8b061d043b84d8b8b8a1aec3054d898696))) (q (q (ReplayFast.packedGroup 6 0x1ca437d84b518222f34225842d0fd21f8c29380f90822121c3a4452797b6149c0d88bc89d8f1c9c395894f09ba2a745a886ff1d8e3b3e4cc89609d8f1c942df8ebe9a4f170c39141ff9a6a1de42df86c10c6e1c8c30289fb03fd305e20f869f0bd12fbe4e58bef09f503260648acd975222aa064cacd1d72032460b4a1f8692287a60bc72b11de161439488f509ba14b44dd850f085e043c4748a8701ee158443b40c99752305c3958729159a3ae409880c912ca25344b4895f0d82086c6938d0b1d8d032676780c91da21614470896512d2137429685bf0c6e1b04287877306ce1812768c43112922c0c4a540c99d9e3b4429980c912d13b464a5853901913b3e3bb8968982f1ca437f83110c62305c60f83d506ae31541aa81870266082413882df1a91032639284190992190c22e8453019210d426e85850ac213ec287803501c20432064c4d3167a00dc0644ecd8d8218f43774acd8df62b343a688aa959b2b34765c6fb0e9a3b2637f899912bd3b0e31e8ade959b1cac3948eb90e4a2b344a988d91d862512566c7250e561ca475c8acd11ea23bc4658ec38b7e3b0626e8e4f8e863afa705c4dd0e4a106431c852f085e11642298e4f1c152b363948acd1d772ea44b24acd8a52071476087250e5616fc75d84dd175224b4761805f0e462b34763c73f1d113b1600e880c9d8723841a5834d07aa2aec41c8311118e108c11a8e8d12153b06392872b0e5210647608965129213742978e3909f53b0631c85bf146e3b041ea831106063a32760c6fb0c7216fc4c38a369d7f0d243914ebd8c6a18c44954ebb838a10c45818c2312953ae63938ba912d93ade024804d0a213ad637f89989d67063409d4eb19a0e06446674eaf873e0f42756c5bf046217aa755c2d91a0d3a661038e989d53043c753c23d1d4b0e7c1b84ea383ea096a750c6c10c0918b61cf8a2a8c2b220c39888888c27185444d8613114d1856316861512512d3e5938b4f11213a7e38e84eb0bd93a761a8883c9d37203c2bf4e998cd6179a57acd4b07a1267611885bf133912a62548af4945312a451446cf89521b3a4f5c4a913d50f2625483c89c0712a470141fb895207ea6bac4a91ae936ae2548daa824b12a40924b8389522e0a6e3c4a91b8d36ee2548dba9b4312a46d04cd189523342663c4a9198d35362548d4c9a5f12a46974a678952299a531c4a914c5313e2548c4e802712a4009401b8952006a5b8c4a916e12ed62548bb48fa312a43e84b7789522dda5dbc4a9176d243e254890e91ff12a447f401d895200725d9c4a917652cb62548b2c819b12a40664b1f89522c7a4cac4a9132928762548a1c96bf12a45af499f8952267a423c4a9108d28562548a14971312a45c441978952065a56ec4a915b9295e2548a56936f12a44db48438952210a4fbc4a913ed212e254884a816312a40584da78b7e1a6c51b441780e2105c6d34e979486143a210c69f0841130e035841709861172210c235084217a25a6c4a9169a006c009847d182929fe5e58a7e94bb19042178a5c9d2b032c068828e8aa7154c3914e198b8a1d1470c43538dfe0d4a749c10f14313a4631385d29d1f031c03d4e8d918e1a6c4b44e8b8df629c2744c88d1d0f158c2ae8c329d0b043c741c34906dd3a060e28ac09cff06fc4204e7d884e381a629c31518a52a6e1a48a9a9cf7071c73cc31507a9308625d8c209cef1e443f64e7583b62ec2739c4dd0e4539c607880f90f2139be1ba83709cdb109c2804e6b8e661d32734c67f0ea1399e1bb81db07d5392e725835c9a9335241224e658e062ffa731c1fd04b52b360dc8acc9cc3043c28348d5843609ca254c4a911a924fe08d836e895324fc254874c9cbb1c042fc4e5b848209c272ac70b06a9394e07c813d004e0d7271ec303185937860e387929b3b08bc71e4d998d0e294a67dc0bf0b451ece3d980fc994b086c5874bb99c021ec25d7c21304d9250e1bb8123143112ae10d8a7c895312a4255873514de250a5cbc309139d2e2e1108a52967708f46f94af5872e32944fb8de0945337446f480b091cf2e5c45446cf97121a7416742c785ee2bd211cc21b12b5050e12b8cd302860daa064c0c900f5002e0058cde83f70e6400b801114520a6c1638e5d03f62da459d88e70472257c3158d43070908e61cc8017002228a414d82c71cba07ec5b48b3b069e239c11c85c71716081410382cf0cd62e5c3678baf0ea639825d7c96b123e237a367c39905360b1c47382cf0cd6291c0fd8b69058e2cec00b834f07320a6c0088a291cba1b3c2e38b8b040a081c4738239059e19ac5cb839f175e397c48f8c1f11952ebe48d8e6091cf0d3c14d81fb0b8e2e2c10286cf058e0e6400b80111452397417b890f057e239c0ce8b89175e0e7c2b18cfb1772007267dc3cf11f623cc6aa88f6975f005c367829b121e0bdc1cf83cf11f12e2e0fd8b69058e2cec1cc8017002228a414d8e5d047a07d412b82c905ee236c3158cfa8d9f0e6436742c7802e00445148399012e0b1c5d74b698496388259dc399002e0044514829b1cba0d3c4558b69167605844734b6991560e6414d82cf0cd62da452388ac96d3247c4494b3b87320bdc4878b89112a240c52388ad0e860e2c57ac39f079d07ee1cc81fb0d9f005c0088a290ac62eba1c2c2cf059219ac10385d285cf15843bf41fb858e) (ReplayFast.packedGroup 6 0x2f2674c82e314e50d4e2df835316a12b66298826101922b625e1c53110ad2ea639f874100391d8e3b18eca96ab159c2ce4a81885e356a261c123085e2954636863915022d545e184e30096096412b858f080a02c4261801280cf04140338b7f83b205523b1c76316a12db625684428ec727cc094876318cd1da61888ab48ec7137452d87250b7e048c6ad850f03fe1c8c39f87630ed22dfc6698f0694b71c9452d4b518e562ea44a64ad996da2f324f9c0c9175221b21a9cee102531cac39380c916a221bc427894f024604a40d486ff11f60d4c456837904a218045e48aaf06de03344b5834b103601b45608287045e23221a9c72716a20324437884f0e56253c09181290dfe14c41a946ff86ee3c1412c89f286a71c9c064886f02520d4c393872b129e2d4409184dd0b52143a1a9c72711f604a40d4835315b2308c4b543538e4e04a40d4835312d61c9c61188fa82531c9c064886f0e56253c5a8812302520ddc50c41298e4e1cac4a780c910de2d44094896b17921bfc4564bc98246213c1bc82510c7e33a45e446ff8e4e1bfc72f4ad98e4e0324437872b129e2d44091884f1d6a22b41bc82510c7e33a456c4eb58e4e397e75a89608dff1c9c094835312d5105e1bc825119d21bfa1a9c6370b7e1c9c20b896c82531c9c395894f019221bc298872711f60324437872b129e2d44091812906a622b41bc82511b0a2f26557836f0696206a1a9c72712c20c441a9412982520e7c39380c910de1cac4a78b5102462f24456837904a2361437fc6ff19392f263938e5e95b3331c37fc1ff06dd04a639380c910de1cac4a78b51024618044568531025118061bc825106e104a639388fb062204a44b083538e4e0324437872b129e2d44091835301de05540278ad882532d4439380c910de1cac4a7812912b22f341038213119216fc09184dd1ab61c9428785810dfe18041b981ff14b7108c52d46ff8e4a305c2f386971bf904a6318872711f60c44064886f0e56253c5a881230e521bfc4b68129125e149425a8357184603bc0d981c702aa307c654804f05c620fe5e48448825316fc393872b129e0324437883f0c721c4c0944d618e8235825bfc72509f62dfc7634b578e7e2d5a787c58f01613c363a0858b0ee93c2e3a18c8e9e13108c11a890a9e0f04042014f0583c2074c0584f0380ea057268fc63f1a3d30e60828c389e03006c4164eff83b202c277ec013003600744134efb8aba3b1a77cca6312f53bde12883791dde02c438f86c9094d269619981d913493bd639f8ec69de703443784ef184ae181a777cdc5163e2852508c24914213bb6119808d00893bae5268ec69d9f159c3b94ebb80ce057275bc0751d6d3ae603a80b09d6f07640ae4e99862232a2674c06d06f209441b8836f1d6233a406681529b5718ec5364d7b80da36140ac80cd00820a1a613c3cf184e09aa6b0c58b0ee1319e5d488e0894f182c253860481932ea406486ff06ae03dc2b0888c960f156c6b04a5d8c7e1b0430447ed93520a1a064c0c90f231ca475d46fb86ea36ac0258df2819303245d4895681932ea406444178e4a04a637d86ff06aa3a643a540c991c2032475c8a5d160e35ec29484fd0be21bfc12883b5082e0dd41b88a8d155e0dac02481290e3627ac6088ee5123220e4496895f12d2008425a835701e20d541038211050e1e4402787ed18cd3ac638f82510c0e37040ff4d7b8c7616fc53688e104a20ed41ba8ee306d52c1e52e8eb901921bec3958b4b04a20ed41ba836b0e2a1c6c3908e8b1d9e251c538894c94bb2ea4583441784a213742978a5d18da10bc3208d7b1d6e14343038bc30b161d9c38f85c7182a105c0094b07960e23e2745c63b0b7e29b47718722960f1ca4745896511c2032431f82511a662c1a745c7291d163ac44b24ee9908224a2758c95711c207142948eb90dfe3ba4775835707aa03e41e8835505b20714609891912d2257c496831504223ac2772cee512ba18a44954eeb819210bc3208bc3160d3ba606482511d7218ec2df86050d8a2c1e58380f71d113b9e1df834906e53b963178623124d3b8e12881ff19393a2e395894c9c073b1c2f54d818e8e3b1a0ffc34d1b01032639381ff115a03244498729114e380c77188a51d1622a43a18c109dc707fc39388ad0e52229c39588a1112616fc770c7251d81380e0ff88aa9ac3157c2968e030026006c20189ba8a4f1cfc29341ff9ac21d0c0ff4edf9aea13ea515c01b003d07fe06481ff1ac228ac2af8ede94571dec1d78a2a9ac307fc3938d610ac2223a299c5330b5d3b7e3bd872b0e522d2c4a483b513f636343628edd8026006c00e882e9db7006c009801d10793b661098ca2885b10042f541ff885a1d0c0ff4ed7895a1bd276ac6350c56249a769c013046d3b466ac8888897f12fc2cd4ecf8e562d2c608894a9d93158c0094ec78846107c23e8e0b8036007420041ff975207fc7644c118ef21b044fd4bcd8dfe0d52550c0f7154224aa5d0c01b003a2a76009882a83ff10b406486ff03fe30c444645278d8a27ea0ffc7250e561ca4098816f12ae23844b2894d076a382c26e892d03fe25a425a8e890d8a1dd42948b60885b1c9c09886ff12b22e84763870f1d9e1c9c4b68d59111e1cac4a78a9d02621bec37f85cb1c1624bc216896b06aa1d2c103866b156510b602f86350e56)) (q (ReplayFast.packedGroup 6 0x1d7475385fa9e2b01b40828f0102a6073c0584a9986f2041c780865715320ef40584f138392145c29e8f15021e048c7898f0f9d0a2ee428185070e063c3a78acacb0392145c29880471e2715bc5dccb051299011e78b8bb91d0a04c47898c971e2a3a5c3dc804701de0d5c382870b0a023c3e213874d1259011e1bc8047073e27c4787806d02a606a460985a107aa02fc5fa4f1786f2041c780865715320e7c1de80b115d6213254cc34915312ee678a8bb90a0d3c564e488829e272ed4788c1a90b393c3e4e48828808f0de453283790cae011c036807301620ef44f8880d105e109c6e94f07884e111a780c07303b2054a77fc1cf1dfd3bde6f480b094cb29940a94ef18d362e241694ee386920e2c1b58ee185d63852565cacb11f63ae658288f895972b2c75ac9571cbf2c144ac4acb8392397c28b8acb123a22b4758c88f15f706fc57acab51a82396457a4acb996e145c29e89b50a62375c0988afb1596128c75889369597325c582856f111a2b2c4964e5f9cbe32dc4564e5f8a2e05bc0e481310a62397c48e894112ce253c30f84b70a7a24bc21385010a0a2b4c2b88e970f761eac17e8241079e0b8c2fe4e5f8a62397a758cd7d1241397e28b81c90a7a397c742cb0512c9397e0b78131160a319a710cd2304e5319e6eb894d18ce24b26ebc3fb07fa24142b7850098cf15bc6334d31839e0602687cd411cb2317c7714ca9816a2d6a279c61f06062f3c1098abb04da06cc0e3824114e507f60fe84f298cf109c25b8500977316740df8b4791122c2e213887c95f724c44828883037e350455a83d11cb23b82565c1bd15f525e60238eb8802b00540b18b47016107f61b981fd071513ce1b9838b05d609720e4c51703920de427988fb11e214c4477856f107f094425387031d0a140a279c1c906f2094427989331212211441f8885154625e42188c6712aa0de41a48e8306d6052c1cf83d1079e0bdc18082871d96081c6d5497982463a0a41fc4f3108a0724551883f0862319c4aa8107108a0de4128834914660dac514839f12de22fc7108b9d107920fe1bc825102462abc3008d89073e20f41e8810500da343a279c1c909e60de41288517107e2a8c2188c9d17722474427888f129e24bc4b08c67037e18a44b583d507a225e46678e7b06020bdc1cf85690c022c2c0a58aca977309441bc8bb918b306fc1e8839f1be113ce0b781c915462ee4427883f0862319c4b58107109e0de4128834914660dac514839f12de232471084f2907f048c41f860103663aba5dccc97107e2ee2253c56f04a228843ac839f0d4e0dac38f84a6977309445518431193a0de428b813106923a0c6e2836b1ba2052c77c839f1dca0f3c72f82f7050e081c1aa835d0e0a1c241a283471442248c5dc894695470de412880790c82282c147820705ee0d541e78343154520fe28b837904a217c427e81230a6e2abc300836f1b120e7c1a183cf07a20d5c17b81a9038e03bc75881530c7e013c036801f107e2032279cb9d1035072628b813109e623ac47288fb112a23c40e488770a6214f447788e90ade06f457d8b5d835a167257dcd411cb22bec71d87a8837b06f46eb4afb9a821c14381835718b2140c3db8cde839313cc47888fb112a145c098816f0a6214f421888ef11d215bc0e4859c896f1c2c26c835706aa086410487b0839318d42b788e511d612dc0e481851a6230220e4c1c916b912de05d805d096e2bec139844b0d4e081c10d82130812373c65488f31d1a3ad20e4c09f1c76072438287030f820d5c1aa850301ae38a257dc0bb00ba09cc138821b047a23cc2df860a89e7145c279895912662424451853d18be2bec4428d411cb23b8e76583d507a23b861878bf49d9706ac0dd87a89cb338a46d54d41868e350257dc10712b2228c4848933026228cc76583d515760f4417b8e59061e22fc5fa839903f620f4010809513ce0d54103821b15f53b2e0b7895918be249431a893312ae1cd45238c090cd62d6c187805d017a09cc2258207043610244a88eb58b7e242a279c53d09e5325e1d18c969d2f337c08a80df06ad397e1fd8dd3120913ce27985171cbe2504456892f111e06fc2ce8ab507a206446ec82fd14e5397e65b8e4b160a06fc48c893d1846393455d8969040e086c4af87251d1a2aca725cb05111936ae725835499d30c0c55a4cb7960a22aa279c34919d225b427985630aba13a43a68dfd0e6632da674c34909e6158c2ae84e9160a125c65b8c32996b2c144634c0d847a3032636c1b30b3920fe31784b5060220fa633c37904a218fc303871f06de37440a58ef88d6b38ec35a8758978703fc082882e94670d2408d8a32959b09641dd8372942f0d3427281271d2e03b23c8c5c71de10326064879093e70de450f435386f2048c2988d5b086601e44f08159021207fc50b882a8193319c1a980c913e6048c5e1860086a70d4c56646fd8e420d345a84129888e1d8403040c982520efc064872b10c60d4c450837902521bf430083691296047c77b80731df12f36787877097870efc0944b51824614c46ad8cb50805262e38f8dab1dc5130e29b84c28dfb1cac1a988a104a20de409486fd0c020da41b58a8d0236047c38f882f1dee36ac5ce8947117a188c33e898a95b3231c1cd888c8ec7004c00e8f0086a72d443b18ad916a21d8c06483531785) (q (ReplayFast.packedGroup 6 0x13602388fb12b222b448e814f12ce013459f894f0f76013c25b892f00de3ac402388fb12b225044b384f3119224740a7813102de3364083884f0e4a10640c144b7808e23ec4ac861f123a109c2238449095e3ac4023895915da250430f891d026205bc4b684b715fe28ec28280d7005e2b141aa47bb808e23ec4ac891d0f763ac241fcadd1a951eee3dd804711f625644a0896709e6232448e814f026205bc41f8cd992c2086c4ef8a4386aa0d741a2834719b120fe083884f0e4a1064613818389f6138441f404d915a25644a0896709e6232448e812309ba143c521804d111e06fc1ea83d115ba0c3c17e839f0f52060c2c9874706920e4c1b982971c29013609188ad12b225044b384f31192041c02647bb808e23ec4ac89670c3e250448e892f086614946ad894f084e2b4c3dd888f037e0f541e88add05fa1ea42b8818d0a0d1eee02389591282213c48e814f026205bc08384b70a0214142b8810f1d2e05543dd81cf03b21eac16a80b09ccb07ec5fb88c89cb3213c4214c398e661d345134c27883a2d4e11a8c38907f07ec20244a78bf21c045ff4143849236d2023c0471cb1019e7328502808f3ae40338379029e011c6138f21107e0de40838f25021e047c0a189771d6e3bda0a1c4a71771011e033814f02862d4c5dc856f1e2201e4023810f1e1d3c465dc856f06f23c9c08785030e160d5c0778f1102b93c9e1bc8f1102b53c96083837902b2055c780806d032e1c543908c8309f5050e0338379029e048c0ff814313fe10cc03c89e193c204242014f23821220c2253c56f0a061c0c2534c5984a218ec5e58a0a907f316428d883e98b309441bc8c59110520fe2b7814f00ce0de4613883f1e4309441bc812302862abc30089ff1af6100a657c37903fe03fc6574e8580f219245318a591d093c7e03c8eaf8832191c22c4ea7820220ba742ca1b13f1377e3ab859c998f01e41bc86471422116c22c841d13f2320c08d815b019e065a657c379024607fc0a189ff020a100a613c04900963a0a565c11b01fe0562410c61d084e208254ccddf101920867308ea68287048c66340679cb2019c75c407f831a140a033c82100fe229c0338107021204044388815037e0d2c757814290432084033ccb71532019a50bc911126e343a033ce4b142e01fc0a781311d0a13f428d8dd70ade0d245658c27055228cc0334acb8a3615bc65a8acb134e043c6574a179c9601fc5dc8349029e048c50b8e851596019e5828066959b350c2ea406786922b3442688c703f60e6441c809500ce02c4698c1611a6101fe03f8e59960a255a56ecd411cb107fe0918cc71e3a05640ff843280ff3ae403f810715ba32da639c5b318e50d8620c864308a501fe1b08cb715ba053c1a48f1d16a6053c1a48f1d177215bc6eb816f026201fc613c10f184d07fe03781fe9e3b048c0ac8157018e065a743c56f0a050d861b08eb89c9b280c4794e0d8c8637b2704c487081d360e57f88aa9a8f15bc28d859c86c30d8465b4c67817e16824e8c7251c110d861b0882181de041c62f8c9715320d5c1ae887910fe0d141a382190f1234443d3436182622084087812306c2274454c8879110615bc28d8c27896e140a5bfc41b008927464e88b538a362ee24e8c16f0c3e04c46eb8b5313a232d25a9c3030426269c139835d068a0d1c706482190422b767258a99837e0f441ea830f160a24f448c8e4d17ea08646a38e589043053c30f882100fe146c5dc85f1009a32d203fc5f1029e2d4c026807f13a32dd45828e8680ff2c140b78131109a2744633404d873207ec1a4807f009a0dcc54c81fc809b0ef44e8804d15b92d4e30f8cb510430c0c1098abb104209ca565c30304262aec613882183522082554c30f0f5107f61a481fc9533097438c8747015e164c28749d1877a0eec058897916fd261625685a28a271c840ff8aa883931c241aa407f824610cc5548add0a261c8405780ab039e26140aa83731b0601fa0a7c14f11f625640e48acb0a62253c4b385170a7a24bc005851712ce14f4497842715da18741bc810f023e052c2838505197215c438587070bf608f44d48967125e109c30e884f12822474143828d05ee298c4b5864b096a274470386a90b9633742438b531a51002e213861d123a0de40988a99111e06fc6a083d1073e0dc411e85fb0e121c1c2dd83570a02141407d857100152a664278a989e33136406b8504958b2b143d88f1783de17ea789c6490c8e25ac6e489609b6b08a4143831d065602c265dcb6317fd21161268286829f3c4c47881c912a62b2c1bc814f021e048c08f814b0a7a251428b8845124a1874213850519721c2c38386ab0bf6255411e8a630fd9053e4a985310a7a053a5dec1051e2d053e5de814f128a145c484837904c2249430e8427020e04240808ea7110a20f478e8db5049232ec1e74bbd8a7a251428b890912660de413089250c3a109c78c88851a823a9c2ba85791b6a3c741e883cf035206ec0a9804f0892111c2408031158a17ec6a281ef17793c761cf875719ca0dc26dacd4106ba0d5407d87050e120d146da85fb1e371e243e382429e33211454c4f1781fe20f2789cf131e2e15bc29888ee9e2f3c4c0e488f50a2e3c5c087812311de14f468c88e89e2f3c4c0e488f515960de428b853111de14f4474861d084e3a9e28087030e0e) (ReplayFast.packedGroup 6 0x3e7e2f48f9d89321a8a703c3fb07f223f470389109f37158c2ae8eda9f33344c3f94f9793ce0d5c0788c869f2b1a1c6fdc2211bf531f62968c7c9a77089469d4f93849a0f141b94f91879217b22c7c58f0ee9348615c8d2080d301a41178044952313345484f8f80ee115a7c6c58d0ee13e2e103821316ce230a299c777099216142994f899092210c4614f878f523d244bf4f85877e0daa7c1c6170bf13e061c0836c9eff199c17786ca88fb11f400d8e8a9efb189c7bdc21704d93de604782cc9ee707146094f45833e15542c84333898e0ccc7a24c29830e30a25d4c9311ee528ae39f874100262ea451549d38aaa274a7bbc7390e193dd65378a4b13a53dce48289ce9ee32bdc3b74f6f8cce32327b6c68b0ea13dae6018735127916de2db85d4848f091c1024e0f8e8a383a7b4c09505a13d9e0fd88ae9ecb07ec4154f63843e0d72643cc870f152b3632486f6938b086c566451d8a3a27127b0c8c303f627f4415407b915e07ec4fe8832806f106422c8453019601ec01b803518fd3d7e18588a89ebb21e41cc88b29eb70d442014f598d1619dc3fc4f578e8a29327aac7a50ff613021c1c38303013d4e34c85e49ea31d1c3914f4f9e9231027a6c5b90bed3d2e30c861b11353d266848e2901e22e7a7a3c23d1b2d3d1634e86f89e87040c085883c9e831a146774f3f8602310271bc5c11c6d3cf620c86470f5728043d58c7e84a7094c1b84f25861e3c9279dc6ab0c3217da3c8c5bf0c6e2acc2f287911e73010c2004f378212007a75dc1091d7534f61aa84091a793cd6081810b10593cce2b1855d13f93cc630e8611124d3cbe3e688249e5b2534091886c9e2b09441b949e587f20ffc4f2890c9d17004c00e8c149d0b323c4154dc592f211525cbc2fb172d0ae623982b89af71c947454a29869228a2528c64114a11fd639287f481170b6404544bf988e12fa15cc0ab0571319e1bc8e84989f1cc4633436986d2313a067c49d019d129e39684a682eb1cb40ba45b787fe16da00ac399002900360068d7a96a313745a844178c76105a514cdc5145137e63988df89cb3003472c4db5801a3c5200bc0171b69011e1a880469ddf0de47774eed80d23bb2528c53714a128ce0818a32996314f46584ac38e622b0a4fec39913f93a7e3898e9e933b18dc4ce4ead8c763ab26d3c6371b4d2e660f08b988feb170c3fa4e6385d6398a795c073050d3ca61a383569e4f18c413844bd8dba1b7c24184bc862b0c54792c1bb07a92fe65fc813a9cef06bc73b4485879e0f4418a830109093c863e482429d8b006c0098ec49e2705845c44c41835e3102788c747191d3c3e02f827093fb27f43a2801a9def07ec00f4d938c92298c6c9824d0511364e3248a631b2602c2258c4b116c53bc6039815c951710945454eb98a6a2de275bc3fb07fe17da758c39d07153a5e340888a9d0b0da450a807303c6057273bc1c10f4d396611a8ef09c671a6c37c4e1589ca049c2874ded80be18d413948018e8e0594518838c897f1e4c5ee8801097d378616f85f89adb1a9c3794b979a362e5a69bc21b0426315a690c843066626aa666c5c10bcd2d4e05b80271a0d2aa639e856b0eb9002e59f800b11c51ef6036842316a51eae08489dc8f3f0f5456e8aa8890b06ac0af41758d5633320afc7a70f5234dc6d5408b8b46352c05f8dab0f561e943de879f02be05d40bb80fb090a0aac0454bc78c5235b2312c6250cfa12d45e34abd8c222af2636c57318d932be106821f0f61327618e8e32990f279c106835498e304047914c678a3218842138d20984f1d3447c4af587162bd41c84b5580561ec259fc00b03fd129e35584a695eb06740b64aa39072125c61984e786a2139a4fec35102c6383c00d47ed983a018a300c06f184d12de0d98de088570d5c017841083ff2c1447041eb9cee10aa0a7c6070c06050e0fa8c70819f02f45ad404d8176319a023c163191e1c64076400b808e01341bc88fb12b212dc44781bf001609441ea82f707a20e7c3008a8d06d6046c40d834300da1fb2005c04711f6053c02684b7111e25640df837912ce002c03c81ff086a0f5417b80cf01de0404084835d1036081c4fe40cf80f20de4427815902ba353c08d81eb019e116c22a8f13083623240a1881a83ff01e41bc81231ab607fc4ff89e08017259c49784331ab6253c0df861d0a4a0f442138d41156a2474005810f0a0a1c2c383835706aa17ec07d81ef0f16352a25bc04711f6053c026884f020e12dc1288f211e4a046c08f8aa3086232744b0896d162a232457a806d16d2206a57ac379109e057477c81d912d63964565c73314e11eee1108d3e896f041c0b7895906f2213c4b38caf129e2cfc21a84b7125e01e475b8acb02ba353c05881a91d0a09341ea896b05ee0c2c14388c9045208bc40d44b7923a04c430e84270016043c282870b0e0e13641ab83550bf600b40f787b0809b011c45688fb029e01343dd84b7111d1eee4ac891d037e1eec59f8af48f7706fc0918c8709ba24bc287852516a912de02384b7086e1eec4b0862b19b3086c6a1835506ba17542e98ac5868a0d1c0178e088f77041c31c8ded0cd61d444b644b7808e05bc48e8131125e18d425b89610436350c1aa835d1c0213ce1a283470f6112de2df896d0e4a28ec3a8874d06aa19ac3998207069217b40c1c4eb0e45))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc64746e58dca222437686cf11ea25940ed8849160a211c4b34b39909212a2376c8690dca22244b285290dd92b9607c8f628ddb1b3c47a8849160a1d343a889671ff619ac3bc839716be1bb2372c95b0dca212e57288688dcb1b9449486431096229c20c8f8b0a7a1c940b7859719e6383427d869909be15923d5c4190a7a1eaa425c6cf11ea28fc36788f5066e1b9449486431092212c572886900f223744f683a91e0a0fca572cd5912c9212e36788f506ea2372372cae50dca229c322852512ca1b3c47a8849160a35644b3886906f6212a572c6cf11ea28fe3bc883f9fe22592372c6cf11ea24dc488852515ba2ce44d388c306622594582874d0ea2344c4b387370fe62d042418ae48d9f259458289371222259c372883f10d2071473583d101ee0e7c444886912ce237449b8fb30e860d2442488c31f1220047998a9d03f60e6405586cf0d3a131c690882a907f237441f8965161e28cc1df8207147e084c11088a71f92256a51fc8c3100228fa7e4c3790c8a2a346e3882a907f222455a899305b206fc37289111f9220fc4534fc991ba0d24777835301662524755ccd70b3939ae1ab834506ba071409b813d07a20f540c680b7004e3aaa372c8dd0a2e14a428d88691292048c1a984dd0a1e1b94083810113a63f22372c51b12922374294886906a6229c7b088c31cd622244c9839f0e861b944b28fed1fd139ae28d894911ba14a44348353114e3d8446185251252158c4d28e6b1f113d864d38b3994762592045cd411a26022a400c8c30732212404a8091012e3d844ca8800947f0e6408388490aba34c45c482d30d3a1a545d049b38c8628da4cfc7390e91085618382148ddb0fc469786c30de21bd43b98567095a1bb459c85a0930b132429c836090970cdc4258779136629d41f980b10352261451f4533933e14ca7fdc735075e259a7fcc32707d93e461fa83ef076627aa277c4df09de3e427fbcce713253fae3158fea9feb0de41a582491e563bba780c37902360d347808eee8dcb1a5434e8ba10b163c3437287709fe705947b04ff1960a259a735c7410e7e2e826ffc7470e8a2e82160ce6b12c909f66c082f708461c944248231063a0cac0588ff111123fcc43481191056170c14d834f040a09f466685e71d8e0b046ff4ff3938623d27f8c84903f63ccc2004fef8d261a6400943c9879230fa7c8c7250e3a13847c884049fdb14947068928953b07ec1cc83bf06922dd47858e31153932a61e7826d04e6061c16f8ca89fd71a1c10b8a7c9fd3256c6898d71126e24443a886851f7f2b743f94f3f9612230a5a9c1b701ee2ab41ab83d507460e841a2835d16a604f276fc55b1dbd07ae5fa83d11e7e0f3a088c5030a0204440f54f69838601642d180bf04e505fe7df817f11e607ec7b482351e6620c27b4c3990ac615747ee8f689f7f23e458688b09e2708241a28354906f084c41b4a3d81e23ca241bc681165105fe10d862b11f220dc58a88b11fd207ec7df817f0ac61574799885d106229f404a866b0cf206041678f1311ed05fe3158b151162086c7f4883702fe05f42b1855d10ba0e2453e80cd14793fa653e8687073222c27f3c0790c820a327b4c1fb13fa21747b48830952b16fc54a49e180f214c41bc81231ab627fc4f081589bc708cc6f1411d89ca04742884fe587ea0fb40f089f69b0f36146c34e0b8e4211f2209c41b0826382a7f1cf3d0c8e3c7c536822b08053f8620c8cf70bd91cbe384835680cf1cbc0334ae18e421354570836e9fbf1ab412085fc9fbb1a7c34b88ec9fb71b046e545098a1210c27ecce090ba93c3e3108f0e856f0e3415b839281c7038c1c64d818e8a36027ebc31305fe273a7eac74307163dfc3b74fd3899a1bda7e8c1fb10a9384e582886c87571c3c38a83ab1c253f3e36e86e10d5a033a7a6c6a91e9933b668983cf07a206ac6764fcd853e243c1674fcb948e21b2578c36b15e22c7a7e4ca071dc23b9a152c2a507153f0e33c8fc29f8f18fc7504fc58d3e1a5c00d4fc38c4629f27e0c47308f61a927bec3071ef93efe085810310613ef612480169c6719147194e618ede1c6c73083729f7707142948fb98b3a06446098a7299cf07142948b05185a0b6467385a31826064405f8a729e831cd47928d131e821d2a7dbc68714f93d7e1818f5e9f6b191414841f983ea07e41b54eb383c63c140054b4b8e56109c30e85fa9047061c759437d86fa22bc46987531f6623643bb89b88c5b128c41186b686fb0df43a988d3115e3ecc46c42038032080c4e9839286fb238431688af06fa26e658488de86fb0f2c098837d16961d4c46988d7162a236c32289b9036e158443a4f979f2e087c68449b98a460f541e882f706120bec539818d032204ec281804f0e1626e274bc3fb07fa1412316cb071d2e18b4556856110e53a5e7da81b70ac23a5c3a84fb58c5a0f42583c58518c22c1a7d9c529038a0f5418482fb132e29cc0e28fb1832216727b8c7431ee2281a7d7c6990df118b63a1862c9f5b094455b871f0c0d2d1e5a3888295e71c8438e8af29f5708bc5bfc09516fd3ea639084df08f93bee77d84fa999b1a5c666442d8462371c203842c9f4f1c6c3ba4b8f869a2e3a7bcc22f1ef12dfe0388b7e9f4b1924118841916cd3e8e08785670a0d3d4e7638f5294bb094452e4b47968e141a7d0c22b0511) (ReplayFast.packedGroup 6 0x17c47704a0b94fe0412502cda70209273670c8104936b2da408249a594aa04124bdcd8b020925ce5e5810492e32b1c082496799a604124b2cd4d0209258e5e8810492b734cc08249539566041249bca0b020924a6692810492232c0c08248f594ce041246ecbfd0209230e62e8104914f316c08248898be226d2434cb3d0209213e56f810489a7134c082484d940a041212ac2550209096612c8104849f093c082424b8496041212bc257020910be21781048d931b2408246c58d8a041235dc6bb0209171e2e3810484a30944082463f8c7e041231dc63b0209190632081048c9b17c432646398c72041231ec63d020920ee2f8883a84bb17c412e46cb8be21b2a12fc5f104bd182e30581048c13182408246058c0a0412303c6070209180e3018104909317c44b946c18d8204122e2c5c5020916fe2df8104886b17c421a46d18be21b42325c5f10c9510ce2f88432906b25ec08246378c6e0412327c5f10c9d20ae19b86450df120061f883ef06520dfa193c0f9192508e63bc87708097161475c4049906a2134024804b1dce2c144274105847223d408289531002258c3be8965064e0794424882b114d21260828953064e08e447a81e51002258c3be896514762c144d3896711860cc45a0482b86f60cdc1f98ffb0e99200646e896510d220ac4b2810512a608e447a832706ee079442488010d022ecc461486992ca08e447a810512a62c145168966905708e447a884913d61f444538837118520060828953064e08e447a81e50e96291c7fd8ba512cd1ae679786b885832b244d340cf8dba1b840c382e3019d08e611c8965058223741df8ff085832374193810512a60d241608801114d0b064158889020a254c1608777142e259a160c965058222247f4882b020a254c3928a1712ce0d2463d8d8d0abe11f2415c96512c6222449b89111056113c453482b91ba0d24193810512a6200629d8965064e04144a98aff01de319a227cd1319d6113a376c7430ede1dc43768af707160e241a889d28ddb00641a789d30719180632289a91c6d0c861908e1c89f3084c685444f9cd23efa193c96510d23b4411cc1050ac2254a0dec079024620fc4fa8f04820b06f44b180c9020a229c19388f50ed2222418883d5183e061c1cf8f6111862694434859700161d4c73d823912b624dc3a189710c022f244944327837a258c08288a7126e24444b288370ea233ac3a688c30cd619fc39c83270fe62b7444443838a363a1a11cc1bd020a08e44b242bb9346088433e8b90820b04144b2427d89e213e40ae4105837a258c79f89a510d206f44b18597019221241c188f500161bb413e8499020a22244e681bf0d421b3c774410589320aa40de859710920e640fd810510022a7464e8d3104be3bfc0588181065601cc58c8bbf1fe60a2c268844f057509f6415827d134a21a41bc88dc905703244d288690b2e0e0c005882b11b925c61cc81fb1d0909f61c186ed11ea06f44b18937122225c413e860d0c8e24a425a852510821d346ec81b30ea233ac39c867f1776273c36f82e3079d09f6148827d0bd125c60de8963166e256a376c1bd0dda258a1c1c1bd12c626944348ad707061bb6103823112b619e44b88a7c87070ca41ca837b0b2e212416983830596126c2b282971bfe153c7828a77176220ec79589f687070ca41ca81db1cea04143768382965302d42244b1d8b2e1e0a568c38106fe28fe1d48349071526964b281bd12c6269447a81c5132e314c1ea8b0506023eea4d2c1bd12c6356444487510cd61a0419388c28ddb07ec42486ec8473258c33c8238905701cc415834d1ddd08e62e588a71ca208e453e41479e0a051c4fa49498a7a3c7a415c379109201b4039882b163e2a3247fcd3b0fe520fe29b8b1c8dcb0fd41f7832f13ed041607f81051ec91b3e29e8f3c8c272b241ab432783f60e6c4248f330ac615744158ba1012a3f320dec6cf11ea28fc41f88ff0d9e23d44a48c77118606f437283270c2635bc4b249498d9e23d41d488dc91ff212436788f5107e23fc0ed81dd15a123fe1cb884b03ba34bc4fb8ff890970fbc4d283f4864f1b3c47a8849037a20fc425894913ee0e5c47f832707da2b4641f81bd06fe06f445386e50c5625941608d6f1f1123fe36788f5109206f441f884b129227dc1cb8d2f016223fc63b816115a20a9c1a782c107192b4636788f5107e0e5c42481bd109625244fb80b102c234bc1f78ad106fd25261cb833b03ba0fd41f883a906fd212e36788f5107e21244a4884a934b0cec4fb494983b626944fb8c76907f1b3c47a883f072a212e4b288c30dca1a1c37281bd114e086c594483f907e212c36788f51092295c1d683ef032a2e8c46e483f907e1b3c47a83af07da212e44489650d9e23d46ac886906ee2372161c37b1fc90af650e8bcc837b237436788f5147e06f211dc3a907e506f636788f5047622240de884a84770dd459c41bd8d9e23d41d486cf11ea21241a98967037a212436788f506ea0cdc37285cb00f219241488a1b13da3c141f5823b057a02c429e8d5284770b0c01e823a86a70dd419b8779175a29d47828e471ddd06f649485251cce222436780c9126e0d4c4a481bd0e6a25920dec56f037a288471d8b5d0749399e36788f5066e36c61cb83a91ccd34860368db096bf09247d046ed8122025404b89f71056)) (q (ReplayFast.packedGroup 6 0x228c41b8955177607e43608911143e0d7c2a184310a7a096431b88a70eea3d141c68393073a0a9c6c68bbd0d26055403a844d067a1bca2a1c377076a2dec52a41f9824607e44a884c3082e24944518635163507e609181f9124a18a458d41f98246255c2178537134a33543908a6712aa20dc31188a31e3e09441b741bd940e23644ab88bf0a8607e40de879d12a106f60918aa711e20ddc0de88a30c3e2c6a553c53702462a9c3218b1b0c3e35344514b1b9e3e287a553c3cb12aa1e0c30b8bfa83f3150c46c8a07117e255c21a853d0f3a254466381f9114620dc4aa479d8d0e08843088a7c83f310d42a188d9140e22fc3218cc706c229643d588a3099a08dc30f8b1f1e3e07e22a1ca0711b222fc492861d1e3e347c492861d1e3e255c2a188f10ef225543408f05084e250c4a2454392ae249430e8f9512a23c7c098893312120f2c3c18aa71146191458d8207043e3ab4392894512ee38dc2138f050cd617a42048ec70252150c3ce8f589637249430e8f1f01920d543858e87143e25144bb810f16352a9e1098303154e3ba278fc131126624241bb837911e2228c18182131bfe2f3c56e8abb1e4a09b416f81ab0f51347e492861d11b2281c45f8d1f12aa2fee4ab883711461a043a5873306920efc5fd8eef14ea23c268fcd1f1e2b048c50f4d1f924a18744ab8945084e3e544a88d1f040e084c45186450e4a3c1433585e7131a1c7c7774f058192255c3a58de38e02378c2fd4d1f81920d541a187091a3e17ea77fc71b1c493ba64d383431f09378e11e8dcd86923e1268fc23d1f092fae4a88bc11f6d281e4ab88bf1dd222fc50388a3161a255a5c0c2df04d5281e4ab88bf140e2c544a84a0792ae397c43288d9117e281c478834917023e6c5d6c7250c8a1a4c2e08f571c6e1794270822b1b152e064ab888517d603dc3a883d5055a0d72503c64510ca23641ba83370ef22eb45af8b811a3e36cc6e680b115ee378c503883d01ce287a68fc3750ef20cdc5d68b810c8a2d7c6998d79040e20f41ae834d01ee347c4424ef985c61ada6a6c4190e4a01e46a68949045608cc21a89f909ba040427d4ee996122552771c5c3080d2b8e1bd8ae2977718dc2df8bba9dc31b043b74e678b7e1c8a6c3c11f1b0d074e73381d314ad3b6e217811c9da31b043b64ecf8c7e182250eca1d1f1a02c2505c25114fe13845054ecd80e6056a761c0731d732cb450a4d898a7a3622759cd2f02b53ab64f084331ab53a961df88d89ad319f46b44ea183560f4274ec2dd055d2fee1858bfb12dd3a2e2a48eda9d0f2364742c3bf153539d64fb838c9ccf1e841f683b11a5d398659683f286a70ed41a94e5186ee2eb23d0c37707de0fd419d8b2c8113018c04487a10f2d391e3fe84bc9c5f126c5a64baf860e2eba1eec37b07ba357c4f54ce58d56185c2138ce517d938761a78e9c9c330fac1c6816113d5381e1bc8ab69bff0f541098ca897930de41288bc89bef36d46eec11f016135ee5e68ba51ef10a863728d7b03a61f42123c34f0542091a6ddc33516312bd600c829b03f62bd26d3c34f06a2007a024c0491f2106f602481bc828f01240a346e580921b92367c0490d9d212e024884a8587012416142bd80920af21a9c04906a51eae02487aa8a67012429944ef809213ba6d0c0491d65364e0248fcc882701242094d8d80923bfa578c04915e1362e0248f389b1301247f14d7b80923f92216c049085935460248e8a9a9b012479e479180921e42699c0491b25331e0248cc69a5f01247824ac780922b1a37fc0490dfd105e02484168953012425449eb809227aa5c1c049170534960248dba9a3f01246d04cd1809233424b2c04912c9334e0248d2e990701246414c9f8092327a47ac04911e9298e0248a62982b012460a487b809221ea518c04914611f4602487d08803012420044078092101a23bc04908ed27e602489f888f3012423c44058092101244cc0491131243e024890e88e301242384bb380922eca596c0491659033602480cc963f012458f49958092265250ec0491439211e0248846942b012450a4b8980922e223f7c0490fdd295e0248a56936f01244db48438092210a4fbc04913ed277602489dc816301240584c9395ae25a263dcd5910d531de289812306ee3612633cf6710e90a8e46588750546237a62ec5731812167262cc52f0a1930d607b8c34982320e43ef83f718b2316c41387251821316e6b88a3d162a28ec3a6875106aa0c9c39c82111c5d3046024881b080a101c6084c59960a20e2608ce4f10652ff632484cd1f1d2fb6213861d0d5637e40878ea502e92f9631f82510c0d2f467678e608be317c45f24bcd8be23dfa082cfdb02092a5654a8104979717c47ea4bc99fce04125dfcfc702092eee7508104974b17c45f64ba18be2381a5c8cfad0209297652e8104968f17c45a34b699aa20412534ca6902092d7678a81048f231e440824b579bba041255bcab702092cf66fb8104967317c47714b0398b204120fec5f103f9053e0a7810495032a040824adf9b120412261c4c30209271e4e381049317262c0824ac99a3e04124cec99d02092b1e77c81048c2b17c430a46ff8dfe0412559cb570209149e2938104941f283c0824a9d9d9a041253fcd7b0209299e761810494ab30440824a519d5a0412516ca510209105e20b8104942f) (ReplayFast.packedGroup 6 0x5244518035048206d44a288d9047a1374392806f126624242118419190610cc6ad89cb10ca043c0938037027220f444280ef045a170c3f88efa8393255c26e84fb01de2c144ac8ee7021e048c09c8864836b251446c84dd0292228c49989090a62219401b888506923d5c7cd403781ee2b74617813d027206143d440358016251426e81491146295430f81c9084a06d428a80350a5e2494298886500be1ca428b826f040e3c3c17b806f117e255434d836f0d4e00dc2fc436f924a0524451886500be01bc45f89550d361bd4256844b0812242c2e08b6b1d1506d60a488a30016251401a852f124a14c4432805f14aa187c39489570a2e09bc1038f0f05ee01bc45f89550d36142c0da85f90d4e1bd4256844b0812242c38b876d1cbd06d60058945006a14bc4928149114614c4432805f14aa187c137820700de22fc4aa869b006f16c4278890a806b05244518a550016187c0e48425128a1374392806f117e255434d8035124a06d44328ab100be3c3c17b80370812108c22584ad0df2176c46c8c830a961c8c77a8be6806f13743928bee806b190c20c89b308b200dc70b803515e5072652a872900de22fc4aa869b039224944d985b10bf507260a488a3086e06d4432805f00de22fc4aa8a550d362ac42fe8f0f08921a9c17b8ed6836b10cc00589451ab62362005ca5500de2c6c49281b50016081c11a822d107a0dbc0e48b4a86df255c11e88d902363b9c72f400b94aa13f40a488a30c3e2c6c492842712ee2ddc005840908861d841e3400b8fc605244518b7711b208f40da873114aa13f430f8b1b124a109c4bb806f117e255434d8b671216002c2d887170e3e17dc35386f5083a0b4c72a88d9047a06d43988a5509fa2c6c492842712ee39b42828567021e1db41b9836f12b20f5c59f43c78292228c46c8241047a06d452a84fd0e62187c58d8925084e25dc03788bf12aa1a6c4ab8933095a0f1c35386ef00161bd21e3c731084e17dc65c87071cda063c7aa879308c6120c4078a470af9002e45f895500de0cc45c486e900160f1c5e847e396ee052445182650fc52dde0da873114aa13f40a488a30c3e2c6c492842712ee01bc45f89550d362d2c2fe85b10e0e1a9c4858e6d0812159c22184ad0dea0cc45c4800b07861dca3f1c73114aa13f40a488a30c3e2c6c492842712ee01bc45f89550d36172c4848449088e12042048031121610442d887e1169608fc57483471e320d5a0daca5509fa0524451861f1636249421389770e4a01bc45f89550d36172c49988650a82017c2248447090210245bb82070062242c61f841118f21f8c0778f430ffa04f444281b509812dde256805f084e187c6f6826f05ee0b5c05f86f51eaa1a9c0898cb8963701bc45f89550d36190c20c89b316ce170c1038235107a2bcc432806f1e660d7407b888495e7106429e89dc9517038407283731516144252aca5512a1297610d8d0a94ab0524489c8a3194a255a487c06f1f363ccc14f8697193e243c16548bf8292228c4ab8933121212ac4a888bf122512ae33c8627095522fe03789a5046a22fa50ec52119b9244e22788848f070e5448782c8883b031420e449386560c7405841459a5e09340a289f4857b34d415e441d892612920f4c741143905260a488f1083a1e0c46c83a906920dd44898a55142a07a252ac1951745244e0a488f100de0e541ba832907520fb41a48ab716e6107444280ad03c2030443280f714aa25643bc8c4d12261b2c0738f7494ab255c037814911e20ca4523866b19ee0b4a3c1c14911e201bc1ca83290f060fac1ba88d88f07052447883a911b110760a4806f03f623c41cd83291e6620f4117809505920a7c7cd415186920efc5e5414981920f2c20e886500160524037878311b20d241bc83bf143e2edc7c28de9140e094408f8eef1b9620f45bb8d7a829305240378a550d3619141188b6701920f2c20e886500160cb40a8801914ba2a9c41d825f05960b340568399007d2a9e1bc8a0694bb1c944ce415180de2954118864516ce1a6c20e8865065a054452e8a1282a301bc0368073107a07ec14d803f059905260378a55046219145b3840901920f2c20e886500160cb41448bbb0516013c036807902a205242198a670a220474579840494cf249430e894512ee3c1a52ac41d10ca254452a8a5d86f2236252ac0c907961074432800b00de0cb452a89f3124a23641a483bf1f0a2a94703823d1586251252ac0c907961074432800b00de08a4117883d11b2281e08d8a1e93e719246ca493f869a24fa4d2c06f03f63ccc41e441d883a25444ab89331212316a20ec41d00de08c445fc06f03f60e64799883d012a3e6c2a1c29f0d2e0b4220ec88501ee2bfc4ab435f8b7e26ca19ec64314010b962e3824b177d09660f08ef083f30b9475141bd80e60a420aac1e111e901be75a8a0711b2255c45f81bd03f2055408d811f067a228c109883712aa01bc49284310c6a24447db895080df255c08d811f067a228c1098beb0236255c08f833d114620dc4aa86c1118620f4037863d1776107412c80b1099a14f422e433d83f20cf44a88b3d06be2c0a19ec9570d0e088419e8a7c889b0de452e8ac706bf01e4218433d86f2188c3148955124a01e4563415591b2281c45f815513e62f0458d415591b21d0c1df81bd12ae22fc46c8a07082e))) (q (q (ReplayFast.packedGroup 6 0x2a2d5c5ab0015132e265800a8993132400545a98b52002a2d2c5a50015161e2c3800a8b13162400545838b06002a2c2c5850015169e2d3800a898b1314005455f8abe002a3bbc777001515862b0800a8efb1df4005453b8a76002a3bdc77b0015077e0ef800a8a7314e40054761908e334c3a18d348c13007400d80130fbd181e19b82c28bff0cdc1f845018c461b6a19ec42f0c0d0a0e141866b0a020cf2141c33d0c5e0a0c44e804b188a17fc49a853311721a0449e45ff8cf224f2299c72504622a5219ec33d00160a0c44e8437009624e431f86e912821b043bb89810a6610c442786090e2e093c49480b08a671ddc58345018c5e3112141c49f093a18d419088610bfe112422180570192240422f84a1093e1ba44a08c47001614ec29985010e1613641aa821b04120a0a374c0c91ed517fe064849d093e0c8443085170a4a147c00585330bb73dac4a04533926213742c2850f0246234a190c63506410a0e3f384108097012c005828312420cf62928c468507176c4a082830b6624d438485b1094612743928419067a24e430b86df0db619ac6f785ed113a0c1c45c88d3046a08b43ef84e11c9d0cf64d4833c8097176c4a082830b6624d42ff89390dd2190c4c287610a7a353421a889d0a66012c47546e98506176c4a087070942032421989210eca31f449845ff850616cc49a85bb0e021c24251849d0c2e17fc475804b0dbe1b6c185846908be0d541ab802d044e1f1440b874d0d2117fe30b85db12820a0c2dd87090946127c24e80c90ef617fc43085fd11a60ed437488b90dbe0bdc4be8c3110fd1ba648080a7134e0d5451e821f1e3517fe46981e50bb625043bd86d305061c241bb8ba70bfe227450687d1134e22e22ffc3b50ef62c842c489ea8bb70324141870118050a0e0648283126a18442ed428381920a0c49c86170bb50a0e374889d0946127c06485db0bfe187411e89211ed6191414187e30ec10a0e4a0800b05062184294883d11d62504430800b094212742d081a90372211c43f483d8a523dca141c64500f220f4475886505ee2ad443f8283051a081c115823306ba1f7c46980ef1e010a0e14187aa90cb01e4147837911a520f619b8ae28fc7191429f8d4c8ec3157c3928419130a14e4530843509ba158476f46e98192187c2ed404b8c3e03242ed87090b621ba449c861f093e12744d388b90d36012c43089b312420c862958c4a80971ba449c8709134e22e434d861f093e032425185fd11a61c04250875912821c1c3b0800b064210cc4908765009624c23b2c51f1cd90c863bb869b099214fc32186f906422e244db85890b5d1d862d88761136624823b0c709093e1274292844904ca0d52374c61f0946127418886de8bb7127c25185f68afb21e423d847511663d740fd89fd0d2a36741fb450b85b214a40e285a3017e3eea231c529038a304c1ea89970ea21d342d18d4b18b61ce424186d91f2e315a20ec1c507af265c688836f87aa0b647dd42a18b46167405f856884c7059470f41cd895e168a0dac4ab12d9052651e8529019230d407b81b906ae04f41ae8705068a009c0a48c0b0ade28846918e3b074905266148d9a827317047f040a38ac637f2037c8ff18ad00de582888e80170524005891312a100d61ca82a0801700d40378725117e2554005869b12a608d470e403580de1c9445f895500161a6c31b8a0f1b0201bc39288bf12aa002c34d8953045a18dc5078d8b09c2399a005c035128a22fc0a488a30c3e1ca44aa89331212028c47880370016221456e8ecb05fa090413683cf040e086c17189510bfa17e421385b1067a2492005c00b117e028c3c08743006e06a401a895500de07ec1cc8f43134a02540c08f9b1e8a1af475287748147255c45f800b12aa1de472f4037806a25144ab88bf0292228c394895500de0aa4499890911e20f541e8803710ca028c09c820704c6086c4a8869b14760d5c0778e0d124a299c5a584091a55028e1348b0e806f0bf418785231f0e044c41181910a0609a472a40358016255c45f814911461ca44aa890909fa137401a8925086623646ad81b510ca017c051823d047e00dc6c7813b027a043c06b85151816159c4118aeb12b21de43b2838106e100de0a488a30146090401a843311b2356c4328933121200dc7a788f0806f242449989570292228c45f800b006a249421988d91ab6219402f81b50146090401b88850c3e1ca44aa806f05520f2c3bc8c6f12b21cd46048c070176235448789508147052445188bf006a249421988d91ab6219402f861f04de3c3c0da84fd00de0aa44998909043208240518a87027a061451e8c0a8147082410c80f701e238a43e087d306de02ec1e380a305fa07321e3c0bb0fa6310418d436f8276302c051809d10460f4418d40358a5e00d20e4c21b13bd00d601a8a5482732c3c4ab4035917e25540378643083234040e4400b917e25540a4806f14aa1a6c0058945006a08f446c81390a2e06d432184191366385c650871f0b86277441e80e11c2a2abc1b9854907020ecc1da8592836b10cc6ad8ab082730524451803511b229540058945027209940da81c9124a10cc02f8d5b10c9072603788bf12aa1a6c321841919e6385a0dac149114614bc298892500be219209cc14911462954005803511b2090411e89450e4a06d40e48a550016) (ReplayFast.packedGroup 6 0x3940714ba7974e16725dfc56f0a36166a5dec5bf0bcd29562b7851b14aa38825ddc63b0c6e22a25d4c0790a7a05725d3c0bd0b352e8e3be81e507e529562b7804c8e230dd419b87110efa0fb2388c77d14a915ee388857a972f29f433983551a7e33040254b838602338a4ecc77d13b12dee1ba82511be527f6197808f05a51e0e14f83950d2e1c942e08543059617b4197803e81470e540fd80a308ea11ec14f89fd103602546c987830d2e1a54103822f12c225b44b58a0d1159087610e8bd496ef37a40584b5b9a760d723f9c96d123a2ddc46487f3161e259634286730cf2344c6a0806e8fe725b44b282110fe624bc59b8b5b12d51fce314874b0e0a1c0439b873906ae174407987f296b7086c456896d05522d6a5bbc2210d0e25925adcb5b11920cb4324807911c60de45a4829096d701e449749659f8625ac53e8a530c5618a4456892f06ba03bc07b88e310de14f403c8964814715740514b5b9ab221ba505c3a906d50d063238a0085d3094453f849d0c76282c4c58dd109c20ba4531849312e60d025acc7370e96195632a8653160d2cc65968b3117052d4e2b0888e968f1924264845c967f20fc0918781032d256e31f825112b52c86170862c806300c4017835c96371aac65c81751d5217f2581c26d047a1812028c31300a209ca20bc41702362c0a583c61d195512362f2848d0ddd2bae4fb838a9563179c37882f315f12a762c18ed094e7147c2b7882094cf088c20685d494ab2cb40f38048947316142864a37885e152a516cb890de928860eb81e70161283633c87490e023a424e7c2211a15272e264845a938f133c00549c5815a1292451c649114526de3a18842935f298c37b46e5872a1b941f681e713ed26962df86bb1c6e298434987450cd2273425181f71b1526260558d86930b15542c949818e4a38dc701497f883229844bec55f0ab637f2484c4dd085e316431e890892ef079c19d83f092e31cfc51c48d389ba234a4b1c7e50aa525662af855b17d1255e35386028097012c7cc414980960522037c04b00dd0f1e02583c6889f012c22749558096316a4a8c04b1bfd25160258f869283012c5a941eb809607aa49ec04b1951022e025808a9273012c735493580963522499c04b180924c60258fd69253012c5f84925809633b2490c04b1e81244e0258fb2921f012c7ac48ff80962622478c04b1ea916de02585b6890b012c24248eb809633ba46ac04b1ced22e60258c4082bf012c0af489d80962e5a442c04b12fd21fe0258d368f3f012c3cf4869809632f2430c04b1a1d12de02584b6874b012c1d2480580963b2a3fcc04b16b50c5e02583168fe7012c6ea47c3809632fa3d7c04b1a0d1ea60258cc28f4f012c644478d80961e323d2c04b0f5d1e860258bf48f27012c4e7478f8096315a237c04b08dd1e1e02587868e23012c3c746e980962012304c04b0ff1176e02587928ab3012c3d340a9809602a22abc04b0f49154e02587f28aa3012c3d4450180961f0a265c04b14e5130e02589ae8947003c00c8236893b09444e344958c5e226a234cb2d1c49119e38d8eb8867f02bc19f445f82de0432141c01d1da5074e0e987a0828733441f783f507661f42053c5510aa502962ab85590e45028626581e70015012e06488850bb6012c498851b0c11012e05080a5050624e4388852f0e3a13ec38f8717009623542e2842f109a18f42a4849501c23542052c52f0142012c2e2842f098502860a18935127a028424e8938814311a405080a7014a117c23385db0c12146c5d4852509462482261c54b0825128e025863d12e23dac3608940894318ac4e242838286140449a4143927a128425181431b9e25020a1c2831242106402584d30c7216fc2ed846908ce117c05380a50142182428d85291752218419e8971145a130c0a14609988e176e2ed86e912821ddc4784501927a1276251849d0cf214022edc609126a23fc43f8283009623ac49089390992244c44e88b910d2176a45cc32d121e22e2489c28312421324025887f127a18ac10d8f6b12822a743358a7c921f24f4531858914062502484c4c90a72160421789630826114a480c1e502ad182647888ff110a1c9420c864314c215242af860890ff11a4233845f014e029405087270e5621fc4a048ff809623c447f855f110a18f4264800b0ab6182458b89630d76033449887730e56176a47fc539110923c649c88eb927a11a4233845f014e02940508283009624844758c450c62188c44e8c4309a608c458488b891d70a0c490804b127a11a4233845f014e0294050866b0cf2310c46cc6390b7e28da46ac4dd0506012c49088d3885e316245fc58518c1228e26486f8910b0a0c490487f8b0a2ea2410c72d1041127e3968ce4822f127c08b46158c2a2d1a432c7310ec911ce2398f52828b0dec0a2484f8a7a35320e9c37703a5211e3988e6c907b186c7ef4817877e3dc23f3c72d1e7509661bd82588fc714dc76d47df83c236ea024c37500911e060568da08eff19145ac45978b2e1dfa2d7c5970f0115962cb85648a83165c2a044a58b2e1292268c59709a1164e2cb85928b23165c2c8400b8b5e002a0f1c1e30015079e0f3800a83ab075400541d783ae002a2c0c5810015156e2ad800a83cb0794005452d8a5a002a29ac535001514fe29f800a8b5b16b400544cf899e)) (q (ReplayFast.packedGroup 6 0x318c5908cb8913b0794375c53b02b91b3e08d810102811786015827906f237ca1f1c041101909664fa8eb282830de44fa8d2f02a5039608083e280570de40728259028200ac06bc53b02b500ae06b80e500560de4039827b1cc109ae03c853f02b5096606b824d0056096206bc02b01ca01241bc80d713d60f646af4259823e0d9c53a80b082972a6440d414181ca05040158b7b06f2096406b83f304922cb41b380731732052c0ad425980560394024814116f60de44f583d9023e27c41b8827b1aa6054c0a5c53d029505162b784a681cb03940a2414180560d2477783b514e900ae5bd8349005609ac1268d2f0dd610d412c824902821784367894e8dd70de40918ecd16611b3e1bc8c4d19b6046c1f145e1828200ac135824d04b234bc12483490bc21b3c08d86eb02122032375c02b04d6093412c83491a5e05042f086cf06f2047c4f580b102362dec27e84350492331c4f98ebb17d606f459b88268d9f0de46268b6b02b517860a08b7b005609ac12682591a5e092411e834906f217640878c4d1b0a040440d45d98a3e109c30e872918c505065bd8729005609ac1268259047a0de42ec85e1021e047c0a089eb0522183436784270a3e318a367c26b049a178408f80b10056096408d85d9049208f45bd810909fa10d4200847908ee11c44068bfd1276331c5d588268bc300ac135824d04b234bc124837902b6361403c85e1020220322f0c26b049a0de401585d916f60964124851f14e61df424f8bea8bb300ac135824d04b234bc124834906f217640ad8d8500e62cc475345d9805609ac12682590492046c09183e3821220ba12ccd2f06f209646ee815684d70d241bc83dd1d860a1a0a3c1471259019e2b78066828f147c539877d04d500ae29d814706922dec1bc853d005627ac19a83dd023e3bbc124827b02a6052e08481188057052c015814706f20fac1da85968307123c268414b8056051c1d48bd4823310cc6ad85d8805714f41a4837907b62a941f18b7b028e145c098802b0232046c08f814b050e0a4411e824d0492060c32580b11ca21bac58c827d011e1784367889d124e24bc50188b6913b2b0c53989608d9f2c144a7411986920de462683db13e22a945bd853b023204242ecc10104f9046629d83db06f20d2462689f113ea2a945bd814702a62e64036827d023202c213ec82f101a29cc40d402b87b60f8c1a4837900560d241bc83db06da1764322834906f20f6c55283e3028e2dec08f814b050e093429d872504fa17b430c87170b82165c36587748c3315242c845e1821e1ca4796892d084e2d2c38385048bb319141a4837907b62a941f18b7b0cd617842ec8619023e052c143824d174a14ec2cb86cf0e661cfc3a084990e9630ca367c7230eea137c2c84619989a165c29d426b92d225b4496849f129906f6084883883072e8c29f864a81ff186406484270a3e2c6a06bc379050e05140398e60811703dc4a089c3155a0bec1848c290995005600a8968805706f450a4015922a00ac454801512ba1d3458a87050e6a23141aa896b11be081c1df8994802b28ec1aa874d040e060c045892b0a4a0052045c737005622a40c189150d9e118c435401581921c141ab802d01de1cd44b587030e66081c045888b005622a41e58183163a245407f81c510d60054462820d02e21ec41e780d7073e09ac4a585030ace1dc2135c7250a62137452d84fb0aba369c77540158f7a005477b4171855a1d4207fc0c90e6a25ac39c8703005622a40c1891507aa0f440e6839f01fe231444e8913031a064446f886b0a062a6c4a5408b805622a40c189151fee06fc43586cf125614941ea89931f62022a015c3cb03062c741308c0502e224ac292802b11be231458782070e9a1ccc39a896b077e1dc42b3826b1392222a135c1fb07322fc4785801e82e3098460289e10057084c1aa8347068a0d741308f5f030624540b88e3d1a222aec5e787b1036600ac01282af04e609ac16e861f12692786462841913c2222c2ae85631276170434b890b1e66327a4f0c41903063fdc435853d15fe311c0778c788307060c60342e98a5a137451c418398f624544f08c090e4a0ba44548ebd11be1584445886115ba344c4b58751188a16fc623841f0846320c5158182988f1d443358725169217b2622c0c9125624542198d5b1296147c32a84270aa6310e243848308850ba660489e112560f2c064855f0ab624ec46f837905d21874756894b084e2c143a68de312d50ba61748665093931060f18c1383aa02c2604c9e1122a25747728d6f12ca301e2b0888a93c3158444588df180e05c41bc841712ba280c3ce896b04a2373220bc07913c2252421a8416980f222c48a88c5180e25944ae82310d9d25964b28b0e980f14ec60287250ab610643a8866b16920f242f68beb18f130164548ca512b9300e270840482e324544548f5f179e2aec1098bf715ba05c474e880497f7078c0584bf586120bec2a84bf1873202542ae85431d91265607f888b12cb25943a840ff83f60e64785801f012a158c2ae893b053e0b241c48161092500563a1839901fe323c4ca83c10786076400a433d8b8e092c19e4bef89f62fae0808f368bff1df42ff4be789921bba5eac37b06452f46329874a979721447e88f3482ff05fc43b4bc18872166a191c33707d503961918d2e81c7) (q (ReplayFast.packedGroup 6 0x220c0608bc3012a01a413f40e584520752046c37905760cac4a5863f0c92023449f814101ca20ba0a0c37902820962072c2bb04ee251c195894b0c7e192401082210775023612c802b11de0934124828104f2039406b81f5105e220c022808d04fd0cae13b8947166e253218ecb0912990aee12c837906a60c7477780ab00e60cac1ad8fbd1b7e0aea1adc32b04b23bbc13b88bd077a096477780ab128e22f41ad894b14c601cc1bc89e886b701cc491802b11de0de41ad43bd80e602ac4918277128e00ac477837900420d6c4a58a630522081c1ddc277128e096401588ef120a04c40fa8e3f06cf13cc1aa435b9c8218940f186ea865709647778073015609dc4a3837904a21134147832b12950c761bc834d069620bc18e8dbf06b622f218ec34d069620bc1a9843104b200ac4778379163e2e441ad88bd04ea0c7413f827a86b709dc4a3834313450d4e12c835b06a63bba1adc35b129601e413b894706f20d9c128828f06570cac6b488bc86cf01e421a853d08b10d6e12c837906a63bbc5788bfd086a09421a9c7150e420d341a58cb1105d0aee06b882e84ff0de46fb427b83ea220a13bc259005623bc1bc8349077e2a9c7778e07151a10d44178277110607d4068cd7901a2367a13bc259154e0de41df8a8d105e2f0c1a48eef08463bb212ccbb9129d07d61bc8f1504b2035c033835701de0d54103875306f20d2450f8eef023e02cc0fa8ab50a4a06fc4c982d91f710966382874d129907d60a2853b03ea096400a414580da01cc0a2882e84b300ac1bc815d0352078c1ea80b1018236b20fac37914c60754417806d050e05741268bfa83271ca4213851f1d2e141438584d906ae03ec3948c63197214141708f1b0e1634720a6c2e11e35035e1a680d702360de432b8a230161035e08d837900e6281c39487810202054a033c72900ce00ac474811b069a0de408080d7125e3bbc1b68073073e299206bc34d0202046c4ed83790ea62ed43c081670cae02c2061c34b04923e12060c31d1089019e033892f029a035c4958147018603020a6c06d00e620340a2c34b1ddd030e10380c3101a08ac11489271bca22da061c021046608bc4938193116d0306033892f005623a406b814706f2030c124880d01820d2477740c1925604240a28423008a3bb404780c110fa22dc0ae830b156a14ea0a2c92b0c96249c6df82bb116d030e033892f06f2030c406814186963e12061c0d706f20a3432582870212108c02280c31451019e06b892b028e1ca41bc87531d5a248c0a0880d00da04240338781145208f412681451825019e0a9815d021e145c033853a828300ac4748ead12461aac47e8147176e22dc4b7830b07420e8c36f83d50dba120c05e867110d232ea06bc2610da6035c4eb8141101a053449641d586963fd419c8eee829b1e745db88b682830504369826101ae275c47e8147004205344978193116e0cb44968a4712ca19ac43e83991b39064e1108e3f13461eec0fa8a52829b0de4036814d116e0cb4143824d0e52051c0c98e85047a16cc2fc8261143e042449186a7116e00842d988fd021e047c058808f008a102469f85d1148a084453785670a06136426b85011259064e036837903263ab449141938a2e146c0848d4f17f605720a6c021028e268c1a2834704423414344840f0f75050606b86d304c2275c0a0814d1019060e1a18354829b08bc45b814704b1050610381ed045222dc71f8a5313be00bc243840f068e0d5206bc37904ee064c0c18141029a298c08f81d501ad05361488a1b07c505061bc814704ee064c0368141101a249c1248259116e0cb4114814c84ef01cc19c829114362034119822f124e22dc3ce892c83270de40c18193023e075429d815683270de453180b1049a0a241478dc102822034493834b04523bbc45b892f140624b20c1c1470306249c1bc819304b222dc13a880d049208a4144427580da36f212cc2211c7e1eec1aa8ac514a507d61a280db1c11064e19688b7162a24b20c1c02b11d20de408c880d1a420bdc5318325156a047c6da887c828f00ac1bc860d0c2e1874308892b11d2249c08c8141028e203469082f714c6047c0848a9302a5051e30e8611124e046c1a6860d0c2e24ac0a0872906f204044ed81530326298c147824d01622a9c3c0414182320de40368073101a0d3408d814104ee0dc408089db033a0eec058414180da0464406811b069a04044ed827f00e60de40a0819d051209340584141869a0de4531827b1ba104661bc824916be298c08f83bd06e100ae015811906f209dc6f941198bc207d44f68d2f00562dec1bc8ead132a04641198041007a08bc0a0889d021e047c4f580b1051e245c11e836714ea051c1a98182828f051c4a78947117a280c4a641478bb222dc493892f1406051a0fac02b06f207d450d89eb02970ecc6af411984b214ec4ca86cf16f63ab40158479105e046419b833504ea17c400f846707ba27ec0a5411996f6265412c853b13da00ac1038379051e08f44e180ab023e0504077811906b63bba4e1c6cf16f63ab4417847708f220341bc85910bb2043c0a0811906a60ed462686cb1f4d09664ca86cf16f63ab44f68d2f06f209646a9810f13d6286c147880d105e08f42ec499596f63ab421a86cf13da34bc1bc853d14b2354c4fc89eb143509661bc82589227) (ReplayFast.packedGroup 6 0x30ac318806304e20b7c61b8c23030e0d1c1ab80f310e6045449a87f90a4a2a142fa8e98822b071c2b04063916203240108c1f1846061c615863108ce22cc05a811510c2317c3d0855701521e643da8b9f0f7e009409981cb13ce03f4031800501ba3a6458886530d561d542de870c822b00844588c23016a307c0c38c2b0c6222cc26582df05c609b460e8209022a28f4612805f0f12391a08ac8b1004230ac3188c1f184602d40c384cb05c61b7433582df04da08241038c1d08ce23044598855022a22dc03187970f120d1c1ab80ef0e4a14f420c8c790bd9045601088b1019230ac3188c1f184602d40c384cb05be09b410482e30dbe307445984671192230474c8441087a17f428587c1039635043c487b7022a16fc3a183490e4a393c73984d50a0a22f2285c8b315ba140e2b0887288cf008465288c6885316cc2fc8d4505be0f3a068c3e30d6d008646380211182034442a88b312a90f8e17182db079d0bbe4398d59118d0b56214814d8bee05342fd42478f1217dc2fd87c7029b0b8412141459b021792010ccb501a21c9442a8349112223241df8743028a05340108233182213844b882d5191a0a9c1778ee7015e29bc6e581270c32169a010c89101a223240a2814d0e860efc39288550692091c53f897100420b5464682a71dce043c09388bd07c60bbc71143e38a4603242838427116e191c20c8f9e85ab0e2c1c98163073900860a288c5112223243a180d114fe185c3928e4f0b620d244b8814d077e215445988110042108c16a8a6f1b960f8c1538393033e274c058844d82163bb21f1c0af1f2604b458e858485ab032435386cb0bf20b5419cca3d1e360d1468e4247912203444648145029a1c941a480c90e3a135427084dd0682204445e88b7137a10c42118b3d0bda109c43285670a0a29bc0878f931749053639280190b8608ac1248c851c9e0d041238ee709ba10c40968b3d03461b2c537414591921c944488645028a170c1158e4f09be26020a2c0d110aa224446483bf028a30443a18349029a1ddc6e5881715ee058c758414d9162034442a8997038a142c1ea41458c8a1b4c1198dc7084621cc2f48d591d1903461a4889106f2053446083e30492113406881451192281c7778811067234820a2c14d118222440a28417116d0516226889107c60934124823d029a2304163808d06f229cc6208b4b0b622ed4536881081a30f8c11e8891011a13f40a688c1058e10d406488c50c2e034446486ab094e17f427f89490289034644883e3049208f404684fd029a2304163843506f20d245038eef143e204408780d1028911361f1823d1122053446082c7011a0de43238645116e0514462851f021e287c24f88c887c722440a688c1058e02341bc83491f0a23241f186470c8a22dc462851f17d90f8e0a688c111220de449f8a2900e635fc508823310210b1e1bc863b04a224fc51489731afd05364488379069222c40a688b700f20f8c12886411c0e0b1c14743e39122053445b8079011a13f41bc88b10c2210d41f188c90a7a11342338649118a365c35584f3040e084414382f707aa0f3c6f580bd07423c843d044f386aa34fc6828345068e00c47044467851a11641038d3c889b01e41bc8d5d011a13f421a823d0492365c40888c50c9229621f1c891011a13f421a814d116e01e41bc8349140e0efc7778a8d03ea20420a6c0c91122023428f862906f20d24459844d0e121c2c1a283471c021e2c0a6825107c63a0c5148dd11f0a081c0878073158e23246828503118a15d4499414d95860534583444d81922244046851f11660d5c1aa802d040e08441f185b31586109c5838f1902990f8e4488379069222c41288e0714520e7c0398983050d0f7616c805f061e208c26543bd877e07f219ec64106790eee2e1834086c70ddc0158d2f04ba39440a58a5686b710bc42689bb0346164a1a9c5050e061d32195c7351b6d0aee29d89008503370c50f427f88ba14bc21a427b8efa28841f9427987d60fb42cb8a2084ef1c943238539182e33342ad8d7518fd09ae1ba83b3165a27ac57742598b8a19a2072c64901c907d629e841b19fe3aea0eac32d13e50676218860a82a710245b64145811a176403341418dd2201a072c0790a7e272a061c42304660112046c08d0a62050407281a9073e0f44061414181ca0234091837902b6361403c80730a262a0c1268251028a02c2006c0e5011a048c1bc8535001a144c541824d04a205040cb80b104d605160d2843316f1050603981e302b50036046853501ca048c1bc8d85001a078c1b1819681cb2a6c04640c3811a0de409189ff0056030c791808d0202030e1bc812313fe00ac0728831069a2abc5c78f1d04a214dc21980c281cb0d24091837900da054c0648197143e1e02061c3791e3a14d409184e501da376c0ce8a1f1309023612c8379018609641bc8dcd011a0944072840904ee2ae44a340e584b20de450388bd011a09641bc81451b1610040728287173a124c58f8d5e81cb09dc4a388bd04b20514072894b04a2183c2d9808d0812253433c85d081cb02342048277128e096401588ef06f20cb441a89f3028e16cc2e8866b04f60cb41bc80c1135609fa046c25906f20aec195894b0c7e192404688bd01ca050413c822f127e20ba0a0c25901ca096401588ef06f2035c0fa8145105e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b44dd43d39142356c42941f3912e2334006885a82e719d434486e881bb18a4533405d80ba03744c940df811a356c45040dd83e60bec02e81bf0e5218a42928abb0f7e103420583f90c4a16cc06f83d3192e06440c585a108722f7c2fb80dd14a619d4374881d1df1037610782ab04863c6c0b987c701b603742f086e881bf1ca431485250b66168c3b280de87a71efc1fc81f305f60c242a887c900ba06fc55d83d308161e4c33a8a53041e090a1e9c5b30c521ca429281f306120bec2ed880f00ba06fc3df8bdf158617e421c87c10b421d5c2bf41f3956a017206fc4390bed0176394862900ba0bec2d987b7079d01763df85b30c521ca4292805d0bee10e406f85690b45037e39486290a4a1efc2d9805d0bee10e42fc80df081a102c1fc83d3096e1f2c26d870d03e633e226dc54509b6037471f44b78a4a1ca431485b30f7e0fe420580df00ba17dc21c83d3087615b42fc85470e1a151437486751bf50f4e1e986e90e76168c2cd81b3096e3a6a2b6c303178915162a2859a8a8f07cc12143d38a8e166a0f8c56b196501763df840d08160fe431487290a4a18940f8821718d20c0c1368bc50bea08fc02e843f0ada16840d985690f521f3c15941f18c4a1ca429287bf081610341e9846d0f8206cc0e385690c5a1ea43e7856b0e7a1d741e6822105660abc0f88bc117bd1f0631283d10ecb14946ec846d0eca377c31647658a4a30622b4c1b3038e15621e9c6250a4a1efc1fc840b07a619d431285250e5218a42d987bf07f2102c1e980df14a6083c3b281b30ad216723b2cdd90d62176c2a8880f0f9215fc2cd8439029915a60c883d087a71ba41e9881d06121adc636879281bf1ca43148525158616cc21385f705c22bb43df840b07f218942b48c6901bd15a63748609103a12dc35b8ddf1ba5037e39486290a4a2b0c2d984270bee0b8457687bf081a102c1fc80df06121d940f78a530cea18242b484b70b391d9629284d98e52109c2fb82e1029a3c6c3e584d9015214140c7876481bf1ca43148525158616cc21385f705c22bb43df840d08160fe431283d30cea294c1078f1b09b2178406f850487a71ba4304881d096e1adc1e98dd911d51efe2d98629044217523dbc2e31bc11eae16f82428f370534094879b0f9515b62d98bdf0bee0b845ee86b70c5a20742b686e88f03087c1aa47619de612920acc1571c2205623aacb9b0bf20b7c19c419d8b8e095c461819c861b0c3452746eb84560eea367c22109e519c63358b1085d70dd417583a906923862152c745069e0a9232dc24f15c5196629f81e502b9194e2aa864b833e164230cc4190c72283a0f4ca3703d1183e33c86231a05178e3bb88be8bc3196c32c45df8fda3c9a2ecc6c50ee916f60d88c188b4f35c43a486850c11155e2e1834f0e45142e2df85eb0bda18dc35145038cd6178c2ef89570db51356079850088cf310c3c74021804222ba222c7370e72154a082c6dd020a1b6a220ca5716850f861038362878f200c2ac43638c6a306a1adc77d07de0fb40eb8a5685d728fc1a48cd305d6282a135c2510c8209aa010c021118d0bbe6f4827a84071df4451402180422c1446441e989ba14bc1ad41cb890e120c22541158fb61b7436d82d9020b02fc18b40ab8696349a031cab71e8e0daa010c063004200ac42a86fb05dd018e0828063118a00844598891118e02ac45d85ef089e21ca055c0630e860d2401080ab149a230446284ab112102ae23d8349076a138426e81150cce27ec3ba877b0b2202ac0d1819f1cea0f8450c411586920ed448d83930336326450c819f07c21dc2082c021118e041401586fb10aa35644394105918e018c462847f11662244082856310e504166898add19d6154a031c0630042072c45d8115020a23043a18021076a1de43b885671dc21a640f489b31c9e22dc26a84dd10ca22f20f4c0210ec221cc1a487791a6a0ed47708771118e080c1b18d5910a9072e3bc873f1aad04160108105118d045646380210e4a2304082c76110e6356442a8ca500562242031c0210ef20ed406487410ee23b8469a89fb0b1616340f486a7117a295c03181050e4a230430885b3160e22dc5488b4f09e5041601083b50ef21d043b8855509be0ed43bc877106921d847278203102d018e01083b50ef21d043b8855509be3f043928e4f0b86205a010c8c700c6231423388c10e4a041442a8021116e190c20c853d0f5629841038cf31c1a13ec34c84df1175008603188c508ce2304392810510aa008445984370c6a1d3451d87510e6e1ce41aa866b0f1e081c4a984331ab622f428f8427188504164588063118a119c4608725004209840988381019222cc08a8c551e921e8446481050eee14a40e28d4b185904161a48f85047a09840828dcb142e187c35385f9050216c4760411591660f441e78f4905fa0f1a031c8b1004230ac31888b31846307c0c3806304e209cc61b82df0432045462a87ae822b00844588c2b0c62018c1398207183e09c416f8c23030e119c46088b310aa045445b81cb0aa22e7c0778725083214f427d88c715ae3a7a0e5cc23038e06ec2814115804222c4615863100c609cc10c8207183e09c416f8c371846061c3698467118209844598437022a1e243c587c70ab2201412281c7017a3f3c32786df0cd617d42f48409088904564588021183e) (ReplayFast.packedGroup 6 0x7560ea802084ef09dc01040a3814600824ddca2d00411b9637280208f071e0c01049b79e1200824dacfab004126ae4fe8020933b2fc40104995936e008219fc2a9067d150e2a18020806b00d401047bd8f7a00824c5caf500410ade15b802084c7098c0104493892600820a1c14300410a0e154828289470aa425145338a6600824c2ca51004113be2778020930726d40104979939a00824b1ca050041255e56480209003200401046ed85521bb24a7c2a91f390eae1d5802092933f7401049339f8a0082254c4a90041246e719802086fb0aa41be406980d2008248bcc9d004110b62168020921f3334010477f8efe0082480cfa5004123c6707802091930aa47b748c79cb2008200bc0170041231660b80209183267401041fb83f60082210c421004122fe70d8020917b2e540104385870a008245dcb8700410ae615c80208feb1fd401042ed85520bb245bca89004122ce1548c8c9163327c01048af992200821b4c3690041217642e8020913b2dc40104891976200823e8c7d1004121ee5db802090e72ecc01048699682008242ac2a915ed213e5c48020909b2dcc010484596ea0082421ca2f004120d650980209063210c01046a5855227a2048c0910041023e047802085330a6401042b5856a008218fc31f0041026e154809a853f0a7c010429d853a0082351c2a90d450afe15f80208d2f1a5c010469f85521a9204ac09500410a6e14d802086530ca40104237855208da153c2a9054d0b461688020859b0b3401042cf859e008204bc0970041024e04980208d3b1a7c01042cb85960082169c2d300411a5634a8020873b1a7401042c5858a0082117c22f004108a61148020846b08d4010432d865a0082197c32f00410e6e1cd802087330e64010430585520e7202cc0590609204e1d48b388fe3017c1b18271055a1d2a280c5010ea10cf63928bbc85cf005447b82e7067a21aa3f1c68b190e1112173c96905ce3564445475d85ea1b2a254c5c90fe10bae296850e85cf13543ae84a905ce13541cb874305d6237a3aec4d506ea237a26ac01511ed0cf601588de852f0ebc1f64255852e0082090c61109e501ee28d85290a4a145c42b88d711a2233426e812100f6042452d88db11c218443ce8cd90042224c19e822f16fe21d203dc1210a4a2344294885704aa01ea19ec79d161e35c457f87511a26084411284d480f7224c22c88db11c21e74466833d1ae20844112807b10ea1d4457f8d1309a901ee2b1855d00f51166323884e867b2c3c47042558a36235c26e852511a2145c12a89d101de2bfc470425591b6086c090861f03d3149427941218a36235c26e852511a214a442b8517085e21343f18121067a224c3ae8833091211644bc82550c161b240f4475d94b6296446d863d11c2086c50688de88b3145c29488570a36235c29288d1067a224c22c860d0c72336446d44598a2e14a442b851b11ae1494468833d112610bc22c84090832128446d42c98592008219ec7e3085e01e4320833d14b227e2348c8cb011a22522c3c78710261a42220c77d0ace161c220875c902f0fec1ff85fa82b7056c070815c845b203c11648118e4a1c746588af2845b1c944858f09045a300c5f7480f8d2e1a7c49d43c9879200823eac9d1086502a605487d4900f0dfc1f947fd8abe30ca3fdc7010e99192e1c6838b179a292c32587748ff30c1c653475f98060d3439146d585be132a135c26b0da905a63a1838d149605a443d86cb0162023c72c405d8c220174367448d8c6e1a64246473b968a008234dc7770b0a3b421ddc4dd09c2300c21889730775186e34d80208bef28c439145f5937e00822dccad7187d15ce37082db0db512ee3948abc896713242fa44a78c361aac25a84bb096607c42b984a70ebe1d6412087010e061cec43485f70dd201fc64a45738c361aac25a84bb096615bc2b987a50b722f74645883c8893112469484428fef157c77e433186622cba3f6c22d00411f6e4e8872109c2137c24c8d5087bf0f7c1f282ce8f970074009801b080512262e3840681130c0c1ea81b31a22132c1e7402381120c0c6168d11079e2ad416f82dd042609b431a802281130c0c1ea81b31a222ad410985511412359c2ac87cf001211843d482b280470abc158802309120222118c2310041032e37b8e45094a3a5405680cb0f83286c12f47bf80a609ca3b2ce3511251c6634086dc8e1b1ca472e46d593162ada357c62f162101fe2b8807e8bb70f3c18485db1a26243c3a84625817a2ca22facc4100151786091871506ee38946268b3f00ea2cb22bbc2d90f6e1b7431c8b348adb1b544cf45478e6a1c9c357875b05b21b7a2a2ce3b174e1562283c5bb047e358a272cb670041138e3a18a6a89b70cc401044d987e20e561ca802086670ccc01043ab872a0eaa25fcba71c7612fa260c7210e32138c272838b170e305414f8421002512de1fc8963082110362d9862906061034111820f055a17442d986291586147c1fc84d8881b277c25b840d08160fe417d830b0606109c28f85b30e5218a42fb8a53089219d4260806109ae2d8c068862d103a15dc0b944d7884e211c28384d702261e4a260c67508160fe43cb879902e6320426b8846896f0174185840b09821fec3fb87fd07f20bec21385b30e5218a42fb8a5311e219d40b986b70aee1cf41d1875c8873)) (q (ReplayFast.packedGroup 6 0xbb474442ad90ee033c39488791a36344c3a68a3b0ea21c041aa868b055a1ba41e783d50f6e15a2176c47508f61592149c1c110ee033c43c861d0c3e21f4438845910a2083651e81c50a520f441ea893901f225fa0e0c9cd11161c9406781c10c1a187443e84190ab629840f6c55f110107064e6888b060a21dc43c81ed041a0f3c1cf82ed1f2e07043d0829285db07b410689cd1116223443b872512a221c42af855b1476180444042e59f2e15420f6c9cd11160c144468877019e1ca443c83d107aa0b9418481ec85cb0e7c1d18293911e1ddc376420d90ee0c0c438888d019e21e41e68875041a06bc0c2818910a20034756845910fa147c30a420d85f6176a0f6cd1b0e9a1d4438087390d161edc3c940cf90ee21e40f680cf05ca0a4c1038213043e08341108871110e2a5431d85bf09a619ac536887d105203543c582ed061625bc31783d50dc21b740c380bd05c61542176c0cf03da0a4c11088870b7e084c438863b14da20a4103888b13020c1417642e58e4a223458a8886819f223458780cf05ca1d4444642e58c1a081c33585cd067a221a067c0cf05ca1c94446888710ea2cdc2e342e590ea033c10382e51116275c44385c790f221c41288207111618fc196828906f221444aa888c85cb033c438820705ca221c59b888c85cb07b439285bf0c7614cc4878a6d118a19ac446888118061d2c39985f6819f21dc1038261116a1c944eb888b0622134c43e8879019e04c402f83811e4e0b940788c1f184638a416f88b885cb08f4543810f1d0621d2067c877040e098445a84d310fa16fc0f680cf15fe2232067c261116a086410488790f62035441489b70cd6186c4458311183e308c58880ce8267084c5fb89a7157609cc012834702661ec20f6c1ed040e0a4e587888c83db21dc1728871069e171c0f6887913ba084c5fb89a706062f3c1a3839f10ea095c1028df105260e04157813116a927761a785c70536081412b887493af186c4a942e585ca222c4c189cd96122232172c2e5138b392c44748a39dc22acc3a0888090ff0794439482596762eba40cc1b3038e24d23e1c32d114519b617e8e5a8283063c0a0446f875221d2189c68f08de2062133c6110e521aac6cb84a703e209046f58a350626099c336867b0f86208c3c944ff89fe302a1ebc7350ade0f5c72b47ad89b61de43a183af10d206a42ce856704711bee064852918ba1bec554856b03e20b8c5d383a48df7154c4f380c90a52317437487ad0a890556439834902a9116e554856b07af38ec1d243198e9a28ec3a8873710fe0d5214bc395052d08ee4e286f280b7016c4b6823b038a23ec1eb831911590f5e02d823b0372223c0e288fb0df6238a11dc96d00b60f5c4b0823b115a18ac41288fb043634141ae868701ee116a11dc05b0476209447d423b91c60cdc3be805b03520dd411d49c987520cc21e4c7ed079125f6077810b0206399440d43d780b620941eb88fa904b06dc5a943d78ac225f444780f70e4a0d741038783101e2fdc456405b93ae25b46ac888f147a016c47d8e53123a209202dc9d700b625b451e83d7115a24741e583d5132e255449c85af05ee258407c87250c8a25fc480877f0462246c30d841f156226b4252497f990e352a1ebc05b12da0c641eb88fa863328f46ac888f123a0c6407c882581461fa63a887e30e990c661ae82130145080e2628fae80b727243f488fb00b60c644b08203125e2fdc45683371049242619b864506ea36cc13d482593ae0d744718207153e04f4456804f06ea3ed23f4c05b13ae0f5418482fb07a2132c4e48c2880b7080c49789d70da61fa447d83d500b60f423f4c31912c2186c3be84db0146223c07b835d11c6081c1d4833114420e54086c255059500ee01d810c88b7028c447405b93920b6454f813d1852016c44243198b96275c369845b0436088418c88ad065a23ec4e4877d1399116e4e4835c8633247451e8d3b0fa6088410d83d507a20b6418c80b7139204f2101c0c9123a10dc4bf896108b6080c27e89090c2216cc51e84f30436084411287890fd21f1c16a445b886e18343248cd91159080e2ad89dd12fe258429c84c913ae032448e86d3086a18442d9845b08a6013c204841313be194410d8211044a088451e813d115a39c43c587890d2a0cb441287d30f8e080c06d811711f527764bf896113ba27241ae8221073a1a546fe49dd899225f435d86ef0de61df417b83d511f5275e09885291646275c4bfc64312fd275e29489cb939625824e6c96106ba38fc471821b0dca0dd445649cb8fe62d4a4e4c0f716a5270e57f896c92ff1c944bf49bf908a0e64718822c92cb0f2c59582a2909727dc0f3884a920f1d34715844491ab2be437948a99b020d44483816b1dd51f0630d84e50bca385c02089dc8f57023446b46218c4232aa2e4c349071a36441de428f8f820a3a214c2e71151045e06486110b660f3c1e88d45017634e206dcef90f5617e2068c0c90c2235c42d9879d13be0d741aa83f900620d1406d89e712ca1e2440f87b109e603442958b07085212ec2fc88d508760ce41e8813b1046315408b422d803a08b214ec5c9053a19a2407c6451c6d08b600d8013182220b2010c22d0041142e407802082d305a40104331866200821efc3df004109d613a80208983130401042a98552142a060c0c10041) (ReplayFast.packedGroup 6 0x21e4042803b01aa020c44185750c12154c49888ff1ce238a460780530065020e2968e148077023c02688290076020a062c23106520dd4165825504f1027e0148617008a032400c808f0796027c3bd888f0e6a36bc3558bff0322045204fc09f148e223a04fc0290da600fc0a88874808b1d4401f80c90032023c43c868111161df4022874d14761e043f1409d8efa212c1ad4045811e0d1c51e89a710a2181c438403f8052032400c808f10f22c14447803f0812106443e84330c3a0ba44418b0b0a3e110c22387510e9a2bfc24180251e3211146438394807f023c1ca87510cd61a044458a3b06aa269c1038b3310e100a601b874301920064047877b10ea0ed429387710b0607b200cc7250b96023c04f804510fa033c1ca8783003221c4194803f0c361a7444084df0e8e00a404e89850b7e108c2fb4029808a21f404f803f0c36222c317866b096a1b6c35386af019e023c3c1869d1102267c00c88710a4a172c1e583af1e1a220c21880290c7616fc3014029896a1b6c2b986a91cfa33740148d2d096e0c5c4f781cc807f027c0478395003221c419480cf008a21f439285cb0a660b4c1658255007e2f3404e8743075e126c2b285490ee9027644584b50c3a14940478879111e165c39a8a350ada2ffc35585470586312433786df17ba21442a981c3016e1f946c78411055900fe19482d30efe191401f85f50bce03143bc88d480332b5c067809f011e0e5400c887506ee21cc01a8d2f07d20432026c3950e4a30fc14d834f1b022bac19782ca8033033c022887d013e006443a885100be023c3c183950c6a0984026823d04e20bdc16982cb00760a6c0418828809b0d2404783a90f060984026808310520a6c5c9408386920ea41ca8725002226dc4d587171c5e020a026c85101de2f4c543401990a2027c0478395019e011443e800f003203541a888750752013411e80d101c20dca026c87500be18d4292808f079621e4138826f043238a410487d301b6013404e81b10636333c0c7813a809b01342a840db811e0ea41ca82610e4a0b6c17f82d91116275c061870d0eb6223a026cd17009a13fc56940cf811e11bc04f87ed046a20a404780cf10ea0ddc08d8a18819f011443e8207013e08c443887ed046a20a40478395019e21441b1823d10ea03461a88c030e4a034409380e70a820e346c084fa81a30d441b940cf86a2023c08080e110a221d41b183a915a9011602284f501de1c9404f8ad70c32106406880cf10a214a404783cb01b6223c39a8c5d01c6081c11882350fda21c4414861f17b611bc1ac83d710ea1c24545888281c71c9404f8ad70c32033c42885290832023c1e5890b0bd216c430686430c8e222c4388daf0d562f6c2bb83a481b7023c1ca88510a521d0c1d788bb01c620a401d87ad008226dc2a182d30e3e1f442f8858f0c950346392871d09be13841e48829136e1a7434b8880808b027c20c8725008a1fb42dc4045808a15942a7854d011e0e5453b8874808b1064068852f110613a40678725011e1a74247849b11ba011441480db06a211bc08b8415111621d4727832b111d045e1ca8231086a1c5c2ee838d0716115c6c882b51d1e07f41c740db8d3a106448587170e3e023c1ca846f05a60e340b387d0808b08d402284510841034639284fb18f20342067c4190e4a20440678c9b01a3137c270856507921a744db8470819f023c20c87250212040441483c905360e5444c409f90ea21e404f8851017b28f457287e8813f023c0158b0d10e1023e4468751111a344c047888710ee35c406785b30c221ca443c86790d0a18243748b0506321f343eb881d01a2045c10880da811f21d44e2808f01de027c2e080b595fe3a2204fc72509da393a047c877019e023c43888750c3e1c94394888d02d2062461189c5030e1d4c04f84dd1c9e16c43db84cb1cf614b43ea82e8813f1d4c43c8877019e21c443a8883013e04c41c08dcd142e0a0204fcc23030e187c394809f09961fec3db409f830e33ac188809f1cf602f405a83a7127a3f3c36f8c3704e21f643ee82190cfe17cc4f387a71eee18220c4c877019e023c43888750c3e0704445861b03120c3c62a83d510a2383443e84331ab6220c585851f0c4906260e0888b0c36023c438888d02d2033c43a861f0e5209dc706818910fa10cc17182df1ab633144414277873e0d2443b88710e4a033c43c885107023d243d0888f0e8606be6e68a1705020e4c26e8b8f0156274c12e86c314dd0626445861b10ea38342198d5b03122c14265418990fa220c28f8191031a18520b4c87910ee033c047887110ea187c0e08729183e0f441e7888b05fa0c3c30d8b0502d22144706887d0866356c4418b0b0a3e2d640d78185031218520d7c55112261ee466f8b9e82d306bc4a240c3909a0d243a1884311760e341de816901ce29e2047c29310ea07041188877019e21e44e2888d19d6023c428846304ee28f4675887910fa10cc1748aff110603e43a68a3b0ea21c0439c83550cfe2d2c0f788fe811f0d2443d8aa71dde01cc414808f01850ab625a852508950a4e43a81c104621c94067888b1202186c322877f0bce108c38e85c3080e1ca4454888d021e049c08d8883137a2c2c1a94005800a03f20b5c35107160e3412a816b02ce02c444e849301260b4a0a0c1410a0907060e08293055a))) (q (q (ReplayFast.packedGroup 6 0x120c2eb42d18eee0032161cd130f1d0af61728944856b1c942ad853908321324321836114c2157c3e540b582b60a6448687250262265c67381c50a520e7c00c80b5002a308c7408897046207ec1cc82b5121e23142168f1104590ad63238ba10c7502d60648529132e07141ea82d919ce00641fe80b5120a375c03f800d119a132c3a180b3061220c205ac99719ce0a6448680b511fa0ad409d40b58e4a106432180e114c203bc05a42b5819214a40e283d505ee265c1cf8299121a1c9415a86350c3a225c46086c1093a0df215ac3f907f604c4223844300be12b444b8645056a3c3437986930d3208b215ac6a71d6e1b02150c77702750a6651d895507f2183c48a8131162a0d5c1aa80f7040e086c00c8897065a0e642be88b70aba08b214bc58500190a4e1ea8285836e027a140c397003109fe5898750835f00ac46d40c38e860efc0618395070206ba13ec7610ddd09e659683d9099e1be213bc27f08ad09c634b89b6848b049c26e80a5014e03b427b8e1484771c9450786bb0ab63b1a0fcc1f904763a8a11cce630cd1086671389688413261c4a941ed8bde00620efc4df03870d247a841c18e6a31d20dac55d0031068620c8713082a137c5308edc8317010411b403982120ddc75d815d11ea00e438a8ace825714a40c5855b1d8a24b409889bd02560684493412b826204ec39284dd0b0a0ba4175873f12e210cc09585d8834324b447e895482cb059400c418b8a52157a0c4c375166105a602d8356825706841b280e90255059e12a8a211001056e2b08d59003105662dd8f1682af0a64334415196ba3e020a1c5b50cea174a09dcb05001904ce66588aa825f05fc44a41179b9223ca08aca710851041e2138c6281c7046c0ac40e189ba14bc4e840db8832156c1e440d794ae2e8a068ca9d0019033e039815b025d031e3db81910209028e083801880d30e6c00c405b81ee027a022c4590b7e1c9420c8d890202138464d400d92da003405188fb008a22b4471891d00b621bc046851b018e24bc03480190e9a06fc55a89930e6e073416c82a080d300344b688e3008a22b402d886f011a031c27e843100d2258459e80d701a210a458480ce81a3011445688e30c8a04646e3881a819f023427e8431167a0de43de887b04f901a602d886f020e25b44718045115a0de43a68b150e6621ec5198831103607640488ebb09e201a2063c045115a238c02d886f06f225b403c84171aba25843f98019162a041c4da887b1035016e05188fb001a011402d81c5132e10a4629836e814725b4006804511c622b4015886f00b610a42cb8d5900323494584839a811f2cf431d82510b7e29fc53683ba801b027c006886f1ab225b2006c9c31396238c02288ad011e24bc07782c7028e0b1c00683790a76011c32b810f0326027e2b08018811f03bc4718045115a0de429f8de9008f31040ae815700e63772022c08f008a011c4378019083a1582023c08f008a238c04f80c712c200640838047046a2672023c0a30032307c1cf839903f6206c08d8046818f027c02288e3036a028e098891d0146258410d862b018b290c69f40a3803225ac083839903f628cc40d80951a62231a04fc08f008a006448e830312da027c4b589a712fa2c54382834512c21d2c099866b0c6a3834497409f906e25b2047c04511c623ec047896c81270da46f3408f8032023c43783770ac2024c36988370b2e0e6c0a1409386ee00644b58db1144a295a047c01900b625ac41b80a2807b0c1c340803c810b146473e404591c601144b640838c6e2692029c29f0cd1011648e844f008a23ec4b5805b10de2c3c3a682130e6621cc1ca88431a5d01164b587f312c2032402282fd079e2c3c3a6820704261c0439289d70c3e1eda022cf25123a2b743a88d13100a15441e8818b1c0a0c6201fc1df003100f63198b10807719f410b8f7d18ca31a410586b90489006600c888c8067213474440198066222c00c8b37110d00de3be8a21066100ce4e28019110e00dc36086110d4e00cc441872b0b6617e411e808f075e1d0c43a8df306ee0dd444685c9007a0e5201bc08f0ef200ea019c08f075e1d0c00c8887011e1de4770876f0d4e12ec2128b6f1ac2220415e84c7067600cc43888b517e6277c33584090df222343268c730a5e11540638330806700cc04783370ef21b0431f8e45006e228a019c08f066e1de401b8b6f007600cc3b3858b057a2204446803d072a0a5c1ce833301260a14169403d80321e7444340338066023a01dc4e3011d00de1d7808e80671d0c11c402988122f842814019911a00a444580450192006401f808f013a186c26d877d08de25dc1988a2104aa0f7c165803d15b500a6022803f0052023c43a8037075200cc0618a48806f023c0228329046200fc0648019013e19ac1658255144200dc3bd8868806700ec04f867f0cde19ac01486170da6011401f80c90032023c0a8887f075203144478851109a21c46d78bff0a0e0644029803305a61f444d081ec80a7159c43c80528077027c33f866f0cd600a430b86d3008a00fc0648019011e21e43bd888f1b5e2ffc1cf8567032221d443f8851018a21c4283803b00a7081c11a87ed1052035404188830aea24c43df88fe8077023c3bd888f10ea0d24426861700660b4c16887d107ce285c6e8403390e2023c43f88510ace) (ReplayFast.packedGroup 6 0x23ca0a2c45508c61c3c38b88f708de23cc31b814488df329447c44658e66309a231c66b0ea223e222bc637136609f222ac8e511f2113c0bf4451889e027a12dc3970602096a226c4270a42111a21fc08511dd10be18083b8885b0c0402a8bcd07150e4618c829b025605941c8405598720c04006402f896e1e4c02a802f17b1068e28881a30789105618c8414883b1a9c1db441782c623c220ac301167110362e283a7077a182c14b843087fb0c0470343e983b202c21f1c3bd0eba0eea1efcd711ade2c3c6528d41042214021eeca6315990c1634a89ba83030cf41dc416f82de0c1204dc16f013502660b7809882db05bc0b64019830200620e7c1cf003107460e880188123024400c4095812a0062085c10b003107760ee801883b3076400c41db83b60062081c1030031025e04b801887b7158c00c417d82fa00620b0c161003105ee0bd801882c7058c00c43d78ea6165a1e6c7530b5d0f163a9859287871d4c36843c18ea61b321dfc7530b2900363ba800c877b1db400643bb8ee200321dcc76f00190ede3b9800c876b162400643af8ef600321d3c6c500190e6e2c6800c87331b1c0064397878200321c7c3c300190e0e1dc800c86fb0edc006436f878a00321b4c58b00190d9e364800c86cb0ebc006435b876a003219ec6c300190cce35e800c861f1b04006430b8ed60032180c3bf00190bae3bc800c85d31d0400642dd8e7e003215ec52f13810ae662e8544855b18c42ef42998e5a129a149c015061d0a1628f8820848b0d3412242798e4a1f6a0a4c7130981009e00a8148801f003c013427187b609e20d0c71d0341041e398810684d71c943e0426980562422131c309081909663958654841b1cc458341fb8e523e0a0fac7310c4107ae31782ac809b1fb4026404786f2011a0e2c6270ff105a62df848c82bf14fc259406b80d607d20adc72b0705054639a875a829714ac54f41478e8e139a09dc74504b1036e39280da82730dd4135412b869e262a08cc1471111038e322811881870cb448d40b78b8209c205ac61b0a15022e1bb814a80cb0b9c473405b8a5604aa013c10101c5005604580b7004e05bc05a805b002a01940e283d5060622ac4708349175a3a2205bc02702de02d40af808b8ac2009e05a891900b6005405b80650e4a172c098801901ee06dc4a0800d011628f449c835d06ae04f43a188e1056a009c1a1834505d6030c1308784811702d448c80b70116006202dc1390276016c635809e827704e4556809e80b704e414280b5115604ec05a8065016e2b0448c839f00b600344a0801911c222bc41884230899016e02d83d50602314c3a984ca80b704e405b805b185104ee05b8ac100ca08c41ea83010272314c05a8717068224b46c7813b074630e209dc9190aa2279c0b44139816e02d409c8919127104e674080b501ee057a05ac0b502b6265c6898c2d05b204e46298ceb1cd223ac7dd413982b602dc51e80b5127203e43f48997073e356400c80650e4a005430d81390c1a04ec10385e91c6e179c76387170e3e098a09dc15b016e071405a8c2d0276265a09cc15b016e071405a8c2d132e04e409dcd091a9504e63fd815b016e07146168cfb02b6032405b8a3d016a24e407c87e900ca1c9400a820713ae30b44cb82d9057a208c134833908c617e439b8bd0826f160c00640b78a520194295812b056a0054098813906160a4a032c0b70032158409d8299123204dc09d852913460d1471f80f9038a28f41e883d506060c2411080b705ba2ba441181910f2a01942d08629087e1eea09dc137121a083409d4137816e00642b0813702a21d4c05b801902620714294899707aa0e7c17b83990e8607ec785855d104e07ac103822f06aa229446d8343184a0f744ca891f137e257449384cd057107ae04a839905920b4c33184991df9054605b813b038a0f441cf829902a104de05b8019026e0a642b0815f838a0f441cf8151803223844228e88827702dc04f41378276257a09acb0912b902de19981b707aa03dc71f81370a4614a414c81b701ee04c40a8891905d20034430835707a20d141a382d90746221405b835d026a089460541518a5206dc07b813105d207ac0064137836e03dc09883cb155a0d5c1cf82d906861c241ae8e3f027a30a409b821b044a02dc0af810f0986132c44283fb119a1f9c0a843339ab2257a17dcb0512bd07ae14c891903d504e6392855b063604e2174c52b02560ccc17487250ab604e62b0855f003208b407b813885d3145c295852302560ba40ad895e85d30a6448c894d09ba0ba417d84250c220d6c4b4833d097628f427983e30dae34ec45c83d486b7178c1a9c55f0ab630ca19ec5b30c220a6448c80c9067a294a199c52b0256148c28b80c90cd6156c18d8333053224644a688bf09ba0ba417d8849084a294c2d9833d8436084411284bb0bf628f41f18f1a8667156c18d866b06571d444af431b8d3a1a5c11642b381f603cc47f42a78b22194c05782a707250ac6392847508e50abe31b85c10d76181214ac5590f9e0acc15787a908ca0a52157c2b1055e1a0c3d442dd86aa0d144f387890f462fd41ea83cf038e15a416e8c3c86330e6400c430f8606254217dc42f14710bb61a8872285d7244434d843085cb0d9c1ae4275865a18fc13a41eb9cf207ac51e8b5a84b30a7c12c42e38902)) (q (ReplayFast.packedGroup 6 0xac455803b807607121d6c33b05d60fca1d1c34911e90e8618782eb07710d7e1ad83af07e50d06496852511c20a1473f88f8861709541c5428580560dd44368e93186909ee1a085c11d11098e317892d0c6222ac311895f0c2e0114436801511f204e44704223802a23e20c4c1891155083e32d8d2e80c7257c05d806309e623e448c822106520e54470802b06ea37cc6d183a9049a21b41f58a21004e088456c8329040e0f5c10781d107d60ecc470420f925a34cc470406380c602ec47c818996f62382062c02b11c1018e470895f0b66380421b8261017623e448c802b10da016c062894d005621b41ba83a90692062450c8de900c60cd4087896904f630d40ee828107d503162d98ac3041a1acc19c40bb9232257c00a886d041e238418588ab011a0de427e80bb044616cc21a806b050a1d5c106406b86f224b4279853d00f2081c1108d5d018221ec0de88391a9e01ac05840bb802a21b448c820f11c20c2c4558379011a1c9c1e883cf035202ec5da80c50b663514131892d09e62ea41038221002e06f2131c263157e0a142bc88848617005410d8d4310c20b9470084f2818b0f3c17b801507960de41288a2900e62da414384d5040e121406242ab8e123802107c01510da18ac30888ab041e088e1cf88e10692381a107c62b115618441e5862309aa00544368629125a01e41e782f716d223820e9c861127906de2af849682ef07943be837b066e0fcc1d681e50efa295c1f983a911c1002e066800b0dea15241df830a824306dc0f2877d0b9603340bb81210c9a14ec47081d306ee09c44c480d6824310dc09041b7813e21b427c88aa824305dc455821702410696027865882ef03342af855b18661aec2e2817705a20b740d2835f081a19a42178e6282ef157c2ad8c330d7603340bb88f9036e22ac31f89d8836f03342af855b18661aec0bb88f90efa0d7c4968217036e0bdc37a84ad099e083c4bd823d06c621b44708377165a2e8a107c92d084a10c4190843b10d906de10b862b125a09b411e8ded10da25ec21d843082f30ddc04580d682ef027c48c817710c222aa0bbc55f0ab6130461940d9819a1bc42d686f2819b1b4c3358499019a156c1e18919043230cc45f895f091a23e404f84b31156117470981b70982294c1e883d5041e088c1d083a306120aac2a8817702f203643c5445d894e0f0c33580cd0ab622fc369821912be123447c809f096622ac324853909921264619807908ba10242608611155513064ad88e0896718ac10b830314a60f540dd81ab18be09b41058934891b0f0c24c855b18661974253848d115622fc369821912be085c315843709e5129e2ad83c30da608644af88bf0cd62f1c496443b928623821e1ce4301990cae02188948137026c4fb84cf0fbd09be1a18188819b156c06686e70dc6050426482d10a722c5a066c55b0656050426482d104de10ec37b80cd0676295c24783b5076d033634a866b019a129c56b83c2894f050426482d10dee0bdc32f86950cc218141dc823d073e129c3158bcf11e5129e34a8ad71ef6257a066c14109920b4437b866b09920b4425383dd076a0edc0668539001510ee137869506560504335863d0c9210ec253c751115510ee3a883c2880b0dbc1dc437d94420df4202426f8656050424c8efd04de18f4324889f0cd62fca137c01d0036004c20087cb099209ba195c1410992126434986431fde1f2c00e801b080209be229853f045905060a086d315ae156c10c414185a21264335855b02823b5456b892d186622fc4af86610cba085c170894d0e56147c4c8840d077a08f42b3826f131e175c21d8ae685c30a5c1de41418ab60b4424c866b05c21a5445f8efd0f96004c00e801b1d8a227c24483f7105e18a43a787330e021c0c39b87390ba2050418781a485c319ac170832a89370d6c44941418e56147c213840b02822192170c4990d3e1974330865105a219ac3698ad7125a22ac0d284330b6612244a68ac3041a294c0f782e10d6e3c8440f4489852e10e2202c77d0b52122451043c39322257a17ac40509f50a3e17a83c3051e01cc247c38306fa02c2246c64909921df44ea41a58c7e0ef41dc85a5034a26ba237c2d108e60344237448b85a20ef2244c33d076d120617482dd1df90f6659683b107b2133c1e186f688eb0d6c1dd44738e2e0ba416e846f8f96180a232c36507710f0645988550c090a361f683f11a5e0dfa043c689010e102c245424986f6076c1fa42058c7a3f4a08bc46518e209241bc8cf5040a23a403c828d0c92045c47b420598e209240848da904c21a4427e810106f233d421b843108e611bc55b84890c1608145f28d770cce0f02239cc71049204246d4837906020daa08bcc7119ea1bac08b8bc888df0984348851f093e23dc0718e4d11f1119643d8c70802f092429e8079002e0a1c08f8d53019a0dc2231c30f1d9d115e26e852d052e143a1afc63d17cd0bc642c82a19ab223e20a2c21b06ba03dc0bf404384c2115447b88f9028a0a841e6830f08c6119423786370b7e1c941af86030c0a0ac44a985e5086207e40218da91ce50a8622a88f9028a0a8447b414588aa23e447b8463028a3294479863708ae2c1418783bd077203441da829705e21bba22bc5bf11ee18dc1588457160a0c3a178c4c9099e131421880b111da0bc44bd446f994a) (q (ReplayFast.packedGroup 6 0xd4e61c850483e7136c5b2415f85ba1b2a005c48b002a002c436885b0906005a005c00b002e07cc6b482e705a2057c1a988e082bf35a417382d1044235bc6cc8629061e057c4688457083507ce245800b019214ec00b81f311c2027c1e1839705cd0d4e1a9813487870de448c8485073e2a346f4834909d6011c08d81bc83e7002c1308017166e0b9c168809f07860f7427e81f307310f76168832d04c21eac21884e908260c3c31f83dd08c6124434a847304a203445f444e98c2216cc1cc83fb000600241fc88fd0a3e1e6a264c6a70019106e21880670835057e264815e87bb0c3c31f86f683c7078c4e3430b86320e3c18580b082bf057c1ee448b891623e2273c1370775122e00b88e509070e6404f4481849a13a220dc25108c5104e18789568017002c45580170016027c202c897073338ac5878211044a344c6b888ff05663ca21c9cd130565002e00b800b06da027c1c984d511c20e5e1cb835386660d4a1cbc2d102690e4e1888919090a2b7467e83d505be20121b6cca5002d002e04f800b002d0dae61c81350602139c1c943358abe0b842ad822c85c30b7419982e084530ccc1da85a50609057e057815e801723e410d800b1a162162005c8e5089e23dc168855b0abe3fac29d88ed05ba0ccc17088cb0452122c1dc8c41076a1694427800a84530e6420241118e5618ac529820b022106be2558016826b30e4217407f98720d3a00bc01712be04d41148d59035e219a00bc22904c2257c09a8017019224344798015037e219c46d808d0ea2146c6a0874d15fe168c1ea89930e0603ec05f86d912fe0b6403f8884830330e41cb8180858706fc29288411a821d3457f85a30e6e03ec25787e905861d42114c95f160a22944af8b0d0452257c09a8d5910ce236c1bb890d114a113c4ae803585d600d217dc2eb0c7a081472284ba857b06b42bf4229921a257c09a8017114a23cc3b48229086e0bbc4a3801510ce236c09182bd0ace1d4456e874d0b3e120c22242ef837e1d4428d8d111a261d342d1873704ff120c4944229921a257c00b8135037e249c292874d1a263c4c57f85a30e6e12bc159419386ea0ea41ca83911bd2288200bc2fb066a236c00b88f3025b0dd41d7806d06be27ac1da80e5987211d2036c35b075e0dd401581d7144209344fa836b16fa0d3423a82970259005e03688db066a0054433808d06f201e429f84fd1aba005c13f895d01ca2d1c21a841b061e230c4134119860237c200bc06d11b60cd400a886706f201e46ae853f0232005c06088270212011a08cc229045e209a036c8db066a04d403688f300560dd41ad886701ee04640c9833705dd064e4af8b130c25046646d833500da23cc1d7837501130ca4372406d924e236c19a895f002a219c04683790a3e0d240c98089023201b2044c33511b60054433808d124e147c1a4819306f2022408cc119020d064e4af8927002a219c046837904c204d4486895d1dca39a4492839f156e0db4087819287870f0c3e14335826a257c48688a5066a236c1ad844f12ba104c06b84f910cd035e1bb80d7023e2862209c90d12be04d4452844f12ba0cd446d835b075e136c23388670a2213242408413026e0ccc3fb4511826a03dc486895f089e2574493814b03520cc2233c3771745104e1d7895f09b6140219ac8a512be23cc46d8335164e2c3a0afc3b502bd0cd619a890d12be04d42278c5112ba0054433808908ae10d4264853f18720c0421783bb067a0ccc1da81370826371222bc12308ad0cd6486895f026a113c4ae89271daa1d446898089086612244a3851f04b2109c233408992be0c3c044413585f6236c2a28135039f0d6c1ba8c39069237a414084ff03ba0cd41f541358a8a027c46d895f0a2223cc00a8867011a0de4051851b026a01b40e78ba9124e3cc4083c349060213ac1b5810f047a041a0e7c8f30a8a236c00a886706f207640e78b76826b144409a895e87fb0d241fe454592be144458688a48a870ebc01f835b06ea14b61f9833713d60ed41dd83b70e360b742f88ab68a570cdc31f84f68a4f00fc1b282810bfd13de1d784f68a4300fc1d7836505020fba13fc95f0da609fa288c95f160a0c641ed81b51dfa236c285c301109905f60ee81d1016209540be83888a0f0fbc1c187d087230ca41ba83ea83d70eec1f883b50fa1018603081ea869f0d3c1c8450586ca0eea281c13708e914061e186f489ff39d40b080b089ef0c3c37b8e45099e12ea276c1dd0161120662883bb0abe1202275c30106d913a61b7836a89cf23241b5438f98720e3c271430b98720e5c18544e3863205841c64089960a0b4461c8979077203441c783971dfa1cec058406d861e02241ab8355005a081c593863f16ae0054433890d0fd20354413806d126e236a044c01510ce0c3c1a188db187210bc1808e0705a222945938023979e0c0c0118b810111133616e83ba897f317425f44c786b60ee2261c4eb0846320c77544c18b821fb44db875f116112ee187848f08e60e821b8c3710967005443643718e5214942e580bb11560e7c2598ac3084e08f425d86a711c20de45be83711f460032259c8ab011a2382043c4af010d129e1da89ea892f0a5c1dd448d80be07aa22ec3a705ba08e4305443b8b7e2ef435183a705ba180c1708430881b017c5e243bf86b600ca0e2c15504c6) (ReplayFast.packedGroup 6 0x31443643bf807601744708069077d0ee62e283a70c090eb636c85a2873b0a1447040f59ae62e341ac80f5195a1c241a28fd885f70c3c26d82fa849301a4194824886fb136c12e420f80f21904107815c81cb0a041b28c3908ca0394353871905ee0fc4112c1d109d900ee00b822500ba00ec112805d002e2c540c4403b8c5635bc61c8365074200ec4b44371987211921b3c30f05d60e84263838314ae0bec468434b8e360ba4552859080ab16444648054841f353c4f5820e860b123c0e883ee85b70fb41fa81dd091d0896112805d002e37243ce886d1872273c4b4828104ba295c4b2816114ed09d61408b38833330e41b2828108ca0eec1f783ed03321fba12ec2eb18720d94140818107e20eec0cc84ec844b017400b8dc9044a098463988e103ce25a2112c611044a35bc455422580562c5447041e785d6079a108c33d0191079e0c080c986ee0d6c69783ad04ba02c2035c0a31751017603580170192017458a84b283ab005442b405d801603240f3806b00ba005a0cec8d1083613f4046405d962a01741fe88e0819301ac00b8b1511f103061a8841680d70d2c00a834b03ce09840058017019221b403582e711c20de404680c10c22067449684f3040e07520cec5b306e208341e883cf05b6071c0d988848183023427e8379061e06741288275127e20e2035c86d0c46238404684fd01820ff421a821100d50306470808d0a360de431180a307fa089449684f30a7a01e45d482071a9e03041f44225820e2382108c4b5170614640df8919090a39ec66b85a081930d2c0f3800b002e0d7c18280c881fb023403d40c985ce0cb4064875101fa216c1cc885b0d0a19cc33584f3040e08941088d1306fa23fa07ec2e7019203f41738a3b06aa081c1cc88fd073a233207ec7510cd60cb451d8355040e0c641b382d306a203f21cec37903a90326173832d04c21d44064885b0d0a0e743358907172e34ec103837c81930984064839d8a4a06fc55a89930b3a376416c839783222212064c0c90ea103f6048830a8193149433582e704c2032457f874d14761c041aa8e01040e173c10880fd120e0fec466879b07f903f619687b501fa0df606a836780fe0c641698091012a0c2c1a4883286bf2cdc00b434b802e079c47c81d90696278c1738c3906320f6c0da88ed10ba1a5419982cf0cd2024438f830a86972cdc47c4229860208a219fc333026904ee1d3813a842f017c5fc836283cf085c11181e6842f079c00a81e71ab204ba0f3c1e71156005c44b8399042d0c163a885cd161d085e4498b1518720c041a48319042e08a60b2838c838b01fc051853d038a1c543908351196220520e2c1c51e060c2a10bc319042b0c0442683db113d079e0f3836d1232002c00b821b0c56350c27985251c02266417289e7037e2ad46a5899283cf005c09788f903b323941cc41c583b20c2a0d7c4551129059e1d78475094e0d7a072c367077102261d78167094e0452032c0170c460192005c00b075e0394044835b06ea01b4296408981122382088c32908ad0226072800b002e0df4044837500da0d7c194833703ce0b9a044c37d01ca002c00b81c505ce14ac1d781110f3a0222088c3af066e04541bd81110d0e06ba0e2c37d01ca002c00b8623075e07146b7808883cf0ebc31181d785ee079a0e2c1c50c460dec6b7811198720ebc1ca880103ae139c08841c58c460ebc0e282f70652079e4f583b5076e1a9c38c41c59ad6115a067c1e70a76033a0d7cb8b0a55059e1d78c390775045601f828107e104461d78c39072a059c1c5838906a205b2067c37b019d039600583af022a044407288e0822304540058017035e071445589190ace0a5c4a683c30c56148c10b83070cfa08542068e910e0e04420d7c00b075e06bc072800b075e06bc1ad83b50fa20e5461c834a835f238408ac00b075e005c08a8687035e224c1ad82211f8610a411483b714a60c3a114c3b514ae3414306861109ed06be1ee8115838a002c1d781af022a10a4114837d076e0cf401b4229801604541148428822b002c1d78017022a0df41828acb08e90c1633c862302620cfc1cb41158c461b4c44b83af076a1f4424d8457022a1c1439c832707bd06be0e2800b075e06bc18280e5002e002c0e281af060a0ebc1ad83b50fa2297422b43058262002c1d7837d060a0edc1ce8a21100e136c46f439d867a237a182c131075e0ed409b87d1100e28842d588df067a26ec182839d17d10e5e1d78c39072a1b940b38ad086fb0d94005434b90860e5a19fc3af067d0716005801706960df443688e1038a0f0e0908968838b37240e2437d8696005c1be8feb10a50df61a5800b06fa224c1bb80d70a410df61ee834b80160ebc1e1837d10da23840f2835b06ee0fcc19787d1063e0e8c12ec11f011609741a58e2487870ebc449885306b60ddc0f283c286fb002c00b841310ae2cdc435837d002e002c1d7835b166e0cc44354457807e01a41f844138016005c1b284ab03ca0ebc20983b7083a0ddc23a835f0e360b74197831f09b61b2c47a441d91be0ccc4ac441383ca0ebc1da87d109b10f767f5801686d70b741d383b884530ebc2af81370452227a19fc2f70fa21b741da841c81af0ebc0f2837706b60fcc06b833f18720d2450c836b0a06046c0b643c386be1f441da811f1dfe11d21cbca2107e1))))) (q (q (q (ReplayFast.packedGroup 6 0x136c29480690b4e154c37487cd0fd60ae42b780010242279c06a80f106b2081c0bb40018b66000470082d482cb002c02880dd0e6a14a4393801702c2010403483cb06be1d246b884290cd61a1426d816d02ca18a40b9812101aa03c40bb8347152d05de16982cb012a0a6c40a417385560c9a0b2c0510016059425f416d8082018a0b2c89b00a2002c2b3856f11a62282031c37500d20ea4031839082c301944704121802e002c0288735148e35c434286fa821719ac169409780d207440ee87d113ee02c412a8097059d037606e816101ba010409040dd82ca01041e5810b10da05b4429808710d6050c194806908f61a543a2829f01ba0b2c167822f012220b41a88aea821705b4020806907960144085800a82db23840b2804100d20f2c00b821b14a619e41514165825605140b0c04100d20ea44268142828b01040aa410b8546224c12486d307ad040e08581031059050e1ed81b50ec504ae4708017008201a41e5800b1aaa0a8a090c1db10e5045603487150e1e0eac27f4079805622aa028c09f022a01e4028800b002e07645238e2b0ce6317c7928d1302420fe42504121802e002c3c989211d41045602880e6818f27dc198405180a20db403c4051818e014403c8017008212ac07ac87f11c103763a2812a80a3005c03c8051013e086c2508e2b06ba0d546898d7107f20d14159405180a2031e020896911c20e541d48037036e210a028c86d018e027c21b801700f2002c6b9821b0c561c9c1e580f706b21c1438483451d22175433d840f00a230ec17f86d70eb61d640c883a4818f21b404f805b002e01e410d89e51ae603dc1ac8c2f0e120d14496821b0c5637b4543814b1c020bfc3c68185181502ee63388328127040408d82ba8117040c0858838810f005c00587270c4619e439a80410b661aac6d780c717fd01e6032800b017623e445588e10082064a02cc54b03461432020c0171ad20102021c1271019010600b800b140601040218017139e21b2020c0170016280c020800b017623e403c805912d101e60bb82e680830104032cb050015010600580430082009e48c802710d9010603280430082022a032c043002e0884005872700ca10a448a84f30a4a021c4d38d411e261c141ae814300f10106005801704421c9c02089a306ba34fc0a18d050e0a0d141a383f90d1207a403cc0fb01260aca020c0170c1a1844314862b125a22ac03c853d066e0dec10786a5008227ca045c00b0176010c00b82210e4e23dc472808b09e614940438d4106aa0d746d581430e0a0d1407d855301271e242b582b88117005c308862b0125018e6f482248087002c0218a03002d010e0318043013d016609080168087010c04580dd00161c9c00b862b0176088448c886d0a52016414082a306920ea407a8ded06c6085c17c81b1126a0e942ac820b155205ca07ac115002d022e00580bb002e0514709404392d2010c00b862b0442022c4b2404381ba002c05d804281bb03d400b82210016277c1fc8bf30d1218ac2d98c6910da14a402c81151bda0d8c02f80dd05f208fc4d38bdd0f5e208c52041158c561b3a07ac017044218ac07388e112d2022e1bb81db05020ea41f582f714ae09b411e808a80c7018c0c480e680c7005c308800b00c622aa073c00b017623e2049c00b0176225431f88cb04a20de44cd8a2880bb0ea417b811480770fc41c6816114ad00661ad832918720e5450c834916f629dc1f58195085a1554073816c8017002c00c8d5901e90066005801701ea00ec02e80190126086c7e18069079607140b282a2812701a4098817b06b630e41a48a7706160774049417b838a0ca4449401981ea002c00b803b00ba0b6c255805d007605f400c409782f60e2200cc05d007601a400c837518720d2411482148033005c07a800b00ba00ec16d8fc3040e1b4c034813106fe0ca400c809105a60b2414f84990d41006601d801700ba03d403f83290cf2188c369806906160d446828207003202c412a89170596025c04a84790d41006603f81611066025400c42db82620324130837f02fa08460b2835b00d20fc41758c39069208a428583db127505961978349061503261be8428815f01a416d832f060a1f4200cc10b0031002e0058017194a03d201ac0c9042202bc263834b076d002e07a80170016059417d80f50076017400b8b37006a10a20b2c0f50016017400b816505f7216c1cc416586f61012035c33d0de1002e07a803b00ba002c00b8165077e0bac035885306520716034836502fa0faa035c4290cf2076c214806900d60d940e283eb11360bdc357406b83b601a4448806b091e0f6c26880910fbd059607a805d007601a400b82fb06e2214c1948bcb18720d9403f825d085219e40be83db02ca0d4453e882d040e025400c8387059105961c6838b02ca0a7c3b1417d86ca01a40be437181ea00ec02e8069002e0dec0ed83db078610a4481836500fe0dc41f381b514f6227c44e829f102a02541c2437186ca01a41f882f70dba1a9c1b843c383b601a417584db06ca0fc217dc03b00ba005c308862900ca0bec42f837b11350efe03483bf05b60ca442943bf85b6076c28340f5807601740058017077e0f0c315821b07ba14a40dc80f701e90f76130886d18720e544708377102605521e1c8ab077e017400583c30a520e721e1c05d1156) (ReplayFast.packedGroup 6 0x5c0a2839903a2086c207823518062c140e18c32827304e452388f882c712d43178162802f005c470416387860e6423140af873225a4175830f06fa05a4239827d077a180c10c8369086101461838be300a10106436801511f225a410c82e906cd005e4668016805318d402f8446802f07fc0578029002e075442b88cb0082081c1ae80f7001d03460bb82e680cb0e64158830f05a2019423782e1086102be00b802903fe08c41bf80d111be075444988cb089e0ebc05740d187320df4158830f05a208e423980d0802f00a40ff81d51196058c00b80419126010441b88de82c70514211809f11be058c0e2c44f1125005e1d78387078614ac00b416387320f0c2ad8464805307fc42b81d51ab2232c05e80290462103c11a837f106607140b1835118720d9415b4029870e234403d81d51196215c6ac8399028a108c46f862f096a00a41bf8893091a1024114866b0d5e0bdc0e24029828a1064014840a847308d42078231073205140a784030676068c16782dd074e08e41dc448598721c8a241c145045213ec467821b1c1511ee6dc84d48757051472183aa88db0e640a2837d056205ec4bc804d154508561e18399028a0eac10a865d03921a8a235c4511125118675e8461085111960a28215065e0b3a231c3ab005208521fec74707f9118675e849488bb390c20c445b865e11660da82ce845b0b3c11681d10451000668a80008893130c000427b9dc60002017c27b0001001e003802e8877130400042c3800e0b0a104c20900010ac61588000816f02dc00042b5856a00020d0c1a100010c6e18d8000847708ec000421984320002157c2af000101360268000885b20ac000402980520002215c80f0001108e4eb8000811f023c0004045808a0002135c26b0001080e101800081c3038400040db81b60002134c269000108d611a8000846308c4000413982720002210c8110001107e45880008837001c22444198a66000220bc9b7000105a60b480008827231400040b5816a0002010c021000110460038586881f1fb4000427984f20002206c9d10001102e4c28000880b230400040ab815600021fec5570001038e0718000858f0b1c000414982920002154c2a900010fd6375800087df236400043ed800e12da1f4cbbb00010f9e24e800087bf26040004083810600021eecd2100010f2622c8000878b298400043c38c7600021dfcb3d00010eae54a8000873316fc000439189de00021c6c00708550e2631c8000870f134c000438592c600021bec63700010dc65c9800086db0f24000436192a600021afc79100010d664a4800086973604000433b92660002061c0c300010cc67758000865f243c00043278efe0002189c90100010c167ab800085ff231c00042fb9d5e0002171c36100010b6e706800085af296c00042d59d3e0002167cec700010aee74680008573108400042b394be0002155c8bd00010a7e3fa800084cf2804000423f92e60002119cd79000108be272800084572934000422992160002113ca6d0001088641a8000843b1a4c000421b8d2e000210ac5eb0001083e1158000841708cc00042058c8600020fcc007044d07a6003868c83bf001c20841d98d3200020e8c69d0001072620f8000836f108c00041a38bca00020cfc5e7000106562f68000831317a400041858b8600020bec5c1000105ee30d800082ef19140004173883200020b6c647000105864c68000828b1c94000412b800218dc392841911b214f453082788243067c1e240e793121f42052c0010b7e1c9431b82b112c6186c2f28431136e1e446418a690202046c4ed80a5003503761d782e90a050356000872503bd02b600085bf0e4a17b422e8ec6811300042df87250c6e186c18789d7056207e4302408785ba006a00bc0010b7e1c9400b4065800216fc31b82b1061e29a4237406385ba0072028c0010b7e134c31c82071605010600085bf0c6e0ac418782eb097611cc3028603077a02b419d82051d4610c41b48980802f17ac20f843a801f0d9404440078b96000600381610002003c4a184350082005c43981a900c5005e00b80df194a2532007c001028a0582005c02b06ee14c45408123001e2b7c5a840018002002c0288027960a009a031c0511a8e002a000c001000f0194073400180020fe400b800700c6072444b40638082018c0954007800204ac00b846b08c20fe4003800316f6225c315821b0b6d000606e80510082002c00b87270a520004043862b04363da406a826717e6277c243812108da1cf42b5868f10060ae2090c01717e616cc6b980510082002c0908c5d06261ac42fc8c75048208fc3d2855102e61e2a06ac051002e021c31580dd000214a4005821b1ed21c9c1e5816d01aa1cf42de845a82db005c31580510a52002c171859b177e159c4a688d3125a017c205844a81ab005c04380dd0002086c09080d502cb194474441219c5a005a06ac6e900a2005c315852900163da43938c5d05721e4c2b3856f18ca25343ad88d305b237b44964087800201040b0806311550006005873501ba01442948727002e0f2c000862b043635cc3a48d7118ba3da4090868508b61e4c61d82d704390006005873501ba0144294872702c20f2c0b28c5d02da00042b58ba708b5000600b800b00a2037439386110e6a0f2c3a486850cd635c402080870852)) (q (ReplayFast.packedGroup 6 0x2e140fb83c0802f00e400b8399061e0df415888a70c0611cc02a8431070e062c0954055802e14c4052400d8082002c019801f002e05141cc834901aa0c0461c800d1ce62c741b583bb0b220a9c08f8966808300cc00f814507320d2406a8c390e46082405b841703a2004a005c0330072007c00b837706b6002c29d83af03ca0fcc04f80d7002e0ddc01c806501cd002e00f803300820d6c0a2801700160ddc1cc834901aa30e408c8a190236047c02a819a808301040194065802e0ddc29e83ef070e103c11a82bf058a300c1f5840d027e1bfa019c033003e02b4470800d09aa20dc4498c39028a0e641e18227011e08541d3820f18061c8c5188351059e11c435181a2801b30e400b814507320c3c1be86030c0a023c03284df07fa022412d853d0a120032047c3990c06005c0a28045044e2d5c0478430815b2384019801f18720d941d089b8814f074410d8c328067238400f803315ae0e6400b853b011204ec2af8be88113051426f814707fa0b5c23b4033803e00cc04484d5014e06bc0568769112502b661c8145073201fc56b84170276300c391834314620d5416781c2814f05141cc83c3044e08c4205898308ca051c2004089828a10141c2808881070ebc61c8365072a07aa028c21b036a2fa2019c03300a205141cc8c3906ca0e5445d808315ae10c420b808f9eb639ca041c033028a0e6461c8365072a22ec56b84170106300c10381830e45020e0a28399082e02b40a3847680a3005c1cc853d07120e1c11c814f081e08d426f840302021032019c017028a0e641bd83c3044e08c4194846505220a2426f82e900e6093c1258723091e02c4697847701d603a41cd81a6803f005c098839903fe007c019803906560144455891904260c0c06a806509aa098c4d383d5068a317c136881903a501960a2839906fa0ac4041405188f600e40a28051011e0194052c37d07320ac401c8017028a356c09184dd0a1e0b5c28980a707be1f2c11b8257055d023e01c8017028a14c4032ca47086219ac04740519c860fba01cc2c7002d00ce00f81ff002e2c1448c88f900660b1c4558861013d00ce00f801703fe2c1447c83cd0072135416388ab0ed2307c18c839f006500e600b80a502f60e14122401f802e07fc1bb801f0746078402880390a76024c75d80af107100e600b802b11560514005894d06ee2864087815b0e16269a00fc1ff00a2019472180170a76079401c8377012600ac0bb8a470d02007c057c2571be5019672187350e4e051400b800b00560fbc2188065106e023c48a894b148e15bc33b868b1a261ad2047c36109460d7a032c399114207043538db907d2180a028c1ff0083055400bc0170082216c48c801511ca2dec44b802907de19ac160823a8083048400b8145008221b404780af10b201444298b0910d60df401182b500c9008e109802280a304840288016815f0d6c5bd8853106e21ac175830f06fa0e840b48472811f0104436823f002e0e640b188530242005c0a28399082e0d2409c820910d61c8c22782dd028501060908017002a010419580519872023a020c23b0242005c1ad8b7b008203741d7836b00a222ac07280af0432076676c892c81cb2dec45583ef02ee24b476c896880a3051400b8b7b024203741ad83af06d60b3c1288051015e039441b81d91925094614182a881cb19ac44f81d908c210a43a5870518620392057c2b5129d014600b812101ba0d6c1d7836b059e05145bd8399032a157c1414041828a005c5bd823b024202f44558213015e10dc1f7866b00a20102057c0af194624b211fc121002e0e6412883c3011e08c41dc822d85d208b211dc017024208ec0e8821b024230e40a28fa9002e05141cc8ebe84770e6420b814506921214104c4df18060a7c12b840f09520072090c121160a2462014c3f907f623f402d80288387081c0ca4177828a0e641be823b05c20d82090ce130242005c00a82b702ee23e45bd88ab041224b41f7855b0cd6070a104c145002a23e45bd88ab04260e64651827c82ef0054104832b04a20f9c1e183ab077e023c11f86651c8605141cc83ef034605dc21842099c862dec39a83ef1b7228f41048461125610a43f882131e2637b41ae82f901f23922104c14516f60e641be823b04120b860d188a70946362a15bc121002e0e6415b82e103a2086c06a8c3285c3051400a88f916f622ac1cc83ef125a027c07b8a87072a043c1a480d5075221341b982cf047a0f840ca42b7802a048400b82b708ba0caa15bce43028a0e6420b8349013e03dc1ae8207032a07241a580d507520e54026889d182904860908e1282c7074410d80d50ec504e61cc8417028a0df421181a3081e300c1a58722824304e45478145002a048447c88e91ab202f4097817f080a08c40b18428824304e400b814507322dec0908b05115624b476c827d92d20df415880d50107020c14183de8243005c5bd8139160a22ac4968cad0242086c7444121925a051400b8b7b11560e6420b827d12d212344058409084a0654103840f06c620e411e834d0c16300c39186651d1103b61a684dd036a049c6ed812101d909f61cc841708d909160a2839906fa0ac4211827d0346103c35d8d8b02ef0914167413987de19ac7e5801702ee0fbc335801502720e6452388ab01aa070e10c805184c601420bbc38707de) (ReplayFast.packedGroup 6 0x29dc1a9847f0aaa0292043c92d1ab2217a03bc17b00360dd406882310186058420984a4809b002c003800100362a3c0648261009a24ac435864f1926051400d8a8f016e01dc0db81c91906100460181b5010e0cc203bc14506b606240d182070e3e08440d48216809b01a41ad82eb02f6136c1f881a9044a0cf437a83b7095a3322000c01b000e009c026808f05d6136c0008059195a215a02cc071115500060bd814501a208c406184130de2067c252833d000226b2026c3cb00d20a8a013c01b11a1007616582551a5d004e00588470e0e07d2003c1ff003a029c003801300161cb435581f100363d2c75b8a8f160a24b443688ab01ca017c65681cb02ca1042003c1ff000e0076005801b06ee10cc6ad8b05125a29cc4a64007800e004e013800b014e1cb400d8889151e024c0098dd7160a21b4455894d0426109c2b78d7d14aa0c8435986b1095e135a009c0a703fe13741ed81b501aa30cc006c3490609001e00580a7003600344b4864f10d610a44448a8f1ab2001c0058145086613741ed81b500b202d402a84f103450036053801b00ee002c0ff80a7003622240068a8f09b6026c026854107b606d400982ab0039004e0da83db000e040c009400780161cb46eb801b160a24b44a68e8900be109c2268d7d0a3a2efc3288aed0d6606c42578006802705141d4884d113a0b3c00982f4809b002c396801b151e05ec0a284330796137402683db036a016402a84f509e2105c0768229101a20b441c82070e6a3da41b18ded18ba0904054404d82f6013204dc00d07b606d404d40b7830a103c0cf40a783fe00ac013804903fd024e496885f11fa02f2047c429154221aa03ec89f016e030440a4077960a24b44368cad115501d6213841a80db002c19b801b00d205ec193823105a606dc1658091107601f41454021885213e4435401b8016008400d807507920ad445589690c3e23841bb80930abe01b45fb8307026603bc0d2406d8ab630cc0b9853f01b606f4044402f80da0dd40b3401b8016008403b886d00ea00bc2ad808f086a157c00d8c33115613e41ca80db016e0d9444e883880ef00844368075005e05cc2ad82b512d201dc45588e109f20ea41ca884d0ff901de00586170d5603dc394891904c205b403b835706ba1c14384821f0ea901de05382310311008603b8b05004102860f2802b014100860058075005e0f2401081e50143035c4394021801600bc03a853f02e60f242ad82b50842008405088cd089d028600583c91125008601080d711bd01de03a8539056a156c0b9802f00ee157c07880a0811305f404440f1906e2bfc58780ef040e31e424140a190d624ec07b817d09f20d7405a8207045101de00580a1086a00bc582801b00e33564429401b80ea157c1d785390ab605cc017816d07ea0bec229807700e216942478c03076e103422f801b0cba0aca050c075160a023e29c855f0ab60ebc244829701421f2c24784cc80eb002c0788075129a10d404783c90a7a22ac30f810b11c20ddc08c8969104a002c1bb83c901f1046600583c903cd042e005851b12322efc256829905c625a207cc00b06b630e41ca8b3881cf14f40b980e681e3023c21081730ea219ac5a4822881d703ec3f44075811e0194005872911c20ddc03a81230bc234bc0f081970762094c37e40e7840a09aa047c0e7005e023c436894d12ea06e407b80eb1156238427c8c35027a0e54087804f075203c40058c3903f903c60058173123215bc2d084ad053209dc102896881d70e74017408f805e023c0b98d5910b6214c06a844f161e21ac1038205045d023e00583f502e600bc073843501d20dd40478b0905ce0cdc5fe82331ab220b41a68b0509020492074cd5910ad039e032852f09ba00bc43680f7037214a457e408b875e0d6c22b831f0fa20ed423a815f076d00be045802e80eb0ddc091883f0a6e01d463b84688117002c0ed80e7079214f405180ad115625a430f808b04260c1c139804f11c20ddc0ae40e781160a0400580e906ee039c13081730a7a028c467881281d3039c41b896481cf02b45848428815b08140a281730a7a028c16d83c5119e09e2045c14502e614f40518421081a233c1ed81b50e42138423e8089883e120a035ca5700d602c201dc3e5007501261d48281039e0dd46f4822500920c8c1eb402f805e022405683a90502039c04582a51d11039e1d480e11d121d1405740e580160a6451a40dd987202ba056c0ad01ab2c3457f87510e9a225c42980f101f21f8a057c00b050229dc6c881fc815b01a40a283db036a2c14052c3490a1630e423e409b913e0ea4426408991c202240b98145013606d41b6409b960a0f6c0da8be9016e0b7423c8c03028a0bb402ac7170e3e05f423e402f87ea015404d802f04163a246018479056619841a6822a81372c140e7408f86ea0fd40b68329046208cc14482671bea101c126812480ab238402a808990ae233405e40659c72038202ac16d028a08c41338413065e1c5c38f81b508f9010615c801280730dec3be833704062e8c1ee809a80671df40f9401f863208c41a18705071e0c2c3a584930122042a00bc0bd11c1003601380688017007c019800b0082003401c832b002e3d7c26a8349060230e402a83d512de061c58488ab05263c9436a8bae80ab0e64306846107de0e1c04f816f0716))) (q (q (ReplayFast.packedGroup 6 0x84c5d782730dbe090405c802b087a05d43f383a50e0206445ff402b803624b2014c0f512d2002c109861f11c20ea42338c0d02f1005e00580ff002d004e005800704c2000400d8b0510da00a4369864f03b2002c00d886d00b6187c1308729086624b44708013129a027c07b8a87072a043c1d4814903fa14543998c008027002c02f86ab1d6e109c50e801309723d3441e84b080530004436802909f2002c000802910da006c496805f04c2187c4b4877d05020274099805d06fd00a600d892d04c225a43be84db005200fc034845700660ecc59684cf0122034c17f8080805321b43be826101ee052c1ca81a9139200ca010c85709f2259200ec02910b5004626d86e4800f001c5828038800f004400e80071156006c27e89bd0016006c49688e106ea127a003c01d1b72002c00d801109fa26f439483cb000e1aac30b8eb7004222ac44d885302a2109c6788df9041a3d342fe81130b760b7c12181050f8e19fc37440218016006c00884fd137a001c39486170d562c1449684271bf205d42fe810f073e08f473788e0800f000400d801109fa26f40038b05004100460008011005600d43d588a0806b00d40058db9003610cc6ad88e0806b00d401cc07911c100d601a8897002d00d60f28034802f002c39a86ab0e5205445ff8d1319d639a400b4035801636bc1cf8395112100ae00580110c2e1aac39480010056027c6dc886d01ee0d5c3828709173607ec3db8eb706ba087c19c402b996e0004582819311c100460008011003a10a404f8cb701a200e200ec4290056016400080d103fe1df400d8269003a1c42015c001013d007600583d9043a09c200bc1910af50046005800108521df40bd84db0022079400e88a101a208c4015837b0de2005c1f9401d80160794214877d0e5214d400e88ab0e6a0e54063844103c5007600584db02f6006c21980d1064e08c4015837b0de20f7408e83f305120a3c200814509ba19941004011801610a426d80010efa006c219801100b626f442980d10462080c0a28439085616043b140118016001c2148001003600744918011114100860058429003624b445580118c3a004200ec00b000e0004214801d0c3a32dc008c00b09b605ec3be80d1064e030c11886f10406102425684cf0896013c110828b06ea20ec179825f059a004404c401d8efa006c42f889b01ee030c1ab84cf04de2342003c42909b600043be803f000e115c03483a90065006610783de802f0a3c0a2842a800f1df406184cf01a209240888b2d00d9000600580170002185c0038019003a0ddc01080350a4a250c07c8107063900d600d892d11fa113c44d402186ee002c1ad803a803b002c00c800100362a3c5d0801d00b2021c047844f10d90076005801b151e00045d080190da6193c00b8007003a008401a886d106e214a01aced9017a22aa010c6d3001601a41ad801b18720d240f681fd1086213445d80af09c60c2c0208127044a1f44048808108e21344069401d8036024c005806906b6006c61c81ed03fa213445d80af0082010a00cc01700021b4c003801b06ea00741a08b090031007602480178016000436980070036005c098801d0c9e009c2928ba111c200d4010803d00c100d60058ba1038900860058069003610cc1b2814507b6014401088d7010a10240d181b500a900860a4853105ae047405d401d8036007401a800b00420074292801b1742098409880c500c3002c30b86811cd233ac689830d0e961ba402587050f2e1f941aa838d043e018201ac00b0a4a1ca45d084b50c2e0d047348ceb1a261d3461085a30e0206b43c98d4519c5007600d892d161208c4194875106ca0e54335801d1121005e00580010da6001c00d8a8f006a0dfc327802710ae023c00b8076811f32b402c4077806a009c1b2800b096a006c4498765091a337420488d70016185c61c80770cd6074410d86db012a2fa203bc0690312025c10383eb05ee2f5a01ac01b00ee00d442b80178016006c5d0801680ef03a41a04035865208c40348035011e026c16980770122123a04dc21b028501de61c8076811f002c25a8069065208c413086170da6006c1e5808f091e02cc0ee809105a619ac0e886e10ae63594268831701a606c40c789b0812b0da4264408f987201dc0e8805080ef01a445d832904620b4c0b58091012a09ec2008115032900d61b280690652006c61c803503a2086c039c1b51d8900d645d823105a605ac04a880c8043002c194823106f6076c0348891091e01cc048828710760b22000c007000200840158377006a25a42148b0d01f100d6005835b06ee00ac1758034807730e413a40218002001c4b288df004200ec4708aff147603ec07989a7112e1fa201dc00700020bac010817b09b623840038a3b06aa081c1b28395021a0a32010c00b05d6006c1bd80d1066e0084065833d1a5d008600582eb00360dec068833707e6032c199828e8003001c00d8a8f000201dc01d8021011e21b427c828500b1023e175874d161a1d4439980590cd611d421685671b4900ee00380770002023c01d8968811f023c48a80bd10d5023e003803b85d60d6c61c825d05020d2401d819880ef00044b288e1009b35646a08aff10b603aa000c04d000231ec4b44001803601340038001010e0514175807700b232b4436885b0e9a2b743998445072a) (ReplayFast.packedGroup 6 0x14f446781b5069e0f6c18c807c8037002c002801b0866037c46b831909ba14c416b81b507b602ec0608be880370014070804511410066004800b0002001425a88e50c2e33ac7348d130f0e1f8420d84270d21000e71c80010006145c26a851b001e103407082050341003e002800b0a4a146c21989231ab601ea001c003161a0004002800b0e52000c30f84d501ce006400f800f037e1d341e88f250ea216740e687010e6e1edc0c883c703d1003e0058003003e187c00d842715a62c14005874d001e1c0c2b888648037000426a8145160a006c00e88d6803f000400284d501ce006447e8afb028a2344582801d98720c6403f83490602142c1ed8b4c80330004005861f11ca05fc4748b050e9a2b743a88d13088a20242578c43039a166c21382bc8007000c00ac51b0a4a005444d80e111410056002851b01f900260008005001622541e488e88007005400e80030e9a2ad4382817106a9000e00e8b05000a004c0058429015a10cc68d80031112226c44b8f6d0096224c011842707a5000e002801300161ca468d8429015a034400c801f0c3a3db401084270046012c001800907f20ffc3cd40238fca1e64011803103bd008e00984470252087c50440218f56001200fc19d000900660058005015a10cc0a284dd0a620b5c08e81b509f609ec00c8400803b005400e81bf13260f542d180bf05b20e5c2ce401d960a004c005842900360514394801d003e18742138021112e1d34382835706aa00b478c81590f61008600584270c3a05ec068832d064e08c4204819f088616c42568d6d0419007e002842901ce051444d8327046207242158072803b0014005842901ce10cc06f88d68037002c00280e7086605ec0a284dd0a620b5c08e81b509f61004167833305ba0a7200acb05001600040028895079223a430e801511de232c1bc8106802b000400284fd0d21004e0988004801f002c3a687010e6e08345a582410c59001e00587010f6e132a002c005001e013400340119a821d3457f875101f61f8a003c001001600440028729000e004c00a885b1612135415a8433006a217c2448863084e28ec57f83551e3232ba008c00f000e001400881bf1fee216c58482c310be01944ba874d1a260f542d187510e6e0c2413f4011800a001c00980110036008c429401b800200440028b0909aa05140a18a3b135210aa002c00f0016007400287290026004442d801b0c2e113c4298d1319d639a42a987c91b56007c219885f0912218c213815907261cbc0a6401f8ab60c6c00f401b8002002c008885b000a007400984d5056a0b4401a885f066a187443184270036214c3a68add088a310c3a8401d803a003a00fc23102e6007a00ec007000a3fdc42d82c310be05cc00e87690ea201643358231003f05b40c4401d800200140038ff710b60b0c42f84d50626214c57f82ef01de03844314005800a003a00dc32702a6030a007c00f10d9001600080070026006c008801d1cd2216c675804b0f8a1ed40098261003e0d5c1aa802d000a07e200dc001000e004c26a801b003b0e040ea800b1872105200dc14504620c9c215845880230054003c00111f2000442c8d59013e000442c800700020a82003c001025e000442c80110002006c00e88e9096a1b4c58e823110b214a40098007004e2d84010402785ba086c005800102fa0d24114822b0812137421f40218016004c1f1871704590076000823102e605b40c481b506b1006e000801b10b20046000801111f1006e00082f1000204bc000814511ee0344118845b064d004e7098b05001d004600088e50179003e0008222800f232c000c001000e003c00883af06ee02840cc401191c200040078007003a0044466846a802300441b2800b06f6185c009401180160dec0f283af003610cc19483f30022123a00ec00b00360074444802111a2224c592803311ae259400588cd134e157c2ad870915ba2fa4106881f0ca23432010c3af00420e0c24787d111be133c20e850080430ebc46f84db083a05ec1db86f5026e0ed426784c517d202c40be82dd02ad00760f283af06f60b9c0158b00802707941d781d707e5004624480ce801f001c000801b001e21b400e80110da6008400981d91155004e00d8013125a00dc4554021944e00ba00ec8e1001f0004003800f025a004400d802100e200742274021801e001c00085430071004e045800a801f03a40038001001e0dfc29040118036000400383af002600440108029004e24ac435803781ee052c0d480828053002c21984f9134e217c384813509121a9c1068862804f0d6c1d780288043001c008835b0002004c13083af1872125c01b40118002001c009826106fe00841d7801111bd004e005801b0002001c1d780131136214c0138033114200e407b83570e1204d4353820c807300cc01bc35b01b900ce1d7829706a5009e44980138852001c000801300360d6c1344013801600040038013003610cc01380330912002c394861d10ae233446b8a3d01ee109c1ab835d0e120d1410f8246806b002c2198489137900ae1d7801b005500ce29384288057123c26781410859004e2148001000e0ebc009835b0053060401b40138002001c214889302f60ebc06880c30462133c247806b076a0eec38b870f033d001e00580010796001c30f8013160a00a435580f5060e)) (q (ReplayFast.packedGroup 5 0x187c1ea81870006027c18a8b05000e1d32007c001001a000c2ad800909aa027c2af800f1232218461982d105ba0ccc21788e0801f0014000800309aa033400681450ab614ec5828b0d161e1d34103873305aa13ec167817d0666014a006c003028a156c007801111562c24449855f160a1d4444f82dd0cd6003421d82d480230014005800f0e52000c0a2855b0a760f24010855f002230cc470808d008e0de428f8427049a03fc57082dd089213ea008c0050026002c001809f0792008421986170e5233ac5828aff14761d3468980fb1cd212241aa870107da1eac5a5851f084e07bc3cd400f8002002c009800309aa0ad4219800f1156225c444889b11260f4c00b8011013d005e00584270a3e000c04f875115fe28ec68980f304b2310c0378354801f0004002800309aa05142ad853b01a2003c103820f0416300c27d82cf161e238402383250d7e036200ac29b047a0dc2004c0010006002447288f908a2000400188f90ab61354465855f160a23b4168833e801300140008895002a0004002800b000605142ad853b11f2002444a88e50e52006400788cb0d22011c1bc851f084e093400b8ae106de13ec5be8448801f000426a80d1001d00660008005000614ec47c88950416232c6d4804706f22c14240400f800a000c0a2855b0a7610ac1ef82cf18f1000e001800f00361da400c40038016003c00d861f00320c441ea81b3038e000c10989a717ee2ebc13983450482009414a40038016003c00d80190622187c0018023003e19c44964023800a028c0a281730a7a326c0da8e8907b61384044400f803600640078ce90016004c00d8019001e0c0c30f821307aa269c5fb826d04e60d1c12080250f6615a2007c001000a002c00c84d500361ca400180e70576007c0df83d507a20bf40078005001606fc2198003123224b43cf8191031a23846ad8d191299007e0058005002610cc00d861f0006051448c892d0a4a23846ad894d003e008c204803105ca3a24103817d0329008e0058013084e110c223859900ae313c13282e4803f149468883d507a20bf4755401b800a002c00188ab079210cc496861d0a4a006a00ec49f020d006e47080df06f229cc0834019800223e4001ce390005005608b88ca8007002c00186170e52005400c8c1f1cf6308c0d9801b07f63adc41e86ab0995006e0058013184606cc73d8d131cd233ac188804b0f261e6435682411d320ab200cc00108a9005600a80031612000c00c801b037e1d441d68ab4803700140058d131cd233ac30b801b003a2e843c387e10046007c44d4023801612d403a4021800a002c00fc06711a100760028173008a) (q (ReplayFast.packedGroup 3 0x1aac75b88608003003400380ef17ee001400084d50012001c07780a302120404006800f02f609ec0a283570e0a0d741038391032a1004001874d11c1000e001855f028a156c03180aa801f002c30f872906ae0d0c1ae8861040e205c00a83f6801b0014005800d0c2e003c45588e10792008404683790a3e0072007ce39000d003600380ef1b06000400284d5000e040400681bd01c62382006c00501a2001c080810904f603bc0a283570e0a1d2c1ae866b040e067a003c00b001a187c00487290006003c188809f062a0f541e78187000e246456e87ff0aa21ab4670883d0cda10f425e4007801600241888729079e) (ReplayFast.packedGroup 1 0x2800b0e52002400380ef0146003430f800106220d5c1ea8709035606ec60f87b70996)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h28 h30 h58 h60 h64 h90 h93 h106 h110 h123 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),Z2630⟩,⟨⟨Z191,Z3970,Z191,Z191⟩,Z1006,(R u37 Z1906 37),Z2768⟩,⟨⟨(R u106 Z470 106),Z4081,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1191,(R Z2191 u171 171),(R u57 Z2923 57)⟩,⟨Z699,(R (R Z1446 u90 90) u124 124),Z2409,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u26 Z882 26),Z1757,Z2657⟩,⟨⟨(R u7 Z306 7),Z3991,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1060 93),(R u37 (R u7 Z1973 7) 37),(R Z2800 u126 126)⟩,⟨⟨Z526,Z4103,Z526,Z526⟩,Z1212,Z2232,(R u121 Z2944 121)⟩,⟨(R u71 Z748 71),Z1562,(R (R Z2460 u64 64) u176 176),Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1836,Z2683⟩,⟨⟨(R u71 Z362 71),Z4011,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1117,Z2035,Z2837⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1232,(R Z2274 u124 124),(R u121 Z3143 121)⟩,⟨Z775,(R u93 Z1594 93),(R u121 Z2519 121),Z3471⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3949,(R Z162 u3 3),(R Z162 u3 3)⟩,Z970,(R u37 Z1874 37),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z415 65),(R (R Z4048 u27 27) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u121 (R u106 Z2100 106) 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u93 Z628 93),Z4157,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1373,(R u110 (R u106 Z2368 106) 110),(R (R Z3236 u64 64) u191 191)⟩,⟨Z801,Z1645,Z2578,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z866 26),Z1712,(R Z2645 u123 123)⟩,⟨⟨(R Z269 u5 5),Z3975,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1018,(R u37 Z1915 37),Z2772⟩,⟨⟨(R u106 Z481 106),Z4089,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1196,Z2201,(R u57 Z2927 57)⟩,⟨(R u7 Z714 7),(R u93 Z1494 93),Z2418,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R Z1787 u3 3),(R u60 Z2661 60)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3995,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z2807⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,Z1219,(R u60 Z2242 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z758,(R u93 Z1580 93),(R u110 Z2465 110),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R Z1843 u164 164),Z2692⟩,⟨⟨(R u71 Z366 71),Z4016,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,Z2054,Z2850⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,(R u121 (R u93 Z1274 93) 121),(R u110 (R u101 Z2304 101) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z779,Z1604,(R u121 Z2532 121),Z3501⟩⟩,⟨⟨⟨Z179,Z3955,Z179,Z179⟩,Z982,(R u37 Z1880 37),Z2748⟩,⟨⟨(R u65 Z427 65),Z4067,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),(R u110 (R u106 Z2144 106) 110),Z2892⟩,⟨⟨(R u93 Z641 93),(R Z4163 u126 126),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1388,Z2383,Z3253⟩,⟨Z806,Z1652,Z2590,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z873 26),(R Z1737 u42 42),(R u60 Z2649 60)⟩,⟨⟨Z287,Z3980,Z287,Z287⟩,Z1022,(R u101 Z1934 101),Z2778⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,Z1200,(R Z2220 u123 123),(R u121 Z2932 121)⟩,⟨(R u7 Z725 7),(R u93 Z1498 93),Z2430,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1813,(R u60 Z2665 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4002,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1098 u30 30) u150 150),Z2023,Z2817⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1223,(R u106 Z2253 106),(R u57 Z3013 57)⟩,⟨Z765,Z1584,Z2488,Z3412⟩⟩,⟨⟨⟨Z153,Z3939,Z153,Z153⟩,Z952,Z1864,Z2700⟩,⟨⟨(R u71 Z370 71),(R Z4038 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,Z2058,Z2858⟩,⟨⟨Z592,Z4147,Z592,Z592⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2313 101),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z787,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1890 101),Z2757⟩,⟨⟨(R u26 Z443 26),Z4072,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1172 71),(R u110 (R u106 Z2154 106) 110),Z2907⟩,⟨Z663,(R Z1392 u123 123),Z2389,(R Z3260 u123 123)⟩,⟨(R u1 Z823 1),Z1656,Z2594,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z878 26),(R u106 Z1752 106),Z2653⟩,⟨⟨(R Z295 u69 69),Z3986,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1053,(R u110 (R u101 Z1939 101) 110),Z2791⟩,⟨⟨Z520,(R Z4099 u126 126),Z520,Z520⟩,Z1205,Z2228,(R u121 Z2940 121)⟩,⟨(R u71 Z740 71),(R u93 Z1534 93),Z2444,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z914 u90 90),Z1819,Z2676⟩,⟨⟨(R u7 Z341 7),Z4006,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,Z2030,Z2832⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4124,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1227,(R u106 Z2260 106),(R u57 Z3111 57)⟩,⟨Z771,Z1589,(R u57 Z2499 57),Z3425⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,Z961,Z1868,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z392 1),(R Z4043 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z2875⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2322 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z795,Z1634,Z2568,Z3609⟩⟩,⟨⟨⟨Z187,Z3966,Z187,Z187⟩,Z1000,(R u101 Z1899 101),Z2764⟩,⟨⟨(R u26 Z454 26),(R Z4077 u126 126),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1183,(R u110 (R u106 Z2161 106) 110),Z2911⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1428,Z2401,Z3299⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),(R Z2616 u179 179),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123)⟩,⟨⟨Z192,Z3972,Z192,Z192⟩,Z1007,(R u37 Z1908 37),Z2769⟩,⟨⟨(R u106 Z473 106),Z4083,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1193,(R Z2193 u171 171),(R u57 Z2924 57)⟩,⟨Z705,(R u93 Z1487 93),Z2411,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,(R u106 Z1758 106),(R u60 Z2658 60)⟩,⟨⟨(R u7 Z314 7),Z3992,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1064 93),(R u37 (R u7 Z1974 7) 37),(R Z2803 u126 126)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,Z1213,(R u60 Z2233 60),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u71 Z749 71),Z1563,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z938 u3 3) u27 27),(R Z1839 u164 164),Z2685⟩,⟨⟨(R u71 Z363 71),Z4012,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1119,Z2050,Z2841⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,Z1235,Z2276,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z776,(R u93 Z1595 93),(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3952,(R Z163 u3 3),(R Z163 u3 3)⟩,Z971,(R u37 Z1875 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z418 65),(R Z4049 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z2886⟩,⟨⟨(R u93 Z631 93),Z4158,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1378,(R u110 (R u106 Z2373 106) 110),Z3240⟩,⟨Z802,Z1647,Z2579,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3754,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z868,Z1724,(R Z2646 u123 123)⟩,⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,(R (R Z1931 u46 46) u166 166),Z2773⟩,⟨⟨(R u106 Z484 106),Z4090,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1197,Z2203,(R u57 Z2928 57)⟩,⟨(R u7 Z719 7),(R u93 Z1495 93),Z2420,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,(R Z1788 u3 3),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z320 71),(R Z3997 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1088,(R u101 (R u71 Z2000 71) 101),Z2811⟩,⟨⟨Z540,Z4110,Z540,Z540⟩,Z1220,(R u60 Z2243 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z761,(R u93 Z1581 93),Z2470,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R Z1844 u164 164),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z4035 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,Z2055,Z2855⟩,⟨⟨Z581,Z4143,Z581,Z581⟩,(R u121 Z1276 121),(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z780,Z1606,Z2541,Z3505⟩⟩,⟨⟨⟨Z180,Z3956,Z180,Z180⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1882 37),Z2753⟩,⟨⟨(R u65 Z430 65),Z4068,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),(R u110 (R u106 Z2148 106) 110),Z2902⟩,⟨⟨(R u93 Z644 93),Z4164,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1389 u123 123),Z2385,Z3257⟩,⟨Z808,Z1653,Z2591,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z875 26),(R u106 Z1749 106),Z2650⟩,⟨⟨Z289,(R Z3982 u27 27),Z289,Z289⟩,Z1023,(R u101 Z1935 101),Z2780⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,Z1201,(R Z2221 u123 123),(R u121 Z2933 121)⟩,⟨(R u71 Z733 71),(R u93 Z1499 93),Z2432,Z3328⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3902,(R Z61 u130 130),(R Z61 u130 130)⟩,Z906,Z1814,Z2666⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,(R (R Z1102 u30 30) u150 150),Z2025,Z2824⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,Z1224,Z2254,Z3105⟩,⟨Z768,Z1585,(R u57 Z2490 57),Z3413⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z954,Z1865,(R u37 Z2703 37)⟩,⟨⟨Z386,(R Z4039 u27 27),Z386,Z386⟩,Z1128,Z2059,Z2859⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u101 Z2316 101),Z3211⟩,⟨Z790,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3547⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1891 101),Z2758⟩,⟨⟨(R u26 Z446 26),Z4073,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1174 71),(R u110 (R u106 Z2155 106) 110),Z2908⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1393 u123 123),Z2392,(R Z3262 u123 123)⟩,⟨(R u1 Z825 1),Z1657,Z2607,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z879 26),(R u106 Z1753 106),Z2654⟩,⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1054 93),(R u110 (R u101 Z1940 101) 110),Z2792⟩,⟨⟨Z522,(R Z4100 u126 126),Z522,Z522⟩,Z1206,(R u60 Z2229 60),(R u121 Z2941 121)⟩,⟨(R u71 Z742 71),Z1540,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3914,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z915 u90 90),Z1822,Z2677⟩,⟨⟨(R u7 Z342 7),Z4007,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,Z2031,Z2833⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4125,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1228,(R u106 Z2262 106),(R u57 Z3116 57)⟩,⟨Z772,(R u93 Z1590 93),(R u57 Z2503 57),Z3427⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,Z964,Z1869,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z395 1),(R Z4044 u27 27),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1139 7),(R Z2086 u42 42),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u110 (R u106 Z2356 106) 110),(R (R Z3233 u64 64) u191 191)⟩,⟨Z796,Z1636,Z2570,Z3610⟩⟩,⟨⟨⟨Z188,Z3967,Z188,Z188⟩,Z1002,(R u101 Z1901 101),Z2765⟩,⟨⟨(R u26 Z457 26),Z4078,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1184,(R u106 Z2167 106),(R u57 Z2919 57)⟩,⟨Z680,Z1437,Z2404,Z3300⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123)⟩,⟨⟨Z247,Z3973,Z247,Z247⟩,Z1011,(R u37 Z1909 37),Z2770⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1194,(R Z2194 u171 171),(R u57 Z2925 57)⟩,⟨(R u7 Z710 7),(R u93 Z1489 93),Z2414,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z884 26),Z1765,Z2659⟩,⟨⟨(R u7 Z315 7),Z3993,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1067 93),(R u101 (R u71 Z1988 71) 101),(R Z2804 u126 126)⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1215,(R u60 Z2240 60),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u71 Z751 71),(R (R Z1574 u27 27) u29 29),(R u110 Z2463 110),Z3382⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,(R (R Z943 u3 3) u27 27),(R Z1841 u164 164),Z2686⟩,⟨⟨(R u71 Z364 71),Z4013,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1120,Z2051,Z2843⟩,⟨⟨Z577,Z4140,Z577,Z577⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2287 37),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z777,Z1597,(R u121 Z2525 121),Z3491⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3953,(R Z164 u3 3),(R Z164 u3 3)⟩,Z973,(R u37 Z1876 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z421 65),Z4065,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R u121 Z2106 121),Z2887⟩,⟨⟨(R u93 Z635 93),(R Z4160 u126 126),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1379,(R (R u110 Z2379 110) u126 126),Z3247⟩,⟨Z803,Z1649,Z2588,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z869 26),Z1728,Z2647⟩,⟨⟨Z284,(R Z3978 u126 126),Z284,Z284⟩,Z1020,(R u101 Z1932 101),Z2776⟩,⟨⟨(R Z487 u90 90),Z4091,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1198,(R Z2217 u123 123),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z722 7),(R u93 Z1496 93),Z2424,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,(R Z1791 u3 3),Z2663⟩,⟨⟨(R u71 Z321 71),Z3998,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,Z2011,Z2813⟩,⟨⟨Z541,(R Z4112 u126 126),Z541,Z541⟩,Z1221,(R u106 Z2250 106),(R u57 Z3010 57)⟩,⟨Z762,(R u93 Z1582 93),(R u110 Z2475 110),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3936 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,Z1851,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z4036 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,Z2056,Z2856⟩,⟨⟨Z586,(R Z4145 u126 126),Z586,Z586⟩,(R u121 Z1277 121),(R u110 (R u101 Z2310 101) 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z782,Z1614,Z2554,Z3506⟩⟩,⟨⟨⟨Z181,(R Z3958 u126 126),Z181,Z181⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1885 37),Z2754⟩,⟨⟨Z436,Z4069,Z436,Z436⟩,(R u71 Z1169 71),(R u110 (R u106 Z2150 106) 110),Z2904⟩,⟨⟨(R Z647 u69 69),(R Z4167 u126 126),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1390 u123 123),Z2386,(R Z3258 u123 123)⟩,⟨Z811,Z1654,Z2592,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z876,Z1750,Z2651⟩,⟨⟨Z290,Z3984,Z290,Z290⟩,(R (R Z1049 u5 5) u29 29),(R u110 (R u101 Z1936 101) 110),Z2783⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4095,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1202,(R Z2222 u123 123),(R u121 Z2934 121)⟩,⟨(R u71 Z736 71),(R u93 Z1528 93),Z2434,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3906 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z1817,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z339 7),Z4004,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1103,Z2028,Z2829⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4120,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1225,Z2256,(R u57 Z3106 57)⟩,⟨Z769,Z1586,(R u57 Z2493 57),Z3415⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z956,Z1866,(R u37 Z2706 37)⟩,⟨⟨Z387,(R Z4040 u27 27),Z387,Z387⟩,Z1129,Z2064,Z2862⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3226⟩,⟨Z791,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3550⟩⟩,⟨⟨⟨Z185,(R Z3963 u27 27),Z185,Z185⟩,Z997,(R u101 Z1892 101),Z2760⟩,⟨⟨Z451,Z4074,Z451,Z451⟩,(R u71 Z1175 71),(R u110 (R u106 Z2156 106) 110),Z2909⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1425,Z2394,(R Z3263 u123 123)⟩,⟨(R u65 Z840 65),Z1658,Z2613,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,Z1754,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),Z2795⟩,⟨⟨Z523,Z4101,Z523,Z523⟩,Z1209,Z2230,(R u121 Z2942 121)⟩,⟨(R u71 Z745 71),(R (R Z1552 u90 90) u126 126),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1825,Z2679⟩,⟨⟨(R u7 Z343 7),Z4009,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,Z2033,Z2834⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4128 u126 126),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1229,(R u106 Z2264 106),(R u57 Z3117 57)⟩,⟨Z773,(R u93 Z1591 93),Z2511,Z3446⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,Z966,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z396 1),(R Z4045 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1143 7),(R u121 (R u106 Z2093 106) 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u110 (R u106 Z2362 106) 110),(R (R Z3234 u64 64) u191 191)⟩,⟨Z798,Z1641,Z2571,Z3612⟩⟩,⟨⟨⟨Z189,Z3968,Z189,Z189⟩,Z1003,(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨(R Z462 u42 42),Z4079,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1187,Z2170,(R u57 Z2920 57)⟩,⟨(R u110 Z682 110),(R (R Z1443 u90 90) u124 124),Z2406,Z3310⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,Z864,(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123)⟩,⟨⟨Z267,Z3974,Z267,Z267⟩,Z1017,(R u37 Z1911 37),Z2771⟩,⟨⟨(R u106 Z479 106),Z4088,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1195,(R Z2195 u171 171),(R u57 Z2926 57)⟩,⟨(R u7 Z713 7),(R u93 Z1490 93),Z2415,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z887,Z1773,Z2660⟩,⟨⟨(R u7 Z316 7),Z3994,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,Z1217,Z2241,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z754,(R (R Z1579 u27 27) u29 29),(R u110 Z2464 110),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R Z1842 u164 164),Z2689⟩,⟨⟨(R u71 Z365 71),(R Z4015 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,Z2053,Z2847⟩,⟨⟨Z579,Z4141,Z579,Z579⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2290 37),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z778,Z1598,(R u121 Z2529 121),Z3500⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,Z976,(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R u121 Z2109 121),Z2889⟩,⟨⟨(R u93 Z637 93),Z4161,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1384,Z2382,Z3251⟩,⟨Z804,Z1650,Z2589,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R Z1734 u42 42),Z2648⟩,⟨⟨Z285,Z3979,Z285,Z285⟩,Z1021,(R u110 (R u101 Z1933 101) 110),Z2777⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,Z1199,(R Z2219 u123 123),(R u121 Z2931 121)⟩,⟨(R u7 Z723 7),(R u93 Z1497 93),Z2427,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1799,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z330 71),(R Z4000 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1097 u30 30) u150 150),Z2022,Z2815⟩,⟨⟨Z545,Z4113,Z545,Z545⟩,Z1222,(R u106 Z2251 106),(R u57 Z3011 57)⟩,⟨Z764,(R u93 Z1583 93),Z2486,Z3390⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z950,Z1856,(R Z2698 u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z4037 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,Z2057,Z2857⟩,⟨⟨Z587,Z4146,Z587,Z587⟩,(R u121 (R u93 Z1279 93) 121),(R u110 (R u101 Z2311 101) 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨Z785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560,Z3519⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,(R (R Z994 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2755⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,(R u71 Z1171 71),(R u106 Z2152 106),Z2906⟩,⟨Z652,(R Z1391 u123 123),Z2388,(R Z3259 u123 123)⟩,⟨(R u1 Z814 1),Z1655,Z2593,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,Z877,Z1751,(R u60 Z2652 60)⟩,⟨⟨Z293,Z3985,Z293,Z293⟩,(R u93 Z1051 93),(R u101 Z1938 101),Z2786⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4096,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1203,Z2223,(R u121 Z2939 121)⟩,⟨(R u71 Z739 71),(R u93 Z1529 93),Z2435,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z911 u90 90),Z1818,Z2674⟩,⟨⟨(R u7 Z340 7),Z4005,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1104,Z2029,Z2830⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4122,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1226,Z2258,(R u57 Z3110 57)⟩,⟨Z770,Z1588,(R u57 Z2497 57),Z3424⟩⟩,⟨⟨⟨Z157,(R Z3943 u27 27),Z157,Z157⟩,Z958,Z1867,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z389 1),(R Z4042 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z2863⟩,⟨⟨Z595,(R Z4151 u126 126),Z595,Z595⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3231⟩,⟨Z794,Z1633,(R (R Z2567 u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨Z186,Z3965,Z186,Z186⟩,Z999,(R u101 Z1898 101),Z2762⟩,⟨⟨(R u26 Z452 26),Z4075,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1182,(R u106 Z2158 106),Z2910⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1426,Z2395,Z3298⟩,⟨(R u65 Z843 65),Z1659,(R Z2615 u179 179),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z881 26),(R u106 Z1755 106),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z305 7),Z3989,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1058 93),(R u37 (R u7 Z1971 7) 37),Z2798⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,Z1210,(R u60 Z2231 60),(R u121 Z2943 121)⟩,⟨(R u71 Z746 71),Z1553,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,Z1831,Z2680⟩,⟨⟨(R u7 Z344 7),Z4010,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1115,Z2034,Z2836⟩,⟨⟨Z573,(R Z4129 u126 126),Z573,Z573⟩,Z1231,Z2267,(R u121 Z3142 121)⟩,⟨Z774,(R u93 Z1592 93),(R u121 Z2516 121),Z3469⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z969,(R u37 Z1873 37),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z401 1),(R Z4046 u27 27),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1146 7),(R u121 (R u106 Z2096 106) 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z4156 u126 126),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1369,(R u110 (R u106 Z2366 106) 110),(R (R Z3235 u64 64) u191 191)⟩,⟨Z800,Z1644,Z2573,Z3613⟩⟩,⟨⟨⟨Z190,Z3969,Z190,Z190⟩,Z1004,Z1905,Z2767⟩,⟨⟨Z467,Z4080,Z467,Z467⟩,Z1189,Z2188,(R u57 Z2922 57)⟩,⟨(R u110 Z693 110),(R (R Z1444 u90 90) u124 124),Z2408,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),(R Z2620 u179 179),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
