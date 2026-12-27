import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2468732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 123708011454609) (lf 11953832472922519257092) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399558) (lf 12215091254) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104984289445) (lf 1712333) (lf 17114718439)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 9076770979996205891734) (lf 2072827)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 173731159212093) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 98531217821735768159698950) (lf 15638257865)) (node (node (lf 385055) (lf 105564391079976) (lf 385055) (lf 385055)) (lf 130304007577771) (lf 1958095) (lf 1071986469257216176)) (node (node (lf 6641530511650192507012) (lf 647235) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101167217803412) (lf 14564384921) (lf 69827243663423)) (node (lf 10805813389) (lf 106115691372719) (lf 6913040483) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 14362001415) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 114912455614601) (lf 16040943787)) (node (node (lf 3288473609) (lf 1597612) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 5839151123) (lf 2023635)) (node (node (lf 118208171548823) (lf 13422420040) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 16980386011) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 35738356162593) (lf 486445941139456036) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 876635) (lf 15906676909)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 1761367) (lf 17114783975)) (node (node (lf 396334361072549896) (lf 16912449615) (lf 396334361072549896) (lf 396334361072549896)) (lf 101716973658265) (lf 69825498701915) (lf 3252619)) (node (lf 10625612834976808763408) (lf 1153027620231053472) (lf 61029808365607) (lf 3293521)))) (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 6644097059) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 95118293049477) (lf 13423050824) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 13758931085) (lf 140203773485231)) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 53332287348809) (lf 2056427)) (node (lf 10537361555) (lf 69823350956087) (lf 9371950412022486253726) (lf 3326229))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 1187975) (lf 11274936360) (lf 1187975) (lf 1187975)) (lf 792728653582860428) (lf 53331750363153) (lf 1007735)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680295) (lf 15101272217) (lf 572024230804963390)) (node (lf 2214846487) (lf 140200686117023) (lf 6913024035) (lf 3178801))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 5436219409) (lf 14362706006) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 1794259) (lf 137455464104146)) (node (node (lf 118209782210711) (lf 125357748158536) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974287310998) (lf 1843405) (lf 141304359002305)) (node (lf 12819095703) (lf 35738289045536) (lf 128108474425509) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 57727112241161) (lf 1925325) (lf 139104127590605)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 12953460911) (lf 52232641372183) (lf 16577781943)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 833265998702641304) (lf 69825498701855) (lf 3326211)) (node (lf 106113677910173) (lf 565315) (lf 4353927054535982596134) (lf 3342675)))) (node (node (node (node (lf 548899) (lf 10200743943) (lf 548899) (lf 548899)) (lf 55528088969251) (lf 15369609413) (lf 57731273269289)) (node (node (lf 918828891648401540) (lf 15033663584) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 1695823) (lf 16040927441)) (node (node (lf 10537345173) (lf 117660629778496) (lf 10537345173) (lf 10537345173)) (lf 33538661720085) (lf 48934106505241) (lf 8389607532)) (node (lf 14698111123) (lf 69823216672799) (lf 53332622901280) (lf 3326231))) (node (node (node (lf 10000343173) (lf 1105987) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 44535120453641) (lf 1925227)) (node (node (lf 1302663) (lf 125355600674856) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 114912724066449) (lf 1007699)) (node (node (lf 47832447049751) (lf 15301640259) (lf 47832447049751) (lf 47832447049751)) (lf 279253416822489110) (lf 1794139) (lf 141304358953151)) (node (lf 6375596059) (lf 17114325167) (lf 15772475619) (lf 3326257))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 88859811084653856798556166) (lf 8560262142083443753096) (lf 15906726117)) (node (node (lf 14026940557) (lf 16912842876) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 1777875) (lf 974935)) (node (node (lf 7896026205551422750854) (lf 14362001487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719541) (lf 16980385949) (lf 17249050817)) (node (lf 1318945) (lf 141300197744817) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277372936) (lf 1925315) (lf 1957999)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 4353854988144777674774) (lf 8523849851)) (node (node (lf 101715631349897) (lf 139652339056726) (lf 101715631349897) (lf 101715631349897)) (lf 16845725851) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 88521223381137) (lf 1614019) (lf 128108608413863) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 1630279) (lf 7047028777)) (node (node (lf 385041) (lf 17046929534) (lf 385041) (lf 385041)) (lf 15772000427) (lf 909391) (lf 17248886961)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (lf 32988905898004) (lf 6510288921) (lf 8389492796)) (node (lf 86322065875085) (lf 12953575607) (lf 17248821471) (lf 3178789))) (node (node (node (lf 11074117765) (lf 647175) (lf 11074117765) (lf 11074117765)) (lf 1026919682362613892) (lf 3837319128084159954952) (lf 7449960547)) (node (node (lf 1695919) (lf 12081004596) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 15101206673) (lf 679987)) (node (node (lf 87421443301523) (lf 16912449603) (lf 87421443301523) (lf 87421443301523)) (lf 531458844581478422) (lf 1794203) (lf 140204310388927)) (node (lf 3468267126628559306774) (lf 9371810785588483047582) (lf 59930162520101) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 10470227992) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 745551) (lf 130307900350637)) (node (node (lf 11879587985) (lf 12080144436) (lf 11879587985) (lf 11879587985)) (lf 35737416572945) (lf 1777861) (lf 8523800631)) (node (node (lf 18143619768329) (lf 15301640271) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719513) (lf 16980222109) (lf 3187075)) (node (lf 35736342700049) (lf 141300197630113) (lf 61029942616135) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 5436448837) (lf 13503584176538449985582)) (node (node (lf 29138736029715) (lf 13893025846) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 122609976533143) (lf 8523833435)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16778608794) (lf 140202833862875) (lf 3244303)) (node (lf 123708011454621) (lf 1613893) (lf 9076870068535266394310) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 155653) (lf 155653)) (lf 8264866511433774596240) (lf 11953940561512599404548) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 12886179904) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160357) (lf 15906513101) (lf 16040911023)) (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 9076798002144061472918) (lf 17114816747)) (node (node (lf 155037179559963) (lf 139653412798566) (lf 155037179559963) (lf 155037179559963)) (lf 1564735) (lf 140202699579551) (lf 3195157))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 127008023060679) (lf 15638257833)) (node (node (lf 647199) (lf 11274838056) (lf 647199) (lf 647199)) (lf 95119232770189) (lf 1712209) (lf 1153052362329948336)) (node (node (lf 1237015) (lf 1695811) (lf 1237015) (lf 1237015)) (lf 12148048020) (lf 123709622509721) (lf 69826438225983)) (node (lf 10537312397) (lf 106115691372703) (lf 7181475939) (lf 3309863))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 128107668906183) (lf 15772442795)) (node (node (lf 5435957257) (lf 13423181896) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 6107586579) (lf 2056419)) (node (node (lf 118209782161559) (lf 13893173320) (lf 118209782161559) (lf 118209782161559)) (lf 135802505322647) (lf 2072795) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 35738221944865) (lf 468429893160960036) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 12175328519692063703106) (lf 16980484301)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 52232775720983) (lf 17114783959)) (node (node (lf 396334361072533512) (lf 16913129596) (lf 396334361072533512) (lf 396334361072533512)) (lf 106115288604825) (lf 53332690034719) (lf 3260675)) (node (lf 10625756950164884619280) (lf 9445602264933327044768) (lf 56631493189671) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 3615787041520735256611) (lf 15369576645) (lf 57731273498665)) (node (node (lf 112711552835717) (lf 1278031) (lf 112711552835717) (lf 112711552835717)) (lf 8560081976655523119240) (lf 1941709) (lf 140203773452463)) (node (node (lf 12147925139) (lf 109964048269376) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 6510288983) (lf 2056411)) (node (lf 14698127515) (lf 69823350956079) (lf 1843297) (lf 3211543))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1646665) (lf 128108474212521)) (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 12396576851988690042896) (lf 974947)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 14564270233) (lf 572024230268092478)) (node (lf 4228128799) (lf 12819292335) (lf 106993846205060452603936802) (lf 3211569))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 9731940489) (lf 15033794656) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 1728659) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107986675685179542) (lf 2072801) (lf 17249067233)) (node (lf 14966579351) (lf 35738154827808) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 1794255) (lf 139104127590573)) (node (node (lf 3025491222364862709779) (lf 138550545711156) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766697) (lf 4353854988144777773126) (lf 16577650871)) (node (node (lf 101715094462601) (lf 125358687682646) (lf 101715094462601) (lf 101715094462601)) (lf 864792845495894168) (lf 69825364451415) (lf 3350935)) (node (lf 106113677910169) (lf 581699) (lf 4353900032388126785574) (lf 3244383)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 125907840311429) (lf 7047258185)) (node (node (lf 918828892453732493) (lf 15302099044) (lf 918828892453732493) (lf 918828892453732493)) (lf 1400875) (lf 663631) (lf 16040927409)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 32988906012708) (lf 5973401625) (lf 68727664902204)) (node (lf 981871590655615122) (lf 11732417495893667069982) (lf 53332622835744) (lf 3195163))) (node (node (node (lf 11074084997) (lf 1597575) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 3837319128084159971396) (lf 7449976939)) (node (node (lf 1433735) (lf 126455112319016) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 14027432081) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 15302418532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 531458844581576742) (lf 1827035) (lf 141304358756543)) (node (lf 4228112407) (lf 17114325151) (lf 1053968771944571074) (lf 3195197))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 647245) (lf 16980484331)) (node (node (lf 10805715081) (lf 17047060606) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 14564352197) (lf 974903)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 2072781) (lf 17248821441)) (node (lf 35736342749209) (lf 141300197744801) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277356552) (lf 1925339) (lf 69826438324327)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 122610110881991) (lf 8389615723)) (node (node (lf 119309428072601) (lf 125359358771296) (lf 119309428072601) (lf 119309428072601)) (lf 12752076954) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 106113677893785) (lf 1630403) (lf 131407143526567) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 56630687899719) (lf 15638257893)) (node (node (lf 647185) (lf 11544100904) (lf 647185) (lf 647185)) (lf 15772016811) (lf 1712335) (lf 15638077617)) (node (node (lf 10537312389) (lf 139650862661696) (lf 10537312389) (lf 10537312389)) (lf 101716973625493) (lf 5973286937) (lf 140754468946156)) (node (lf 10537361557) (lf 12953575599) (lf 17248821409) (lf 3195173))) (node (node (node (lf 13221601413) (lf 1695751) (lf 13221601413) (lf 13221601413)) (lf 1026919682631049348) (lf 114912455614661) (lf 8255299691)) (node (node (lf 927837191354318982) (lf 12215222326) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 8265082710607389065360) (lf 549504032302579762)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 10805829787) (lf 1581121) (lf 59930430971941) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 92369177608216) (lf 40134925950981) (lf 40134925950981)) (lf 819750800968704134) (lf 876623) (lf 139104127639725)) (node (node (lf 14027071633) (lf 13087703092) (lf 14027071633) (lf 14027071633)) (lf 1369121227842846736) (lf 1777813) (lf 7986798679)) (node (node (lf 18143619751945) (lf 15302516836) (lf 18143619751945) (lf 18143619751945)) (lf 101717107875993) (lf 1135030266031079580) (lf 3195139)) (node (lf 53328528744465) (lf 869299194036617376) (lf 61029942616103) (lf 3293515))) (node (node (node (lf 6198790635083801870468) (lf 11275567144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824393) (lf 7315529805) (lf 16040943847)) (node (node (lf 29138736029701) (lf 117659958689846) (lf 29138736029701) (lf 29138736029701)) (lf 11879653521) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 137451705548954) (lf 140202833862871) (lf 3260687)) (node (lf 106113677861009) (lf 55530505183301) (lf 9076870068535266394278) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 13758963909) (lf 1908841)) (node (node (lf 95118293082253) (lf 1278019) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160329) (lf 14027432077) (lf 17114718383)) (node (node (lf 10268876947) (lf 139650191573046) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3227925))) (node (node (node (lf 2483101701) (lf 12214255623) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 647215) (lf 13087604776) (lf 647215) (lf 647215)) (lf 130303739125925) (lf 53331750395977) (lf 1153052362061512880)) (node (node (lf 30238247673875) (lf 1597519) (lf 30238247673875) (lf 30238247673875)) (lf 101167217803412) (lf 119311441666201) (lf 572024230805094494)) (node (lf 720662262378037388) (lf 140200686117047) (lf 6778806307) (lf 3326247))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 128107668906121) (lf 9224444023324234498218)) (node (node (lf 3288604689) (lf 1409103) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 12470404365078690807826) (lf 2056403)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 1794205) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 35738289143856) (lf 486445941139210276) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 10201096216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 1695949) (lf 16980484269)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 52232641470487) (lf 17114783927)) (node (node (lf 88520954929289) (lf 17046683727) (lf 88520954929289) (lf 88520954929289)) (lf 864792845495992488) (lf 69825498701911) (lf 3285391)) (node (lf 10625756967207516225552) (lf 1153027619828400288) (lf 61029808136231) (lf 3227987)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 1351717) (lf 13490495621) (lf 7047274569)) (node (node (lf 112711552966797) (lf 1695900) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 1679501) (lf 9372022478413690945710)) (node (node (lf 86321931657349) (lf 12885549120) (lf 86321931657349) (lf 86321931657349)) (lf 33538661834773) (lf 53332287348761) (lf 2072701)) (node (lf 10671579283) (lf 69823350956063) (lf 53332689952801) (lf 3227927))) (node (node (node (lf 4630814725) (lf 548871) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 44535120453701) (lf 15638012073)) (node (node (lf 1433745) (lf 117659019165736) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 12396644407632502292496) (lf 974899)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 123709622395033) (lf 572022031244836926)) (node (lf 6375612447) (lf 12819292319) (lf 15504023779) (lf 3244337))) (node (node (node (lf 1122439) (lf 15435874311) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 8560262138234951729288) (lf 1639370194860933196)) (node (node (lf 10805715085) (lf 15302230116) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 14698602707) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651826838) (lf 1843357) (lf 17249067201)) (node (lf 14966841503) (lf 106115691389089) (lf 1062977070778040516) (lf 3260743))) (node (node (node (lf 110510650499205) (lf 13892780056) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372964) (lf 1925327) (lf 130307497500845)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 4353854988144777773078) (lf 1144050110474928310)) (node (node (lf 119307280507017) (lf 126458199326806) (lf 119307280507017) (lf 119307280507017)) (lf 864792845361676440) (lf 69825364451359) (lf 3178761)) (node (lf 123705863954585) (lf 680003) (lf 4353927054535982366758) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 1277959) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 15369543813) (lf 7047258153)) (node (node (lf 139271) (lf 15436316774) (lf 139271) (lf 139271)) (lf 163834346455083) (lf 647239) (lf 17248919785)) (node (node (lf 10268876933) (lf 125357211287616) (lf 10268876933) (lf 10268876933)) (lf 32988906012692) (lf 6510288969) (lf 8389607484)) (node (lf 88521223397517) (lf 11732696719620923834398) (lf 436900846807679008) (lf 3178785))) (node (node (node (lf 13221568645) (lf 13422362631) (lf 13221568645) (lf 13221568645)) (lf 810742502202318980) (lf 3837319124235667931144) (lf 7315742819)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 15101206729) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 15435874371) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 531458844581576726) (lf 1794259) (lf 140204578824415)) (node (lf 6375596055) (lf 140200551833775) (lf 1876069) (lf 3277117))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 630851) (lf 15906726061)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 1728709) (lf 8523800679)) (node (node (lf 18143619768341) (lf 15033172047) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974297) (lf 1679517) (lf 1157564759124213952)) (node (lf 53328528793625) (lf 106115288670369) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 945840594210685075) (lf 109963377180726) (lf 945840594210685075) (lf 945840594210685075)) (lf 11879686289) (lf 122610110881943) (lf 8389615707)) (node (node (lf 119309428007049) (lf 126458870415456) (lf 119309428007049) (lf 119309428007049)) (lf 16778772650) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 123705863938201) (lf 1728707) (lf 135805726941351) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 1409031) (lf 1597587) (lf 1597587)) (lf 10773348921001831055364) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 253959) (lf 98967321215016) (lf 253959) (lf 253959)) (lf 128654538801323) (lf 1695943) (lf 1153052362330144976)) (node (node (lf 12147990677) (lf 13422362691) (lf 12147990677) (lf 12147990677)) (lf 12349513892) (lf 15101272279) (lf 2089087)) (node (lf 10537361549) (lf 12953575583) (lf 9445746397715736690848) (lf 3309861))) (node (node (node (lf 11074183301) (lf 1105999) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 110514274869385) (lf 16040960235)) (node (node (lf 1187857) (lf 12886310976) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 1728595) (lf 2056439)) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (lf 135802505339063) (lf 14967070875) (lf 9445881521099734106302)) (node (lf 10805829783) (lf 35738356260913) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 11543969816) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 745539) (lf 16980484325)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1369129474381430800) (lf 1613973) (lf 7986798647)) (node (node (lf 396334361072549908) (lf 15435874383) (lf 396334361072549908) (lf 396334361072549908)) (lf 106115288703145) (lf 1826911) (lf 3219847)) (node (lf 53330676293657) (lf 1153027620231119024) (lf 57731273252903) (lf 3342667))) (node (node (node (lf 7379382255801213173892) (lf 1409180) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160359) (lf 7315497029) (lf 17114718443)) (node (node (lf 1243006692703223812) (lf 123157516910646) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12953460881) (lf 8191327264458147414166) (lf 16980599019)) (node (node (lf 7969822186296669536392) (lf 138553766936676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311925) (lf 123710025162911) (lf 3293455)) (node (lf 123705863905425) (lf 55530236715013) (lf 8781695141208057757862) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (lf 2617548835) (lf 125907840344261) (lf 7047274597)) (node (node (lf 112711552868493) (lf 1597596) (lf 112711552868493) (lf 112711552868493)) (lf 6789194545579406164104) (lf 1679557) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 1777753) (lf 2089211)) (node (lf 10671595675) (lf 35738356211743) (lf 9371954918371161129118) (lf 3277077))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 8486430125394151096454) (lf 15638241481)) (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 53331750395921) (lf 1153051262549885104)) (node (node (lf 47830433718291) (lf 1695939) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 15101272265) (lf 572024230805094462)) (node (lf 1302559) (lf 140200686117039) (lf 7181492323) (lf 3195179))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 5436088337) (lf 1695916) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 1761491) (lf 1859795)) (node (node (lf 118209782145171) (lf 123158724870216) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974287311014) (lf 16980336797) (lf 17249067261)) (node (lf 14966579355) (lf 35738289143840) (lf 128108474425541) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 1794253) (lf 15906480301)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 47834326425623) (lf 16577781975)) (node (node (lf 101715631349911) (lf 17047347326) (lf 101715631349911) (lf 101715631349911)) (lf 864792845495992472) (lf 53332690001951) (lf 3293443)) (node (lf 88521357631641) (lf 1597507) (lf 4353927054535982596166) (lf 3277139)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 29139809902627) (lf 125907571875973) (lf 7047274537)) (node (node (lf 918820095555379332) (lf 14362574934) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 15906480269) (lf 16040960233)) (node (node (lf 99516339658901) (lf 13893107776) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 5973401673) (lf 68727732019261)) (node (lf 14698143899) (lf 69823216672815) (lf 53332622901328) (lf 3277079))) (node (node (node (lf 9463472261) (lf 1597447) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 40136939708425) (lf 1049465172316979368)) (node (node (lf 1695889) (lf 123156577386536) (lf 1695889) (lf 1695889)) (lf 1062944631225090188) (lf 14027432137) (lf 1007715)) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 1008925627905540248) (lf 141304358985951)) (node (lf 2080595991) (lf 17114325175) (lf 15772459235) (lf 3309873))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 1639378441399517260)) (node (node (lf 11879456909) (lf 15436447846) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 14430134419) (lf 974951)) (node (node (lf 7896026205551489900678) (lf 139651399532616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1107989974220062870) (lf 16980385997) (lf 17249050849)) (node (lf 8191210140627843104918) (lf 141300197744825) (lf 1062977070778040484) (lf 3293511))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 468396903785332744) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 4353827965996922093590) (lf 2056315)) (node (node (lf 119309428007063) (lf 138552827412566) (lf 119309428007063) (lf 119309428007063)) (lf 12819194011) (lf 69825364418591) (lf 3211529)) (node (lf 123708011454623) (lf 811075) (lf 4353927053985891008550) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 1278087) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 253969) (lf 16912711804) (lf 253969) (lf 253969)) (lf 11745468587) (lf 778319) (lf 15906709713)) (node (node (lf 12147957909) (lf 126456722931776) (lf 12147957909) (lf 12147957909)) (lf 29140413874196) (lf 53332287234073) (lf 68727664902204)) (node (lf 10805813403) (lf 11732696719070564040734) (lf 53332220182560) (lf 3244321))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (lf 1026915284316102788) (lf 3837319128084159971336) (lf 8255283307)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 14027399313) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 15436636262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 531454995955236886) (lf 2056411) (lf 140204578693311)) (node (lf 6375858207) (lf 140200551833759) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 17046757502) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 745549) (lf 139104127639781)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 35737416622121) (lf 1728661) (lf 8523800663)) (node (node (lf 13745439023113) (lf 15034081376) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719529) (lf 2072733) (lf 3162371)) (node (lf 53330676293663) (lf 141300197695649) (lf 1892455) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 12214460470) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 135804250415255) (lf 8523833451)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16778772634) (lf 123710025195735) (lf 3211535)) (node (lf 106113677893777) (lf 1859779) (lf 131407143297191) (lf 3195245)))) (node (node (node (node (lf 106662426886276) (lf 1409159) (lf 106662426886276) (lf 106662426886276)) (lf 10773348927598900822020) (lf 98531217785703672605851654) (lf 128108608659625)) (node (node (lf 385031) (lf 100066832859176) (lf 385031) (lf 385031)) (lf 97318390292645) (lf 1827023) (lf 1153052362330144944)) (node (node (lf 12147925125) (lf 13423370312) (lf 12147925125) (lf 12147925125)) (lf 12349513876) (lf 14564384969) (lf 69827243663455)) (node (lf 10805813397) (lf 17114341567) (lf 1859683) (lf 3211559))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 25841275035683) (lf 119311039013063) (lf 15906726059)) (node (node (lf 2214731785) (lf 1409091) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 6107619411) (lf 2023651)) (node (node (lf 100615985504407) (lf 17047249022) (lf 100615985504407) (lf 100615985504407)) (lf 135802102669463) (lf 1843419) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 35738356260897) (lf 486445941139456068) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652230) (lf 876611) (lf 15906676941)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 118761350267028) (lf 7986667575)) (node (node (lf 396330512580509704) (lf 15436734566) (lf 396330512580509704) (lf 396330512580509704)) (lf 106115288703129) (lf 53332690034775) (lf 3227907)) (node (lf 53330676293649) (lf 1153027620231119008) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 7379454313395251101828) (lf 12080873524) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121808009) (lf 14027432133) (lf 16040943791)) (node (node (lf 1243022085866012676) (lf 125356540198966) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 7084346957107568115856) (lf 9076798002144061571222) (lf 16980599003)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 173727132655668) (lf 140202833862815) (lf 3326223)) (node (lf 123708011454617) (lf 55530505150469) (lf 9076843046387410583718) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p2468732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c446e8229063905c61c18941106a0df40b8876093631a0434286e511ea270446e8301136127061148117064126c641b837d062608344e6825f05111d7639c88a7033e1a14340808b050a242c30289ad129a252c1ad836111ea2374303830106fa25243ae86bf062608344e885ce8ebb26b44a6819f0d0a1a04045828512161ce4453836111ba0df41ad88f51296250441a873f070605c618081708e73067c340808b07ff183c4a542858c0a252c41b8943050a183c453428585f20d8c14289d70e720f8a142c3a507fd022e04589ad129a067c340894b138223d436e867d0d0a19c4142873f0dc625143ae88a7049217a44ea85a1025a25244348889021e0c8c1ba822f05391d7641b89430eba26c405d49d785f207ac1f149bd814e019c3ba880d0ed926c644489a1830e0dda4cbc11d06451d764a588f5128a0bec4d8890b134221a409689d5128a144c09680bd04c21b744a1891f1282247441a824d0496265c35c830909da26f400987570eb61d643ae876d0eee019c05381ad02c1268617d807306c226824cbc0bd128a250c48f8941106a04b42898335070e029c3ba87770eb21d743b6875b132e26f64eb89bd02b9275e4a1891f004605844dec1dd137a251a4cbc261106e247c48e883500ce004c0af80df01ee265c19149d58dba17a435b8336934320dc12f89a093a718a44a449a1851e0a1c4cd88c2850b1a14340894b0dba0e0c33888371286247c4c888a7050a2684199823d118622241d9822105de02ec145808501a601ac154836f034a041c00f49d18c8e1c624d0c83712861acc1d980bb05f626824e5c0d705152686461888904420214158877f8c8e1c42142c6710d02252c1c186851322229c349868f05091dae3e88691814e1dac3bf4285906e250c4618221056222241d98085017505c636e89a0811726b44a6819f0d02252c4e086850ce223740b8808b050a23d4180869106250a161be82848d230e0c47a8301106e250c1d9839f0176242c05e837d062a00a436e8941123a20d419a833301c20924126824b0026229c3ad86290eba25243bb87c90b42029c2f381310839022e0cf81710d1e1a4c34889c1135a2534340867d0d0a19c404549a1866a0f1c0d489a08e7307ec05d408b91ea2374180808b041a0c4c1be890b13a20f82045c8f511ba252c36e88371286022c45382490bd21abc065890b0e72230a065c37d0e29022e47a86dd106e250c31489490b4217a4065823d050e230c39c8367118620dc4a1808b017622240f889c3810a0372045c8c3106e250c48f8377056206340c784750116007a39cc37705620f840dd80cd0175032e46188371286247c06580bb0e7201bc00f818d06ed1ce641b807d005e0ac2065c0cb056105c646e89c111ea26b44a6819f0d02252c34286710e7205c439f473986021b7441b894307060ecc1cf80bb12160df44c88333066a229c1898315078e08f417d820d02aa0a2c039886882e323744e088f5060226b44a6819f0d02252c34288370d7e1ce44e581d113a2242c1be83130796083416a89c3114e097c145828902e20d9a4e1c20d042e25244e188c293a320dc4a18377111206ec0fb80ba939723744e5837d1186242c4e7c2f307c1272e47a86dd0ce21c5435785e9047a092445389cd07c223d446e83010626272c38c49cd85de230a4e5c20d106e250c32388c305de1a9c144828b01ae0d9c0b580bb039e061c44447178c8e1c5a4e4c2490665271e106831287ff0d8c1d482f9017601cc1ff49c58cc208bc2e749918dba26424e1c6610b9d270637283af0e7d26fe10b8312937b14fc2a48474937707741e349b9821e0c7a4dbc085056126d63ac89b38fea193a4d8c35d07b908de00b8236935f004c053875b101e1dda3b0c3af11e91d7e00987610ebd26b638d8665118526ae18083149353048c19a49a786020c5a4d2c0f70645267600984630ebe202c3eb419f833e230a1ffc25f051d0a9e25c82fb0d49067e4a1891f07fe19543338475033e0a844d2419f8e821cec36586e507fe19944a6866112921b844a1891f0caa199c23a86e3128a269c352862f0d961b9447a86470dc2252c30383b10b421b8c4a285c1041a067c142c39f1215067e3238383106e250c4a08835133a26941be82a7111223741d9831d064602ec142819f01b9269e47a86470cca25344a583b11286247c32a866708ea0e0c41b8941106a1a5c4d282a5073e242c4ce837d111223741d9831d064602ec12f810f01ae0a2c1b549a59112062c1bc499d8e261acc4ce43ff8e820ec41ff499d934204c419a43ff8e761b844a586e511ea1d0437186cb106e250c4ce83ff13470ecc05d49a186660f141e38249049a03144cfc0a705b61dd440687a887ff23d44a283831282247441a80bd05ea1a8c34f84a3097218144a389890e3625344cf86af0de61bd41cf890b06660cd44c68249049a092c09788a7014e18a43bb89490eba1d6c3ea801308c6192c1ff85be933f0ccc19a8249114e18a44a485a10d7613942c7499d906e250c18088dd076602ec17a86a30d3e0344158899b844208bc317499986de0ab24cbc227003d26563118257051d264e14e847188e2007a4c8c2490bd21adc199498f8dbe04b428684ee931b04c42b38387131713b435c8334931326242858515128926264b4850f128d261e285851910dd) (ReplayFast.packedGroup 6 0x2e062e086b7062d0b8e17a82e30175270e03a89c28fab118c33b87d5101e1ffa59dc0f7167528de45e8359064e1bac0a18a3696ff1bac0a4834896fb14dc299873e96f7122c24682ac96f3013c02888570dca0d3a5bbc0210ebd2dd60a184fc96e7013c028834496e31c2414c837496df19f439e4b6d8de21c425b5c85b042e21ca5b4c6c30ba52d9e33085d496cb1c2431f8374934326845954b6383260dda5b0c39f0e812d2e5a5833496bf15bc2b589d693431c1c1cf89a114d12d762d6861b0b992bee57d897296b71d34340869e96ab2d540534b598482082a5abc6f10d75078605381e116ab1dd4406879496a7198411285d496a30e0c19a4503893e126c2ce44fd89fa1b042814b4f8492257a3cdc80f0f352d3637384230a052d2e091817a96931d643e04b47824601540bc4b458c3a17325a1c39515032a04053477b900a1dea5a0c32f09dd2cfe27485ea967b0da41ed4b3b841a269a4dac6cd13692ce610b88cc966f0c044e44b358a6e2cce29c837696631b4436988fa938712dc4e14b2f86020cca596c08503492c6e1c18af110ae2802585cb0b16352cae1cf83e09653188434086a4964f07441f04b25860226fa591c055089d26a61c189a8964316b42e74b1f827a13fa58ec14309fd28ae1a48347027e28aa58dc6a50d4e122c31e8474963319c439345358a6a14cc27d4aad8d9a2ab258bc12309d92c562438481088d0d361c1812306992c4e1d183a101752c46250849f11f222ac4af8741161f0e0c4e44b0d8d8a1cea1ffc3ff0c3218344594b0b87e20fcc22343ff87fe229a4fbc81b0c3220da3a1c2f713ed0ed61da83b701751d063a186bd0e812c26250849b0d492c1e12a868b0bf52c1652783129607189c2e64b018de21c5257fc5ad15d12bf6091855d09fd2bee33082b095f316b42d7868c95ef190414e4af5949e0c52579c4bf0abe13aa578c6f10e512bbe406875700251f1640587c495db0e0c1994aeb80f20a3a3b8c80b0ee12ba637086810bf127ee1ab89fa95cf140428184cd0b0d2b96246808e95c71ea416d4ae186ba0c9256fc37d12351f763ee846295bb08f41a74adb853a0dea56cc301066d2b5e254843693fb0d2c1a482cd13f92b563848a8a95a71b1c3014ad18d7a0d1a567c07908992b362d385a913392b2e0948125135d2b2610b89a6958f04b436f8334958b106c2f54ac385e20b8405d47778eee029a560c5a10bcd2afe08b831e957b047418f4abb827a03d255cc257068d2ade1178322956b186c2e749b58da624123ebc7d708c51f4e23189b50fa52ace0a185009563050c1a44aaf80c6058a556c6cf13052aae10683169553059414347d98c5a1a9a3b2c4630eca1f62553c23d0bd52a9604682b0954709242f54aa180c6146c0af4a9f85320aba54ec5ad0dce108c30e85fe93931b744e44a9b808e012419b4a998dae2a5e3788a38952b170435787129527182c124826c95230dd41b9870b151f070c0c94a8d8492184413746ff8e36121c37f4a8b87320dda544c0ef150f14e40c94a8583f60bdc1b183e29507029c1cb8a818ef620143de4781802603f43ab880d0f0129fe2d6840b0c3a174253ec22b082a174253dc14109fd29e61cf873c94ef15dc53ac4cd09f529ce09f80ba94e30b9c05d4a6f8ca216bc2e64a6d822a137a535c071081a113250ac6fb142929a617e82e901751d663ac87d308c5299e0a184230a0129962d085c094c7203c3ad4a61885218942124a5f86ee14f43a24a5d8de21c4a52dc42314221b1c2ff4a59818202fc1e44a578c6618e42df4a55838e14f42c3472d886a030c219472b8e5a1aa43954a538d5a1acc3944a518c8e0ab2527c6b30e29293652180bb1497061c1d6837694870a5c5214a0b86ba282a524c40b0b9927063a489c0948f06244ef4a458faa118a521c3ab06e92906110831c947f061c0e749a38762268a51ec7010e0e261251dc187075a283a500c39b140128e62b28728946f22ec51688bc944706ec1bb8379037e288a51ac3af069128ce12983ab068928c6295811102f11bfe37e86ff08e928be1d383a9017528b61cc83489457094c05d4a2986fa21da513c37d11a1289617782250521288e16480ba9443131c3718500943f16b42e64a1d8cd6173a50dc6cf0da222cc21188ac94330e243934a1784ae0a3250ac6810e791f3640287cc94271c1c1bd4a1188461b9c2804a0f8692283635e837694170bac11082909413102c2e84a07874a1b9439e4a058b42181c2e14a03803e0fc41f9844c891f0aa4155848f011d28061ce80ba93f7094c4fd49ff858a27f60df80ba93f70e841a249f985ca094c14749f785ca02ea4fac23b052127ce1cf837693e307fc0bc49e18d8e278426f49ef8dc613fa3c9c80f0f2527b608589de93d7040c18f49e98c5a0bbc14549e785de0be445e49e5844a18ac14549e38a5604140be47a7901e1e9a4f0c105003d277e26580f493bb24540ff897293a7274c45349db86be0d8445049d9838e064a4ebc0a708c61ddc40787d493a3131c4e6c3f909bd134e36384d30ba1270637d871a9363131c28049ad82160c7a4a5c1c301e2052a3b0c5650b211d762ae87248e7309242f442858cc20bd415880d10d4d067e289894482e3131c27d408b8116067c340894b0c0e25244d6894d0d0a0a14485875d0e72229c30289b10e7e)) (q (ReplayFast.packedGroup 6 0x1140b04c3386a20c7a2b1c5630b2130c60ec8162985f07746154c2d87ea0fdc3644c2b8926125c2ca4c2992e608bc4654c278ea21d1c48d4c2585b207641e44a6394c604da611c1ab035a1ca2610cb5503c9307e24c84970e492e261f68b88983722ac60d4c1d845a0c9260dc019003a200a581c4a30b29101e2038b02968b101c5a24b49969210025f8c90f17e12f9e00c8be6981b30342804c1987160e343b34c178b42182c2e04c1589561d643ef4bf391c22fca609c0f70246057a608c1dd1121303e47c8019003a2292606c1490b0e13ea605c2cd04b93026117831c980f0fe42e14c05895212945fe4a398dae28e2601c7670f96107a600c6dd0492182c5ffc5a10bd52ff62b0856913ad2fee02e8bf983b6058a569cad30a092fde02b826e97eb231c3318beb80322faa5f9c01d003220ba5f8c01d0032221a5f7c0a7100e19da5f6c41909f92fae00e87fc97d31b1c27d4be7803a20325f2c59f0d752f861228be097c7157439f4be184822b2a5efc4950ed610825eec6e10d0e17e25edc1c301e205425ecc92d12aa21144d74bd787ce1fbc4d74bd5820a04ec09c8177146601cc05d42e187320d645e983db05c22b0c09f8bd097a70bac1b183da97a30d141a486e904b92f3e5b8801c979b255c28c886c97972cd42aa8189003a1c241bb4bbb9776255a5e4c9430a2a255a5e3c8130a26205a5e2c39f073a161a5e1c8790a3225e25e0c01f0a32204a5dfc98712d2144c4384bbd92f2142c4b84bbb8a16254a5dcc8790a36253a0cfcbb9033e21a25dcc50f0a3621ba5dbcbb510e2146c4a34bb58a3214544344bb389fa13fc3738426976316bc3644a13875e284a5d7c075096e037255dc10515752eb60c5870b15152eae18183050ebd2ea6385818f15152e9e35f834e974b1c2c2378376810310542ea85d300821b1c040844509bd2a5e1d78a618e0e0dd2522c06b01b9288e38389f293430b84178893a927f15842b287dd0eca1de43b485a50d7504e62658139031a03d249dca010176061c1b949378d8a137a499c18102ee14840a8492f90f6085c449460186020cd22fec5fd0d7e1802237c19108dd24ae1c1839f152e259a493c2970fe602ea492c03b011d247e577875f0f321f5c325821c92130ab415486550cc2006411c48f3921e0a6400c890f0532007444348db8e9a2682460c0b11445007e423801e90cf214c46d48139026219a452c8271181221e41588a4905f208c4434817908620ba407c84f101d203640b880c9017212c405480590ae2012401c81b10051ff640f87fc8fef20dc3fb4833893a298223ac83f08e91fbe41e87ee8f7f010c3df43f380a60fca1f3c83107cd097e028825e885312742144425893a1092213c49d084d1fce41f87f288431254210441f892a107a20ec495083910861f58420883f0fac20f441d87d6107223ac83308e9006600c8474803b007423a401f925e007a46dc93b003d219e433801e918323cc00f48a59212007a443c8db003d20be495801e901f24dc00f480d910e007a405c933003d201649f801e9007229400f47fd9182007a3fbc91f003d1fce493801e8fdf249400f47bf905e007a237c46f003d0fce1f9801e87cf0f9c00f43f587ea007a1f8c3f1003d0fde1fb801e8ed31efc3b447b78f7e1eda3d8c7bf0f611e963df87a48f231efc3c847898f7e1e223b9c7bf0ee5118e3f78462814f1fbc05340138fde004a3f0c7ef0fc11f3e3f787ce8ec720143b147e9900a200a262c80b09891e8640587a08f1b202c3c6478590161e123e5c80b0f951f9e4078a448eb7203c3ad47e5901e1fda3e1c80f0f851ece40787b28f07203c3c14775901a1dd23edc80d0ff916ae3f985aa898b1f94262477d8fd213123bcc7e70989118e3ed8462814f1df405347758eea029a3b3c779014d004e3b380128ec71d8c00947698ed2004a515c35b14552c2e5848b0a9597011c565498d8dbe26323eac4990fa92b361f78acc8dff0fc437f4a5f8e16297a511c0b7144527861fb89e0937b01144de4a5b8dce296a583c6e1160d29ae2958a6a953f196c54f4a658c0e2992530c3f314c128963148a2493f30d5c4fc424f8092093a099c047026509460248250898b0fb426245ab87de16aa33cc4990cf112ae24984aa8cef126433b4575892e15d22b8c4970ae115ce24b857288070fa4201440187d21002033c04500cd019602280648843012c210441f8096107a20ec04b083912b624984ac826f011c09b4135808e04d257cc4a115f12e5e1d78b9680ff013403f407b809a01ea03ec04d00f9020602680808977126c25d414d809e05320a8c04f02a1052e027814a829f013c0a7425f858e097a12ec05104b9096e028825a9747014412f4587893e161a20bc3f1082d16ce1fb85b28b13127c2c44585893e1612214c3f3085110961f984248d1b1284346442787e6109a57bc2cb15ed2a260cd8a8894ab127c52a494b809e252a5d0c3a50e9a0f8a5cfc5a10bd12e76354871497371b9c21185f8973304b42764acf88462b3a3bdc77b014d298e0098a630f152e5e3728b958e0e1d125c9c305060608543af4a8195020e4a5c8c12d066d2e3e35f85d28eb71d6c0094b8d80d60a1a5c5c24904dd2e261f786ba93ff15743a240d981b227fa5c3c6c30bf52e1635b85c09707051c1a44757802608743ab880d0f31) (ReplayFast.packedGroup 6 0x14ec2c34ba58322005c2398ba51b4e0de2677ccef09dd376e35f85ce9bb30e641a34b8d84462e326ebc6eb15a932f62b285611979375608d8109105d374e20a85d30b5e150c2a980189ba3195c38d4dcf93f2094c1728dcf00660a22212c0530849373e056807d13f12ffe12983ab068d18263048bfe9b9b133c0a385049b9712a40ef8596958b18242d08ac49b9312a421c4dc787f60ff44ce4dc58aca28e435884ea83930d2c0e483469b8721dc42f837d10c5370637887249b7f1a7c352848301b612ea6dec707075e1cf26ddc73d0e7607342c24db9844e0fd26dbc4df090e105a6dac04f00a20d2a509cad5142536ce176806b1b2b088c1484c85990a13ba56ac0f11b290bde1cc8349068e094c6d482eb05ee02ec49d81c315aa0a726d8c6d5071619d43934daf84560a426d6caf70e8936ae38083769b5335641ed4da785920a726d2c39907b9368e1d38da18d0a1cf26cfc6d918921ddc2b487289b3b128424f873a9b3718f43464d9980f20a425b4c07705211bfe32e86ff16d21c6a6cbc1dd1b1536560e1814c888717ec22186029b2703ec02c81629b2316c433d86029b1f17c4213428d851203541464be78b5a08ac1f985fe911b22345f34d8d88361b5c2b285e70d5e1c926c5c0630a2e058a6c4c7010e16314a635c7050dc631aa586c49d093e12843718b0d0a09361e1af89ea9b0b007400c81209a6f34dc19b4d838e9a0e941ee4d81842e0c1407c83169aff1bcc3248712990315842c847798fae1de437b86ba8b47168c6404d7d8276278a6bdc1430dd614844d8468b8dc21a2a539c6e914e535e657787c108011a2e34583a70e79285e1ad8a169aef18b411e828a9aeb0d6c09f817e9ae70d6c4ca4d71830206f40be4d6f856e165c2c880c9036e1d9a6b6c57b0dc613ea6b5c2b9056a17a250ac7470dc228526b4c6b7137d359e18986b70b853596109875e9ac7085c16d4c938c36324a6acc1f71ab1358633d85b11735357e17c835d0511357633d85b10bf5356e1778aa49ab307a405d4a198de228626abc5ad0cc208942e74d558b3e174a57fc61b15fd32c62118cb09aa715ec3a5873a9aa31a04370873b039a1cf26a7c0c3017e16526a6cc8509d5352e20d84ea9a930c041894d4785de1a7a6a2c2070625350e1c28387133d350607d80f90eb534fe1808ac69a7b106c2784d3b83b6058269cc245048226ba69bc26502bd34d665787769a671ae42774c7d98fa0582698c387070a09bc138821904220b6456587771a5f32bc19b4d2d849234ae1c486d9165d34961808d25078934a636084de9a4f1bd438a4d258666098c1894d23870607441ed4d21878a0f2c667838503be275a68fc2d903be0f2a68ec319062603ec5d54d1b8eee1d9c3ad8bab01f20c5268ccb850625345e68185be9a2b036c2244d13842e1712688c0f70631343e1c5838d13ad2e4e18c8b9306290d361e3834d02c1343607b8cba9a1703840994d09883610da683c78d026534162ae81709a071abc3884d0180c60c0436e8249151a0cdc10a820f159533fe015878099fb15942b38a8299f71abc38a4cf9841a0c8a5bfc4fd15ce07345bf4cf7883617b2679c6f719e533d61fe8baa99e71be44eb4cf1824613f2677c6b50bcd33b62d886c8806b045426f803502f933ae37c872499d310345364ce7825a143456386b909d9305e10b8c1699cb13b43588a3899c710642784ce18836179a66fc7690f8d33760ee83c899b7105401e85d49547106c5514cd98cba1c6c37f86c30b99335e118847099ab048c2ae8bb299a708a45704cd18a56137a667c387199b075c1e34ccb866e0ccc3b181b30f1e04d2664c75b0f921072663c2c70539331610d83169987219c660c18906ed32fe36c8cbe94e30bec5384cbf86020e2419a4cbd883a1f2c3eb476b8bd2179c123876a9977057457e85908ed71dac20e4cb9890e24da65bc6b30e4d29ce1ac8b13068e0d2412c8a72996b0d541a54cb3897e13044ce4cb18dd6050c4d841278256049c4d74caf860e0c243ad4cad825a0ce2551c61115461adc4e44aa38dba2a8a655c117064517462058ca70ba132a62bd8170994f1b1c26f46898d121cf2652c24904e1328e3788ca187121b643944c9f8dae15943924c9d85e60f9264dc2cf04b5326611987fc992f051c2678a10992b041c19146398c721aea649c5ad1389324617889b6991f06a40da8590991b0e0c4e74c8b857e0ae41364c89843e09ba643c2b90fa9321635a85ea98c72bbc6314c838cfa1c0c39d4c818fae16943af4c7f902a22144eb4c7d865e09c262cc2d707160f123d7c777014e1d6c3d782dd18b1118e32684630ff531ee062816298f3215449e89d698ef0b640ec83ca98eb0754094816098e7018c21b4c718926125c2c74c6f82ae09ba636ca9b1049311e2d28c4698d713343644c698eea319e3d482dc98cb0ccc5f0833498c71e6410f4c6183b21d9a62fc41d0bd5317602b821904e5316e044804098b309cc103827098af0afc1384c558dca0d441d2834698a7258c00c801d10cd314607b8bfa989f0fe42e94bf58cca2fd2626c6650cba2332625c1dd079531261c8838f0eed2e0610b8b80988f08442e04c4586a20c72621c1d5188306cc0ae4c3180ba30c261fc20d04d930f6136802504e130ee0838119102530e6031826e986f16a42f54c35808e))) (q (q (ReplayFast.packedGroup 6 0x2dd633088c696c32dd45dd4a0b842e09ba16dcd9710d90a96576837484f31d345b04199854222ac463846b0cca37dc13c8a0b11f219844ad82a512be191c532820d03320b6c732890e891f06243f942db85de128424d82db0d49066615088ab118e0bbc10682a904f202bc34a828b005e123c73088e11abe39b40cc832294170a944af866112b60bbc3238a0b0d2a39343898a65041a0a241ab8353121e0df44704e4d893e12843788b9712cd36961068a6494170bbc24d84a10d4a39cc3168713015e282c470822106a60c94143803100fa043c2474a0b86fa243c1ab8da484f3231c330846b0cca37dc45582ef0c8e126c2508a0b0d4a188c13b895f1ce2238472682789ce71bbc3788c3b12cd09f61d2874084f30bbc250849b0d4a09dc13c827d047a127c47c8b2f07061d044b38cc707ba243a738c2ef0942126c352827704f20c72737c9530dd605c2505c8ab118e0a847308a0b11c109f636786d304f9282e34a82ef044211ac05b80af055239bc2478017005e064c5058e6c9cdf08844cb4e6d817202dc1bc83730e0e0ee4520c35314813986323846b118e19946fb8e610e9a0b144874b0981c20cda13ec95f04ae23e213cc27d04f22c225cac3831729399e4ab89bb10d9367631482291abd30ee3728d9c8cdf1c741dc42a188d611b45fa82a0854b188c6f342a1918e258c32382a10cde2c24152874d1cc10a964b182a50c8e243c72e87188cdf258c330895b05420a94337864708d611b424f846509421a5472688f91cce243c16d88ab0492305c4708cc712ce1c1c3a08d9d07061b8c198832312a604b461d888c9cd70c8c0858e69823e1fca16dc6dd0c0a16844918491093e1284130862d128616fc1fd8e5d0e2629746bf86b30dea259c3ee87410f620e0c19983c7078a0ad406282da9ccf191c34a8e659cc22d8624f84a116c1398e1848e5b824a0cda726c95b093e12845cb8967198e243c6d2835106ae238460b88aa998f397452e466f92be331c4ad89630c8e127c250866f172e3982663c46d0cc2186c6638de68cdf23e44b1895f0c8e11b423285b50cde0a941508e5b1156188c250849b0d4a3934730cb6d12cd39366f3823d0da6127c25087070e9a1b843a2890f0706393472fc7131cbb11ac236846506fa23844cb888c9cb7257c4b186470172098412d8de70d2a2db44b38e598e0e395e3708d9c95a71b9c5694e5583922ffc05d4e5391ce185444e4e5185c6199c1564e4f86fa2bd2726c6b306650ce64bd821711d10cc619c86ad0661392e16a83c49c931b5c4714e478d6e1aac1994afd95fa1ca2722c37d0da63492721c37d11dd39061c183c49c7f0ab41548647041a170271ec37d14b90b161be871881ab071406c82c5017603540bc818106762f6a71cce39079138ee1be83c49c7307741e28a2910bd242615686671211066e0cd84de9c6f103408d84de9c6b122c38d4ad780c22b5a719c6110492106c36f850f139217ac2f686b50e4613aa6a0cdeb02be35043bb4e1d863e046470e4a61873e2982718c39b06e5120e35284830d3d38be3a6867d0e8138b604482b09c571ca416087249c53029c4034e2187363882713c039034938961f283df05fa28ba5b7c70316dd388e41388f91c36388c45d82f30caa0a6415680851275388e70d80ad104e23e43848a011c430a6c1ba4e1f8ca2173a70dc5551c35387608388a49c3715146074e19852e0aa270bc70b1c2b062c1bb4e138ca61c6a58fc4cf163d384610b891e9c1f07742c84e0d81c204da705c77b0f1e04da704c97f071223fa68ec37d1a39381e35983129c0b192c38c4e03842a083c3af468b8dc217f42fc86c3140e1a2c12d4e0186b20d225aacb5503c537fe09684209bfb08b44334df994a62722698c2490dba018c6988df89bf70c0436e8249066d37e612486dd00c6272419c8a8d04e20c1c10c82d905ae2b2a6fbc6670caa314a6fac2990caa19ec3224df38d8e17326f8cca70b9937be524840b0a56329a6f6c36300e605da49fcb89127d37ae02e8d3a9b9f017c6e74bd580362f5265ec3eb1979299e3758a66974b006c5d24de980a2014c2fe4de7893a12842fe493f892e24fa6b7cc2b1add34d60228d349b9f145c56b4dc787d2371a602c4971809371636b8dc499fb125c67e498b8dbe262a69cc0491a71339e36f8ce6995b1b7c6564127808e049a5afc49716bd310e28c8c4297ab0d6c5ea4bd78f7e2f5a5fec49717f933be36d8cee997b125c65e42f786ae0bda6abc61b1aad35e61f48d7899670fb46594c7992ca31e263fc88b18fd30363758c0c93fb36d44fe4a678a4a299a5f3c61f17cd37361ab8dce9ab7199c6ad4ba58e162e925c6c2ed1719368e3a68da29aa71b8c6a94ab38dd62aca55ac5ad15692d162d68b44880f197c2034bdf80962f7a55dc4cf1575230605588c09b1f1bac6e64d618c4235825aec65d16b930ee0878c3a97bb16c45ee4beb918e2faa09cc105027136260288d8e924b1c246c4483389122492214c0531065109e029842885a3014c21342c98d7a1afc16482d10c89369e4b380191b4d34d602e80571a6918ee35d85e90c7619e26f2c113044e0c8203fc0d300fd378e14c83789bc3035c03d4ddf8816137a6eec3fd0436170a6d3c967003a201229dc083002e00cc14f837701ba065c0c944f589f213d422441cd839a) (ReplayFast.packedGroup 6 0x275c57f864b12b524ae08e8715149e1bbc0c48cc11352277a0b3c3bb08d611b424f84650942231c383888d172e397408e831f045a0dac3f984cb031203d41bc816705460692247c2a306f10bfe4b3858b0c0a18a4311862d12b6257c4a18bc90d9e0bfc47c848f118e1ebe1108e5c891f333c6bf85a1124620ec24887190e2a372c32586f513ae35ac69042ff893e12845cb42db849230fa13ec58b04f21c341dd8199093a126c24f84a10e3a1d54351827d0a0e2f245dd8bcd09fa18843168b610246257c45588f907120a86124833084fb18141dd80b9015e09f44ad86290c4e186c45582ff1286266c235846d08ca223419180f7021e0b6a13ec2d508d611b423288c705de22ac580888d04fa077c1e4838307120c3447c82a110da26945fd427d88da11ac232888d118e0b5413e83c90706265c186c29f045a123c1b942a186aa26e213ec6f10d9a248c41d8491077e07745788a390e4e15842c68b6d0c9619245fe87d71b62322c15f87cb0ee2108410c85bd04e210cc03242798c0a066424d84a1121e09e445586290c4618b417c895b12be250c351874d0ea61d444b389571792258c2d088ab121e11ac236846504fa0a844708ddd118e223418687f30d33088c716430d8d9e248c41d80df061a0c5c109875b0de220ec2488b6d0c96192449f8af11c5616442c781ab018e1dda186c6f1093a127c18088f906ae363c5ba895285430d7415089ad1cd109f613e88aa85430d744d68ae1044e1fca13ec0f70de21684367890f124620ec2488b6d0e2a192c32488c704fa23846ee830d06221aec50280e5127e2bc471585910b1e06ac063842d1cea31242f5824b0eb509f61108ae084f3243c0cc849b094209e46af895684f3243c0cc849b094209e4150896284f3162c13e88f90da6243c302827912ce1bc44958ad310da2f34576812d0c0a243c13e88f90da609e44b386f115a621b42c58bcd15da254c63487270d322cbc47087af0cea0ae44af82710c42018c4a147af8252181449184911a6a09bc1068c43064631443d74c6995a621b413e88f90c0a243c369827912ce1bc42c58bcd15da04a441d8491071e3504137826d00ba31a26a0c605121e09e44b386f115da0e3c0948c430f5e076c02e8c7d1a4703242cb47af824a04a430289231076124456582110f5e256c03186271285310e41d8491005230f45fd8c6895db248c41d8491066e0cc46f5838f0722367c69a8caf04de00a40af4ad3921e09f447c8ad312a6310c57688e098871b4c24e849f06020cdc091852109f92b4e4878e5f04f2259c37886050da6142c51c838f18862384180833715a6257c71989430c4e256c2d086bb09cf139c2f54ad382a61814369861b0c42256c569894298870d7c6914ad38de220ec24883011592282c19b805b00c203846cf878301f924ae487827d11f2162c3028e5f04f2259c37886d3124620ec11e8241049209144af861b0c42256c4a18bc9125623845648ad310da310c4a98a390aca0cbc27686b5098237743c04c43893a127c3738b778a4205c2569cac9048a09241208923107612440318d8101f631d43b48d391a821f446ff8ad69257162c5e489430936066425086a304f2259c47c86d3124620ec248846b08da11945698aed10da31d462186c10d7a1b9c4a9852f0aca24ac09683771bd613b4446819b0ece13045bb8416988723e4369849d08d611b423284a10c061b0c36388c71886254c49583771cd622340c48e6e9887127405b849f0a0a252c0a58377079e26b2576c35f063a361c3f9822d118d2b4e378892310761274248846b016e128402d806300c221b46cf835f195e1d6c69180df12a61a6437383830c060f6c36181f316c51a6624e849f09422724199833512be08f40918ad284fb243c193869910da39646fb89571cca254c368827d12ce159473988e115da1d444b18e4d153238ac62180f90aca1814491883b1cf2025c02e81db072616543dd80c91c0609ca73cc5651cea39de0ea85909ceb20ec2488a80988720ec2488bfb18862a0213ec49f09421d3413e4e7388d611b4232888d1ce304746194e658c0a243c34c886d1bee39944ab4e6f845a1fca732c6eb1cb2243c0cc892310761274248849b093e128426381710a0a147c091894300c639944b18aa101ee37ac0b081d51866238407c80fb1cbe1a8c3a689670f5e2c041888273056a09ba732c19909361284150c7510541396624e849f0a0e144c7374df7893606642508d5e8d33066424d84a10d32357e3a982a08d33066424d84a105422d844ab83590d321d343a8896712c6331c4a98d238de22dd2663c3590dd630ee0a18a2c96eb159451c8d230b212d8624e849f0a0e2d82576c19909361284150ce5f0d4506665ba88c703323994487895b1abe1a54150864708d619946fb8c3b15da257a61dce71041a39646638966961b127424f84a10d961b3436786d30da2259c4af88f912a61d0461d8b0d0d860d043014e718c0a39b668185c09ccb11ac2368bf50c8e357c34a8e6512c539863238b6c9abf191c6af8e610e9a1d444b38b6d12c5398624d84a10d4a397e17988c69abf06645ba895b04c20a84323846b0172127c25088c70cca37dc6af896715da257c6f38b9704b52bb64878a65041a1b3c72f86b30dde393447c837504922bb26afc64708d6231c3328b6d1bed)) (q (ReplayFast.packedGroup 6 0xd36366891b12f207740a98bc30da225c455689b50d961e1c4a7861900c605840918899161a155c20c875512b610dc1e5834d09460b542f885f70d491e1e36686d112e22ab421189b50d96131c3c34c43809e014c2804c3f876a1cfc39e85830d0a02ea5f4c3af12ad15464bc855111312f560d98160979f0adc68d4b7f841a2dfa5e6c23d07060d125e5c6810bf52f262a98bf09777223c36d889496732ce444d4b958d8e13542e94b7f8c8e173a057c0af1ca92d860578e508e8702bc3a14909815e242206ac0af01a92d3e0578e24963702bc6d44b13815e374a37fc0af0dfd2c460578d8485ef02bc17b4b0d815e2dfa576c0af1ab12b9e0578cd894e702bc5394a71815e29c200cc0af00310076057801c95c702bc5e54ae1815e2f3a56fc0af17a92b0e0578ac2934302bc4d0493b815e24ea170c0af05c12b4e0578b1281b302bc06c43b5815e0ed24d1c0af134528be0578a2e91b702bc46d4ab1815e2c6a515c0af14550b8e05782e293fb02bc4fe4a69815e2b9a52cc0af14d129360578a4c940302bc50040bb815e02ea4d7c5ad0cc229224d4c98106fa245a4cdce431205259e52a84fe8337131c0cd4963944e22f2209c66d08251026036840909621142209c231082617524afc89706fa220a4adcadf1309255e0578b35003a006423a8c2c92a702bc5b88bcf003230b24a1c5570f2a0a6443e49278426247a491c883117a15142aa8bf1121f16c43848df491f3034c03d48e188e6150c3f948c7989a198446848ab8e122604468886d8b6237d241fc9031077155c44047f3912e1ebe2aa854518a51e562ab85430aa622323c3c1710a6630321c0c7b7070118ee0f98bd28b370d5c6ec457181f203ec3b444a1840e26ba24fc6ef0e2912763b1878701fd126e1af8abe88db0d1c6eb834488d707cc1ed4465898e045c26f430d846609e626583f48417044c19241998b4a082a05bc12309e102be13c80b70942126c0cc80af0d3a1a8424e88c712ae21b44b182d508d611b424f846509420bcc177890f0eaa3374625838306fa23844468b97061a15b61b5831c8a071b14282427984f21276235846d08ca15344464279918e02bc0cc849b09421a8434e80b704f223e44b182d505e60bbc48787551156127447082ef11560b54235846d08ca22340878ab712b633e430a8a9304da257c11e8de6893b0df471d849d164a35244ad820d1bb5127624f84a11729124609d834a84f3127c2508b971cbe1d520cec19d06f1078e35785e883471bac55840b98e021c6a057c0af12c602de236846b08ca155c446406580ca1dc43b340af84f202bc470837d173a18141be80b712ae127c2508af50e321c545808a4f0dde1ac437a86f31c9a259c18988f9199e02e41c183850e8a1b84371895f12a62eec31d832f049213bc455841b0c5a250a05cc02906fa248c41d8491165e18044d4820701c2247a057c2790172255c05788f9016e127446381e30345127624f84a107060e244b3874b0e81078e35986ef0de21ebc4b3874b1cae2c420d1c46d08d6119413c80b9015e23e44468aed156e256c38881e30c96068a0f1c0b912ae11b4235846504f22b8405780b7111a2c3457683bb0332126c25081e30792074424e8af112ce1d2c38386a30a06395c177856d06d5127647c83bb0f5e22ac1b5849d12a615ac4b3874b0e0e140c72b856d8a5a266c191449d893a127c250852309fa048c198823d0492257c37382db97d2180a0f1c2790172255c57080af11f202dc236846b08ca223458681e308c20eec0cc883b093a124424d849f09420b54351874b12ce1ca4393856b0572254c3d788ab06d60b6429180a709fa201c09182a10ced078e0cc849b0942078c1e482d50d461d2c4b3856d0e51068e4ab846d08d611944468b0d15c206644918491093612840d180a1012e078c1e482d50d461d2c4b387290e4e06d43198c8706621d641248ae283c7308c0d481d312ce0cc4436874b0e0e0d8472b8b4f1155068e4ab846d08d611944468b0d15c218140cc849b0942068c0f189670e961c1c3518e5705de257c45582db0645078e1e4892309221ca439386330eb21d943ca87ed0ae2166c04c82bf195a078a2cdc3c9124620ec24887d513ae29640ec886d06c2329445541a392ae2b843028199124620ec248849b09420b54351874b12ce1ca439386330572321c4eb876505b2032406087ed115615c4316836109c2250c0cf8d08816f2b4c5808966815f02e44ab8199107e11ac05b80af08da1194463888d161a166c18d81070232249c0d182ae8b370c8c586822d0fe606242cd837906e61b1419d80f48b37066424d84a10b352c36576831e8b370a7c15186a30b360692576c10702321fca570c6cd161a1d2c4b34ad38332126c24f84a10e961a8c3a0827d85aa390205cc49f094209f44b38b9701710bfe08b816786aa0c7a05cc60504f223e42c5827d12ce0bfc0b388ab01722b4c6558e6695a7333c36989670b16127c2508383070a1c1c3a286e10dc6257c4a98bbb049218ee41d84910e2a293c35786b1066e17ac31d84e910121644495c1df0d2102e62c5870d08d611942ad827911f21b4c13e896705fe059c455883f017202dc057846d12561c6438a8a4f0dde1bd437989a907060dd414e822d124d26a666789231076127424883c7078a27240ef82d712be) (q (ReplayFast.packedGroup 6 0x1b4c36886cd0d5a1c5c628891111de24540a1821712a60c4c477870712be258c1d78b791d423364443495398a2357c4da86fb0da2244436988ef02861b2c2638c4309fe16042a983af12a628da661c70706fa330a684c10d0e5d314638b89b50da6285462886a90e2a342250ac70d0da620fc50a89b4992f108c6bd4a6781ae1a82204c1430846299c64b861d153a2d345ee84cd00a209642c183f50176102400c4cc392be258c42983af198633665268737821a01a4397c1f102f11c5e6af89b50da61b44365871712221cbc47747178e2e16b451e472f898e29b42d681431af613fc36487030e5e1cdc74e8ea68e2f26d436886cf1c8233646cf871712dd39061be85f112dd357e130834d1abe2dae5b5834d0da621844da86ad062628545144d5f84c20c2c1b68d5e973b2e7443b4d5f869a1b4c43086d110de26d4365868115fe39ac51a4a3d947a26d25bfc22311a526d65bf86cd069a21e43688971136a050c365835914592dfe5bf86cd069a21e43688971136a050c3658d5f1cf222da6afc6cd12fe1ab410b8d5f12b60c4a5bfc6cd0c3616b436889710d963904366895b16fe2612720c5ad0cba2d743808ab5007e39044024eab86b6095c1a24a6d882a29b2754c4b7165139d63828e749d4f137c5be8df49d4b160c05d4ea38e0a16043a24ea18e0e330274fc4150462174a74ec10507e53a6e0fd81eb01753a6603a81809d2f1cec27985f89a8f188c6a34e958e0a160439d4c5b821a316a50ec22514393a4e00e88129d2305ec0c0814100e602ea747c1f101753a3600c801d10153a2e2a28df48027004c403499594e22652742c35b1d093a2617a89c383e2270a743c7031be93a166da83b514553a0e5d88df49d0315743a04e7f80d2060273dc0751cf539f603a80ba9cf707c40c04e7986b6095c1a54a299452218a73ac5810e7d39ce5ce8902970f1a043118b869c5b14fc7164d538c4631a634085fc970f2e1c6a9459b8d0e16c4301434d8b361b3c1a68c690da62404365889505ef0d5c17b80511bb139be32b85d29ca31b3c368896c8b371b4c6348e51069a166c4408e6f11760bac111808905520a6470d4b7f8d521ab41898b7f0e2539be383839f198222922cdc34d0d96166a72ac3a506ae0d1a2cdc2570b3531a63678e5518d139663388dbc9cab2fa40a9834d1ca21b4c36786cb1caa20fc72c82570c461a042fe8e5f1cd713e45cb4e558da21b3c72a4e698aa63612733c18b1b0939962ab88929cbf0ebc1a74e5d8f2a1fca72ccc07130139563658b3112da25bc12b86fb075e39541bb4e5784a602ea72acad5069d39461a686cb136a2ab412b859b1ca21b345f4891a9ca31b344c2834d0d9a1b2c55689b504ae188c6ae8e4d8aa6390e2a18da69c83133c3644e3b8e1637d251ec6cb147938b62a4851d003200741f9817096232c4426f4e258032007440b4d85803a006400f434d9b0a1c1c1a64dff89461a8a503c6190c2a25221a6c6cf069a22541a68d850da6281c440434d9b0a1b4c367834d0d9a1b2c6ff8901074a233c3a68da3139e2de45764dff9b0a1b4c1a68e23140f281c1a64df78956163a6fac415082211d46f3c01d07e1375e4e788ce940f1d343408a06989b31344684dd3803a36a600c880e9b3f16b430e865d149136161a686cd136a2264469839915c62eb45b88555003220126afc6cd1ab3155c44c4d41882219b42ea4c139362304c26f468b8e9a108c34086210d1512be3408d52869b12bc1a6854d11050d361a68be986fa2e721a6c6d10d9e12bc1a6854b130225bc3408be91aa533662128aff12d9198e1be8314895f1aa425786631142032c45a46638d9e198c634c923122d198e33184af0d5a31a44bb897306fa26fa634c34d02a60c2c1b686a90a3207746348cd90196342635689bf12f9336636986cb06fa266c4a68063075e0d24091816098d31aa43678c6901962602634c6a901961b444b78d610fe531461be8a2713360ebc626cb710fe5198e25786d10d9e0d343658663122e24442d68a3d898e286e38386c88cc71b3c331898113522e72331c6cd14361b2c2d68663098e28f45ce86c917d31c0c3f94bc397be10d251ec37d147a1b2250dc6d30da21b3c2058a1b130226a44b684c70a3e137c07b8af4943716d4365861d0b5a292450d8717118d286e2d6861d14920df4513899b0cda196451e8be88e2f1aa430e85ad0e2e292250ac3af142912be25786ab8d9e301a257ccad069a12bc35587878aae220a355c153176e1bec36581dd0e8e1a043c3873a8cc7109457f44af869a054c18586cb1786228445786cf0da2286c28c81dd116622b4263851f0a0213ec0918581189a1aac3028bdd18361d1c3408663095e1a725e1c6cf1786301e2ab889497871b4c1a68bc30a3e131c0a9830b0d96108c5088171024616046268c0718d23144656c557112131a637d86cb0aa633b45f84c518a3207743554c078c0a185447f8a150d020d042fe46ab898e1aac0ae80f70aae137c449892f180d3136211851f098e102c30e84df0aa6155c5ee8b1097871b442f8c557111d0d360a9830b06da1b3445b86cd069a152c4c2895b17390d36366891b12ca24f442a81530d5a25e45e181dd069a17c44a7806302c2364c44c855712b60f2c1898c77078e0b5c10781b31a351e1e2ae85908be31b34368851f12e1) (ReplayFast.packedGroup 6 0x19743504ec980de0434747817703ce02ea763c35b02223a3c5198ec7075a02ea75ec1830a0e3af42958ecb0246050c7648ecf9d9e23a446e8d3d11c53b3e7568ecd09da13c4358841b01962532766cea712dd3b2e75e8c570306141c2908ccd1d93159475cc96f1d4e238a666cec91d8a33344748ea713013336023832702a621fc760895f199a223c099878d1d7203dc18a86b30d7213ac20d871512993ae61ad8eb9101a01bc0bb81d1185616541e580c918313b261ad81111d1e28cc7638383075a02ec57888529d8f0d6c7478a3b16e53af60c18ebd0246050c29585070aae3b142b2888e9d8b223c73e84f09d7b3af42ab85651d8714844474ebd98ae155c2838ec109b63af2760cebb15bd3afe3b0888e9d7b0d6c406806f1d793ae61ad8eb91d7b05dc75dc1d10b213ae603787f7102e106c6e24eb7883610d2747c07303e205da72bc1e71d1d32d65ff80ba96e72dcc72b83448e3f1abc38f85e89817302c65a4eb582ce040c089801e98af0bfc62b4eb38cc20b8c1584d0786ea39241a34c5798ae341c48d89131d6324643788829121a141c0a9852112221594755ce2b0b22163c61180c703c1341e62b8d0711ca25dc1be8b0112f1341e62b81830a0e0c9c0a98eab1042237c47688e9113a23ac307852111c6159454c838d0a56237420d84eb15ae13c42608d0718313abe5f48af09d57315c75588b719cb2cc46724eab98ae141c0c1832702a614847558855127a25944ad898312e2183c268852b129e106c27584ef15ae159c099878f0ef60b5c12383c5058217b2755c5210a0e3aac42085651cd53aae62b85210a0e060c2958eab1d5b26044d48b009d57054c74e8ea786fa2c02752cd4f04e53a7674b896f129a159420d8dc509d62fa42684e9787d60fb4494856509d5315e62b87869d27079c0d24c57995a35642ab887b0aae14840c1852b111e21fc28385651cd6054c44a88851112106c62b84d109d53a466e28e7d912a39ce20d88889cd7011c02584f09cab013473e4b2d8036062459680ba9ca30d3c1ba8e49858e0972720c233110d38f60818113110d388e116801e83070bfc0c14dbf902e08b44644c59960223425c3c9110aca29ee12b86e914f52c5e086882e94f72bec3588b170695060e53d818296ab03843c04afb84ae1ba451c8383068d29ee374825706b60d2c6da8a7a89a31ae426083150626085410787808307134449140eb830603aa268c507170e239429584d1112204444bc88af108a24b44aa815314ea2d541e583c705aa0b644658c19003e00840448bab0626083410b8afa96ab25e462c89470c3221144aa855712ee1bc471e8c230c8e2d5416c8061018e09cc21c820d042e0fe44b985ad0ba51346374837d09a225da3e7c7cf0f4533361c68ccc8267342c09980e70629300e24a8c029abf005440b4cc387d637144944b87970e330c43f895f19b22262672cb0111693366580889699871ba4268c7010a86154c268886f0d9211d400c801d07ed315e283888910f6221440a888b0a42186444785651b96163c2c884a50786075c1df8a391b8a1cac679843118ad2e1e2ab8507170e23b4475852111c631462b28c43953230ee5808be9877e16425c3c5570dd22e1c4c2895b0aaa151426887151b4e1bbc6764b878dd22e1c2aa854509a22c044928ced18a52e1e2eb837d16f322ac3f94a27944e22e2598c89d06fa22d2583c1d70b212ab61c18ce494f707240b6899494eb04ec5234a158dd209641d5834e936b133c0a380f514aa363a4b3c4cf028e259c07a49538a8a15545f9486f8dfa33b238bc033007e112a356c8990dae223a257c10b023e30b21a6c3391c9223b219cc4af1ca21b3c3698901069a21d43658b79095e394436786d312020d3443a8143155a1b2c19c835b14691aae109875a867312bc36788b30e2e0c2c19c89170da60d3443a8aad1ca21ab429086ab12a60c4a355c4af0d551c5e25786cf0da624041a688751ca21b2c29084c71af629b462182d10816189c46789e10cc21732257c6d3069a1b2c4da8717142a21bc5988861113e209c291857b0d02188c3a584af170e0a9c3a086c5059a29ec05d4a158e2e26d4369834d06161b2c4378b3110c2227c4138a75142a0d8c583874d0d020be43118b5b090636fc3528e95181e0f8c25d80d70e0616c432a83a7052227d474b803d1d212c1e36989b510de0d344308717113e2854413861f0b5a2c1c74d839f17a622ea5cec18901e92856369886f142a266c739486f936a1b2c5f482571caa2fa44378b9d028631447554b9d942a0d345148a15069a2e725f4c86f142a1c5c1a686cb10b622d45f488a116f30d6461d486f936a0ebc1a686d116f221ba5eecea50e7d29d6292842300f218945678bdd089e11fc607858114e931461d789b4806b050c2908d7b006a0fca204c52508112de63688717115a095c1ad89b50d963aac09d88171d0a2e344644a3d8a86154c51b4717947a1c5c3698b6b9c46220251eca3d0da21c5c4da83a506b22dcc5b586cb18752dae44788c903e60b8251ec34d136a1c5c3698861074a216442e8bad16e2155451bc0191d251c5e51b871716d616b451e8a3696d71484130834d16d528de3688911146e2fa44b74a37936a1bec3688b31111e23241d78b7106ee3a8440b818b0ab200624a9c99b0286330a38bcd5f136a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c362ab8b0d00693a4603c8e7c9963155c01a86eb084e10f40b68cb100f2224c73ec40b0c561132658c6eb131222541ad8b0d0aca222473e860d0e6d2c36375888e852301340be403582da10f41ad8b0d196200d46da84271dba01e41ad888f0aca3a44760862d0522280a756c7230b213a460bf81d11d7d00d621e835b161a01e401a4cb1887a2c3403c835b1b6a05b40888e7b1ae232d2586c43d06b605b416885470aae2c3201ac143098e278c01a4b0d911e0d6c2b289891d8a048c1a483831d2104361ad8b490a8e04341f949f5827604040be49538c1a106c39bc0b713e917c625b844e8a8f050c586443d887a3ad421e891311ca151c75389768a8f10f40b6884711221c0452588cb1486293475e85470be110f64a9843d11421cdc4414c57836613b2621c5430b0d1cde48b8829121a05b40a9855712321bc4773811114ea1ba44158829121a0c9c0a189b1098e32c450a841909fe242c2ae85150c321ca47158ad71502069c1f9873701752f266a7827092a73b7c4a94ab3822220324a9c16712a62ab4672495382ce10f44a9887f19b2225443e86e9188613242658ab303260eb476c4ab38e02250c1bc4953979210f40b68557156623ac54c838311722dc44a94ab382a63ab4270850b1d2e15947358ab314ea315a756cead11d12f2621e8bc9112a21fc4478cd90dd234262638c4390de1e525e4c43d02da2f2447488e30dd2050c4b3855711d62c0450a8a27105e00546214bc98aae3b340b686eb0286259c5e48c579a122c0462b4e939ad2170a62bca1510a6315c4684d09942a289c1be885318af219c621c0890e6e02ec596c1871d2510f60b6843d12263b4c596816711c92cb6423889111963a9c4bb87010a8e29345218a4b0be307c4596818100d2007a2a3c8470e0229345218a4b03e22cb42a38559003e36140348d0906762dc221ec5f11dda10f23d7c21708c510f63d7831f0be23ba421e85f19dbe17c2397c40b0c4e111a2f8c7af0be21cbc18f8ce48e5f0c7c3978cd910fd1cbe0b68b490e5e142c75c472f82da2d2475c85650e5e310c475472f82da2d2475c85651cd63a5c0a9872f1567048c27686b109a22fa451c4aad8aae21ea2f8c7af02da2d24556850b0be12ab63d7816d0aae2d2444785650e0221f45218c57024604ec5568ab298af315c5e84b498dd6050c0be817b01a627f23d7c7af16923bb608a8105110d3bae4af8b0096931ebc5a48ee992321bc4414890d0bae05b40a9888317923b9e4888ee38aca142c7554bc9828607325a4c7af06aa10f646b88a102da175c21e89110a16159438088bd169228e41c1837716e214e45e44b49920e243435986b10dee1be4275841b12163b8c48a8217182e281418b802b08fa2d22771c66b1db510f60a1843c9db7189c6f74c3b88fa35e221ec6eb1362131c16884ff09be14cc21e8587038205e23d7c3550f5e30ec757c11110fd30ee1aa87af1d5e048c0a188e30aca142c27686b114723b6c61d88ea9db70d542ab887e9d5f0d543d7889d0c1e05b476d88eb1dc6238c2b2850b1d5e2c02771c5d70dd626c4263841905a213fc2ae8af107060d3c11e85eb0b42377c4734edb86aa1ebc2eb816d1dc6238c28585571db622e2771c6eb12ce26c4263805305a2137c20683f08f5f1ebc771887a9dcb159428585909dc71ebc1aa855719c93b8606485948f5f1ebc76fc11114d30454082880c8f5f054c5348123028604ec19d87af1566257c4428815111e159428584d109d92ace4a18a908f5f0d542ab8ab30f5d31662858b0112dd1ebe3d78c589567289c5b88ab29d3b18fc7124a699d3a29a466cc95f19b129a674e816d14d221f476d8edd8a16223a76dc701148605b44478c571db32dc43ca4c578aca175c1c183ad1d2239542c881d102f129a638085d70dd621f45218c57075a29a402982d1017639540bc80d9019a19944a182ac9d3b05b41aa85570e5e142c76685d703991cbe2eb816d1db2073439787af96e22acc58087ae95670df43f9472f9d4e054c42988510e5e3a720e6c6eb039a3b6c1a78ab31ca13b6e37583ad0e5e014c5344ed9944e316262bc7011ca12ace12e86c50e1602d42c384fe8e5f0eb41d580bb1caa1cba51dc5330b0d07360a186eb05a22acc53484fd016a073412e834e83071ffc33c416d9476060c62b852112e23b5c28389830a56253c20d860d06b6048c09d813f02da13bc35a85eb047a3b645bfcb7f10093b6642b8a71050d3b5e44c88571d8d2b3626080e109dd28ae56687810e2f081c2f54291827e01e41ad8a71051e0a441a08717096e28aa765c253050d28ee7658a3b18ae0d6c76b81031db20c7276bca3b18ae3b2c1ad8ed706413b66113801e9daf08844654ecb9476060c4ba8c5706b63b2c0918143027e05b42958969122623942838847128e183420d84ef0d721ad42f5823d14e20a1c106831306fa3b56448855712ed3af60868ebc9da704444484ecb9d962242768c75b0f3e093a765c8471d8d3af6080801e9a7b040c0898816947728ec62b8bcd86b62afa51dcebd14761594290891094773af40c189170a0e28ec0918143122214ac69e890a94773af40c1891718ae0d6c2838521122214ac485860d083627d627586b10d6a1ca45e685ea938701e4415835b0e562bc43388919146618b47648a3b14e202ec4e189f5096e) (ReplayFast.packedGroup 6 0x8446e84190246145456b8331066a0c2469c4ce5898e29b4551882e98b7235441388811176386c5518997045a11c2556c5431be91f4e23d87d284cf00d4133883b173a054c20b8389039a37bc4b785650a16316a41dcaad1076054c0e6886d8aae21f444a870110da1e5241dc035107507361c4878b0399099e01a830b091e342467284c709c2105c1338def112e054c49c885112fa085c4d38aa3197e34ac43380e1048200843c042678712054c0e682670222257c69242678712137c1fc840b16fe0e2449c885112c2253428a8619197e34ac12282669a13155c43d80350aae22042708153039a22543738d089c8307140c94c1d822630726f7c38916fd33fe0c48de3003933c6124860f0bda275420c8cf099e7092430782a11c8e33ca5cfc249173d32de15a82b9196e0cca679c12309fa10642f54b858d661adc1838309170a1c9c2e186331b8d33360878aa3156e32641914b4d88462d3416dc12305b532d615f833285b71b9c1988335047a1acc52987270aba19c416d4aa382022dca247c48f15462242658c5431cd12a8e2478aa31105328e1248ac4954714ac290848f006a141c440887b111e22241c4856515462fba495c1d712552c3602380490661123e01a8111091e23f445789130712155c4bb8b7f1196239418f817302de0444655822d1619123e290850702a6123c4868829122215942ab89190de23aaa247c521006a155c2478b9d913e22b445a8b878aca328a247cb87173a123c2b283890a0e1e2c5f7c98d14a62fbc199448f822214844648abd02e605bc191822d091e205a5cec1110a4223ec4818a9907062af44cb816f138622ec11688a4970f2e1c5ce85651962328c4754cb1973a141c1c485650f16316e695898d17df09144fe81df0b212e761c4852112de2dfc4714b8791aa105e481899b160100ee01d841696ff0df46924b73827a04ca133cdcb191e2f7c21a843304ce12941e48cf30b1a1ca259fc1bf07712c36247801e8f1709243078df90542391c59f416d871209244e48df9054226441838309036a19d409a878b0f1e05b43ad4afb8cd602e253dc0c51dc1123e0c480f5034a1b142474a2b845a0c8a4fecca114a61cac37b8c6d09322fba4faccf90b851c8635d87210bd1270e0c48cc10d8a03d22a3c5e50e5507363078389039913461198802881f390419141cd8492272415089911c8e17ac1848a53008e126433a83eb0ad204d43c5878f195e05b63bd82d9187904ce2678b9c821b36dc01f84de806b00d444c8035123605b4099854711da073408686e913fa04ec09f840f00de2012207c35b10ae2652086c1110a8e23b41ad8857130604344b88bbd081e253c03c8e7b13ea06046b880bb03a2094c1e582d516fe0a1a207c93d10aa054c306841b1dae048c27786b90d6a130418a83130bd6079e01482070f0104ce17f803511da00d445b8133113200d442a81cd03ce10ac207897f0c2a085c6b483130632170c2e08303060a00ac61d440f822218746f785570c8e1c644c241e7806a073449e885502a6253c30c81e712fe085c6b483130632377413cc303060a1e020f3c6e90b5a07342ab8985149e1c6438a83130c8e1bbc10685d309aa1b220e6cd5912b504ce01a88b702da260c0e68bbd12e204cc02a8279129e01c444c803510aa260c49e816d02a6155c4ad840f0222215c20581e684f300d44bc860f083610d421b84a5113200d44bc8af310aa2594307893d02a6155c4c2895b09a22bd452784ef01c200ac5158312826700d444c8133006a21544c188d3127a05b40a9855712b609e4207c97f042e2814159c31306320c0c1828cfe84f3044442b840b081e079e13c84de839b22640a18111039904ce01a89791306183c4a782d10a2a35ec4b8841b15ae226401a832712f221544b28857127a05b40a981110aae256c26884eb09de159c091813302f21e3c0f381f10ef60acc05d440f881e10f61188c5a806b05b421e80350a8f0d6c53d8547138529ee03c806f009a045c190822904f236da4e1c11702fa0c846f2804f1b720fc426f4547820604ec0be4035806a23942a3873792ee3a9c4894547995a00d621e835b006a151c5b9891911ae3bac48b882b087a0d6c0b6810d084e24442b2850b1386254c09d873712150436375810c8a8f00d421e835b02da151c3748db5161a29ec374835b022227f4091813f15f6262473d8cb495f72bec75c4547806a10f40b68547170e3b744478565196201e466681231d9d32c6447856510fe257c1ad8eb5024613b435c831501ee3aec0c04b87887a05b45c386c10222137c658804d00de3b1c09d83f0996304441ad817d03020d0c0cb8a0c970f10f41ad816d1b6a27f409f8b8700e632d25c3c9fd027e04441ad818103e232d24fec11106b605ec74789fc8a8f10f41ad816d0dd6050c5a4854705a201e44f1c9e3022a0fca5b9cb0d1222142c5c349c386b615942858953121601e40bf81f103ce2dcc1c189c2806b155c658803495f7159427686b115f5285e12b86e90c3e2f9c50b4cb1887a2c3453dc88f0a16159421e835b14f52c3612b86e906b6050c1a54aa788322a9a086c35b16920404086473780f23afa01accb10aae00d4375843d02da2c3421388950aca142c1ad86070e6e106c44480791d7a013c09d8ebf8c5a29ac5014ebd80f23ad61ad8ebb02fd)) (q (ReplayFast.packedGroup 6 0x1b9451a459b8dc2166a244c5b5118d00ee244803a858f0b1c12d4e6f8b5a2872734c3050629052602781490175394e6578334962f32fc1e389ab162e3522590c61f16413906336865917e5357e33280b883b3074c0ec46698cd22faa672c01d00321fda64ac88f119208bc6728c951abd386e0c382e298c3074c6304c5998b20c8a70cc01917ad33fe031827096d333fc384801c962f06a425041858c5a29c458b8253051105160a2818501e92c5e3168a7116d202ea080c101162d382e37887269bef0c744f584d09bdf191c5324de5822620326e2c3eb07de179a5b1c4730e122d8a6dfc87b044e2032268c22909a12ae63748ab89a1334246a6c221044e1ff2684c89b045a200a0ecc1d90eed33ce0238e0a99cb2adc4e28119020e0fda66ac2311d65333633086a69987133c0a384fe995b018c30c8272994319243884c799b1612aa62dc2451a69316643d81070232200a14ec64305392fbe1a9831e977b2adc42e49678dd6259a3f1c69117fa1f8c6fb4b89857a17a25c3c6710d412dfe6a7816096e7385c6c249b7949a0bd44db476f8eb61dbc033443d8df2158439440d585b22e1a01ac0d5006a23b40f3c117063e22644698cab045a2014265818913be05bc26f84870a8a34246d3403581aa246c01a890503ce26144ad843d12fe2dfc4bc8965127a21545b98507177a14544a784c719d2259449e88551a921c5438c8d7f0436084c37a891f01be20125b9c301062a333c6a487150e3235fc25086f50c962dca21ecb7f116e25e44b2893d10aa2bd46678d490e2a1bbc46984a107062264660880500de105421e44a18052180407084a096ff2dfc592897e96ff25e41808965127a215457a8d1f16fe333c6a483850e32083410782150ece191c3af80e1066e092455a8982970f0b5c63c4b738fce34841c283c11a461dda186c40b061a29fa5a6c40b06460c3618684de953f040c089880494af04544f0473780c234e2250c3c5078e2cbc06282b50941079e6ac80d581aa079c52b81e719861cda272c6f107122a7c30084e515e12a7e18083890d7634ac2f0872694af23941b0811713fb2fbc465477f841a352220bc5af1cdd079e06a841703ce0d845c4441783ce235c20b89190de220a448681531dc63ac448889190de21dfc44149778c26295a047c65b05322a7c15582ed011d105e01a80d503ce155c2a1855317e222f4479865b05de0aac1568223011e32b444341e781aa2e14661803503ce2e1c20b815312ee31644fe497786fa25dc285896e83cf00d46618cd501aa079c47588d5160223ac1c4887f02221bc446f88d91042208c2638261144e2dcc417802100de088c0448a6d0082239c1fc840d11ba184c650856118b61c9c35b830706122d3452b891f0b7d079e01a8cc319aa035420b8ccd02a60c0418a8b01107621440f34ccd898e0df44af896310a604445b9886700de088c0448041081a32fc0918179176623846664cd58a4233545c3cb8711a93356290850702a6105c4fe897786fa25dc4b74ccd8382161a661c0d5006a155c43e85430aa6250c3ca865b05de0aac156822315ca2034656c0ad01560ee457049fd87120c0454d83151986079e6958cbf1a9203840f349778aca0e241808a9b198634ac4bb8cd5131a371439581df0bca0afc4fe42cd859a0dd2560c60715812e161b089eb170a2034113831c960f15a45834b9d83be348c1e44b8993d637944434b8586c226e25a6c8dd11ce184c5c249778932125c395448f84460a2a0e6c2251bb505b616f8e1881ab00d424781cd11fa244c5ce88e5171225dc457838915e21574465815312aa24b4422816d12ea324c3788117108e22445a68cab01aa32b411684df080a007c2a28cff0e123612656c117195603540864b4d822e131c5a68d251b6d2fbe19289ad1c452e760e68913115e00d447e8b891bde25da5c4c1cd195905b61c4860f0f1605b257ec5090c22106c6a6499395fa18020e6c1cd110600d40e68829121a123c0a9855712321bc477389190222228441588ef098e2e2446b84df0aaa15145f88b9d07062a8c384832306ea00fc14c829b13252e76263811115e215745518cf3081e0c8c48b8b4d02192e2648c86f10eff131c48c811109be1c542aa854512c61c444798b890c8e1dfa5c4caa3110d1dfe044803f055d035608886c50992132c5c483f50aaa022400c829906f203543bf899897131b1426484cb07ea0dd42aa8299003120ee49c86f117110b6e38084c90996250c133c3751c820de20e6c03504ce0b6c41d8b9d19ca2e1c1c48153039a2fbc4b78dbf0de233325f7c38917dd36fe4648cab1b7e15542a28e251a131c2467f4b8791d62e1c4714ce5920623ec46a811711022a641c18323117608b457188a499ab142c2b2838919421acc35886f70df20ccc4c684eb0e56165415f85e5094f19dc3ea8809094e1a42666ca39111d2fbe2b2850b17dd0b6e133848f098e0b6c44e811710f6137c5518997007e200a16dcd0904ce123c01a82da98b70cd466a8af085b7316c0a981cd0712131c672811709be121c16d855b112a14cc5a6887d156e043465542db999a054c0e682da9a4b08b44cb42db898e045c26f83891546265c086803f101e284421182da99cb054c0e68389098e21fc46c88df11d623a43738ce51ca62bc4551855d0ad220bc5a684fb09fe) (ReplayFast.packedGroup 6 0x69470d82ac8343185445e8217105606840cb85550a8a23cc1b98e6d01b2294253bcb6911e6370c44349e380f214841ad81431af6278c0be44cd8672133427d8a770b0200d2267c4cf027a14027b2cad713ae1ddc252875b00b610da7b1c3e507ba07ec5004ea38d763774659c4c1097e32cc6e38ea2826b0cdc19981b3026928763148a1c9bcf10342028de68d131c0c3444f619056208c1be88529ebf19b432c8bf09ebb1a046de4d3b80be34ea4ffc9ff09e133fe3088cfe9b43268c6d0873f038e0dda794c8bd13ce3ca27adc24905422e7c19b82c11a693d666928f579d76221a794cebb1e52221a7aac9e70d3138ee3848e3a9ea71ecc1bf4ca18de632827a8c7090d913d3e2b284f09e8b155c42c4a299452217c42e8f4510b128a642c8a290aae2c0443b4a29877628a258bc389162d11b62368a0c9453155c51443478dca0d1a7a6ce1715c13d2e4cb88589e931d4437f4f47853226841564e3195da0a5c7184f459a4a3aec4094bcb8dc22f2a703ce070e25099e38482669e870af45a14f33823604244434ccd82160c8a3b8c629199902de37280b7069d0e5e0ee85190b2206dc6158c350ef61ef43f687670f0a1dc43e587770b2e15d43688f4306fa0e5c096815d02c23ccc0118caf01fe0cdc260898f0862107c12480669e871dec3de87190e2a11ec37989d7072e04b47994f419e56311279fc6e11e7d0a4602782909e7f1a043014f3d919a28144674f3b84660fd279cc60f09a13cc6407860710153c3e37285551e1e131c2a287071e623c1a787c997023a1b943838f3901620edc78781c1038e072c0d289df007230b279cc6e50a8a15342c283af1e1f15147874f319e621b22228c451089218842134f0f8e8a15547874f3794fe08cc1f94f35837a0532798c643152d33b63818cec833714840cd4f2f836a180278cc1fd1d3600d2713c6d1083618342f54d4d807a389a4f7c21704e513ce0d58bd4853b22ec5f18153053a35343a58f34853b1b8c26384f3053a289a279c4c70dc62f8c40e88c50e96232c0ee8519079626ec79883831a86048c53d87070aba27bc282851f0dc613cc78182d09c53126471486789df33be446e4be391763cbc0a98be31e6a3536513887d023a265c6a681891d423c644ef4f3582a62efc40e88c51192232c09681dd1e612f8e79786e31e6a289c79b8be311953cde28c88ca9e6b131c371829d8e0e21f436489971a9a0624750837907620a725f1c8c5103a26ec62583831a8629ec3838be29e670fac1f684ee9e6305841e583c70182350a797c54d10f938b62bd86e3190638b2796c54318353cae4d68d089e53088c34c8d5b0a8a195400c4e8b9d16137a793c51f05a13c96316822508162d9a791c1230aba13c2776cdf51dd9354e12b8d529e4315145f54f1f8aaa15146c24f1d9a4e1f5a654c51d1951359610d8d649e370c8c6dcc2211e3636e2538ca7105de3c6e00d80150ff92fd63298bf49e330ecc0a74f178a7626da78ac06b044601026d0c0bb13463682789c4b70fb12df637283af16f934ce36f8d329e23213c52688ce9e1f19f47834f0d8ece3b9c4cf4347875e0d1a785cd0906393c261b6834896fb1cf45be863d9c6a1c6c31e8f0788ea00746f24f05838e14f42c24ee189660bd47704f038d021d12620c1ab18813c064a88f0093b314f44ec4ef3863e3bcc1914119823208cc1914f01925221044eb4295852a066277fcd0918b13bf66bf88cc983f307c37889609df7168c2e145b78d7616dc3884ef18e123bc26f1c7091bc5370e04482ae820f041c4e14bbd8776370c75a8bbc9df323a421188e29def006c00a88129d27085c7494ef586660cd4126824b1595143628687609de708841b54ce78aca339a2e8c8cf16d2203a06bc8bb16d2229203dc40b089a111c06b807b006600c42e84ef18c7e0de2777c709176112b63ba87df09593bb632f85cc9dd7047c085801e9dd33184773c37d1dcd34ce0968d32992b32544714ee79a3a380c07c8b929dc7132c6db4ee18cce1a9a76ec04b008a10da76cc1090236007a6fecdfd11a134ce6998ac69daf047c4064ed3897e13b2767c4bf09d53b361fe84349c3f16bc70f4ec9881618ac52bca0914ae1742763c5ad0c362ad42e6803f807e0fc2760c4c717651cde02d87369cff045473f4ebf8d720c4a75ec1090236204a75dc5550a8a2da275cc07900de36da75ac11f0216204a758c04b009217aa755c7a510113a8e32585be9d2b1ba412b834e9d0b190c2d94e7984420c8a6f2c019185904ce0a3813293d727ac6f28324836306a461186b3066906be0d881af14a60cd2737c61f1cdd128618884a08a77119c29d4cf18dba33c26dac6e91cf12e7e36e8b9e9a631b947424acf8c4a2b3a573c75115cd1f8e63887e293270ce44c946178c2e34c229dc0ab0a75129e24c84a68f171b5c3c54afd8db62bf2491c37d12451f4e24987d2811f11a404744e58dae13922d1c3ef0b4530fe3728c3e815f36d40574cd5802a335238fc0151d911aa6354871e973f182c5cf4ca38dbe328a567c525159d2b6619c8ad8969f1d345a74c038096300a53ac10914e933a62958ce8958b1b6c5624a1b8dca286a4d7c61b135d37b60fd8dec8c030ce43004b2f86722cba080c10f0201330e3758cc29963152c6584e7b8dc63a8a72fc6e31d2928d63728e5e918f))) (q (q (ReplayFast.packedGroup 6 0x5400d801f05223bdc5438823085a2014029805112ef166c4bb8475156715544064977802a006c413c545101912fe37080b1104e1d12216c33d0da607d469f812d06020cdc15e8831008615947a783910a1a163c27681db0d6212fc64f86710bca213c2538c031bd210b44bb861b10952a1e1488ef7067a04b436981f5002a006c00f883100862a1c42b856519ce3d3c1c8838f0b1e13b41c186b90d6212fc1bb880d066e327c29c85550bca11d431884a6950f02c41488ef7067a04b42708015003620342aa854508ea16144dac05300a2166c174833d063e0d7440d82a1070638ba4c1c41b05d1260600a801b101925d63a6873e91d304a40ea815c852302c4054804d009e23a408b829102f20d7c10285550a8a065c40f8de308e923a619e88230602005400d88e9062a2034026804f022225d40bc48e9809a0054027801b01ee05e4474880d12eb07cc4b6c5571ec123a600a801b101a0cf40fa804d009e03dc0bc81d10522005400d801f064e20f402181f3110e0d941e583c704c2348c6a148278a6616120fac0b100a60054027801b0a0e07d400f850b0f27210c4d884fd0dc628ea0fac79310a6141c19e86d300a60054027801b03ea2f1c4d884fd0d7a1b8c2ae885715e20e0c2a688e883eb005400d804d009e141c413811703e9209e3c98507067a013400a804f0036208c18088271ec20c5407b81f582f207d440648278a0e013400a804f003607fc55981788f27152c28380b100a60054027801b003e142c42189b109fa1b8c621465d8c0a19745ae85d51e720ba219ec827067a1e4c0278051146a02c402989b1098e1474423ca3b0a091e4e00d80b10f26214c3808847150e150c2a98f071bc6207a332c665103d211e3c9855710a51e4e0278051146a215c00d8015069e1bc4421838314721ee4423433d904e013c0288a3510ae005400d879307320cf4443891710a6005400d880d1d4e2af4411491780360054480c55710191ee62a6880c8f27005400d880d0ffa2dc470b848f8aaa11d2075c04f00a2005400d8805146a209c4188043072a1eec3dc875f0f2603e409280ea80d701ac24748e993b20dda44ac2f907c10ba644a82e90a9a25d2467c39f16c9203e05f84368d570e641ba41699d3605a44fd45d18a563a422acc6eb05ed127e4d386ab18910ba62e88917119e22541748647109e3aec2aa8545101e374c0448f4685d3174448b82e90ea226043a68b6d13050ba62e88917093e375c2e88917109e225424f88db13060ba44da88e906720e0c1cc89010ab2155c4c0860115322bc4091896d0aba148476045598ba2245c1cc884f112a25ec58b89b506d1127e42785d1122e22544bd81f303ee2bb42ac849e92f722cc0fb8aed14023d92459c3df1ed20f92174c5d1122e366c17485598e123882174c5d1122e213c58b8895180e33f45008d9b05d20f7424fc895162e174448b89b506d22eb46e98559162e22cc4bd85b5136a23a424f8f109b37174448b8895109e2c5c6038cfd14022bb46eb4cfd936a0bf40fb83e507c20e641b44c078ba2245c44a884f119e07cc7448a01139d2c5e2e88b1711292fd63808bdd8e362f3e2a18bf4962f2c5c4674b7d8dc628bc5ee4b2786c63d8a58bcb171d76203a58bcf550cce19545934a85896e02b431686a51b363c4a4e3c74d150a34c24bdc9c712f5295e0378dae938f174448b884f112a233c4e3808501120234500880f1ebe33024e3c84f122e198417989a9056208c44078189021206924d4caed1c620a5c0ca82ac90eb31d418083391bd6057c19b80fb01f234e234dc74d05e61a6a426c40b0a56295a2e8c5d1077626d44748c071351174644a8f57160221344c189c710ea07741e38383112a260c4808707109e233c78885d11d7636a40558b610cce12cc78b880e938f213448088950e0e271c4c0874716f9271e4da88e9160a083446785d11ef5257667e8590926b0c54181831903ba05740b183c7079606cc0608025179d21364e389b511d20ce44ae8935109a2c5a4e3c983112a26d44748301138e21d4625831305aa083446785d10a8a3de24e3c9b511d20c044da88e9119e17444e38f7a8ba3233c4278089010a02342e889a31c2d3dee088884f0a8a2cb41718f798562199c32a8dd29eef044c1914f75844232aa7b9c2d713ad3dc63138a489edf1bd43884b278a8a374a34dc3e115da1a1434f86a30e821574251869b164e16524f9c18b13e53db625a85270e5d3dae094815d188206b44c54bdf856a2f7a7b4c39d14b13d9e371873c9ecb0ba41ee4f27823e0c921d1c3e507be0e8c3a149b5912a265c7b28ebb119d259e4da8f2712cd302e1aa813b18160d227b2c8cf045a203a7afc70b0e12374a24fc26113023d7c1858981109e191c4678895093e26a4179870b0e12374c0468aa5055a08e414b837115da35327afc6ef0e21142628484a90b1d36a61d78b711d42385c6d44b118a7e2c427accd651a393d5e2ab89809e6707742864e6983b601742cb80c904e506860d088d71eb222f272ccbdf049233ca70dc6190da2092420d8afd1c4e2bcc2f685670d6e16a42d38e47066e0b040978f6494ef1b8467641a1917a068448a8a7704623d5a53bc5550a8a3d7c53b4dc381f239a2528c6e51cb1068610b8615123220ac45e8f33034215542a28ebb11e6221c73680890c8e) (ReplayFast.packedGroup 6 0x1d441dc419d833a110c01288430ede131c00a801b003e214c40f81f500a60054027801b0b222c042ae88050dc6141240fc015003620347b087fd0a8a155423a865505320bcc155419d8ede208c00a801b041a0c4c406896d0ffa15142aa84750caa1c2414c82f3033a0ab23b7c76f0f9f03ac19e832709b63bcc40f476f88861dba268c5dd041a0cf400d865d140a13423b7c0150036007c19e81f51dee009442180eb0a3e20dc2638053009e136c2c8855d0a0a1b9c191831f05d208342ee835d0edb206c32ec0631715177600d86190c261346268884a8a8f26940b144fd841a265a25fc063195a2a345ef826e88873bdc00a801b101a13f40ac85471046110c2a28ef7002a006c00f81dd105620340128843067a107c4fb881b098e20dc029804f132e0834546826f109e12fc3738bc50a09151e19e86d303ea3bdc27e8155134e08340ac80150036007c40681db004a210c0758053106220f402784c70a3e20dc2ee85050dce1b8c17488570c1a151c1c1838f1a021db440d454783b60cf4418883d165e3bd40168439086a16342a345dd867a1b4c77b84fd02aa269c1068159002a006c00f81dd105607540ed81d100a201342ee8b2f0cba206c3b7828b05d6207a3b7c33d106220f4314884b198a3bd4311884e8cbb0cf4418883d042a2f822eec0eb004a210c28f833d1056005400d8383065e177415b838f100a1ff432e881b13ee09c232ec2eb0e9a0f822eec0b10bba28ea27ec0150036007c77b880d03ba07540ed802510860cf436981f50162014c0278335066e0e0c15e8443106e131c25f882309fa206c32e815b134e08342ee88470edb005400d86bd06ea385c3fe82991ab611d22eec83d0086177232ec1f5002a006c00f8ef7067a1b4c19a8337004a0e0c15e84bf1046210c26381dd03aa076c0588053107a010c027815f01f603e45eb824b109e1b9c2828a3b0bbb1c745a144fd867a20c441e806310e912fe42184c7002a006c00f880d03ba20ac19e80b100a60144027841f1036092442786e70a0a28ec340874d1e7e1b0c7b34443804a210c28f80ea804b0cf436981f51dee03ac00a801b003e20f402184e1025a14bc27e802501ee3dac0ae880d03b6077408e8823060234fc7a18336804b005400d833d0da607d400f8ef701d6138429784fd100a04b4418883d088612fc276855d004a05840ee882b101a177440d8875104626d44f9848e8bc704b43698ac7066e0af41248c028bbb005400d880d03ba20ac0ed8567067a04b436985e30bba1dbc19b45dd867a0c042ee45e3867a34fc2eec823083f0d7455e4025802a006c00f833d0da607d477b812d01d6138429784bf09da159c4c784fd100a10ac2f18ac706621adc18383090cba206c4de841f0bba00943b68bd6883f107c3e78250937b0cf40298051049a213c3128c688cbb0cf4418883d18b5178e00a801b003e0cf436981f51dee04b407584e10a5e12fc276855d088613f440283830bc6213c3708f028bc7005400d801f067a1b4c0fa8ef7025a03ac270852f097e13b42b3898f09fa2014418883d008617742f1884b1eb6168440d80250cba0cdc4ea8307061232bc1608bd719fa07643c9465d885620f415e89bc8bc73bdc19e86d303ea04b407584e10a5e005400d801f09fa201425f898f0bba13b42b3855d088610ac41e865d057a178c124881b004a26f64de876d83b61e4a32ec40b0706005400d8805067a1b4c418883d066e275418086710582208c3a287411a6a134435f8b8f0d2a28222eec5d7067a1b4c1938051002a006c302860f1e62177440d840b066e2d4c18088231b3a197414e8886897f0cf436981f5002a006c00f84fd085604b435c84c1158e0cdc25f85670eda076c0b087938186165a3b6c2bd067a07d4418883d00861dd43b6876f02ba05840118d3900cd1dbe41e82bd00861e4a25fc33d0da607d435c8ac7025a0cdc15e84c10d6a005400d801f01d6110c27e88050856138427884bf0bba0924125881b150e1dbc5eb802502be058407d802900562c5a012c33d03ea008c012802702ba269c58bc5c303ba208c4258cd310551dbe4188043188213cc011876e950f076c5bf44bf8706213c34084be89fb10ac19e812d0aca339c7a784ed071e0e4435c86b1066e327c2f28671109e300c6f48deb0c4a206a221c33d025a014436186bd0dde1c1c42b8c9f0aca3d3c33884ed08861ae417482918bca0cda075c29101d61c243858cb908e90a4600a801b052210b608e880c852303dc19e86d303ea0a4477b80150036007c41e804310460c04216871d09fa210c0968f6b1a7e0cdc0af815d057a02fc3c9c1dd168513f63718a86885b0a4477b80150036007c0588053009e215c2168843147613f2075c0b100a6013c0758792950f014c02789b081d70cf436981f505223bdc00a801b003e20c441e8043025a03ac0ee898d0a1a05740b085910b2e008c2af80c3150e0cc472983c9056a1dda543c33d070a0e5c48b885281d70a4477b833d025a1b4c0fa80150036007c4158a8710460c0469f8337057a10b458b82e9049603ac2608cfd036e39da67ec831107a010c5a1839503b61eec0ae816100461d7a075c33d025a0c0419b82491036092c69f82bd00a601344c784ed0836159c2af883701d639f44258c4381f6331258bcb171055301e0ed8596962f)) (q (ReplayFast.packedGroup 6 0x2d8600a8f4696bb00546d04b5b802a3cea5a7c0151c612d3600a8de6968b005472b403f802a00fa594c0151ec52c8600a8de4963700547644981802a26020c2c015030926de00a89b6861b00541864b17802a2d3257fc0151d652bd600a8e9a908f00544234aed802a30fa257c015095d2ba600a8b608e8700543a14ad3802a2d3a567c01516352b0e00a8aec9573005466b467b802a19ea55ac015185911be00a846e9563005456143f1802a0fc21fbc01507ed280e00a8a0288e3005423843f5802a0fd24d0c015134124ee00a893a953b00545d942e1802a0b82542c01515a5036600a80d8876b00541da49a3802a268a517c015145d236e00a88da85c700541714a59802a2962526c0151499280600a8a0093c300544f040bb802a02ea539c41d186d266600a8481091602240c38ac316f60ac44cc829706e214ec05d4a63808e298a52dcb6b11dd28ee2b48c230b21249e28f84fa8f7300541dd842d10261b3438e803508e2296a216ca3b14e620bc21687b914ee249a3dcc1530f722f02539ca7306fa29dc57a80f7124d29ce1be815314e62c044024a7f9afe370c52787150e320c4c62186f504263842539c01507ea0fcc2838a731781249e00a890110ce20141fa83f70fde1efc1f383f11436229453f882f06fa2bd46a48dc30e2a1c6407d820d0de61bd432385d310162c944934a7f802a0fdc1fa8a1b02a60eec77987fc94ef24044338a771d4e20ba53bc01510ce29dc40b83f50fde1efc1f383f10f72007c0ee880d023a137c28f8b6d160e16442cb87f70ffa158423d84a9132e2adc1068d09101632b46508f7294ef20342a68f33003d29ce6b68bc694b7162c6584a3b802a11c472e40b79d0202da50fc685074e1d022ebc5d71509259e2eb8966942f175c6054a158bae3a12174cf5d05d1284659082e893ef29dc17449f39e7e0ba24decf3705d126e667682e8936b175c79e49af97960ba24d2cd5305d126562eb8ec4931b35cc17449839d2a0ba24c0cec705d125de55c82e892db39bc174430d861a0ba2491c5d71a0d245e50b82e8921f175c7284875992e0ba2437ca1505d1215e43782e88813102417448539b3e0ba2427cea905d1212e6a382e8908f265417448438bae2eea2cdc59b05d11a2e34582e8907b2b3c17448379b6a0ba2418c5d71c9120ae4d782e89047248c174481f921e0ba240dcd9105d11f3e5f382e88edf324c174476d9aae0ba2376cb9b05d11ba650f82e88dcf358417446e19aba0ba2346cab505d11a1e5ae82e88d073544174468195fe0ba233dca7305d119965a282e88c872d6c17443ff8bae0ffa317cb2905d1189657482e88c4729fc174462194b60ba230fca9d05d1187650882e884b30964174425584aa0ba22fbc5f705d1108e21182e88c371a0c17446038d0e0ba22ffc67b05d1095e12b82e88bfb1b8417445fb8dce0ba22fcc62305d117d630f82e88be7189417445dd8bae18ba2d9c6e905d116c630e82e88b5b1884174425f8bae097a12ec5d704b913462eb8ba2891f180c17444758bfa0ba2221c5fb05d1109e2ff82e8877317e4174433d8d020ba2168c5f505d108162f982e883eb175c2d9419d8b620ba2075c5ad05d102c62eb84268153175c34640538bae0b42028c61b05d1013e2eb86ec809b0e7c3838f6680870f841ef82eb06d100960d483c6802b00542a68980803709b4060826e802b005400d80251202214a012c04f067a1b4c0fa80eb004a1484421852b106e005400d801f064e02c4054805300a20134418883d008620343fe811103e624cc1b1881b1c36213c0ce83b90b361c2414c8ab106e906760298051002a006c2b288050b360ee2027c025067a1b4c01a801b002a221c0fa804f104603ac29088430a5620dc00f805300a220c441e8043033a206c70d884f0b3608141be8e5c840b0cf40298b2515fe212a0cec0150036007c0fa833d009e208c36980eb004a14844218887131a0c04295883702a620c441e804304c2245c7b08315062612841068029070a06741e581df0eee1d9c3c187a101fa00340708acd066e106c128419d84c20cf4028804d107a010c16a8d43051612a40608605086e188c4c1404f804a02c4054804d009e045c0ce844306c205dc4dc820488870cf4369819d002a006c00f81f5004a00d40758521108614ac41b805300a220c441e80431036386c4bb884e87731514247419d89360092059c35f063d009600a801b00a6013c0128843033a20143718707098e14143648581101a02cc5308643091d02ce19e80b306021f3c411419d867a02cc180882306120c1c359802510861b4c0fa8ef701d6005400d801f033a38ac394839106562a1c5eb83b9004600ac406851f132e20dc2ee84d117850ee60af80590a3e20da0cec33d01660c04411802510861b4c0fa8ef701d6005400d801f00a6013c2ae8569098e147c28288370dce0ba4306819d07720774415880d132e107c106876c87730cf418483070d66005400d815d02c60cac02c805f0e4e19d45eb419d804a210c075851f106e014c2ae804f098e141437382e9067a02cc18088231dee067400a801b005620342688996833b0cf41848307060220c4021849c8167110c0ce8665004a210c263833d03ea005400d801f064e02cc0588053009e150c2ab85530b22064c23a855d0dfa141438d86e3141a) (q (ReplayFast.packedGroup 6 0x182e00984e102da22bc30783a1128e106c4c488cb0cc2255442288710a5e018c21b843508f20fe4305820d0ba62ecc653460b8946018c20d860f195a09bc16a82b501921a8c2568671025633ba1d0c8cb0c4e102c5b3823117be007a1c9c40b0a562782009c01300a6251c4b985a102da22bc3058ed512aa24b442286cf0bba1a5c4728217182e37742e186470c96192450b88fd074209cc13782d5056a090c34f86a70ce2179c20d89691af621c46c0875f133a1eec29886f514a225e43928727036e33141c94a518e0e19f457684b31b090e860b688af12e6004c4a3869711ca085c30585a10b86285c47e86cf00c610bc43885e714a20e8250bca8d085e300234bcbb30026251c4b9816d115e232c34b8a1711fa328c4b48521098e2a9e5158db6942f1b3c5d9816d1196285c1d04697976621c434b8c3318d62efc64e89788d2f004c4a3816d115e018c5d988fd19f22a32009cbb300251a2637580ed069e2a9c280401392e6004c3448cb111960bcc1cc83e10d2e2242658c42b18d622440b688af0c163b5443888cb108a334c0108a2b11ca085c6c08c1706263a4c32583031af131ae48988cb1daa0df44728cb111212efe78788908d131b3c0b688af11963b541d0868912262e6c4728a1786aa285c71183209737085c4fec37d16091a26372852b17360e9457a8da30d121c145a689368743232c01a82f306b20e82009c9730d9e23f4009852b177e239467683f91a52137c635803506be27f2635c16d115e31ac3388b9e99db33e45024bbf82a605b4457842b12aa21144fac2170c1628144d3802b00c9004e0b688af11fa09244b98ed5125a21144fa88e519da244c696801293eb25cc47e8bbf0a3e131c2d0816d115e182c26f83f913e92efe438816d115e0924367860b12d22efc09682a1066e27541c186b90ce213b42ae87230e8225e2676c16d06160da44bd88909457047c5154cb19a4a32c24d0c8cb1e3e3aec14c8659157226841554c9d96023b525bec22d19a5230638388c0935326841544999919600f464e8089135235344cc8b7c993b0a7c4d04aa591960ac45528c9c97370bcc5cd42f591960bd401a81f305c10bd6465816d0dca1c1c1d78a4d121e2dc44918e1703e20bd4042816b1b0a120406e4c9d91960224042801f14023d325bec8cb034a2d847334b5582da22bc1c183af139223f2517c2f306be1d345174a0f81a2283a176c2ed05be02ea554caf504a62aa44fd484f9e2637bc4274a459b462df2507c485097505b60b688908eff06f40dd8a0e82db05b4465891305d63aec00f822301120aa414c8f1e8d2f232c4d48b4f0cce195473342cb844a198431482ab05961a7a0b6cc9d10e2232c0b68f7511c905b634b88cb02da1984112833907763274438803505de1dfc3b68a4504be0aaa522c35b19cd1dfe465816d044a18a45b38415003d1a5e465816d044a18a43308ddb16ce0fe419c83bb193a21c401a82ef051230b4145805500de01e40ba816b00a6068c28084cf07e9068e4a3860d12d2262475b416d993a21c476a837d12e6068c1ad88fd0efe3274438897303460d6c47e8ed506fa2554496884502da0e0c012c3010672352418a8025066905b664e887112e6068c1ad88fd06023b5419c83bb006a0df446582ef16aa0c5407b88911d42007c03780890d320a2c596816d0d2e02ec5a28a4496ab3274438897303460d6c47e823d06023b5419c837d125a21146a483150052084c5aa833680270c041be83390c0e16846a483150052084c59783370bd235fc1c280e1002619e20d1c33907763274438803511960bbc6768cd7128e33f447e83af068e068c398823d158a25a267ec33919da0eec64e8871006a3b541be8301135603dc4488cfd0246180419b8383047a3a84143806f003d33f64658e8f13463a8400f871f011205b2676ced506720eec64e8871006a0df4465820d0446007c6738d4911f9339e09d88c699af18b46cc4c9d9196224464e822319a7232c658cebb003d327664e897311223b544aa892d108a32c4662c37d14fd327644888cb044a3272658c99711c932764658ebb003e022478f82af853219641574c978e1a3c3c14e4c9381d63dc2504c627141131ae36284c7099236ea569c4fb0e82014c19e4a2f95a60f740fd8a2e85870b0c12d467b83f619ea634c35b134a211c03c842498b718a432885af1dde387c2e684cb007d30fe16086789637102c03c8b1b0ba208ac0588a03098e041426f4c3798d637d2575c36315d530b602880eb135d302e2fe833d0e79134e2658b5b09a526f64de810b06192f9e77584de97c30e840f58a5897bf232c75d889097af08b47bb4bcb8846133a50bc6e5142d2d262908b488e770cf439d4bc78bf211d25e2c51f0c392f0e57a817e9783278c0298d7a97771b946de4bb39db222425d1ca97142a286a5d0ca0106ed0e865c583dd07422bd24e3c3a5138d2e6e1ac8ba097170d641ef83e505fa2a125b9c48d12ad2ca6091860087a30d8c1e88743027e0d12558c5b31bb11cc61ad897689430a5c05d40c18e622dc45b94025804a1282032c24906020ce419b8b3703662a4c50582b7018201921d1cc9d165207ac5584015802a0e8a0b4c01502d125ee00a897a916700544594b27802a2c9a5bec01516f926a600a89a88d37005434d484d802a21325bfc0151e31) (ReplayFast.packedGroup 6 0xdf438c87150b2e29fc37a847b08c5098e252859683cb38d432d8e42816f0bbc6ad86990caa369a050c0a1016e1e1c48c40b783ca22640f28013016e14640ee8c2b186a028444b887d0a861e544a1850d160e223c40f8263107e34ac1c48249049a0f245ce899e84c7099c6f180ef12cd07960508557067200d405b8985002614640ee88d11d7629dc2a28c350aaa006428685970b2225bc26381e5129a147c71b41e58c6224e419c830b180a22ac1c58db10c1a38e43578d6a8347155449240b781420ce401a8f4510ed028619c8035016e0284753887882db155400c40a1816e0df45808013016e0df44dd83830142234c5b88e17018315546d340b781421c340d08f2911410286386895f16022262018c7270e4a0e3c5af401f887e10ec26f40139122232c009881f1e3d004e00988e511220474191801311ca232c5be8890802722440098ed50e1a02843aa870700620744489837d003e232c76c8cd3011206942aa8f1f1e0a293c060867d16aa1d12050c8cb05e60c2c0b688af014225cc60b88910c8e2a944cc8238814326844484031803e25a476a816d115e1b3c4658955125a2114489837d07960f1c0188871014202dc1068263042e25cc330812b062a03dc76d89470346389c1fc8d5482570df452740b793fa3b52050c37d04d62c12018c2d705b20df42898f0d025613cc0db84ed04d63afa00fc0131daa05b445786cf125a13842638031128e014c00f83270dd635ec05b887100c6028411e824303ca239417a8d9302c2058c09180e10a0a298c2ae84f315e225e43a6873306da0d1217ac1e511ca05b445780a1048e00c4029801f1af621c476a8955125a211417a8ee912250bd642289551daa05b445780130062251c029801f1af621c403180a1048e079447288910c1e1b3c1dd874d12f21bc46118c21018a27bc4d0897283cb00c4029801f1af621c400981e505ea3bac61942f59daa1c3448987551e1e30420f2c01f014208f4018894702da22bc0298d7b10e2018c00980b70dd6131c76a870d02c2058c09180f70a0a0d3c61987330ea90286018894702da22bc029801f1af621c4031860f04de0834050845711c902860b688af0062251c029801f1af621c4031860f04de33fc05b832709c225544968845042e0854107897301422a840b181a914c6370c1d088908143083c10a831101f2380c3cb87ad05ea031425680a105ae0792256c0c50f5a318416e42f582c2298c050809709e60f1c16e401f8062251c76a816d115e183c367892d108a23f412482f5095a23945978301066e06cc00f8871176e018c32e8cff024a085410782b715de2f643e080c9018a10e40b18403062211f438c401f85ea25cc0188053098e007a256c2f512e6232c11784579dd60c8a17ac16d115e23f41248031128e183c3678955125a21142d083b7041a085c47282f510e22edc0318cff08ae185c6b587ab05ba03142a343b7942e281217ac5210b6a00c426388cb022e2a9a018c4c702da22bc4aa88450856147c0188973076e054c17a84191af623f44fa88e5022e137c1fc8cec85eb0edc0b688af0a3e00c44b986cf18020bd21dbc16d115e147c01889730856131c270860f0d9e24b44228871076e23f41248c01083a1f243e18457140a2994137847d00ae100222bc21904221d6c6578e5a876f05b4457803112e60edc1fc8a05041a085c4728c4519610ede0188973076e115c5f3897314ca191c0b68891047226646584457876e299432388cb112226dc76c8936876f05b4457821717ce239205bc0531af62eda018c8cb0cc2189c2058bb31be1004e00980b702da22bc018824912d223f437584c711223bbc78f43a1934231aa018c16d115e02dc4b480310a3e251c290887100c6004c30786cf04de083467f82d5119619841d084570bd10e8605b89690062147c4a3816d115e148443880630026183c137820d119619842cf84d90ba500c60b688af002602dc30783b708321b3c4b484c7119619840188947074221c45db806319fe09bc16a820d095a0fe421c84a30d461a9c33885c70bd21adc357857302460cdc47e86eb0a6a1b247438c0c8ae7131c54e89b10aba1b8c3928978895b131c5c78c128063189c2058f71089a01ec6f8803107250ede00986cf119619841db89471ee2167c2f543b782da22bc21583a110e2018c46580130cc22edc2f68cff086e19c416a8dfe8743014c05b8969098e004c00fc52114da007c29084c7099e04f408286e313be295454e40b7802616d40b688af119624b442286db0c1e0e844a3860b02a602dc1068c290462239400f80df076e389c13786b70b52016c3c08316876f05b4457824905eb23f417a8890816f004c270816d115e183c1d089470836262434b80b707f210cc39683b6816f05b44578697049223f411e860b0db6004c270860f0742251c20d8989119619845b385d3016e167c2f384578ce21a8c50782b0876f05b4457824911fa091c11e860b0026138436d860f0742251c20d89891196198476a8955108a128c1db86710d3a02dc35143b78db6106c2f38cef0d6a352c0da84ad0d22115c23d87f116da15ca05bc8cb05e60b8c3498035076e02da34bc60b0db6004c270816d115e183c1d089470836262446586611c4e17b42cf86b50ce2174c6a583f90aba10cc25186a305e60b8c01a83b30e81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc01a88e5033a108c30e85ad0a662c540768b2084ab09544ac84370a3e10ea204c45b01360294051845308b20364249850b1e02102428a89410a0e09544ac8437087717ec21186e70a6a2d32204c0d90bde10ec435852b01b2116c22c8453014a028c04d84930a163c042638409006a119446f443b8fde259406c8693121a125c28c8696886f181c21d44098b5a115c37684230c3a0b3c22681411ca909564558961092e126412a8dc112c9095621b88df04aa250420580350b6203ac06c845b08b2114c05280a30136124c28585191e0221ac22b86ed107a102464d4437886e1256249846581b2116c22c8453014a028c04d85070a161464780846510d5124e63880d8886f036424a849307f2102c4a085150fde2594219840b1282183421b84250d0110de26389f701d630da06cc0d911fa1ccc4b240d98ae6256421b86050c2a184c30388a9128212d406c85ff0cfa1a9206cc60b01b1111e25a85270aee108c3738b4d088d10de06c86251116254406c86250ae625643178941086e2242317c0d90c4a15cc4ac84b50fde25942bf843b0c5e0b8c462443b8b4210ea445c7ef0af625922b9c0d9111615cc4a0488b8816189c537860b8a66232a2b9c0d90ae622a430c842b0c4a1fbc4b2857b12a21094287860b0d011fbe4558c1e8c4b116c22c8453014a028c04d86cd0da2222c4b245738ae618a412a88df0452387c13088ab01b20d4c1ae836111ee243443586d3183e25942bc8be31bea16722b9c25511be08a4190811f02161fba06cc0d91282152447e89650a7e189464185fd0dc615ca06cc0d90a92102c3138a6f0a7e189206cc95901b210de30385a10d9e10ea06cc8ab086e152448985ad096a004c29f862516161b9c2ff80d912a21d0436889209227152422d845908a60294051809b12261b2c36686d112ca3c04641833d1cbe1892489c9411156152422d845908a60294051809b11223c042fd853f0c4a320c49048918a1e22ac24b849509d6307c25e891312c910de4558497092a124c283851d0a52149c4a8886b12821094368889112b2184c49684f1183e10dc096896500c623dc4d288a8925b184c305489191221b4445586811241188e2d88527137a102c311830d089a111c1148233022e3782490cc1f12c9244e2a4853f13ee189247ec8ab12c2125c24c86f108fd23962638255006a25042fd88db8846249a465c5490c4922be371857b190522ae22d845908a60294051809b0aae31fa448c60d0c171b6c24b84950c151e1e25a86a68ae72544306850f0db6125c2b98786911715ec780447f8d9a1c92227c44f089a11fc00c48718176296430d86a4908b1b747ad40318db200c2421c6dd1de920fe36a89529073098464b47f1892a396214ec261053906c64218994835706ac0d8465d8db610fa308c6110cb91f0e0248ed088cf119c77641af8db206ba3e0c36315511e5e1ac8be08f0f1b6c6a546d78dae3d3a3bfc5171a75185e31686168eab0d447a04753837e1dfa3a7c525179500561ab80148e9702b45bf459d8c522d4a050c7510141162e2c587548407162c101455b8b16156a297c58b0a5d12ee2c584ba8b0f162c2c345858b161612009c59d002507f60fe80128403080400941ed83da004a0f7c1ef002515de2bb80128a831504009453f8a7e004a0ffc1ff0025147628e80128a47148c009452d8a5a004a25cc4b9002512d625a80128afb15f4009457f8afe004a2bcc579002515ee2bd80128b33166400945498a92004a2a7c54f00251cce3a580128a9b1534009469d8ea6004a294c529002507e60fc80128a4f149c009465b816a02ac49d404d91b607e43a68ac3143e1c1c0fb8ba10d0a013478240a18e8e1d3c0504625803a00643f745c78ea20be459344578bf6108c21342a7844a284212ac5c70026115c454842b006a17e432d8965067a1d2c153869d084a189423a86c304aa1a0c05d469d8e9638b22a5c54b0025196e2e3801306721cca22bc42b092a124c30c845710d61e1c21b843300aa016c19c892108a620e424b84950f2e259463880130a521a742a584eb09e2258435c84c102461f0410b820f0cb51f06189831706fa03dc4f8890c8f2f125c2498339183e152c2c780128f0f0ce4249849508ae21ac21585070a2a143c009869d12ca1cce2a58c1e8d3b00d44a884c70bf615ec54e8123028623dc30083830af61d2c56944578c32115a32dccdf0805182e27585738d6a10ea01ac573002600d42f7c9410b8f14546384035806a16844ac859f0b8d15ce01a859f0b4225642b985c7918a19847b84573806a15cc4b286b5092e0ce40298941087e25443718ca8843b26ac1898029043915ce01a86af092e126419c8724806b0ce401a89590c0e10ea01ac573115218a424c8495067210ec2f7860d047a250432d871d183e171c30586170069171e1858ae70b8e028232dc6290616196c30585c68cb7004c32d886b0a321a4c48689650026125c34bc4930b2a074446d888a8d271464617465b8cb619f617788c4839f061c2c18141039d196e03c89e51189185e17c8aea8c1718a42968b1a8b8f15242058f6d0a4e29bc05884c70a9a2c422b9c3390c1e10ea22bc51b18e510fe2878d4a8877125424c85e6879322142398469117e2da432a869907cd0e8615b851903ba165c064839685eb14640ee8c2b186a) (ReplayFast.packedGroup 6 0x29ce17c83da88d7129c1c4804f0706159428586d3193e370437786b11232225c1bb818714b211ac5cc887688d70d7c2354291809e23ac46c8821052223743788c9f14a7129c1c783910712159428586d316da1644390858f0c660784252812d1da617ba172c2e515e90a4646c8821009e23ac215829111ce129c1c783910aca142c4c5cca116da1c8432587e2852316d4215804f11d60a4407585b11cc22922148c04f11d61bc425385650a16138436980b109d6262c096832b09e20a4464f44eb894e159428586d309d529464ed886306ba216a486c23d065e338c23a47a98aca142c2c746b58c6619da027c50b0aca1b4c02784a70d6a1c862c780c70b211ad62b28e6b0bbf0e3c1c883890aca29da2e3c5650a162944752420788b2319a027c04f094e0e3c1c883890aca142c27086d3025a3a5c735832b09da13c454383370d62130420c8c0308b208f464f87a90ce211d4302820700c61d6455080291219081e2b2812d0da6142c2788419094e0cac19b823d009e13b43588c9f0ce211d41c783911cd62a1c05388070f461ad412882070c0a19dc31985c100a217e4458404f894e159428586d3009e04b419584ed09e20cdc35885e5193d013e25385650a161b4c02784eb8492183c05c84e706571ae419584ec89cf139c19b40b98aca1ad405c84ea89cf139c39040b98d5e177c64f404f894e0e2402787010b8e22843a880b91c6a194c79645c78a12171c51ec7510172194c51e45098142357c45e404f894e0e2438e832709c2013c1c18a530b6a29cc284885b09362282539c85f14e62272284c7011b560dd450a86c901e6142478d4a5394a6227442d88a111620d7c6fb4a5394a6217c539c5c711ad294e529835d13b6218a529c701095e0c7a4c5c85f113a23742e888e68e6f01e429581808a13045c08f8812894f159428584e10da62c3474b898b14721cac52981310d621be437b833309d60afc2f284a684e7159428586d3102a221442282731472262c3958a530df21bdc0988333057e129e253858e84e7138421584250a16205444288450c321594369838907220e3c53984ed0d721ac42608337193e08f433884750a12221439b881508b21d643d482dd00a209cc10c889294e70e241c783910a16205430c8565025a0cbc5398a7783c21642539c56514a22f2252ac69d03fe0f8a528c56514f5287e1c48024942f0b64652495186ae0be44a8869d07b9254634e895094230e0c5008af10e4e0ccc05e8633057e2ff205fc15d017e057a507c9ad101a08b479349f591aa387444049f19c0e19241898d6719ea00d24f7c35704ae2ac24f2c8d3018222624ebc21501f6269a4e6c12d0252113420487cb14e526f66578e5306660494120875a936f1d7c2d18211060e2d624d9c36300e618045978123047a37b459d8286934b0bc404182b0855f0a6432c85af055e0aac2e982f110650306060846908e62da440280890caa2d820cbc197169d079638081e50e35268610c8bf6933f03ac221499d8602282c5a38336933315cc4d940c18a8a03024cac073108d2626379871312f318d4319895892e7259c73c88d292d3153444c4967823a22624b2c74b0175258615f8e288307125c0c1402d805a00ac18c4917999e347c22682d7070a0f123b5c331066e0e1c3b54837906e04ec48b49598c1a33824aaca0106e90b3e2e7869f059e2be22ebc2fb0bad254e2878565107d254654282010029251e1ae83dd07be07bc3a1494184420d4c12b85f905de0a223ecc2ef0fb124ee2bd84fa926b1704532859f11b5249e2fd84230a6912e61c1839d14021c9c25c8671124d24b6124860f025a2752495c6cd15e1249e17186a2924307bc10080ba923f12e40094913815a12ea0fcc1f907c1243616e82728f0f18b43c3473f8dc615ec39f454f8e0e293203bc0770515150619c8d650b720c1435d80e5062903662a0854f01b123f60508afa91ef387c537881f04aa00fa472c53d0b0d21c634e820103de21c246fc9cd1409111e26385fb0846249c2d6844691b716cc36448cb84020bf41f0473b8bfa1cea462c5fb098e236a455c4010f8b1f1422948a9940a17f2317c75f089902fe05f862e806b00d478e44ad806a12b2012c0350049224601a8cc480cb00d4032488b806a3c3224fc035093d21ae01a8934908b00d470d4843806a32ca41ec0351d451fbe01a88448fcf00d460a47dd806a26723ebc0351df51ee601a88428f5f00d46874737806a1cda0ecc03503b11e5e01a899e8ef700d43d74779806a33ca2d1c0350b451dde01a892a8eeb00d454041e1806a07823b5c0351a691d9e01a87788ecb00d46e34759806a34e2376c0351a351a5e01a8d208d2700d46a14691806a2d0a093c035024d19f601a876a8c5f00d46104625806a3192305c035183117fe01a8c488bdf00d44eb4463806a118a2b9c0350eb1126601a8764892f00d43f34495806a1f72249c0350d21119601a877a88b700d43bb40a7806a029a22cc0350ee9114e01a87d6889b00d43b34437806a247a204c03515950cb601a8a8284ab005c11a40d997e2007400c87b8814b1e5c5c540a38d6e0cb42f5409b847a315201ac45b08b2114c05280a3013600d419c86cd0da6237c4b288f71e1e31fa01ac0d90bde036401a89510a16124a01ac40904aa00d424a88de806b147c36384df0d86)) (q (ReplayFast.packedGroup 6 0x29c4562841b047a33bc27885671a6202f40398947050e18cc6d241bf82760d6c5c6882e82030d6c0df834504a604020a2c41504560102080c35b10fe040438f8dd5017620bc2658144837f0d6c4638343037e095c36d8253038a0d0c0df82570db6094c1ad882f00de04541d6896502ed06fe1d581bf06b620bc24886cb0dca071608289df038a02ec3a58ade837f0d6c1a5835b00de0d0c270834d022a05dc0df874b075602ea1a5c3b5171a22e21a1c34b06850f4e03981fd02fd0d2e1ad86eb02860d2c5e08256820321fc0808e8e87a304144ef4343911e23241a18a75027e205c17680890aaa088c34c82a90a8a3a721a1c88f06b628cc53a871f102d0d0615f87c285bf0eb405d427f820a28cc13f80bb01ea0eb4360834884ff063451980ba84eb0b7c765416986fa22242ab894c82cb01bc6ca4015802a05a413f835b04ea05941a042d395ea0f4c1694281844622e20b4c169002a27bc1ad8bc10b120a0401e82230dae048c09f8743051e08f446483d111850a0617c8589050214a41ad828f047a0d0c4f78bc1102e1fdc1ad83d102461b5c4e38894850316241a189ef178227e457a835b050235d40918743051e1fdc40b823d07a116264f78bc101620d0c2958a6b140505a6316816885030d6c3e04169868623dc0b489c7100905a647b834313de014c6bd8169102e1c741a189ef00a635ec00a828106b625840ff85291aea209c2c481ff14aa1a7448f8a8492c327bc49dc35b12a523de0b4801506b600f447b8015138e088c49d88d2928f32144b08cee927727bc00a822300a635ec1ad8953119123de0ff8529030105a600a83430fee08ac0b443438276041436b4169802a0a041ad88f70d8224ec36b810d068605a41ed493b807a04143fb48f7802a09dc1ad84910fee005411188c28f8327ec5e146d786b627ec57a817685cb209c559855a84eb00541ad827500e62a141a2427b8c52239a00ac27b002a0b943e043d18a1e106c30686cf19090d0603986d684f723dc1e8825315ea0d6c1a0817f00e609ec36bca8507b50d061e8825315ea0d6c09f83410e860f6a1e8c35b07a20a1c0398a850dad23de0b48399083d22560298d7b020a205c3fb8953100914ce2998584906f045443346d78f820f6a347c51d098e1b8c49d467f88fa11ec21941ed83fa07b405d45d180f2278c2e880b1106d18e626583f48bb70ad43cb45b7847a181433885db0bf6267a25cc12315b10a9608a807102f102fe253854c8063129c40a82a510b204b4289803110fe32fc3008ad911060e0c1c8838f047a02fc07c80fb0b6e21ec25c816100aa1a7417c85e311960f740f780bb10fa0a5c1b982d30cfe18e43478283055518e614b828b044611bc5bd888c87030e0424a45e38d3a22522dbc87f10b218041c18ad9110a0c9c130875906d201740b081d10d3a0f7a273c71308fa100a25cc4a7054a2164096803110fe180465f838311060c9c0e8887d0d3a010a018c2a510b20c9c01883bb10fa3bcc515810b085900c643e82a510b2139c44b8513094e1b4c5b6812d11061bc440a88850c8e1a7425c82f3128e0f8443d81d102ba058407b805d00c62adc4448893096a192c32486a30ce200c2152c4e7112e1bc4152887f110a1b4c2db888307122bc4393887d0ad62afc1b0887b0f16045c6558ab7041a224c30a8c8b19421c4432587d48b6f0a9424d887e854b205444284a7054a21ec27385b71106257c50f45b783fe21f41758bd3070626cc50044e7894e152a152c4a70b6e0a942738261061601442a488f70a7e2232273c6d30c1e09242f685e913aa1abc2748724854b0c0425384e10da60a94058860f049227242738e330b42222444985df8a5a12d439742a5894e0a942db45d98dee18e22dbc893164a2b2407b85d903fe18541808153102a22143698529133a09042a588970de221f42ef802b0f0203942db45df8de2344c323869d0972273a2ecc54b12bd16c612d8474877303dc4d342a5894e16c4270842501d619c413083010da60c9c0288475077208f416386bd054916c607585b11492191c2a58b6d112d129e139850b0aca129c1c48391071e1b4c08c8327060231b40a984eb8e4229da20fc36314e509ce08c850b04e6129c3698565064e0c0463687210bbd09ce369850b023215941398dc1064e0c04636804f1076129c52985d885233af442c427382320c9c18086d30a1631b402784a7071e0e442b28877025a2a1c56c84ed09e2029c3588807193e17943f986310ced04661488273009e129c1c883890aca142c20f8119157e178c09684eb0dad178e55e88588233159425383890722013c1488273083e0e3c1c1850b09c21b4c74b8e6b1b82176427586d7024629440d0835f10b2041c08c898b10e5046608c88128343068444144eb8da615942858dc1094e0a44139872109d517662b2812d150e13ac278441f8a161b4c48c8897157a107c1af88b510ee04b454384f10656178a275c56506560e3c1c88c03017217642f284e688d709844d68f0a84e711ac2758273121b26b46df831c89d72af4235ca7f06ba11ac139887a88d71b4c2858565094e0cac21584e114fe0d7c297835d08d619c4027811d150221dc45a8997025a13ac2768337097a2434028810c95031b4c28585651cd6138474b8a5294ff129c235804f071220a44838a531231) (ReplayFast.packedGroup 6 0x226c1a1861306b60c9c45f82290d6e0c0c1828ddd04f616cc12b80af0392265213dcac506822562114c1270672226c1a1850f064e22fc18a83130052083410982290b422b1420d8959159a0d02114c89b06b622f42d982570e6202bc1c180731c960a1a093c8b9024e09ec44d4127867e230c140885d024e234445e82291172099c43e8997041a32b41de8b0086a722e443e899719823262133c87d0477039c4cb42298452234a11bc2b700c60b64279832c845322e4787887c824f1c0419f88c3117208a436084c9098e109411d889b05fe186442e8063024e10a4106826f047a206c1d54127917208a411d84c711921b0425e88bd067e230c1bc8237024e233211dc4cb0d820d4c6dc84af0641049e20d860d0a1e22fc44d82ff10ba2b14031823d048e090c277843502460ff41a781270706309211bc2290992132c45c8b5b04762e52114c8bd117213dc46982290dd6232417f84d310b908a645c86c90452099c11b8bb10b1232645d283aa84cf047443e4237942a22e40fa84730aae099c5f7823706450de636786d11192131c114433f917a0a0419f885d06f21b9437588d31192134e799854a8757154c5f54379917222f4140833f06f214cc18d820d04f6226c42e83ab09ee234c2a581dd0e02150c386855317d618c42d888cd0c4e2ec42698b168b6322fc30a8c810a1a165c3e988c9098e24d227bc6fb09ed162638084af064514ce21488b889ef1d1c5ee448f875e243a214c99710f90f4e33a8247071636c4354872a875714642a54379957a21f213dc35304f62fba19fc87d117a2344140885d11723c3c4cb88d3041a039c58083bf0a9a0cfc28688c8867f0474263851f044e137c58b83f913690c3625a85270c4602c4397428185fe22e2119c733181508a62d985530a86215c5f542278bf6147c2a2815188461874140817081cf047455e854502a208a407382330ffa132c0c489df02de15342aa852f17d613dc77740e78452141c0a888c30a8a083446680e7098e148428e885d044e234c18685fb067e06760ce8f50861b1b3445f881d140a29941fd855711a21bc457887270c9228ec2b086750bde3014603422790ba131c55e8f0f0e0e1b8c1a686c9142a29841bc88bd06d60624113842c81cf054446188cd0452141c55e88c901ce0c344698f0f11760d34651841b113634cc1b0885c869b15142fe834c867f15545f540e782a2109446488cd0452230c10686c7097a1b042658d09059a234c29986130a0e1b4440e8a990de22bc429487270ad62174338806304de08f424785a1140a106c33982430d7613bc0738764859b132c6848db90d8a1b1c21288c9119a230c78788bb19460b32114c3ab02a22af408e8545045208cc44d87fd0996062426f8e8b13be3bc457185cb1c763a0c091833f05920de445d8641054217ec21285b087570544461811d041a233408686c70d8a132c2638db91a12109418688d31e1e22ec1db82cd93e60b1c166825a82a3047410683ab02a22c5c69488cd07f226d445485fb061a234a0a8c3ab157a14ac1e988d30dca0544114823306d61ff41cf8ea082a3147c464852b10ba0eac1e988d30dca22ec09685fd0aae234415081511d4234221e9c51f061b0c3446443ab957a10a428385270a56147c42e88c907a609cc2b283aa87a7147c46983d30a67155c4684429885204742a2820d162e14cc46985570a9a23444da83f909be131c0a883b48a670c3446489d1136910a62a2814f11a60c34464851f098e108c30e81710396161c2a643ab91760d4470788bc861b155c2a68a9911a1053e08e85450e0e0eac0a7855711a20f4c18681510e7a0d2e57b837482a33c3c55e83b3073e268c45e8151069621721e9cf0f157a1514293852b076a21741cf88bd069720e41b5414f8a8a0eac7878abd0696149c29583b5079e053c114836a876b1c1c1bb8375030e16146d6434b823a15141d5830d06950eae263834d8aaa26e45f5434b8e0e053c1bb8375030e2bdc3a285330a99053e7878abd023a0f3c1d989a302a20dac0a78261148e34220a8c36100ea07c411b815114610bb607c87588503072c2c3427f89de1ac438a427b935a047c3fe423b8cae19a20fec0e9025a13120e2ca13118d06fe28e89b0837b11b46ec418586ae0d141f18f35040206f400b823b050e061403e41458aba004a09fc52b081a345473f410185de335a049ceaf027e01bc0808529012620bc2658eb8827f0404294835b02fa04ec417828106b604042948d71030207f405d82751171024e080835b027e01bc1158529022a29b40c0814509922e542a4854d03fa006432c8092827f16d40df813b027e09ec0e241bf837e0d6c13f882e837f04041ad852907a50406080813b027e06fc31481c586b629c452b882e837f040409f835b038a02ec03981bf0696211a0dfc343037e23b42b2850b0da20404091835b09da1ac4394838305d907161a181bf11da040409f813b06b607141d582ed8e62254c31688dc838b0714037882e838b094c1ad828f05da22e20dfcd31038a04041a58257037d0d2e4738343020204ec27080b106962374562823d037f06fc45c434b94d620ba0e2c343020204ec270835b085207142958d31069639fc417434b8a5601e406d8449081a20ba0e2c3430a161b44302871d11ce040409f8123104213841ad88dd18d2))) (q (q (ReplayFast.packedGroup 6 0x180c16387450cb6161203ac11103e614ac2aa82a5146201d4048854517d62cb43848e211ca905de5948176895b00bc048449f838e239221fc37f16010cce28a86130da6129c5fe838f0ac21c9c22982bf0cea1f2c731833308420c1c3af876500b210d2214c1d50ac5056e40e88bf014a22ec38685b50852098424f83010a2a1b4c62184a70de232843888a3b0c9624fc390858f0b2238ac5788dc10926116c0ad88090eb610fc35a824b15b1127e18085150da6003407c8e63024a23a433186010efe0af424980a70d221e8c37882510b421aec261847399421c44325849482b70c04621805f02b6127a21fc0a511760c043698c430c260e8445f881d024a10fc0aa84730ebe1d8c20482f70e2a09544698e2b0ac2168c3b34473814a22ec18086d3103a084c2d283130b820954324870f11a624fc2c8443f814a22ec092830118861b4c45f881d062a269c0b18255042635942c688d308120bdc7154429919a029445d83011886184c1d088bf103a226c59c8b2500c6282c6c0861118ea09043ad87590f92373c05f842087fb1e8422642678712099a05fc8d1014a22ec12a887d017e234a0fdc1fb05fa03721efc33d0e890eae088887c8743145414343798a1e232428a8507085615ec371817100a61b8c2bd873319060cf42a48e5f17d50956386830b04aa21f20dfc6e3037d095612a88b885f71e3409a42f78de61bd42294023804600a4137427b86122c2212ac04d12c508d6106818483f31b4c307873883df17fc31241858c3230e2093c69d07be0f740f78a58814b029445c81271ce221f2052c0a50732049a052c0a511a205360508bf4814b09ec469812706720c2c1dd82fb014a00544f3835712ee0534461860d03f2232420d83fd12a618242da869d047a06120fcc6eb05ee049a0a6c1270776279c00a885d0c8e18b40fc887d029a156446441f98d3a1e1a0a6c5130c8e1bc464f85650ce21a84251858e814b0bec323827b11a61bc40938339117e207444d8379029a233459c864b0c9221f45d682350b660294461854d02a2232464f850b0b8e322c51d87e282a3131c28f8150814b192432586f1024e0ce41dd8327117e207405281f90a2a232451d8cc710ba018c6568e6904de0ad45fe877515e107e6378850f193e2a642e38c8b14761dd2052c1270d3a07e405282d5195a217211ac33904f6234c17d814d1672207444d88cd10fa192432383790de21684502823511860eac6ee88c9158a090c41e8843060a10fc2b58764846b168409386490c96191c1bc827b11a61bc419c88bf103a10ac2a682351192331c42e85191cd228ec3f186750cf908d628586f1193e159451d867513150536323889b06160e84214862708163dc45378df30baa1afc3618255046a336c6748ca70a3e053448744298b6a191c1bc86f1067222fc40e88c300a60ff446484c70dd635ec42e851b00c610a423984630c9a14c43fc83ab1dde083410a8e031bea2eac2618be50ba511ce23e847b087110a637584c70de20ce431a86330bd21c9c392823d0486091c0db855d069e13ec091851d15421dfc07d80f90c5d0ff645f850f083625e433f84630ad63b3a1d5c127117e207466386eb10ba146c0318cad04de08f41218247069e048c550816101f603e43af84ac87430c2c346825513010de630c86150c1e230c64988cc85f709ec5b688d285ef0bdc43e42e994b20f8213dc1270393013443e41278456049c13d82fb119a0ba442e81c91186189c205852b109a29bc1068d111db6137c32f84c917d50726093827b05f62334174885d039222fc21586190e2a293c38c86f30dea0c4c3238463041a1a340298d7b1192143c1a5c41b0cfd0ba611588bd024e09ec0e482610616054c1b68339117e20741a58c771dce182c46982e90e6614640ee8d6f18950ba61a3823d0dca09841748bbb1062183c33885e9038a167c2638a1a869722fc40e83c7078a3b9c16b84ac85f70bec09381c90c2a085c45f881d04f60d061598e9285f7049c0e488bd0c2a085c45f881d04f63a4c63b833f062600b428d8063195a0c0c5d582d7095a1bb45ea83c685bf16842f48d6b057a0f12146c28d0cf107260e4822b845223420e4c22b119a072442e88bd024e22fc40e8890851f1c1c119428d85820ae41e242878a9a21f2140c41d0bce17ac15f824e845708ac093822911a2258c580414d829a2b5405a8ada84fb370c3e183031a8908ae46986e51136316c11585530a862faa115c8d30dca0ebc383822b0e660d2c6de422b917a234409389630392217445f89bb03ba0bd41e584610741072644d835b03922334140822b11a6339c69887fd05f6295a115c1c9119a226c11585d1118508ae140889b0456094c11e81c9119a09f41a1835b12a607b4713859f15be29f43fe42819136072431488cc8457226c0e488cd0c520724466889b06b608ac35f8a7d05020a1c09d87fc850f28cc16f83448503226c1ad81c9119a08ac35f8a7d068e049c19c874b15be1ff2115c35b092202bc146822b0ff909f61ad85b30bea095c24880af0f9e0a320e4c89b06b622f40e488c300f20a0414382570be61cc413e828e850f226c0e4828711850cfe1898d671a320c0c182802d18750a1e03c835b1afa0d0c27080b10ffa18b4535428184f6049a0e4c127039209ee4b182298aae21f20e4c1270672) (ReplayFast.packedGroup 6 0x78e36781e288c7159c62b40c7818e203a228c41b0a1e1b4c35786b11682389a212c1ed00250f0e26f83f91a2d0ed65b8802e87571b342b78728874338ac390845a826f04dc531878f0b52090c3e68c5e86f32d9c01743538e0e29e21a6c2f3005d0d2e171890885d7375443f42e79dc200ba166c7211c561f8a14ecc410ee90a1e130890c84ab0bac01742299cca25f2104c3e90f8a100a0e7c3431af622b20bec56119d505ee0eb81df08b5056e1608b88829f0af41274119957200ba05fc66b005d01fe0bd807f02f9029637e8dd08123235408c88e28067252c282402f845221f404888bd014a22ec369881d11a200bc42e80bf06020a1c0a785b500660e0c1cf8a01158e2cbc19a88d3017a049409486f115e21c9c2b082bf09261df435d85d90bc208242d54033829e00cc461887d0aaa15145f581cf082a16bc05288bb012222f4017885d0ca229bc2e9862900a20834308889a829f234414380bf10fa024445e8033118600bc42e814f119a056c12a88d2839f1c2414e887c817f21f42a6803311860e8405288bb012222f445c887d023a0b3444d802f10ba018c63a80bf03b612a42cb40bf917202fc048814f103a3d4c22d40bf812222f443e811d059a226c017885d0066230c05288bb048a13f40c2407588b2319c1384033817e0c2c04888bd10fa01d401940bf85ce073c464814f017e22e2195c3111cd90b9e0e788c9012222f405288bb0a96129c46987490df6270471a8543119e2faa166c35d063d073e28f887d0aae21f41668091117a23441c1839f1402234c378887d014a22ec01981cf03362cdc2eb889a839f21f404888bd039e234c1cf82cc839f024445e887d039e0f3c166c4c71c2e38dc2aa8beb0e120a7666087fc839f21f42a282cd012222f43a888d1039e21f414e88cd014a22ec019830113ce029445d8091117a1bc436988bf103a15545b68beb0c961c247108a11159d0a7631682e710f9073e38e889b053a22e443e81cf119a189c17341cf814a22ec04888bd10fa00bc42e89d709c210ac45f881d0422073a173c40b0aaa29bc790429d86160a72166c0910d3a22f2067c1d50722033a163c32b066d0a76019887c85371a2c0e742118c2a1b4c1248b9f1802398c20e87c9137a1d6c65782c104220cdc00d89cc852b150c0a8423b881a047c26f42338a7a08ae0e3858483df279c316869e839304b46fd414f812222f40a781c911a5073e49381518bf605420a7cb010455039e3ad81ee8123029445d88bf103a039c04888d3071200940a7419b898e17ec4c9409190fa02441bc88c30a0e0a1c019851910ba142c464819b01ce0a5446680a511761b4c45f881d13563524014820d1672084c31680790f0209ec11e828b05ce29c45a281ce83370e0c04883791186039c283887d014a22ec45f881d004a00ca073c0e70776258c0a7c0910a0e21f41d080331185024643e8295119a039c05288bb077608ec1c1838911a61c1c1198a27077a33044cb8abd06ee08346848091152600fc2fe834d0336053c1664233814a22ec07388d104660a5477e887d119a22fc40e87150e321bd432586970a9908ce11d887d078208cc06485970a9908ce05288bb01ce234414a8efd04760e244698707070a0e1c1c1887d119a20743cb8e29173e08cc2fe8e17076a131c1a6423b814a22ec073887d117e207411d88b9144e0092119c0a511760e0c1c4823311a50a5614d82950b6a039c46888bf053a230c1d0854906a61c545808beb0de61bd4469871908c61ccc45788c9084a0d2c340429b858e141c28a85190a16230c42e88c90816131c14d42c7858e0d4e0738a2710fa265c64c823b07062b8a163c29d1186039c46882950b6a22fc38c8b01149e1c54323863711a61bbc37a846308ee098c5f5855b03ba2174163841509aa1ff455189f711920d2e306834a858f16bc05288bb14de174c0288629041a0c4c44d8b0f06a50a7614a840b0c4e29bc5f5855510f90a6e1d584de852b151443e4273870a32d2133c387066905c61808ad9165e06cc22d844d0f4e1d6c6b2829482d70f0c1e0802481cf2fd405088b9014a22ec3a3826711a5033e09481af0ad206e2048c0a5117a217414e836a806722e44cb854501ce0e0c2aa8ae317d61c241bb8375030e0a6c3fe803f017638dc01984b7098e114203ac0a5117600bc293851f119209cc163402f819e0d7c45c8363113612bc08881f302a60eec05288bb0aae15342a2855511a22fac0178179024601d4464814101220e846fd86e71185024609180751192029445d860115b208f412282490bf61c2404881710b36161a048c5fb0706029445d8631117e207420c842309f2230c30c8ad70122234c5b683910cfe2ff427540918c061d1203ac0a511761b4c28584a711a61c0c3008ad9070608f4124859b0c0617f420c89fe805f15542a28beb0a9a033c0b5802f1192142c03a88c3084a0242017c11103e62a8c25681a5005e1ff2256c5550a8a2fac25680690ff912b638481871c4202ea067c0cf03e60444257817b0282048c05288bb095a18041c18a5907b5033e0f98111095e05ec0918181014a2f6c06784ad863e22e2067c0a5117618041c181a507b6155406784ac895f14a429080a51176232425382c7809a234a048c36311921c2444d80a5117622fc40e84a7108a234c1cf85fd0b36)) (q (ReplayFast.packedGroup 6 0x48c03a81a105e60aac0aa82991d3e174c4068df503220f420aac04d0cc20bcc155860f13220e0c12489d5024601d436981f319221a6c4f28dc10aba0a5c257407b809a19843078991070607e435786d300ea246417982ab00f60f843a68985094e1c940aa896e80f70a5c57a404f8e021c6c0a982490c1e1b4c71e840f01be0c8c1068c270036013c1c782fb089901365cf807b122a183c4c8838304922754091807504c201340f080bd0036083424d88e71672224c08889c31016022459684a1135101361c7897f122a013444941e180f607e42d3860f132209244ea81b3008e1b4c2f68dc500ea054c24984650fa21ef41ca81e1094e05f420e82630bdd01ee5cf807b12fa183c4c8838303f216a4357824913aa06cc0238327070a382438381590e2a0ef41bb8375112600bc1368c3d052e061c10f80bb0f3202f422c415983f21abc065407b973e01ec0a688e682ab15742908cf080f7183c4c88b9f00ea0c9c03d8e09122a0d7c6c3831d063e00f4405407b8c1e26441c18b9f0df61d1c71a871b166a2d9474640758a6624b403d851900ea092430786d31cc627546e281f90bda264402381290b3e16a40ab82b7045210740318611041a05642448155037f313c6e44155856e04a402381551b2e081a0acc2490c1e275429986d31b8a24b403d85190bda398c0fc85a913221abc03a85b509cd01ee299815900ea16d4124860f04c21b4c73189d51b8a07e42f6899102461abc2d4841909ce141c03d8507033e131c54e81bf0aba1c945dc44e78c1e09240238157056e04a4273841d0f921f443ad849300ae008c63d44e7856e04a402382490c1e18440cb8155040e0f04557419780c603140648aaf0872008c3b48aef0f8e1e6410f831109cd05662a5807502b225bc21580530d1e261428e84c70a66184410680750492183c4c889d519e20e0c1c481230afa15dc48c8501005e122434e8b8f139e065c2088df515c22d8a0acc54b129a189c205853f14de1524629407580ea0562114c7c90fa21d6c249802317f505665cf822880eb14cc2bc82490c1e1b4c5cf89311092398c0fc899113aa17b42d4812d0252055c1de82b70a0616940ed815900e9169628c8d6f0f961d7c20e8023155d140e48a86d30c1e09240fc89d5025a25ac357869d0a061c942ae85638a3a33c2281c2490c1e1b4c35b85a112fe391c19b85ed0706048c096841912d61cfc371857b0a05055e67f8c3d199105560ab8155004631f415b84088a67158c299457999f607e22b1c57910be2cdc6fd8383024607e42cf85628b47008c13d87808ac700bc42c8291138619842b1407b8c4e01ea2bcc261064e15e41b58b9f10e63024017459b84f6332a2bcca3d10ee07e45cf88730af216260858585956e00ba2bcc59f1a06191c01785639d3e204a2acc6f10eba33c2299cb9f10e513e63a88bf489ef0a64017422b94be08ac3a244f182b61dd226aca2910c5134e05680b5040501de316884f041a01da25ec4b50b5a21c20c7c70706ee063c23780bb0106335223ac667005d115e19e8b9685cb1ccc2bd873a8477131c5e284470a3e051c11d82e4845b08b40174427948200ba212c85f005e0a4473c439192da00ba142c285005d0ca6330802e852b1b3c5604269896a1092049c09311a9073631481cc8373153444941af86fa287a0d5c33d0d061cec538855d16061a92038c5690722323c0d781ab037100ce019861500e209a44bf84a70a9a00c2134c071047a092430289af0d8e1b0c2fe86e1140e00cc30a82690a26142c439873319d21cec1fb85790a920072134c23d0c0a092419e8475083226bc36185fd00661b4c13484f109de157435c8b5107bd09a630a8071049208f430289af0d8e281c019812d10e600bc67488931d760fda0a0c22f005d01c61348249044d00ce124823d00660a5430a8605140e21cc4b585330a4a17ec23a84cf0c42186c405814100e217c405d429584920a5430c822712890a56124823d0c3e09a630c824901d600bc33088891d763a7c3fb4033847a092430c86d3064e00cc13482950652242c30f89108653092430c823d064e1b4c01982690c2a134c14a84bd0c0a13dc1c48e4519290a5630c861509a612f43788605122a14cc7048b1908e909a630a84d304d2281c4b5897d052a111a134c6190c0a09a42fd861f0dc22534556868684d32514429896e8067092430a8619006617ec4a2896b044f20ac017403384c20c9c0a9803306d208f412486190c2a134c25e86d30c0a135438686f1044e03ac21384430ce21c9c1c18391065e0ca4093883b0a3209a477c4227847a092430a84d30c0a281c4b584570d8e224c113844689ab186430284f90a66135227ccae709f114ce30a8a07084625aa26ac6150c0a11d421386c301d614ca019c23d0492185430284d5140e25ac2fd845708461b0c23a80330a6725f43a885430c7900ce11e860504921354503861512d6108c23a867108ae1b1c36185fb02a6186426984bd0da60c9c37887270e4a0e0c2ae803306ed1356124860501d61352176cddf099613242458b2084d309a40af8deb01f60bb21eac3d5055913f600c801d07e513e64a6861f12dd13de37883890b6e1c9a26ac9c5005d134e30c8605185a25244b58423067a11d225ec97112fe187c4a74225844a00ba257ca3f017512b65158ccd05c9) (q (ReplayFast.packedGroup 6 0x18e4086408b845a18e2017c08b005d063e0c7802e839b073401743d587aa00ba256c4ad005d0d2e1a5802e82cb0594017457f9c8200ba13ac275005d0406080802e81830304017457d941e00ba157c2af005d15ee3ec802e8af33a7c0174577934a00ba2b1c8fd005d15664a0802e8a9f153c01743a3874600ba2a8cbd7005d02de05b802e8a8328ac017453b945e00ba165c2cb005d0a9e153802e80d701ac0174533903e00ba296c76f005d148e425802e8087010c0174503943a00ba273c771005d1396779802e895f3c5401744a19d7600ba24dc59d005d11ae792802e88cb378c01744599a4a00ba218ccd5005d104e57f802e881f350401744018eda00ba1f1cae9005d0f46209802e8783242401743939c7e00ba188c53b005d0c366d9802e85f7356c01742f391e600ba178cae1005d0bbe5bd802e85db290c01742e9944a00ba171ca4d005d020e041802e85470a8c017429f853e00ba170c659005d0226044802e855b0ab4017408d811a00ba043c087005d0afe336802e85570aac01742b1856200ba154c655005d08c6118802e85330bbc017429785e200ba051c9c90542048c5f680a284d307fc117c2e1005d088e1ae846a844308840174085810a00ba10fce79005d07e631d802e83db0e7c1ee41e5852e00ba0f0c2bf05822cba0c1c1b71e5d039604c80970aea1fac3f687cb0fd2107433c8294806b145428c80e506221c6430383390a2a146407283111afe086c109820d005e008c1808a9b0a16192c0f08781160200d413d87cb0a82093420e86f503060a520f0c8a310ca01ec48e8079047a27a2072c3010672181c54d85a1134e2814532833f005611f438784010d761f1c072878901f9008e1808339153609240118ac881af142c28c851510c223ec47a84c719d222042aa854501ad023e047802e82ff085c5024179855200ba0b5c223005d05661f884de81b323bc1a188a0814b1c344f2895a814300bc1af8c1d1b0e219a03dc3eb07de17aa02ec05d14f631f203ac1e5005d01964e7802e809b2164096888e8027004c001859900ea000c02680648027000c03280130af6158a026c52319e1004e03a800300ca148c36980a1002601ec5cf8389122a01342ac8918809b029406c4013809a004c03a802f153e2ada050c07500260d7c00181ff00ca148c124860f00f60e0c1f182d504e201540bf812313a9004e050815911ae05ac03a800303fe0284032852300f60e0c0bc88ed0af61cfc00987030e0a12045f9417980ea000c03285230da607e467886af0eb905ae001869c82b3028403a800300ca148c03d838911da15ec67840c3860205ac107831281430c0403a800300ca148c27081530492183c369832700f631b41c18dc503f233c435785a90aba15ec2be816b0e4a028448d81ff0d3a0ba2050c3bb0aa2256a045c40b062626ac10680f70ba634a449b865905d9019600180750492183c369832700ca33dc0ac808b00f62e7c1c18949122a14b4704873313aa1c1c017812306ee0dd414b81ed04d215fc5448e5502f1022e0ac80650142030c369860f049233dc0018075121601ec1c18389129e00bc3998707156e022c1bb810f02062762061c0a100060c32050c0a10162000c03a82490c1e1b4c0614159814202c400180750492183c36981e102b2030e2ef80c283c302840ac8b9f11cd019605088e300ca01d4017822f1a7a0c8a0bdc2e3005d05663078075000626441c1835f024d028605080b102b221040178929000601d40a982490da62cdc0fc83830b5205ac1be891103fe1a744e7416b86020c4c4d582150b350566017816b00ea000c369860f049233dc0ac890b03fe05ec6468b3682f71a74399890b09ca253a0b5c00300ea14b425a872f166e07e45cf83830d5e032c48a869d000601d448a89dd139d04be3638ce907250286058800300ea092430786d3014225bc67b894d0a5a12d45cf872f12f9030e4718cf711b90286001854a80cb2e7c4b54023842e008c032404d973e25fa001c0030a0e0134369860f049217b420c89d5024602840fc86af19e2157439280c31442246a061c1f90d5e1b4c0018507014233c42ae87250492183c4ea85ed024610644d886e313c90286124860f13aa000c28581f90d6e1b4c03a81530a2a17b420e87d10f2204d407080df0b3e2e7c026850712d624444a2840b0142238c4d3820d141102861af811706422d6c26f407b8c1e2642026c60f1322092430786d30bda000c28a850b083a1f441c3804b070a124c3078a1701860b643bb80030a2a142c124860f04da083428381f9173e167c2c9855d19e225ac50489448007092430786d313aa37140fc85ed1322011c0d985a9009a0e14001812f09d201ec1e0859080f730f4138875f1a9e1132001c60f132201340fc85a90d6e09244ea81b3008e1b4c2f68b9f1b8a01d40a98003070a06cc02382490c1e1b4c03d804f08ca124c3c787d10b2e04d420e80e1086226ac1de827080f71b4c0b583bf187a245c18a827b0ebd000e1c2824900060f040bd826d187a1e6c10f40038492013c23280a709261e3c3ce87d10b2e04d420e800308623222027c793142d0136017804d03f21adc3078991049227540d9804700ea19840aa820d00f63d2437f80a1009e235a0aac26d00360adc103407b805e01ec026866103f2167c124860f13aa) (ReplayFast.packedGroup 6 0x22320aac3bb01aa08bc52d834d13b2064c1ce81c307c21d340528031111e131c2908a9d054a2032079c3bb01aa08bc52d834d01e203cc0c68155055a13dc0f2836f111a02ec1f083db09662ebc34e874d03f6127c052817500622a74447415581e203bc1dd80d5045e296c0aa8383140237b4043887b111a2cdc2994155891a0bc206ac34d077607fc57a81eb03ca0e6c1b980d5032603c417880f314c20dd41f18475014a127c35e84851c02296c253888f163e14140b985250746014c30d82d31b121a8206acaf503ca0e6c065c53906e5026633d822e804309842348e5d0b6a1524245848d08ee205444280d506160ce410b8d810196220c1a682ef0c2a14641498ca10e2a39a415882290472008404c8a5b0b82013c31280710eb2055204cc883064e360c04c80a4845311a472e854901aa085c06588831b020c2c0a982610b6a120423b834d06d20bbc30a8519064e0e641498ca11cd208e4010809911321c1c372874d06222d7204cc217067220544428a3b036a114c3ee8c7f175602620dac43d0ac20666715877481ab11a472e854902a616d42a98487102a21fc30a85190e2a15f4256820d01160c6c0838e6901aa06641dd835114b61b4c027843d1ea617fa0ccc51902a6068427281dd0b2215742b088991746115a083c08b0636137a06ac4691cba15242a98477110a1854650871508e615cc3db87df09b621fc42c85070a8212b41bf859b041a0eec0ee80df1cd213942cb8327095610ac0318cad0a5e058416b84e1191e1de202ec715149e1c64379877b0625013e02780750e9a017419e85fd06a501761a680750e9a0eec28c800302ae035402e810681ab19c412482610856018c67f85dd18ea0ae410386a5090602f425d405d8a321b4c0ab860f00060d3403a874d01aa0c2c02e415780963004424405d8ce209241dd815713920cdc1c181b305820f843a0869103a2157402e41578492398c03d86b7060e17ac0ab8c7504e20ae41148207083a04b46f5415784921adc2f583070d72398c03d805704d6318c0ab812d09da0a840db87ee820f183c12486d300f6322c137801b04da011402b82dd139a34bc3d540d5864e09840a9836903d9013e28c832704c201d40a9832901aa0da4027874d069a041c001860f049219c4351869f0946189c0cc8063030a10e410683f9171e0d4a0ccc97b1111041e0288642809f01d41948519064e098407281dd186a013c1068107067a30b402886e919260b0c12d84110267244c35041078da6000c307824900f61844645826f0036015c4e6876a809f0394194868d009e000a072c70d0341013e28c807501aa16d40a981dd009e1c342cb871108f618cc32687f50fb619e461f82d71c71013e0ee860f0a321b4c35986f5139209cc027839681ab0c9c13081530a5a050400186710ada0504194874d069a1a8c34f82b1090a034431384ba80eb25a403a81dd0bc1026611f819880eb054406a8075059e23b44b4851912e622dc2cb847b08f202644bf86151a2d035607280d5130903963188e4c81ab0264650897e80eb01d44bf8099859e23b42c48805023e161203ac2cf11da25a428c80750132048c07285910ace04b448280d50bbe246a06ac973116e035444c8cdd08b20e0c0838804813323b449e8973116e37ac0b080630131039616788ed12e622dc49e89690a3201d424c87ed026603dc072806302c216440da857481cb25c4263893d129e147c26f843b0b2e164407287e682a335644c2413397f6362c04cc7e70b2d01d64b48519059e23b403a89050b22157c4b886eb12e622dc28c8153013203dc6198323123608b42cd8133113102662638d8b1976147c4a74075859e23b44b98153064e02644c280750ea20dac18f89ad023e240204cc53112d2146416788ed12e622dc49e8f6f0b2e10a42c8855f013225fc30a815100c62abc254816101ee03842f3843519f212fa2f3c5bd00561d640c2415192e225a416788ed12e622dc49e8855129e08440a845e193ca246a108c615042209244d0409992d20b3c4768973116e16d4296864d00061fd43fd87db0fc2161433c80f7013231e22efc9671865175e1b58541135a166a167c2cf014a1762167c899059e0306060891a859f25a46ac89850bae22dc49e885507760f2c2e3858b05aa25fc314846b09360894273832908220b3c4e584ba8baf25a42eb85d9829a26122ebcd2713ca246c1e589bb05ae0b641cb416383ca0aaa01bc0370241017e15b8aaf02c6310402f87968b8f370c2e345d1876a385c2ce45cb8fce16522e3cf5905ed17061dd830114b5146e27b834a898b280410088b285ef1c5470282f686f32be435042679c76277c0c88e82807b0ca41bc85cd1be200f44f041318262099a217c4c508a50b7e1bb8ad5091d076619c86070b420762146c2170426086c2d0860706723ac41828bab0eb61eb4400879f029e07661e283c71ad603146b1414f987e053c2f440e38672181c1be8d7f0b423ac46a48a0506320c4c1f4802d0606038c5d5875b10021e0419f828d0a36256416f82950bd20764217827d078e05842798c770fe11146444888f1102168430383391d620c04228883c8b6f18a470f45b18b621fda2a8c0b30aa2221a2d8c3f507e2045c66845ab83b617fa2d3c5410c71169604583228b3b007400c859b885a204a2ccc31b045a))))) (q (q (q (ReplayFast.packedGroup 6 0x221418c83151afe2c0414640c7818e220c0db8883035a220406380f7134e0c0418a820d06fa257c26e84171cb906b60638883035a06cc0dbc11f10fd06ce44c856319b106b606380f7110606b42d7811f10fe06c67278e5c835b135c50d40c7818e067e2c2887e818f0a3c40a8885110603740cf887b045622043078329035a0b6463b83cb10b23b6c44480531af6223c739850f018d06b6194819f10f6070c0d68815110a220c06e822b1102183c36781b31db606c4444805305820af46bd8cf7111d06ce1c1830b110621ec06e8885102a21641b68ee70c16226438386e5068e20c40e2837b1706276412e8685172d06c61948881102a3b6c0298d7b03622c0419641b19112223c28781b7036606c20d6c815110a220c06e819f10f608ac440860f0d9e0f1c1e282d705b20ca458081d310b23b6c44480531af6223c739850f131208ec0d481ad036108ee22689470f1a342c5c941d383a6222a0c7c7070dca0bb41bb848f031e03c4547422b8c1e1b3c4d58d49049200946fd8385041e08542d18c77081108a64d582490b45070e0a68896833f070c440858510fe089406e846b06520a3c314849b039a173c20a86c707ee1b3c0a68267112e048c0a3813b111e067c739827e8387161443f822504c216d406e8885102a0ca41478629093607346a489ab0b9e105401486c707ee037c3ab8267049612e207ec00d01f906461ba837703ca06440c680bb05e229c404382b0811f089444b80bf1626023c72e40dd8452037443f8883038627f2114c86d112d070e136888301ba21fc0e1837d12be0b6c0ce8e5c83870a4c440826d0456037443f88831356070c43d8339110a2054114802511260e14109823b05ed0a4e0e1820d1106037443f817511260a3c442881510f6095c10685f905320a241ad885910da171c44b428f829a257a136c5b3047d08ee3d08d6504a209ea115c89705b6215c3ca422981ba21fc07585f5054e0e4453e8647112e257c31c8a5d0e26226437785fd0d91070e10680dd10fe0984497817586521a3206ec86d01b903ce2998e5c81bb220c11488970afa220c11580dd11020d5442c811f0a66150440681750386223438580f283870c8c1068c250a5a224c30a8885102a11dc0e189df06ee051c3778707111e1ab444c83ab12561c9c5b6856b191619242f741c38b4a122c191820d0b6603c40c6834f10de05ec11e80bb05de061425983711112236c2d682050d4105d62a0880d075a0cec0bd817481bb14b4449861504c2220c08f857d064e070c1b585330a8232ac2d2880d041a04e40bd81730d9203742cf85c307f2041c0b7817593da0dbc23782ef111905ce383870b113222340188ec3197103762a0880d027205ec655820d06ee0dd4364846f03ca0a8c2cf888d0176170c25983f9020e05d40b980dc845709842968883023e15f41c1823b064e070c1c4836b113215046558707067a0a3c2d2880d06ee08ac290874f021908ee1c1852d1126185444b811f110216cc1aa885905260ef41918533041a09b4656823d11120d3c11d8ad506ee1bbc150c70b004300844464293910216cc1c1852d1126185444288151afe31dc191820d152a192c58088990e0e0f7c147855d189607746938519046e172a11fc1c3110108a643d8221843e047e08b810b023e10b475a41ff898e2f120fdc5f300f21d3c50141eb81aa257a0e1c5fd0bf62264018888e838308841b089ea83770a643c341ab841e0c0c1894199910a20540a980d50185064e1c18399166e22020b8c4e914c5057e37884a70aca066454c415580ce1c420a5c34d0e9a1c1c1cf81ed165623040e882030b22033406d855d05621a9c4ba82830dca0da2033c5190c9619243878815110a0ce451d80cb060a03e46c083170b7216ec2de86bb0982130c0748473092e05740af87730f920e840ed858d00ce31fc21984210cea056c39340cb8672146451d80cb087a15840be82c107421c84053875b0eea201c0b8824b0ced032e2298bab0672146451d8497127e0e82035c2a908ea223438580cb00d603ce237837681970ca44498647038501ae07982a908ea2234035892103ca032a035c0f301aa134c06a885901e60744194889302aa170462183bb14b6191c44281bb0296070410180bd03f601aa0a5ca0d055211d4446870b0c8e25d40c9406b837628341548475111a035442c80f303a2132428c80170776055452d870b069a0ce405580db03d601ac0a583d7047a13443528ad9035619c42fb804d014a1414378875c83770aa423a888d01aa216407981d109920ca444981550b82310c1dd8a5b0c8e22141a681bb129614f410180bd01b607ac1eb81fb0d4a01ac11e84d10bee2b641688505009907ee28c83390c0a17e41958a650b421ee40ae821302b610220f5c34d03d505561548475111a1c2c19488930c8e0d345458ba905da11bc05d815510f60d5c0f5c3dd0d2a0c320e1c87b02ab18541958b8081e70d340e183e081ab0d3406a815507c203cc0e1c74d0c8e064e5b680a482ab0eec06a822f14b6170419c8383073e2cbc19a80a5047a048c378803115e2223c2ae84c702a903ce07983bb01aa08bc52d834d07c21d340528031111e131c290803b1576203201dc11514da33a426f810d00760ac2079c53901e50556290819b153a092430b887a81e7055407982a908ea) (ReplayFast.packedGroup 6 0x15f442c835d009e21ea032c8971cba1bec01a874d1c2500e601a839f0e0e00dc449803910f6185437180350e9a302c39e85a10ce2019436787390bd221fc04d888080cb00dc44980350e9a302c371873d0ce20a5420c8b6f010e223452284b305fa00e443d892f182e281432383f90d4e177428f844901a60192043c6e31ce900e601a82f90dc61d3404b8b6f017e00e439a8581148a22340f6847505ce021c14182b0807300e401a40bf8dc60d4c01a4097873e00d2047c35d050d010601a834d006a1d341cf83e11242079453040398e0e25d201bc03910f600dc44b80bf0e0200d472e85af0af2154c470880d0c72162443f894305e21aac3648193047d00e60478037806a025c01b869d069a0ca401c82250596010201cc0c7012e00dc01c85410b12203201cc03501a221ec194834d0d3a21fc0c988cb00ca24840f283d5055600e457240dd806a0e0c1cf8af11131034634e84c5024d031e06880c701d609b436440d1812e00dc384870b0a92223204bc03506721b4c43f80819102017602e8c32806f0ca401a803710f6095407182ab03ca010612a82b1093618a441982850b9e03443a68378806f038c194803710fe0174191403781c601044448035006e02044408359045e0e8c57a83d902c502060a98515110a20541808081101a18e406f810502e6057c10a820f108a092466540818a2a221440a8579082a04540758ca7108a3b0a01bc30b01c601044448859012e00dc440810b01f20494550403790b2018c01a82af0c32098406e823d04e20b5415880370101037601a8399055e098406e8081901a0e642bc85770d7e1b0c5b9808081bb216407b8121154215e40918ba6812f216401a80e30082222400b80df021622041cc8097047a052c07780ed01b9025e44080630c32145401a83bb110a2054138826f042a380c10787ad02e204ec04b82dc827704ec2264171806a0e6413082b9056e05d40c781e30e4e226209dcdeb14f605c456b410b80c6186428a85b5006a0eec442881513ae31d40858e03041e1eec09d8271165e2b6415b839508121bc40cb413b84921d6407581be8217184434640e38082222401a8885041a0894118814110f6203443f863901be038c0858383073e0e6450081931132220405e8af102be2cbc2b4885913ae1d62085c20d044a08c4406814110fe00d4085817311020d6409d8a2d17a21af417641738e1a07ac6a4415f84da03ac0ce81730d91042e0208889041a089443d8231101a050443f803501c6037c30c85150b6a221440a8859195a061403182d5047a042c07d814b11020da41208c7507b615c43ac81d10f8e37241318402829718e41da814b028e03c429783771c76137a0a5c63913be0d3c23786eb1bea14bc26f410b830a08f465682b50a2a00d41dd8815134e2a846c58bfb11020a7409181a90ef228d454c889881c700d407b810501de03b44d38859110206141cc823d01bb28341a740418082136c07b83291926031c06e88590a3200d41dd881501c622643788a3b021608341128231028221ec406887f0c1e2fec0c989a7062e057c44086b70d12223a085c3290816189c2ea40e3806a216428c805d0295031e36384c9099620342bc82bf05c22232020c70d0816031c28f80410ab614e429b888f006a2a2c440803114462262020c70d0816031c28f80dd006a0afc240848d0cca010440680e3044a050443d887f0326101c0a0822501621afc36185c906ee0dd42258ad5053e23e44878b3c81c70afc332840b0ba6103c361862b10f6067c01a819305620ddc0c68a58808308c4020844507a1031e26f8ca7018d0376205870d025e29a466880c78992132c2ad82bf0af22aca02ec10b1dad00d60d6889701c600d4063889300ba21640db81bb11021bc4213887b01ba0e0c1da853f0041037601a854100ba06dc440842710f6220c0d6889710b206ec06e86f11b62031c44981b30c96192407186cf110a205461287290aba2d7c447851d1986203202ec05d006906ee44c80c7006a03740a981b71102169c5d141b7806a15f4441832704420daa0d9c0351106031c44980dd14ca083408f8322835b152c071c883006a047c071414f87a62ff2071c883029e038c42c81dd0a3200d444b80dd018e224c3038885102a0b6c191821f09ca2e8c106887b1132299450283d308fa39742c88e690c622ff2071c035112e031c44980dd0382059c43d888105b60c8c676820d01c5053e01a814f10b2017608b85a500b9053e0a780351106037406388930c0e221440a81530a3206b42d28323043e13945d1820d10f6226453286f11b62192432584971cd22c1c22d41ad9106047c01a414f806a220c06380dd0b4e017442c851903ba16442b088991746047c272405d806a031c44980dd022e01740e08167041a21ec4408a0501c70edc1fc8cd1111101766558035818e224c06e85a10c0e1b3c4418885102a21fc0d9837d035a35fc02e82f71a4e38143d08495092e1ec43ff8b01149e0c4c10b821303b2056c0a787770d2e00d42cb80c90d250176441887f03660df438c887f036606dc063889311060df46bf80dd0b42181c36788850c8e192c24a849716021c5402e87a50f621ffc44c80e30dde21ec0ec873304260e0c0a7873f03760c9c22841b791060df469341b3838621fa0d6c0dd018e224c441837d1356)) (q (ReplayFast.packedGroup 6 0x1712025c081067214641be89bb03ba0f2c15b8021105a0fb41f5804b12523a5c231898f005e23c41968707017a0b8a025c37d002224c402f891d0096027202fc40b0c4e01d453780f70361012e19c851906fa07741e582d513760e0c00889310096186430684011145012e1f483eb02a610d421980630946228c314804b1cf61a84328865f0b39012e3388dc5067900461be83390e1a0eec08a83eb105a0fa422e804b1376077428c83cb05aa0adc0088121123a184c02f872d1ace0c3c41d839680230e0c28c83ed07d60ce4185815312523a5c277898f024623c4060845f07d2004419c86071b8a01ec7498c3f1d56093a090c51907de0fa419c851f023a181c5028dc500f616fc749820d0ce208f432388a30c5a1a8434f828b0946162c22085950dc6341208ec51f098e16b446284230c3a1574091859502c2128c591411580960df40ee8519186a171a088c33916ad012e068804a813b2c04017404b86fa293c025837d02a60c4c10682170042228c14c83c905f615142ce404b8256012a022c045009209ba025c37d1afe370c1898c430e2a1bbc35786b10de21bd401787190426085c19c864b0b7610dc023804b012a027404f8eb105ca13bc780410b935a202a082c69705ae17ba077ce71004103b6170857881c70b0c099825a80ff04f403f408b91fe129c4b5851f053500fe01f808b09bd0236046802081bb05a446e40db8de2327a06ac5450041034e2058407099229bc712408791ba034443480d311ea03544538363004207cc0fc83831402044404340d581a623d418086f10672141c06a838313921804578819b09c6251206ac021076a385c2aa8ce481a703444348cc7128a142c13440d18a320202066c18b0041031e2d48716818316cc4c18f0880e3181c30788b0800701c400180c10e462cda060cc6d09d638ac33a86af02b61caa05fc3390db2235205bc34b14e205ac0bc40a58342228204dcc591a121284010409794020dca020c1410081023e20d8c8480eb131c28f8dde80df149403c862d0dce17ec211808f099a113a035c0bd140100de03783f2805f00bc01b4039841e09044d38c6f15b100be01c88ed0bb200e44768075116e02940358b2512fe0c0404b894f0a5604bc0174097807223b403a88b7014a01ac592897f06020c4c107820d02a60ce449e88550c3208a40ba408f8bf607ea043c07302ed01d60a88021018201ac01c88ed0042029449e88550e2a352401286ef041a0e0c66088050a8a02da035c02100ea21e4088803911da35644c2890500d622dc1ad80a50e2a1bbc53a82e3100a07c40428e7f09b212ba040c54d004101ae01b85e1120a054c01c88ed0776008449e88550aae256c035897f00ef085c30a82b31acd01ae010811114ea20140448b2d0861019e27b864480cb0474010405d8aae0082026c20d0083265c010403983ce00de03a8878806b0eec1b189db113900c61da8e5c804300d41a6803911320134010887b008221fc02e8031110225444f78357002a0ed453981bd0ea6094c10180a9019a036c01b864700d6297201bc2b104ee1a82018c0370062216201bc0391132008443d804110fe0134378803501aa1c52018c03100722264026802110f6010443f803711260c0462186f1006a0eec0aa8714806300e444c8031111e131c010887b008221fc02e8035069a013437880370d3a14742f18715124201ac0f28787055608341dc810c80bb00e444c804d0d9a00d41cc8a0101ba22042ae8031111e017434e851d0402247a02ec035140202f41cc88810072226402686cd01ba060c40a86f107061c9c0f08493006e224c4428066804300e444c804d0de21b3401b8893006a185402e88810062223c0328021070628041e783cd01ba157404080770a420d7c051819b10fd01de01c88990d9a013401b889304c200d41dd888506d20c2c03b843e8103147448f40778f6e1bc4033c43d08e5019601c889900ba220401b8893009a1c3401a83bb01a215f443f8b2503d621644eb806716d9008602e8881009a00dc449803500420d7c43f80d51649008602e80650a66098442c836900ee150401c8899006e224c02686f108de008203bc03911320134378803711260a841bb406591020984124806510b20da42a082490072226401880371126221440a880d199a08d4108406580722264018804d0d9a00d41af819910fd01761308035069a0174032839907b601dc35e86ab05da20c457a81bc80ef0e646ec8a2d10620dcc0788a9080bb00dc449805d10fe085c01a83990c2a0d3401c8899009a0eec40a826d00ca03445588a2d07b608f412c812303a22bd4137885900c6015c28c815d067e019c1954065806a0d6442c803507320ed401c8899009a1bc401b8893166a008202ec05d0069013601a88970ea2013438d86531cb9013644b86fd1cb901060478034807300dc4498081067a181c3388039111e1b442d085e9047a00d41cf8707008222043728dd906b20d5c16f404180ca21fc01b889301020cf430386710072223c36885a10bd208f414a8e730d0a010428580350e9a1c741dd8885102a0c045cf824d049621ec17c861710b201345638c4300ee02ec0d38691072a076c3dd815d01f21d7a032c30b10fe019401a4081808200e401a874d0e0e0e7c3a0823306ed0196040804100ca1c7401a887f0a76) (ReplayFast.packedGroup 6 0x380c0708dfb01c503f60558ccf070a116c3cd8783135602d4014801101fa057a09ac0ab1c8a2cbc2ed83c482631f243e88caf0f2204d2094ca3b0599029e51d84c7136213fc2ae87251c561c8405387e3100e10ac02986b4823b1b4436983431205043645a811d10ee0044086411d8c0e1b3c2d0842b00a614542da806d116a0e0c49c885102a604a4562841b047a0a54338813112060cbc125811d044213bc47584c11bba1e044d5413182ca0d6c56883451e4600ba094c06d12de05a445a834312060884475852116ee02d4267818d041a29c443380890276397208ec0ab021b0884475410780c60494094812d04de056c7668758816304b40918939065e09240a887c912de07fc2108ad712990276044816b05320ac424582a901aa006203dc1e506e901ce129846d17fd01be042808910ce06245d0406d80f60174428893912fa23ac055801110ee01bc50f8903020a22d41a1835b09c201cc04e85a1016201b40a58723027901b61ad8851129a0cfc2958079041a35f413a883710ce35c403680ba80e723ac00888770156214449c806f143e240c08288b506b60d0c36683c7078a07440628adf00e616846b58107129a20dc39b4107829615bc3cb4105802202ac10b8340815f04846ee833e80e716cc05583c505aa0d6c12b80af00e62632068c6b71bb901be475801110ee185430388b500de02761c183890e62240a037c8eb0c2a22d430383bb002221dc309894d00de25bc03c80ab10a21b341e383c505aa03144c68903060204c404e40c187760e0c1c480c111a902de23c810480f7017403d403b807636da04ec13f0f2d01ee4be81d903b622d403d894d013a034408b81671206129c05b896e81a302dc4b781170a7e14ac1dd8abf1956169c0b3820d1bfa041c4818549038a04e417883f907121e2c33785c5033a191c16440b7822e131c66883f9195633b405b8dfc813b01ec0ec81db12fa21dc45a80810a32077404e876112de0e241c681dd0a32253449c86cd023a16840688c311bd60b640708c5d026d03461c686cd1d5a055204ec1dd0a32253449c885119ba1d844b7851f098e04741088903013a1bac68685190a3e237c08e407b83b622d41dd842b039a21dc0688065010207740e98c2519ba0b5c2d28323021a14bc27085d7064e01ec2b4859083a710ac0e6887701a2076c45a8063010207740b08d9701c201941c5838d071215042d383231b6e08342978cad09c20b643bc41cd8856045c0f08529039a074c2cc832283c3045c0f083551206129c4b78521098e15046db41e1822e0bfc48184a712de14842638db7021a082a0edc065043d07664be8615044222d20e9c1171bfa0c820e6c0171dc5072e0c583e0838b14fc2948117003200741fa815883870fd426f4193916a004c481418f8326063c05d41c18b3a2fc205fc0bf0e4d06fe0bb8bc6837b05d41da41bb8836144421a4059824e05d4017402b841217bc02c802b17f106de28081cb033506ce0c48464834b05d44914021834a00820d8c1e900410216042802081130224010411b823600820d6c1f7004106a60f88020834f07cc010410982120082087c10f0041068e2aa8020830f061c0104195832a00820c4c1890041067e38e858a83371c742c340a98e3a02a2017c745005d06661d8802e832f0ecc0174193875200ba0c7c3a7005d06362c1802e83170e7c0174183874a00ba0bcc685005d05de19e802e82eb0ebc01741738e9a00ba0b8c747005d05b62fe802e82d31b8c01741658dca00ba03dc51700f5058e51d83a081471b74051415f860208720adc619097d0556758867c82a32c344de414b8a1e20fa0a0c6df058d04fe1c78cb681a71b1c069408f8db6023a05cc6d5017104f636d895882631b7c098410587d222aa036c06d027d03ee14c84e68107020c25740f3802a3732076c5af01d9030e19481cc816f17ec3a740b581563522030c3390185012e0308a16806335fc6678104802300440188080802302ac04089bb070600840088329016a1814025820d0baa387c2e78df50d863852025c0ab010203440ee8c350096312c05b89ba816b02ac04080d103ba30d40258c4b137602d405bcd1d1add02d60558cfb0156020406881dd1896348c0558081067203440ee8c35009621ac07d8011041a05d462589bb056e222c1c384f304d609f417a85e90de618cc38940118042153405a801110921c7401081530156077428c89bb07960e0c16a87071d42151440580b7041a05ac6a488b111fe08dc2a78a970ba2252425b8310816f02240bc82b10c7e122c74640118102077405583c7070601740088c4c816b008405a80110a9a00c605581dd078e0e0c01840b580ba25f4753802e8157017401083bb06fa03cc25088670112068c3f984f7016e02d4055818714960dcc0d289a3167d02de1be87f309ee008425088670112151418580b6827713dc0bc40f38236042443340e381c600bc1c48e4501e5038e071837d01e5038e07185fd1a92085c4988849004a0e0c3838533122e380c01080df156a385c0b640e3864e098402880eb027630b419e80510652089c07141059c0a349c082413b88d2119a099c04700922b64412412b815629c4041816b0561049e383802e82430c6413c8312822b0a642fc8164813b0834135854680f7018c6c5816101c21de202fc47908f6))) (q (q (ReplayFast.packedGroup 6 0x1b342d086bb16da328432581390252114c65e81fd052a1c8c19a408b8a6a06dc27d4073803e1bdc1c0403f80e600fa041ce63024a09443bf83fc80f71b34180803913ae039a019c3bb14a200cc111885a80673cac0194079832a0dca034c06900f2060c0b983e080f30a5c038403782e60d3401b4023842e18540114043831605cc0218069835a01c202cc1a702e60d340e5401f803e05cc0514023876e008a01fc1b101c500de1ee83e5035a063a019c3bb00f500c6430801111a9007e062801e803b007470c401f816e007c018802f02a60a640388085006e1684303839309ee00ca01bc5330067068c06a859c803f02dc0188261010200bc00f885110ee00cc481835b06862f3447580ab006e181c01f894d067e0834080403f8b422144086813d078e0f1415c81df03ae1e5a01bc35b02ca095c08a849110cd00ce14c8877023a24e44288261170a23ac0558033016a26ac012820d0436084c0868781129a09ec03c8d7680670c040558877023a24e442885f9062a02d4106821b042600dc3c0401f816e00c40178033007e088442f8613007e21a4303817702da181414c80ab00b2218412b81bf08861b1c38c86470d420a4400f405986160a6419383670156204443282f701560ce44d580b5041a35940458288807f181c5c2803f034603542998bf2807f02ac16285bb160900de06f827b047a06fc01b828a80670a64019803f00d2109440886470156016419f403f858a1094162803e80670a640198069084a2044432864b0c8e02ac4f88059841a0162034cb850066191c0418299034603545f984f700d1020e32380ab149e0c4c106829900b30164158403380660b142124033970a3b7c68b871907f202ac03880af010a020c0198020807f2e1401f88dc816f01dc01840b3834603540e0407793ce068c06a8bf105e60aa4034c2ad00b30214038403f9dbe14ac1e1863900e210340414031818a00c401f88a10022026c44e403f807e00c448c801111d6054c034801111d6059404081270a82169c0ba81bd0d920ddc1fb81f501e233341a7820d047a08140c28059129a07fc11940698bae246201fc031014a02040178153007e019404b8323045a02cc216403f8a3207740a9836d007e01560b2801102a6049c03881a5019205d40de812306ee05840668ad500aa018c2ce88dd0962101427a88c4807f004446c851903ba30d446a80e100e202f4042803f0c8e192432585970b2204dc0bd84a305621a84106806911ba1f9c2d6855f042101a630a8063020e058201fc5190022236430a81dd188e00fc73682191ede165c65080b71a2d00fe28c81dd186a185400880631b160584092810704321272018c03110b600fc02bc117063e169400b8efe807f02940408031116a00bc42d8b3100ae049c0ba8b33007d015e44e889f06ca228c40c8057114e1c5428a80250e321bd43798385070e192c6e585ee80af3b7c29580af1d3201c201fc175076a068c60d4031814a00c443b8057022e059c01f40579272214401788eb015601da018c0a50062015c0348065064608b42cd80b3824e05d40c4837680d300c417f8057806202942eb8031007f00bc08b85a7157e005c6558541024e045c01f88a5156a16c4290816d1946205a018c0a5010200bc018802f173605d409381bd06ee068c0668bf280630d94018805710bd00c60578edf01c201c405e80850042062449980690f7e0f9c41788a5015600c2057c1a900e1028e0c58134813b047c5f7409780ca1392012c0ab004901c60708070811708f413d407b821e276c192407180f602ea02bc6150156085c0088d6910ca20440574033831220ba017c03311ce015c0558e6512fa2c0401988e700ae06e4732897d0346035474681bd005e23fa02bc915034603541a68e8d09ee0aa4156809d010a025a027c25506ae0f6a019c03312fa015c27c8914806700cc439804f0226040c405404f806621cc02b80b3122900ce02b891501fa0d441ae88ff116200cc0278057122a03f41a8803306ba028c03888b10116281a019c057122a03f41ae80a300e20d4447f88b10066281c34e84b5088e12f44b58513025a0cc429381450281028e040813f00ae24540c58057122a03f41a888ff0da61bc409f83830e521574253896b06ba22c4424813b0a3e028c462413f8a82202c06a81a305e104ee4a48065019e14643698323041a39a4656813f040d04e63788561025104de338801302ed04d603d80e114b202ec0d683e08217019418f40ff8da62e4207ec31d045a042a071c1ad017503260b281750691015e0ed80570a82202a02bc3bb00ca169402b89ad0bae005e00b818913be06cc0b780d509be2d346db405785fe0194191822d0b36169402b80d509be36dc0d98b4c80af0bfc439808103ba14640328323045a166c06f831f11620324185884901c6147c4b5818913da048c19d816102ba37ac02b80ff0f0a0ddc093860b1531038e29781470312277a070c127032e04ea03dc127033201ea064c97d00da03160b88bf4813b03340c48e8d101613dc04482ac805f21240558ccf005e0f141e380c5026900be4248931035e038409388b101560044439838301fa02f40ef83cb0192038c09b802f02f202ec09c809d101504ee0c38376826f05a44b5850b0b2d038e06481df0aba164a070c0ab135602d44248931122e) (ReplayFast.packedGroup 6 0xbc000800f0016181c2d0801f0de2020436681530a32002475880171b62025c46a8389019e38e45ce8796802f000405281db11ad002e00f8001001e2db4000800b0342007c007802f004e13545cd8edf006623542d2810b0a82005c4524033805e192c324801f0d9a020430a8389161a382c21e8c870faa114c139824505760c2461e89b6804f0004007802f0c961924005801f0d9a02040d086f102a6004404b88d5071238e405f843d190d002e005801d800202d4007400b8002003c00f8081033e191c00584d5003a208c580401d8002003c00f8081033e1b3400d8523170a19c446b8a1911a9006e02b889c801f007c03689188017054c3238001005e19243258009001e002c0178613003e1bc404086cd0a320a642fc85230d4e19c42518e0b01b611fc0be8edd08a61f2c2108dcf06661ebc4774009802204cc00488ee801f00040a98647000e002e45085d71139001e00f86cd0102148c33880db1b8215740ed801a8003017400083e9005e24e400e80ef11b2001c005817f1145002e00e80150015001e0008939003a03bc46c802f08ba11541f4800f000e20b44f788a30c2a085c3eb401d803e1bc40008021003a228a010c8f1003e1b34017845d08aa0fbc1f4800f000e20b41f686150d760c043eb804d11b10076478801f0d9a0fbc1f686bb0602236410f800580ca0baa000c05d000200841dd8081003e00bc3668519000a214407788eb003a185410b8e69004e305c502847d0066118437c85610c9e1f940b14033805e305c2d08d810102007c01a8a3b133219cc2f48c9f048e090c0aa844d00661d7a013c081005e007430a8021000a000407788eb0a32007c10b8e6910a21b3419383bb007e009c37c8429036900fe01786150102146400f805f0b1e1ea42ae896f118a253403183fb0871009e017801d0042001400080ef11d6085c1dd8035004e18c43f94035805e1acc03989be804f125c040802f0c2a146400f8e6910a21b3451d81630bde15742b28c8b12de1c9c46282b7195a253200ec021000a00040a9800b11690036017801f0d9a020437887110c96146451d8ca108e617bc3c88deb1c1a2fea002c01f0de2008404085190d9a00bc00083270776001430a801d042e36040228711194228ec734800d0c9606d42f78c5d056a268200ec0ef0042020428c83bb1042023200dc8e3118a2372002c01f0de2008404085190d9a000419383bb005e006c00e85a10c0e3ac451d8027000a158439081b4800b00bc00f80810042168436686071d621bc41dd87110c96191c650834d0a3211cc22984970f4a1f2c0b18565000a00345d580df01f20c5c1068034804f009c01040058b4200146ee8280803b00840008153003a002c40c401d803e0204010801b0de21464366802f00020eec3888ca10c8e192c1a68027003a184c019800d01be03e401a8305155500d61588089100500ce0688c42803b020400f801d0251009e0a9800a803b229c040801f0aba159446288ac803700043aa802102a62274005c357073200fc02740018042020400f802f0d9a146400088511206002c47583011886007430a82171b0201ec6f580b1003500760178001116a095400e85a10c0e01bc1c984f71cb900760008b788017150443381b30fe50006000800b003a20641118820803b0eec01080010016020428c808c801700841dd813314b600260048301003e1bc401786cd0102168435d85190146310c0678b6d1942003432581251cc6130c3bf824d0bdd0026017801f01020c0462180cf0d9a0024005800d805e007c04086f116da328432580ca8017020400f800d024a020c1c78600801300bc00f80810602310c37885190d9a2db4650864b019604e407c8125092e05742d5860080030eec52d80270042020428c83bb0002055c046400187760084013801f0102033c28c81a301aa023400080090016025404f85330039009e00f8021005e020430a85190776085c6c0813314b639a403d4023836206b452c8a010176079403c82ac8043008408080cd00430174010802310b6039c12a82a90e1213dc156808512a9008e00f802110c2020404c84a7005e181c40886d50206092442f85411e9630041068813140a0edc13780df083a009c09840218132007c36a8081034e3b7c010803316d6129c01a8023060222d44b78363083e14841c18b4a806b3b7c0d3889d006a238c29084c71d720602011c01f0de200bc36a85a106021aec1a6802f0102007c25381a7034603545b68ca10c8e192c011841f07060cd421e80e9085d008e0718c1a8043026401780211206028401188ea8043026401786070102007c76f86d50b420eec08180c9094e3ac4600841900420d7c4d6855080433b7c040801f11c6148426380f10116145435e8d2911ba10340104103877600bc0118a5a81c713dc15583c1011208e204cc0e3013204061cc80fd876a039a071c0e30a66039e0d180d5146d038e07180e681e30eec046c01f0de20204366802f0e2a2db4650837f0c961ed43d9808d0931039e0d1801f0102035429984fd1c4a148426385fb0115038e040801f0776129c52d4021905e06245d08085004103360d3822e819323541af89f4804306b4010408d8ac2058a037c08d124a01ba062c1090236219a05bc1090236229205acb6d003d02be580801e81470c0400f86f1005e)) (q (ReplayFast.packedGroup 6 0xac06a81a30daa3a5c002801910a225344b787f300c6106c0dd8d8d0a1a1ea43188af30cea07542528006803300ac19386d507761bc451d8399076a00541788e25003203dc3df8bfb014100561cc83b505e2012c00c81c2801f00ac36a8005176a007402983bb098e1bac0d180d50116027c26d84d9011a003c01087f71026219c3df820d0de239a40c28cad1476091c1034013834603540434003800a000400a835700360be4079802b013201b4020801d013600cc03e80a914cd000627c8023005e004c01586d5000a0ffc0a983bb0002253448188b50a2a0c0400140018b8200140a983bb14b6015c06a802b034600141ff86d50776000c60d80010366200a009c02b000a014c44e88d50122148400984c701aa022c0d1867117e61afc35e82a900cd008e017802b06d21b5400283ff176a01ac2e0883b004625344818877032622d401c89d70cea2cdc6fd824908121c8c53d8cfe80470da4035802b0daa170441d81330776296c1a68005176a0074015800507fe1b5401183db0706280459b8e0b165e2bc405e8b6d114e19d433985e50cfe2ff2035c02b000a0eec410889d11aa237442f80130492033c33a8cff069a020c103806b07b500be017801b06c60be4015801d01320aac12f8288805f006c01582f9000a00740368099056200cc155808504be01f41454005802e001401d802e80f7150c04f402f979e154c017854300f50016040800500f3005c2958edf012e022449b8d29034603542658f07012a01e2041c1ad0046280459a8082800b002c002407b8d7e027a002c00500f6397400081b310cd028601586cf017213c454c407b8346035403d8165037a049c783407b96da191c1cc82f1076a00641fb807a810f306c1cc83b4806f068c06a80a317e500160158065000a21dc4758903116a0c0412480ff12de031403a4005810e01941b4800501420a4401b818b01f9028601586cf014203dc08d80b702120c044d383e7100608541078d3713922fec00982c10811028603a81a301aa0284051c001036611c2050c02b181e38940e48c1a813f1b0c00f8f06806f01d400b86f1034603541a6803b00fe2dd47124005806e001403a4037812200da043c519130e0a4403a4009822e0022007c4c701aa051c6c7800f01e901e6010893705523c1a02bc515010d014602b80d5009500ae0288079003a00bc06a85330095001e003802a800303b4000409d81a6000204dc5b7000100f601e800080eb01d40004099844a000204bc12f0001025608c80008127030c000408d8af20002044cddf0001020e2bf800080ff29bc000407b9ee2000203cc0eb00010146028800080e7140c000406f81f60002036c49b00010196235800080bf2ef400040579c3e0002027c413000101365368000809737d4000404589120002020c2e9000100fe00389d28077189c000403588220002019c415000100be2e68000804f173c00040218ba6000200fc5af000100761948000803718a4000401788160002007c1c703350036290807e8017010400040098b0a0002003c5b50003020400f802f00021b3400383ed07de241c03680091dbe002c46c8b9b0222228c18088f106b60d0c5a4850b1d2d002e00080091dbe007c003890700da1bc40b38b850042228a004c01f0002001c48383ef07d200bc514801111b2019404b809d0646228c10686150b85001e02e801d0002003c0038009015602ba004c02f0012191c0038001001e002c30385a10102029414c81a10c96192400f86f1033e0c9c0198ddd001a135449d80d8801b000441486470102007c01780cb01be0c1407c8317041a0ac404488868017000404080a5003e067c29186710c36000404080a5001e007c36680db1222382c1c189830292051c0958886800f00040078009064e020400f86cd005e005c00385a10c0e002c00684d51dbe059c013850b11c61bac0a18d7b003610641c18add0bd5009e040801f0d9a00bc30385a11d6202bc1e9864b0c921bc40138dcb029e2fa449540278102007c583802f0c0e1b342d08eb10fc604a465e8b9d0e460a52005c009064e002c000800f005e001c30385a1002e1924323801f0de202040cf80090d9a28a428c81dd1d6236c42c8859709463014013809d0135009e44e857b11b9001e00b8001001e00bc3258649003e1bc4004832701021b342d98007001a135417f8821015e006c1df802711c6148443a814311ba1454053402781023b9400f401b803e1bc40408a391256238c2ae84c70a422c72006c01f010214640ee8c350a1a16442b0800d07160b5c66e400780120c9c003800b80362f3404940078012001c2ac809a800f020400b801f1452077428c802f0d9a30d4000800f0c961924323819f113a148c00386711c1605f43d780c102461dfa004c05d003a00bc00586070b420004007801f0d9a1924325800903423ac4082802711aa068c06a8c0f0a8206cc4524027803e0f4c040802f071230046fc8bfd009632f2004c001001e191c005801f0102067c00484d51dbe009c58080ab133602944f384a71222131c2908033085600ea019c02f0c961924323801f0d9a020448581ef0ce20a5465e8dc0804f007c000800909aa003c017864b0c92191c00586f10102067c366801b002e2e1414c88d510420e24705892b1b6219c45fe869f0c5a237428a8b9c8013) (q (ReplayFast.packedGroup 5 0x2c30786cf000601744758851127225340558515035600444818d7b12de003400783f9005a04843f9820d0009003e0158019083610cc21a858d00b62bf41328120801b00ac00c86cf0156183c28a81ab0022347c1e583c705ae2572000c0010006004c48c400b80160534005889d012601b4039803500f5002e0158007000201e40298003008a23ac45a894d0036024c03680990a2a009c01a809f006225bc29084cc8007002c0014005803e0082001c0071dbe001428380030a160034044807500760272006c0070056006428a850b00a600544a288dd123a20d406e8d7b01ae09240304005800e00ac001802300f2005c307800d0836001456b801d01563a9c007401d802e0984628807101c2068c06a80850a362fca007c02b0e2a003c35885670cb9003601580190006005c367860f04c2003405581ab1d4e00bc42089290022007447d400d80560004003807900a6238c6bd84c70a420d9426f804d001a0fc2011c00700f2005c46e80dd035600ac00c8835123a183c367801111ea3a9c00ec165024e05d40de81a312ad005e00080e48007000c283801d002e00ac003807900a6141c2858515007e2514453803d0126133c1f84015800214544854003804600540038019005600bc03c870d0d9e0094001860d08360014018889d1662228c38a86b30cc60c4c0148acd018e1e02018c02b0836183400e801b053201b404c83f9004e10cc2cf84a3170e04f2001c00700f2229c0368099006a026c0014025800e00ac03c8053003a073c4718841125222b447d801b00da02640128033004e0e0c40b86c3032100be015800700f2014c0b484c70a42013426781588047000400a88a1000201da00ac0010e1a067c01180151d4e2272011c001002a228200cc153000d005e0198ca70119003e01587150d5e1bcc09e8e27048e38a2003c00b0102000401586cf00460174007800710ca204442f805f0032216c1b6860f03560044018802b02ca049c0d24011845200aa003c0010046003c008851903ba006444e836d002e001c02a802b113a2354308807101c20834042804e802f000401d801700fe02ca011c00100ba029400cc01b01320144036400f8016000426a800f0102000438684d5033e005400c8011006d0066000870d01490056015801b003a01bc03680990532019401a809b0d3e12ec05680a8801f017400740138002142446b400f800223ac0088918800f000446e8011121500060058000800b00ac0238049011e20d2000c0010101000e06a8ce48003000402c800100d2010c000c4f9000203340158001000600141ff8bb50026003c29780d50346001c1488014800f) (ReplayFast.packedGroup 0 0x2040038009000e00040018079008a00ac003801900a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468732 : (runProg 6 (evenMask 217) (s2468732,get4 s2468732 0) p2468732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h22 h28 h58 h60 h64 h81 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z804,(R Z1734 u42 42),Z2645⟩,⟨⟨Z192,(R Z3963 u14 14),Z192,Z192⟩,Z1009,(R u110 (R u101 Z1933 101) 110),(R u120 Z2837 120)⟩,⟨⟨Z467,Z4045,Z467,Z467⟩,(R u57 Z1239 57),Z2220,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨Z598,Z4160,Z598,Z598⟩,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2420,Z3412⟩⟩,⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z901,Z1791,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z314 7),Z3984,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1106,(R u101 (R u71 Z2000 71) 101),(R u120 Z2908 120)⟩,⟨⟨Z487,Z4081,Z487,Z487⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z2253 106),Z3226⟩,⟨(R u110 Z693 110),Z1584,(R u57 Z2490 57),Z3501⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z919,Z1851,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),(R Z4004 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z526,Z4103,Z526,Z526⟩,Z1384,(R u110 Z2358 110),Z3261⟩,⟨(R u71 Z740 71),Z1614,(R (R Z2563 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,Z970,(R u37 Z1885 37),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,Z2170,(R u121 Z3036 121)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4128,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1434,Z2385,Z3322⟩,⟨(R Z779 u14 14),(R Z1656 u94 94),Z2607,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u1 Z827 1),Z1751,Z2650⟩,⟨⟨Z290,(R Z3968 u14 14),Z290,Z290⟩,Z1018,(R u101 Z1938 101),Z2847⟩,⟨⟨(R u106 Z473 106),Z4066,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u57 Z1251 57),Z2228,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u93 Z631 93),Z1560,Z2434,Z3420⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,Z1817,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1123 u94 94),Z2029,(R u57 Z2919 57)⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,Z1352,(R u106 Z2262 106),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1589,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,Z1866,Z2758⟩,⟨⟨(R u7 Z344 7),(R Z4009 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u121 (R u106 Z2096 106) 121),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,(R Z1390 u89 89),(R u110 (R u106 Z2366 106) 110),Z3294⟩,⟨(R u71 Z748 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2571,Z3644⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,Z980,(R u101 Z1892 101),Z2796⟩,⟨⟨(R u1 Z402 1),Z4029,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1217 120),Z2188,(R u121 Z3040 121)⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,(R Z1444 u124 124),Z2392,Z3327⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),(R Z2616 u179 179),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3895,(R u1 Z17 1),(R u1 Z17 1)⟩,Z868,(R u106 Z1755 106),Z2657⟩,⟨⟨(R Z296 u69 69),(R Z3973 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,Z1958,(R u120 Z2891 120)⟩,⟨⟨(R u106 Z479 106),Z4071,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1305,Z2232,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z644 93),Z1572,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z1825,Z2700⟩,⟨⟨(R u71 Z327 71),Z3993,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),Z2050,(R u57 Z2924 57)⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R (R Z1362 u28 28) u155 155),Z2276,Z3244⟩,⟨(R u7 Z720 7),(R u93 Z1594 93),(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z940,Z1870,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z364 71),(R Z4015 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u110 (R u106 Z2144 106) 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,Z1421,(R u110 Z2371 110),(R u120 Z3305 120)⟩,⟨Z758,Z1641,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨Z182,Z3953,Z182,Z182⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1899 101),Z2806⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R Z2195 u171 171),(R u57 Z3106 57)⟩,⟨⟨Z589,Z4146,Z589,Z589⟩,(R u93 Z1493 93),Z2404,Z3353⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),Z2630,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1765,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z305 7),(R Z3979 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1058 93),(R u37 (R u7 Z1974 7) 37),(R u120 Z2903 120)⟩,⟨⟨Z483,Z4077,Z483,Z483⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2242 60),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z683,(R u93 Z1580 93),(R u110 Z2464 110),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z914 u81 81),(R Z1844 u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z332 71),(R Z3999 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨Z520,Z4099,Z520,Z520⟩,(R (R Z1366 u28 28) u155 155),(R u110 (R u101 Z2311 101) 110),Z3255⟩,⟨(R Z728 u143 143),Z1604,Z2548,Z3608⟩⟩,⟨⟨⟨Z156,(R Z3939 u14 14),Z156,Z156⟩,Z961,(R u37 Z1879 37),Z2786⟩,⟨⟨(R u71 Z368 71),Z4020,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1199,(R u110 (R u106 Z2154 106) 110),(R u57 Z3012 57)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,Z1426,(R u110 Z2375 110),Z3318⟩,⟨Z775,Z1652,Z2600,Z3666⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,Z1001,(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,(R u120 Z1226 120),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2411,Z3385⟩,⟨Z800,Z1712,Z2641,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,(R Z1737 u42 42),Z2646⟩,⟨⟨Z285,(R Z3965 u14 14),Z285,Z285⟩,Z1011,(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,(R u57 Z1244 57),Z2221,(R u121 Z3142 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4161,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1553,Z2427,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,Z1799,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z315 7),Z3985,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1108,Z2011,(R u120 Z2909 120)⟩,⟨⟨Z493,Z4082,Z493,Z493⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2256,Z3231⟩,⟨(R u110 Z696 110),Z1585,(R u57 Z2493 57),Z3505⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z921,Z1852,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z341 7),(R Z4005 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z529,Z4104,Z529,Z529⟩,Z1386,(R u110 (R u106 Z2361 106) 110),Z3262⟩,⟨(R u71 Z742 71),Z1620,(R (R Z2565 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,Z971,(R u37 (R Z1888 u5 5) 37),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z395 1),Z4026,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1212 120),Z2177,(R u121 Z3037 121)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4129,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1437,Z2386,Z3323⟩,⟨(R Z780 u14 14),Z1657,Z2610,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z833 u145 145),(R u106 Z1752 106),Z2651⟩,⟨⟨Z292,(R Z3969 u14 14),Z292,Z292⟩,Z1019,(R u110 (R u101 Z1939 101) 110),Z2850⟩,⟨⟨(R u106 Z476 106),Z4067,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1288,(R u60 Z2229 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u93 Z635 93),Z1562,Z2435,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1818,Z2689⟩,⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),(R Z2034 u56 56),(R u57 Z2920 57)⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,Z1353,(R u106 Z2264 106),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R u93 Z1590 93),Z2511,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,Z1867,Z2770⟩,⟨⟨(R u71 Z361 71),(R Z4010 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R u121 (R u106 Z2100 106) 121),Z2999⟩,⟨⟨Z540,Z4109,Z540,Z540⟩,(R Z1391 u89 89),(R u110 (R u106 Z2367 106) 110),(R u120 Z3298 120)⟩,⟨(R u71 Z749 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2583,Z3645⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z982,(R u101 Z1895 101),Z2797⟩,⟨⟨(R Z410 u137 137),Z4032,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1219,(R Z2191 u171 171),(R u121 Z3041 121)⟩,⟨⟨Z580,Z4141,Z580,Z580⟩,(R Z1445 u124 124),Z2394,Z3328⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,Z1757,(R u60 Z2661 60)⟩,⟨⟨(R Z297 u69 69),(R Z3974 u14 14),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u120 Z2892 120)⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2233 60),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),(R Z1574 u29 29),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R Z1839 u164 164),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z328 71),Z3994,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z514,Z4092,Z514,Z514⟩,(R (R Z1363 u28 28) u155 155),(R u110 (R u101 Z2304 101) 110),Z3247⟩,⟨(R u7 Z722 7),(R u93 Z1595 93),(R Z2537 u81 81),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u37 Z1873 37),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z365 71),(R Z4016 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R u106 Z2145 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,Z1422,(R u110 (R u106 Z2372 106) 110),(R u120 Z3310 120)⟩,⟨Z764,Z1642,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1901 101),Z2817⟩,⟨⟨(R u65 Z431 65),Z4037,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1223 120),Z2201,(R u57 Z3110 57)⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2406,Z3359⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),Z2633,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,Z1773,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z306 7),(R Z3980 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1064 93),(R u101 (R u71 Z1988 71) 101),(R u120 Z2904 120)⟩,⟨⟨(R u106 Z484 106),Z4078,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1328,(R u60 Z2243 60),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u110 Z685 110),(R u93 Z1581 93),(R u110 Z2477 110),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z915 u81 81),Z1845,(R u37 Z2714 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4000 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1145 7),Z2059,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,Z1373,(R u101 Z2313 101),Z3258⟩,⟨(R u71 Z733 71),Z1606,Z2554,Z3609⟩⟩,⟨⟨⟨Z157,Z3940,Z157,Z157⟩,(R Z964 u81 81),(R u37 Z1880 37),Z2788⟩,⟨⟨(R u71 Z369 71),Z4021,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1205 u22 22) u56 56),(R u110 (R u106 Z2156 106) 110),(R u57 Z3013 57)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1428,(R u110 Z2379 110),Z3319⟩,⟨Z776,(R Z1653 u94 94),Z2601,Z3668⟩⟩,⟨⟨⟨Z188,(R Z3960 u14 14),Z188,Z188⟩,Z1002,(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨Z454,Z4042,Z454,Z454⟩,(R u120 Z1227 120),Z2217,(R u121 Z3132 121)⟩,⟨⟨Z595,Z4153,Z595,Z595⟩,(R u93 (R Z1499 u89 89) 93),Z2414,Z3386⟩,⟨Z801,Z1724,Z2642,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,Z808,(R u106 Z1749 106),Z2647⟩,⟨⟨Z287,(R Z3966 u14 14),Z287,Z287⟩,Z1016,(R u101 Z1935 101),(R u120 Z2841 120)⟩,⟨⟨(R u106 Z470 106),Z4049,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u57 Z1245 57),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,Z1558,Z2430,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1813,Z2683⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1109,Z2022,(R u120 Z2910 120)⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,(R (R Z1340 u94 94) u122 122),Z2258,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z699 u94 94),Z1586,(R u57 Z2497 57),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,Z1864,Z2748⟩,⟨⟨(R u7 Z342 7),(R Z4006 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),(R Z2086 u42 42),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,(R Z1388 u89 89),(R u110 (R u106 Z2362 106) 110),Z3263⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨Z163,Z3946,Z163,Z163⟩,Z973,(R u101 Z1889 101),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z396 1),Z4027,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1213,Z2183,(R u121 Z3038 121)⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R Z1442 u124 124),Z2388,Z3324⟩,⟨(R Z782 u14 14),(R Z1658 u94 94),Z2613,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R u106 Z1753 106),(R u60 Z2655 60)⟩,⟨⟨Z293,(R Z3970 u14 14),Z293,Z293⟩,Z1020,(R u110 (R u101 Z1940 101) 110),Z2858⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,Z1294,Z2230,Z3158⟩,⟨(R u93 Z637 93),Z1563,Z2444,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,Z1819,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z321 71),Z3991,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),(R Z2035 u56 56),(R u57 Z2922 57)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,Z1355,Z2267,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u93 Z1591 93),(R u121 Z2516 121),Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,Z1868,(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u71 Z362 71),(R Z4011 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1392,(R u110 (R u106 Z2368 106) 110),(R u120 Z3299 120)⟩,⟨(R u71 Z751 71),Z1638,(R Z2588 u122 122),Z3647⟩⟩,⟨⟨⟨Z180,Z3950,Z180,Z180⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1896 101),Z2798⟩,⟨⟨(R u65 Z415 65),Z4033,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1220,(R Z2193 u171 171),(R Z3050 u124 124)⟩,⟨⟨Z581,Z4142,Z581,Z581⟩,(R Z1446 u124 124),Z2398,Z3351⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3897 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z878,(R u106 Z1758 106),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z303 7),(R Z3975 u14 14),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u37 (R u7 Z1971 7) 37),(R u120 Z2896 120)⟩,⟨⟨(R u106 Z481 106),Z4073,(R u106 Z481 106),(R u106 Z481 106)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z680,(R Z1577 u29 29),(R (R Z2460 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z911 u81 81),(R Z1842 u164 164),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,(R (R Z1364 u28 28) u155 155),(R u110 (R u101 Z2307 101) 110),Z3251⟩,⟨(R u7 Z723 7),Z1597,Z2541,Z3602⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,Z950,(R u37 Z1874 37),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z366 71),Z4017,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R u110 (R u106 Z2148 106) 110),(R u57 Z3010 57)⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,Z1423,(R u110 (R u106 Z2373 106) 110),(R Z3313 u124 124)⟩,⟨Z765,Z1649,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z999,(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R Z436 u89 89),Z4038,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u120 Z1224 120),Z2203,(R u57 Z3111 57)⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,(R (R u93 (R Z1495 u89 89) 93) u94 94),Z2408,Z3382⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),Z2638,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3901 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u22 22),Z1787,Z2676⟩,⟨⟨(R u7 Z311 7),Z3981,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1072 u69 69) u81 81),(R u101 (R u71 Z1997 71) 101),(R u120 Z2906 120)⟩,⟨⟨(R u106 Z485 106),Z4079,(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u106 Z2250 106),Z3211⟩,⟨(R u110 Z687 110),(R u93 Z1582 93),Z2486,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z1848,(R u101 Z2729 101)⟩,⟨⟨Z334,(R Z4002 u22 22),Z334,Z334⟩,(R u7 Z1146 7),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z523,Z4101,Z523,Z523⟩,Z1374,(R u101 Z2317 101),Z3259⟩,⟨(R u71 Z736 71),Z1608,Z2560,Z3610⟩⟩,⟨⟨⟨Z158,(R Z3941 u22 22),Z158,Z158⟩,(R Z966 u81 81),(R u37 Z1882 37),(R u120 Z2790 120)⟩,⟨⟨Z386,Z4022,Z386,Z386⟩,(R (R Z1206 u22 22) u56 56),(R u110 (R u106 Z2161 106) 110),(R u57 Z3014 57)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4122,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1431,Z2382,Z3320⟩,⟨Z777,(R Z1654 u94 94),Z2604,Z3670⟩⟩,⟨⟨⟨Z189,(R (R Z3961 u14 14) u22 22),Z189,Z189⟩,Z1005,(R u37 Z1911 37),(R u120 Z2834 120)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4043,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u120 Z1228 120),Z2218,(R u121 Z3136 121)⟩,⟨⟨Z596,Z4156,Z596,Z596⟩,Z1513,Z2415,Z3388⟩,⟨Z802,Z1728,Z2643,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z814 1),Z1750,(R u60 Z2649 60)⟩,⟨⟨Z289,(R Z3967 u14 14),Z289,Z289⟩,Z1017,(R u110 (R u101 Z1936 101) 110),Z2843⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,(R u57 Z1250 57),Z2223,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u93 Z628 93),Z1559,Z2432,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1814,(R u120 Z2685 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3987,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,Z2026,(R u120 Z2911 120)⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,Z1341,(R u106 Z2260 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z705,Z1588,(R u57 Z2499 57),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,Z1865,Z2753⟩,⟨⟨(R u7 Z343 7),(R Z4007 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u121 (R u106 Z2093 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z535,Z4107,Z535,Z535⟩,(R Z1389 u89 89),(R u110 Z2365 110),(R u120 Z3292 120)⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2570,Z3641⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,Z976,(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z401 1),Z4028,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1215 120),Z2185,(R u121 Z3039 121)⟩,⟨⟨Z578,Z4131,Z578,Z578⟩,(R Z1443 u124 124),Z2389,Z3325⟩,⟨Z785,Z1659,(R Z2615 u179 179),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,Z866,Z1754,(R u60 Z2656 60)⟩,⟨⟨(R Z295 u69 69),(R Z3972 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,(R u101 Z1941 101),(R u120 Z2886 120)⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,Z1296,(R u60 Z2231 60),Z3167⟩,⟨(R u93 Z641 93),Z1571,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3912,(R u65 Z62 65),(R u65 Z62 65)⟩,Z908,Z1822,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z322 71),Z3992,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1127 u94 94),(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨⟨Z509,Z4090,Z509,Z509⟩,Z1358,(R Z2274 u124 124),Z3240⟩,⟨(R u7 Z716 7),(R u93 Z1592 93),(R u121 Z2519 121),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z938,Z1869,(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u71 Z363 71),(R Z4012 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z544,Z4113,Z544,Z544⟩,(R Z1393 u89 89),(R u110 Z2369 110),(R u120 Z3304 120)⟩,⟨Z754,Z1639,(R Z2589 u122 122),Z3649⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1898 101),Z2804⟩,⟨⟨(R u65 Z418 65),Z4035,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1221 120),(R Z2194 u171 171),Z3105⟩,⟨⟨Z582,Z4145,Z582,Z582⟩,(R u93 Z1487 93),Z2401,Z3352⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),(R Z2620 u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3898 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,Z1761,Z2663⟩,⟨⟨(R u7 Z304 7),(R Z3978 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1051 93),(R u37 (R u7 Z1973 7) 37),(R u120 Z2897 120)⟩,⟨⟨(R u106 Z482 106),Z4074,(R u106 Z482 106),(R u106 Z482 106)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2241,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u110 Z682 110),(R Z1579 u29 29),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z913 u81 81),(R Z1843 u164 164),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,(R (R Z1365 u28 28) u155 155),(R u110 (R u101 Z2310 101) 110),Z3253⟩,⟨(R u7 Z725 7),Z1598,Z2547,Z3604⟩⟩,⟨⟨⟨Z155,Z3938,Z155,Z155⟩,Z952,(R u37 Z1875 37),Z2784⟩,⟨⟨(R u71 Z367 71),Z4019,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1187,(R u110 (R u106 Z2150 106) 110),(R u57 Z3011 57)⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,Z1425,(R u110 (R u106 Z2374 106) 110),Z3317⟩,⟨Z768,Z1651,Z2594,Z3665⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,Z1000,Z1905,(R Z2829 u56 56)⟩,⟨⟨Z440,Z4039,Z440,Z440⟩,Z1225,Z2206,(R u57 Z3116 57)⟩,⟨⟨Z593,Z4151,Z593,Z593⟩,(R (R u93 (R Z1496 u89 89) 93) u94 94),Z2409,Z3384⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),Z2639,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3902 u22 22),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z889 u22 22),Z1788,Z2677⟩,⟨⟨(R u7 Z312 7),Z3982,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1103,(R u101 (R u71 Z1999 71) 101),(R u120 Z2907 120)⟩,⟨⟨(R u106 Z486 106),Z4080,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u106 Z2251 106),Z3225⟩,⟨(R u110 Z691 110),(R u93 Z1583 93),Z2488,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,Z918,Z1849,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),(R Z4003 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,Z1377,(R u110 (R u106 Z2356 106) 110),Z3260⟩,⟨(R u71 Z739 71),Z1609,(R (R Z2562 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,(R Z969 u81 81),(R u37 Z1883 37),(R u120 Z2791 120)⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,Z1209,(R (R u106 Z2167 106) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4123,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1432,Z2383,Z3321⟩,⟨Z778,(R Z1655 u94 94),Z2606,Z3689⟩⟩,⟨⟨⟨Z190,(R Z3962 u14 14),Z190,Z190⟩,Z1008,(R u101 Z1932 101),(R u120 Z2836 120)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4044,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,Z1229,Z2219,(R u121 Z3137 121)⟩,⟨⟨Z597,Z4157,Z597,Z597⟩,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2418,Z3390⟩,⟨Z803,Z1731,Z2644,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468732 ok2468732)
