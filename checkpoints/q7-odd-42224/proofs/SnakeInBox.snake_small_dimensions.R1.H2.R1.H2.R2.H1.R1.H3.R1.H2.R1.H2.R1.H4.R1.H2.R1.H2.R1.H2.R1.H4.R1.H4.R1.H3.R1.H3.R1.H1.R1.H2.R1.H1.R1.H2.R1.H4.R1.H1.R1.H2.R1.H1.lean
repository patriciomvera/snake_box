import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 62128917192777) (lf 508967238012370992)) (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 11879702695) (lf 977398781112287384) (lf 141304224686273)) (node (lf 100615985504407) (lf 101717040758936) (lf 53332555735073) (lf 3342667)) (node (lf 1318945) (lf 57729259986953) (lf 7584161865) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 132506252353681) (lf 974899)) (node (lf 5435957261) (lf 97318524526761) (lf 53332555767837) (lf 3178761)) (node (lf 119307280507029) (lf 35738356260897) (lf 9445746397716005191840) (lf 3318163)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 549499634927362146) (lf 139648446742556))) (node (node (node (lf 22541129293829) (lf 126457259802696) (lf 22541129293829) (lf 22541129293829)) (lf 128104447402149) (lf 6174711876) (lf 8523800631)) (node (lf 45083332362259) (lf 8855301943827497287824) (lf 139103322218653) (lf 3244321)) (node (lf 10671595667) (lf 680003) (lf 57731273252903) (lf 11275395112)) (node (lf 106113677861009) (lf 1925339) (lf 1080994218401956012) (lf 12215222326))) (node (node (node (lf 92919001391241) (lf 17046683727) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 122060287959190) (lf 572024230805094462)) (node (lf 1237015) (lf 531458844581576742) (lf 105784551419033653416149022) (lf 3244351)) (node (lf 14832345229) (lf 954875284611965122) (lf 1908841) (lf 85772107743256)) (node (lf 2751766563) (lf 15906611405) (lf 132507192058031) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 101553310987325458780586000) (lf 141303419363537)) (node (node (lf 1187975) (lf 16913399920) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 6376104027) (lf 1157564758318907584)) (node (lf 118209782210711) (lf 35738356211759) (lf 53332622835744) (lf 3342673)) (node (lf 35736342749209) (lf 3837283095438648967176) (lf 132506789404873) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 5839167571) (lf 811091)) (node (lf 3288604689) (lf 132503030849705) (lf 12839352759550854397980) (lf 3162383)) (node (lf 101715094462601) (lf 35738289143840) (lf 843875) (lf 3244397)) (node (lf 88521357631641) (lf 745551) (lf 1941613) (lf 11274838056))) (node (node (node (lf 40133852274697) (lf 14227767375) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 990910679573102740) (lf 8523833451)) (node (lf 86321931657363) (lf 3691405347) (lf 139103053652125) (lf 3227943)) (node (lf 1794205) (lf 1613893) (lf 4353927054535982596134) (lf 1105987)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 62129856929839) (lf 13423181896))) (node (node (node (lf 6198790635083801870468) (lf 126458065109076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 123709622509781) (lf 140754603065566)) (node (lf 30238650343447) (lf 101167352037526) (lf 140202833862875) (lf 3178821)) (node (lf 4228128799) (lf 56630687899719) (lf 7047274537) (lf 105563317338136)) (node (lf 335909) (lf 1695823) (lf 140203773452463) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 10847144912193109418018) (lf 132505178579145) (lf 9445818464107210014896)) (node (lf 1302663) (lf 62126769446959) (lf 14967087323) (lf 3195139)) (node (lf 1253401) (lf 69823350956063) (lf 141302345490649) (lf 3195229)) (node (lf 35736342732825) (lf 128107668906183) (lf 131957033582792) (lf 10469629980))) (node (node (node (lf 13221798021) (lf 2064579) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 5839151123) (lf 2072789)) (node (lf 10805715085) (lf 132503030833321) (lf 139103053766869) (lf 3293455)) (node (lf 119309428072601) (lf 140750441873584) (lf 6644342821) (lf 3285391)) (node (lf 123705863954585) (lf 1695949) (lf 139104396091627) (lf 13892911144))) (node (node (node (lf 9740205143287027277828) (lf 15033172047) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8560118009301034123428) (lf 52232641372183) (lf 16980484317)) (node (lf 117108525703317) (lf 491570) (lf 53332690034775) (lf 3178801)) (node (lf 1286173) (lf 4899512325) (lf 128108608413863) (lf 1695879)) (node (lf 3422855203) (lf 7315628109) (lf 69826438324327) (lf 14362706006))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 123709622509721) (lf 17114710238)) (node (lf 47830836371475) (lf 101167352037526) (lf 140202699612375) (lf 3211591)) (node (lf 6375858207) (lf 127008023060679) (lf 7047274569) (lf 10201194520)) (node (lf 95119098552453) (lf 909391) (lf 1974385) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 1695939) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 132505178579089) (lf 9445818463007429755056)) (node (lf 1695919) (lf 62126769446929) (lf 53332555817045) (lf 3285391)) (node (lf 1677901832) (lf 11732696719620923834398) (lf 141302345441489) (lf 3211615)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 13893173320) (lf 1368199) (lf 1368199)) (lf 468400752277356552) (lf 50583239802948) (lf 974935)) (node (lf 14027071633) (lf 106114751733905) (lf 139103322218709) (lf 3277079)) (node (lf 7969822190145161576596) (lf 1153027619828400288) (lf 59380608024612) (lf 3187075)) (node (lf 123705863938201) (lf 1794255) (lf 139104396091565) (lf 126455112319016))) (node (node (node (lf 110510650499205) (lf 16107044943) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 531476438915268630) (lf 69827243663423)) (node (lf 954848893111279762) (lf 34638307680279) (lf 69825498701855) (lf 3244349)) (node (lf 50581561671709) (lf 117111747322053) (lf 1071984270166769830) (lf 15436144742)) (node (lf 11208532131) (lf 14027432077) (lf 132507192090855) (lf 2064556))) (node (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 119311307448473) (lf 141304358904033)) (node (lf 10256777031044749778962) (lf 101717107875993) (lf 1843297) (lf 3162443)) (node (lf 14966595743) (lf 1646665) (lf 7584161833) (lf 123155503644696)) (node (lf 1368103) (lf 1958095) (lf 62129722499121) (lf 13087801408))))) (node (node (node (node (node (lf 286739) (lf 117660629778496) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 53331750363153) (lf 508966138500743216)) (node (node (lf 385055) (lf 131956831289446) (lf 385055) (lf 385055)) (lf 16040468655) (lf 1008925627905540248) (lf 141304224555201)) (node (lf 118208171548823) (lf 105565532782744) (lf 53332622934096) (lf 3178833)) (node (lf 18144022470681) (lf 57729796874309) (lf 7584161833) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 1007715)) (node (lf 2214731785) (lf 106114751783085) (lf 53332555702301) (lf 3211529)) (node (lf 88520954929289) (lf 35738356162593) (lf 9445746397716005126304) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 647245) (lf 16040960235) (lf 11544100904))) (node (node (node (lf 22541666164741) (lf 131954818023496) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 14832836821) (lf 7986798679)) (node (lf 10134659219) (lf 450611) (lf 139103053717709) (lf 3277089)) (node (lf 1302685) (lf 811075) (lf 61029808365639) (lf 1409159)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 1957999) (lf 12886310976))) (node (node (node (lf 110511187435657) (lf 17047347326) (lf 110511187435657) (lf 110511187435657)) (lf 1925295) (lf 118761685827734) (lf 572024230804963390)) (node (lf 17044108140563) (lf 531458844581576726) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 990879889489035404) (lf 918844288368394372) (lf 7584161895) (lf 92369177608216)) (node (lf 2751766563) (lf 14832738445) (lf 140203907735727) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 16913006656) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 101553901283135817486237712) (lf 132507191877809)) (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 8255152219) (lf 1157563658807279808)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 53332488618016) (lf 3277139)) (node (lf 53328528793625) (lf 468414498119122952) (lf 132506789404841) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 6107603027) (lf 811059)) (node (lf 5436088337) (lf 132504104607919) (lf 123709890978005) (lf 3211535)) (node (lf 119307280507017) (lf 35738289045536) (lf 876643) (lf 3309933)) (node (lf 106113677910173) (lf 876611) (lf 7584194667) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 14228774996) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160357) (lf 1761367) (lf 8523833435)) (node (lf 117108257235091) (lf 3691405331) (lf 9298167940976811344076) (lf 3260711)) (node (lf 1302675) (lf 46734412161093) (lf 4353900032388126785574) (lf 1597575)) (node (lf 8265006124671624773776) (lf 7315529805) (lf 69826572574823) (lf 1409103))) (node (node (node (lf 86321394720901) (lf 131955623329876) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 119311441764553) (lf 17181958382)) (node (lf 47830836387863) (lf 12349530278) (lf 140202833862871) (lf 3227973)) (node (lf 6375612447) (lf 12027664488512367419458) (lf 7584161895) (lf 10201096216)) (node (lf 2751766533) (lf 663631) (lf 8855513644349823500462) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 647235) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 114912724066449) (lf 8892402629997261095088)) (node (lf 1433735) (lf 35737416572945) (lf 1810651) (lf 3227907)) (node (lf 18143619768329) (lf 69823216672815) (lf 141302345490641) (lf 3244381)) (node (lf 53328528777241) (lf 128107132035269) (lf 131957033582760) (lf 13892812828))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372964) (lf 102157552558725185994768402) (lf 2064596)) (node (lf 14026940557) (lf 106114751766673) (lf 121510733455517) (lf 3326223)) (node (lf 119309428007049) (lf 140750441873568) (lf 7046996005) (lf 3309935)) (node (lf 123708011454623) (lf 1679555) (lf 132507057873069) (lf 116559507521576))) (node (node (node (lf 9740205152083120300036) (lf 15034081376) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8560081976655523119240) (lf 531476438915366982) (lf 140754468831452)) (node (lf 117108257235077) (lf 409636) (lf 69825498701915) (lf 3244337)) (node (lf 51131384602653) (lf 5704884293) (lf 131407143297191) (lf 14228185172)) (node (lf 6644080675) (lf 14027432133) (lf 69826438291503) (lf 15033794656))) (node (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 119311441666201) (lf 141304359002353)) (node (lf 47832446984211) (lf 12282282134) (lf 140202699579551) (lf 3227975)) (node (lf 423372451981025302) (lf 7896134315035445444742) (lf 7047274537) (lf 13892780056)) (node (lf 94569275629730) (lf 1712335) (lf 62129856946257) (lf 16912924726)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 132506252353737) (lf 1007735)) (node (lf 927837191354318982) (lf 11215908654132681310224) (lf 53332555816989) (lf 3293443)) (node (lf 17593863946248) (lf 11732696719070564040734) (lf 141302345441441) (lf 3244383)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 7449976939) (lf 126454307012636))) (node (node (node (lf 1630343) (lf 116561655005256) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 6174711890) (lf 974903)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 123709890928797) (lf 3326231)) (node (lf 7969822186296669536392) (lf 1597507) (lf 57181181870116) (lf 3219847)) (node (lf 106113677893777) (lf 1925327) (lf 132507057627309) (lf 131952670539816))) (node (node (node (lf 92919001325701) (lf 16107823216) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 122609976533143) (lf 69827243532351)) (node (lf 954846693886673028) (lf 30239992635415) (lf 69825364451415) (lf 3277117)) (node (lf 10805813397) (lf 112713432342661) (lf 127558852591782) (lf 16107233392)) (node (lf 1351843) (lf 14832738501) (lf 140203907735787) (lf 17047060606))) (node (node (node (lf 918820095555379332) (lf 126458870415456) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 123709622395033) (lf 141304358904001)) (node (lf 10256777044239291965458) (lf 106115288604825) (lf 53332690051153) (lf 3195211)) (node (lf 1302679) (lf 44535120453701) (lf 860233) (lf 126454038577176)) (node (lf 25841275035683) (lf 1712209) (lf 508967238281003088) (lf 109964048269376))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123158187999296) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 56628540153895) (lf 62127843385361) (lf 132507192107241)) (node (node (lf 647199) (lf 16913317990) (lf 647199) (lf 647199)) (lf 1433767) (lf 1008925627771322520) (lf 141303419248833)) (node (lf 118209782161559) (lf 4362575901) (lf 436900847076114464) (lf 3211601)) (node (lf 35736342749213) (lf 44535120437257) (lf 62129453998121) (lf 11544002588))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 8855378520966094717072) (lf 1007699)) (node (lf 3288473609) (lf 132503030849709) (lf 51132995575837) (lf 3227913)) (node (lf 101715631349911) (lf 35738221944865) (lf 9445746397715736690848) (lf 3178861)) (node (lf 87046200935750735069642768) (lf 630851) (lf 1941739) (lf 100066832859176))) (node (node (node (lf 40134925950981) (lf 16913072200) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824393) (lf 14564368581) (lf 7986798647)) (node (lf 1220755) (lf 417827) (lf 121510330736797) (lf 3326241)) (node (lf 14698143901) (lf 1614019) (lf 61029808136231) (lf 12214919222)) (node (lf 123708011454617) (lf 1679437) (lf 62129856929895) (lf 1409091))) (node (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 128654538801314) (lf 999917878962077846) (lf 572024230268092478)) (node (lf 30238247673875) (lf 531454995955236886) (lf 105785658223678075989245982) (lf 3326271)) (node (lf 1302559) (lf 954875284410613892) (lf 860263) (lf 11543969816)) (node (lf 303139) (lf 15906480269) (lf 140203773485287) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 139650862661696) (lf 1597573) (lf 1597573)) (lf 10846928735012546469922) (lf 101553901350691461298487312) (lf 141303419314353)) (node (node (lf 1433745) (lf 17047715966) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 8255168603) (lf 3162371)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 123710025212121) (lf 3342675)) (node (lf 53330676293663) (lf 468418346611163144) (lf 128108608430249) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 5704933395) (lf 679987)) (node (lf 5436219409) (lf 106114751766697) (lf 139103322218715) (lf 3244303)) (node (lf 119309428007063) (lf 35738154827808) (lf 811043) (lf 3211631)) (node (lf 123705863954589) (lf 876635) (lf 7584194637) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 14362001487) (lf 40134926082057) (lf 40134926082057)) (lf 128105521225897) (lf 52232641470535) (lf 17249050861)) (node (lf 117108525670547) (lf 4094058533) (lf 8265136760400524181660) (lf 3309863)) (node (lf 1794195) (lf 5167980613) (lf 4353927054535982366758) (lf 13422878792)) (node (lf 8265006124671624741008) (lf 6241755205) (lf 62129856897071) (lf 1695916))) (node (node (node (lf 95117487743109) (lf 16913170516) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 119311441764505) (lf 17181958366)) (node (lf 47832447000599) (lf 12349530262) (lf 123710025162911) (lf 3293509)) (node (lf 4228112407) (lf 12027736546106405347394) (lf 62129454243913) (lf 13087473688)) (node (lf 303109) (lf 647239) (lf 9372026984762365821102) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 1695811) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 132506252353741) (lf 9445818464107209818288)) (node (lf 1433759) (lf 62126769446953) (lf 1827035) (lf 3252619)) (node (lf 17593863946248) (lf 69823216672799) (lf 141302345474257) (lf 3277149)) (node (lf 35736342732817) (lf 128107668906181) (lf 128108541313192) (lf 116558702215196))) (node (node (node (lf 1122439) (lf 17047249022) (lf 1122439) (lf 1122439)) (lf 468396903785332744) (lf 1744981) (lf 1040503)) (node (lf 10805715081) (lf 132504104607917) (lf 139103053766813) (lf 3211543)) (node (lf 6789122479188201341064) (lf 140750441808032) (lf 7315431461) (lf 3342703)) (node (lf 88521223381137) (lf 1794253) (lf 139104127639725) (lf 117659019165736))) (node (node (node (lf 84122371432581) (lf 15435874383) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 531476438915366934) (lf 2089087)) (node (lf 117108525670533) (lf 491556) (lf 69825498701911) (lf 3309873)) (node (lf 32987496554508) (lf 5704818693) (lf 130857454854342) (lf 14362402902)) (node (lf 6644097059) (lf 14832771277) (lf 110620845065368920025317422) (lf 15436447846))) (node (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 123709622493385) (lf 141304359002337)) (node (lf 47832447049751) (lf 106115288719529) (lf 8265145767599913156766) (lf 3260743)) (node (lf 1319071) (lf 8486430125394151096454) (lf 57731273269289) (lf 116558433779736)) (node (lf 92370051022980) (lf 1695943) (lf 62129856946225) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 123709085524113) (lf 974947)) (node (lf 1187857) (lf 11216124826914795094032) (lf 51133398294557) (lf 3326211)) (node (lf 2147688456) (lf 1581121) (lf 9445746397716005191888) (lf 3277151)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 7449960547) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 5704925252) (lf 8523800679)) (node (lf 1204243) (lf 132503030800529) (lf 139103322218701) (lf 3178785)) (node (lf 7969822190145161576584) (lf 565315) (lf 59380607778852) (lf 10201653272)) (node (lf 123705863938193) (lf 1794243) (lf 139104127393965) (lf 16912810024))) (node (node (node (lf 110511187370117) (lf 2064463) (lf 110511187370117) (lf 110511187370117)) (lf 1417379) (lf 122060287959238) (lf 69826438225983)) (node (lf 954848892909928580) (lf 34638307581975) (lf 69825364451359) (lf 3309885)) (node (lf 10805813389) (lf 117111478853765) (lf 1071984270166769830) (lf 2064519)) (node (lf 1368227) (lf 15906480325) (lf 132507192090799) (lf 105565330604086))) (node (node (node (lf 253969) (lf 131956428636256) (lf 253969) (lf 253969)) (lf 7449600047) (lf 1008925627905638600) (lf 141304358772929)) (node (lf 100615582834835) (lf 105565532897448) (lf 53332690051105) (lf 3244363)) (node (lf 1826975) (lf 40136939708425) (lf 860201) (lf 131951596797976)) (node (lf 30239321546787) (lf 62128917192781) (lf 508967238281003056) (lf 12885549120))))) (node (node (node (node (node (lf 1106053) (lf 126456722931776) (lf 1106053) (lf 1106053)) (lf 30239724199971) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 1216014783430770704) (lf 139653412798566) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1958063) (lf 1794139) (lf 1157564759124345056)) (node (lf 118209782145171) (lf 173727132655644) (lf 53332622934048) (lf 3244369)) (node (lf 53328528793629) (lf 468418346611163204) (lf 7047028777) (lf 100066027552796))) (node (node (node (lf 10000375941) (lf 15435874371) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 8855446076609906966672) (lf 1007667)) (node (lf 5435957257) (lf 106114751783081) (lf 12839366271999406604316) (lf 3326217)) (node (lf 119307817394327) (lf 35738289143856) (lf 9445746396616225063072) (lf 3195245)) (node (lf 87046201075363972919820304) (lf 876621) (lf 1958123) (lf 105564391079976))) (node (node (node (lf 22541666230281) (lf 139651399532616) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160359) (lf 14564368533) (lf 7986667575)) (node (lf 1237139) (lf 417811) (lf 139103053717661) (lf 3211559)) (node (lf 1286291) (lf 1630403) (lf 4353927054535982596166) (lf 12886007872)) (node (lf 123708011454609) (lf 5436448837) (lf 69826572574827) (lf 1597612))) (node (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 122060220711062) (lf 572022031244836926)) (node (lf 47830433718291) (lf 531458844581478422) (lf 123710025195735) (lf 3350935)) (node (lf 2214846487) (lf 1630279) (lf 7047274569) (lf 100065759117336)) (node (lf 2751766533) (lf 8707854109071898083468) (lf 140203773485231) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 10847144907794660253730) (lf 123709085556937) (lf 9445818464107210014928)) (node (lf 1695889) (lf 62125695688745) (lf 549490837760467026) (lf 3187075)) (node (lf 7896026205551422750854) (lf 69823350956079) (lf 123710025212113) (lf 3178845)) (node (lf 18143888220177) (lf 468418346611146760) (lf 132506789159081) (lf 109961632350236))) (node (node (node (lf 13221666949) (lf 2064451) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 6107619411) (lf 549504032302579762)) (node (lf 9731940489) (lf 97318390276241) (lf 123709890977949) (lf 3260687)) (node (lf 119309428007061) (lf 106115221553312) (lf 7181492323) (lf 3244399)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 1639371844329750604) (lf 11274936360))) (node (node (node (lf 9740061028098951421956) (lf 14362992726) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 6789194545579406164104) (lf 47834326425623) (lf 17249050845)) (node (lf 86321931657349) (lf 4026941476) (lf 1826911) (lf 3326247)) (node (lf 119857371906194) (lf 5704851525) (lf 4353927053985891008550) (lf 1105999)) (node (lf 2617548835) (lf 7315497029) (lf 69826572574767) (lf 14228488276))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 123709622509769) (lf 140754603065566)) (node (lf 30238650327059) (lf 101167352037526) (lf 140202833862815) (lf 3342661)) (node (lf 6375596055) (lf 12027736550504854511682) (lf 62129454243881) (lf 109961363914776)) (node (lf 95119098552483) (lf 778319) (lf 9372022478413690945710) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 1597519) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 123709085556881) (lf 9445818464106941382832)) (node (lf 1695903) (lf 62125695639569) (lf 1810525) (lf 3260675)) (node (lf 2147688470) (lf 11732417495893667069982) (lf 123709890896033) (lf 3342685)) (node (lf 53328528777233) (lf 128107668971721) (lf 131957033337000) (lf 117658213859356))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 468400752277372936) (lf 51132995625029) (lf 974951)) (node (lf 11879587985) (lf 132503030833297) (lf 123709890928845) (lf 3227927)) (node (lf 7969714099905612644488) (lf 1153027619828400288) (lf 59380608024644) (lf 3252619)) (node (lf 106113677893785) (lf 1925325) (lf 139104396091597) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 15436734566) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 531472590289027094) (lf 69827243663455)) (node (lf 702645114753925252) (lf 1499191) (lf 53332690001951) (lf 3326257)) (node (lf 50579682598924) (lf 97926090784102505085681668) (lf 130857454854310) (lf 15033491552)) (node (lf 441380253823434787) (lf 15906513101) (lf 110621361578709332567638062) (lf 16107536496))) (node (node (node (lf 112710479093893) (lf 16913186902) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 123709622493337) (lf 141304359002305)) (node (lf 10256632915856673923090) (lf 106115288719513) (lf 9371954918371161129118) (lf 3342663)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 925801) (lf 117657945423896)) (node (lf 94569275629700) (lf 1827023) (lf 62129856716849) (lf 12885450816)))) (node (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 132505178546321) (lf 974931)) (node (lf 3288473613) (lf 11216124835161333678096) (lf 53332555767885) (lf 3350935)) (node (lf 101715094462613) (lf 35738356260913) (lf 8302034753247350751392) (lf 3293535)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 8255299691) (lf 16912711708))) (node (node (node (lf 13745036271621) (lf 123158724870216) (lf 13745036271621) (lf 13745036271621)) (lf 92919941079177) (lf 50583239802948) (lf 8523800663)) (node (lf 3422740499) (lf 132504104607889) (lf 123709890863261) (lf 3211553)) (node (lf 7969822190145161560200) (lf 581699) (lf 1892455) (lf 10470088732)) (node (lf 123708011454621) (lf 1925315) (lf 1135039063399416012) (lf 139649252048936))) (node (node (node (lf 110512261111941) (lf 2064591) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 999917878962077846) (lf 572024230805094494)) (node (lf 954848893111279748) (lf 279253416822489110) (lf 69825364418591) (lf 3326269)) (node (lf 14832378013) (lf 117111747289221) (lf 130857387475110) (lf 17046757502)) (node (lf 1351717) (lf 13758931085) (lf 140203907735783) (lf 12214362166))) (node (node (node (lf 385041) (lf 16913268832) (lf 385041) (lf 385041)) (lf 1450159) (lf 1008925627905638552) (lf 141304224686305)) (node (lf 118207768879251) (lf 105565532897432) (lf 53332689952801) (lf 3260747)) (node (lf 14966579351) (lf 44535120453641) (lf 7047028777) (lf 16912678936)) (node (lf 56627600613411) (lf 53331750395921) (lf 508967238280806448) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e253cc243060529de315853894eb041c1764a7380ce1fea538c53914df18ac16942a5856e0a9404d48cb80c6232a536c4cf0cc529ae20e851e8df70ebc2ea86fb0e761cb2495c7c305ee0b5c082892a94d307a44ef4a6782120bb2248c4910cd9299601b8a6380720bca530c5e30c29297e082845e94bb026c52dc03700720ba252cc5db0cd5295e0f4876294ab0f541f0861494a710ac3174a518b4619aa527c0e108cd29362af88569497133c524c5c30ce11a7e1d7869f0d891af635e808686f7140c1bd8452948f19842e1855e948b170c2ac41a3810e068c35ec6a90e721af2521c5c30c2129062f2866a947f08142e5854c947b1694137446586e2119218cc3190dc71b8c04346af8e621aba51dc4510a9528e62d4826e946f077c45748b98c6a22e251ac2c303ed28ce1fd8367073928c631c863b0fd5232e20f88ca945f0b0c1704365868a0d92516c5890bbe185a515c181066928a60f482d2944f0414230491d85da0bac080891c944b085c1754a23805a0372510c49108b9267e31a899e943f038422a42f181c20bc250ec03900761572469c8d30b0e15c43dc48d391a61eb247fc2b911fd286e2148456943318841684a178b4e099250ac2190bc2155a509c2bd00ca095a508c42f09a2114a506c06f1419283e49f8947141b06d40b1468d8e721a3400246eb8e6e1baa505c2730bf928260338256940f0d2421c4a0581ca0462352c7370d49280e2ef855494030bd448249ff855a0cc24fec9dd05a127ee2dc826e8e031c041d749f983d215e411c49f783f20bca4fac2c305c927ce318886e93e3100c1c649ef8ebe218c49f49ed8c6222324f5c34f087927a6033839e93b700f44ed49e786e215524f2c6250875278e07480e50d2927860f488ae936b0d3c4da49df85a62776316843a93b707e411b49d981da191c17149d786d2152a4eac2b30546026a452c29b114a021a355c6ab010d274e1b489d18a52151a4e7c40b139b021c38187390d51272e2de89889393086c17549c783320cb24e2c4a10875270e214843a9383100428549bf892e11024dec10705dd22e631d87f48dfb1bf41d746f9875e22e437c49bb890a118a4dcc497135126de2148438936b14a429b49b3820a118a4d8c19f022d26be25089a8935b14ec314843c93570d3c47d49a9869e11024d3c10505d926960c989a3809a04724d0c2ad04dd267e31b8886933b04144cdc2f905d926660ef82d2932f01e40b1499585160cba1f2c1b70ca60f940b14993857618624c8c123049d263e2c78618931b0d6c01383e68dff084c1754699875e1a6437f498b83f2152a4c4c07904dd261e102854a930b013408c498381c2045a4c0c601070e170c1b3855e91ab06c446a497f88020e32461c10505dd07de32288c283e707cc00581f692fb124c0a7497b83820ae44544979810e0c6c371c6af0e621b8a4bbc17912eb02dc04d49738bb625c62d8860e92df17642aa496d89ce11724b5c10101350aa6154809a92d301741ae839e92cf04dc22d839a92cb0afc155809a850702dc141809a8d1f1a3c37c83ae92c710d43194961820a24424afc5cb09aa186a4aec5290a71256e17182e101e6082c104869492b31cec34849578532101c301495586ee16341b94953892a19c24a8c0a501460caa4a7c59b0b3a14da4a6c17d092a13da4a5c42908a9199e1c580a7070d1996168862d0879186e333861b0cc9252631086270cc5251e037893e928b21ac33f8866921f071448749438542093a497c47b125d25062e8865e927f096c49ec143013524ee2e585fa92730dc423349378df60eba49ac58d100d24ce33a893189d619b2497c1b9026d241e23c89068d3f1a7c380492d89aa198a495c2ed0f8124a62078526924f13040dc8925883611ec29349238c621e7a490c6770665247e12b81d904b1247610b809a923722bc3d24919860a0b5248bc2b10b72186248ac5df0cd5241e23d8473120d244e35c86f58e621bd2488c37108c5241e4838866921f1a0c19c490d8a52159429d490b803224261a28347073d241e47d8870920b085c174490384260ba2480c2a7042e095a47fc2a7013523f61d0839f07a60d9247dc429087923e61b8855a91ef23dc15682b1101123de3e182bb0fad23d623c80cb027523ce250844091e30bec156824e903b207400c48ef88360e82476c7531096026a475c67510091b2e39886ca91d305f40a748e78b9a1714472c087075e1aac471c73b0df5238625081990a0d237e1028573046523760bd80c70215236e26a850691b3064419648d78436156a46ac1c30135234e2b9884091a3021c02986a90e721a82467c6450a9218ac17248cd8dee1ace043869f0d65232e03780ba9193077411348c7856a0cd2462c1b3038e026a461c20505c123061a4843c913f191444f48bf83d20b3a45ec19f065122ee037826e91731a3c45bc7250b5d22d60cc83288d2b001404386910e761aaa349c0050d2a1a4a459c2c305a122c623380e105c522be16182d2915b0d4c455c005075e1a4c39b86fc91530bec19c48a7810e0a74452c6a90e721b42451c1bd035a026a450c58b0436095a1dfc3bf0031227e10285490c560b8244ec64701da115a44dc20b0b9a152244cc0f509ae0c2c44bc4550c5a0b8a44ac3fd0946142a449c49b09a2141a448c5770aca220a447c5770fe1) (ReplayFast.packedGroup 6 0x45a5b6c0750ed92bee5768afb16d716b43864b6981c6045a5b3c5ad0b5614d4380869d16cb10b421e49cd8bfa180c13d89cd08112d8e42f8017001a00543b648179096205a5b0c047031e047255dcabb16bf16e42de8b5d90b6005c006801500312d6e31c894a96b30a2c19a4b5781c20bb25aac2950f852d4e18a83130d552d460f48a7083c7078c29c4b4f83162d360b6811696970b1416381e70d262b8259fc047167d2d260cb850a95a3180c56884070d552d1e583843b16432c8c5904b458466007411b4b438d221a4c35585c90df92d0624c8506967f066c08e4b3d8cee1a0c44048eb91d6203259dcb39111619fc4404b398cea19cc43e4b3787d60fc43004b3587920f1c2204b33833e2ca2598c04302392cbe147827904fa08cc596c5350bf92cae00286dc96530fac1f78508964f218433b87fc964b0ff424f8502964710ec1e6843c96431a6438a84a68e1f2c1c35486af0e1e1c74270842911f610ec1e684a6963f008434886c6963b1a0c340887c96370f1c2854b19853e08ca58bc15308752c5658384e096270d0419e843c96232c3c406867310112c3e33b868111152c3638c84e096170a4c0cd832a961306240b78116960f10ac244843a960b135407d448f88561264269848e960710a4216895992b203ea580c16902d6198a57fc6bd034d2bf61f883ef0cbd2b4630185fd07fa2b4257dcaed0a7a0d4c3864af78f622bda57cc5ad0df92bde0068017002a1cc257ac22b0a752bce2e5863d0cbd2bc606280da95df14242fb861a95db16ac295853895d710ac24c843a95d3180427f861a95cf171c2d585fc95cb00f408e4817801a205a571c0e105e52ade3ff8ab6954b00345524ae1861e0c4434d4adf8a5215a429c4add88161a3c3814adb81c204622d1c5a30bd52b660cf81910f312b5e3f38017001a00543d54ad5869e14ea569c499093e1c02568c5c70e1924b631f892c950718f45414acf8d361bcc1b64acd8c8a08142b48acb8a52152a564c34f13592b1e2dc8652958b16a43294ac389a613644724ac1808e067408e4abf809a161411c4abd885a03940604abb8f9a1f5c2db8aa9801a2aa255cc42d08752ade00b8015001a1e3255ac67f0ca52ace0438ab18e661752557c3fd11c92ab62678aab86ce117a554c015002e1c9a553c29506552a9600b80150e71205e00b8816953f080454f4aa3899e141a3f0c7e11543133c3364a9f83fa278a54ec5e50aa92a6e2be87b69533079454bc82310a21a5254ac4210cf21862546c6b30e45297619d86e70d29256e15782a114b9241606580fd029604d448280610135255617b832f13aa04041764937855a0bec19745bf806216fa464c25f002920d6031841f017520c616282c70d2520b602b80ba905314b4317482583d21e0a410c2c305c520760a683bc9033212c12e825f001a205e00a87528ff3096c12e871f01351f863238a8c80331d6c00c47c78eae1fe23b6c75d0fc11cf639e876c8f571d143e3478d8e8e1eaa3a9c75310391cfe3aa878c8e771d6439d47398e7e1ce239bc75f0e6d1cc63a087308e4f1d0c39347218e9a1c82408c3f512a90f0e3a883c28dcf1d3c373434780760d1a19dc74906751d2e01c88c886ef0fd41bb437387ea0dca1bac3f506e91c7e3a8871e86df0fb41b7436d87da0db21b5c3ed06d50dbe19f836e86db0cfc1b6436b867e0daa1e1c74b0785005e00b83c2801b00341e14015802a0f0a00cc82d00311fe641280188fc320c400c476d8eda00623e3c7e100311eae3fc80188f1b208400c473b9052006239cc78d00311cde41a80188e631eac00c47278f8e0062390c81100311c7e40c80188dcf205c00c43bd877a00621a3c34700310cee19d801887670ecc00c4345868a006234ec6e70d391b9637386e48dbf1b9c36f46d78dce1b5a367c6e70d9d1b1637386c48d771b9c35d46a78dce1a9a043c721010d001639080048ddb1c8437647118e421c7a34bc7310d2d1b2639b86c88d6f1cdc35b46f38e6e1bca386c73b126d1a4639d86908e171cec39346b18e761c42354c7390d5110ce38684328d5b1c2c21940878d62021a354c6a9010d1a6e3568086800b1a6c00246978d2e001234ec69d00092476321895a92130be448e48998c8e226237dc3f10df523f648488fc87cb13241f2489b8c8a226a509c58f142525a623c896892e719cc4b9495d8aca25724aac34712a9240617a890088670d0421945d787e2175a205c3eb081517561f885d489cb0fbc27244e187de1382271c3ef09c50d5e19e835688130fac204440d87d6103250ac58b14290a0e1fc828292ef0fdc4bb4069806a01a2212c3f30849108e1f98422884f0fcc213410d806e0432087c037021d042e01b810a91930a144644225807208922f5c3f90bd5088e01c8222844f00e411344f787ee13da1b0c34506c10d8e1a283628bdb0fe42f644f587ee13d21bbc34706ed0dce1a383728bdf0fe42f74375868e0dd250bc287142d25361fb894c91bb00dc46e4a938b962a462948548951f19f42758520951b10a4076845493d30dc44f44a8b8d721abe357808692b300144ac86b4951310b431746e38dc60c5a2dfc5bf04dd238e1ce8838875f13841d788e30e311a463488004950f015c1274a85807a0d3c1c54a838b961982540c4cf0ce129fe1a7838694fb0d3c29e4a7b8b06)) (q (ReplayFast.packedGroup 6 0x309e1f78c26912f191c44b4be18c8e2f82482c2f912092b0e1f78ac297cb190c5f24ce587de33920bdc2f502f5305e17a8cd88dd30cf43744c0f8c96305a5cbc791172d2586239896093a70a3c60745638ac6274a62bc5bb18ad2af61658abc936b0abc67545678ace26d262dc67b197d123e325848e96bf162462d4b3d8b6a2d7a475cb3d11d533f63408ac695531f345544811807620421bbc03b06ed0dd601d837499f7058c03a8cf9828e1cda678c863001a33c25bec42b085a1a745be4cf783ba08925bec6f70e020dac5be4c31808e010c6184ad58a52159c56a4cf581da2dba679c4010ada0e1a1a8c35103da14ea678c863002e005439b4cad8bf232b2677c5b50ca5099e036800900620094133826d01760f9c0af814e99db15b41b48be597ca115a543c2b9150d33ae0f88a86980b16a46024ce988ce0e442304ce7843623e62c688f899cb13542698bca99c716342ab4c9783ca325a1b9c03b06e53386533809a99bf13546004cdd8992194a66dc2b900ae096266cc33106660a9c62a4acb8ace2b2a66bc10708cd335620181a10a15334e201850893af159c29489d699a3100c1c74ccf869a0d444554ccd89aa24b4312845299870edc6614ccb855e015c664c1f104b12e865d084569983086c177410d818e04320bdc2ed05d6085c66082b902f6026a663c63d061e174c3304cc587ae109a661c3c10999330662a832e997f178c3354cbd8c822d4c3558cbb89b2198a65cc5290ac614e2549c63d152532de1fc83f70cd132d62948cb38ac61522658c06704b132be0328258995b2abc2fb85a0821b05ec0864cab8aae0e442af4ca989d219b2653c21f05dd307609c8023027915fe2bf8c1c994b002400981f499470c144054ca1908e26bc4374aa58f262a9264fc295064d32761b4863f09aa151c311865e92eb05d44ba455d8b1a0dc42ae4c35986a0b9264dc1e9058e0b4a64cc43d0c5214da64bc53516ce10ac21e4c958936134c28346ad8dfa1ab4649c6490c5d32462008502973314ac5cc4c8f8b961522646c0fd11e9243e17d82ad121d322e2d48c89892e194a643c49b09a6140a374c68d0dd20d5a642c5e90cd5320e0f482d49903260c1794c7f860a12844fe4bbf86e22efa63ec0a512f131ee17c8101027931e617c88a098ef04fc0bb813a98eb09d42858507015a05c434d4c738d921a6a638c27704e61522637c21b18db0be41754c6b8ce62452634c62b117d319e18282d098cb19fc48b4c6383da308a630c2cf18bf18ac29d4c5d83ca1a4a62ac1bb18a9316e2ec89e698b317642ab4c578562262262ac1ab0135314e235845c948716842c78a4298a302940538602989f06dc4544c4d8942277a141c3330662307c1414c4b89d619e43344c49814e028c2844c4786d2114a622c34f0cc9310e16182ce98830ac43084c3f839e0b3a61ec2c313b130ee0f282ce98730da422c44e38e32138a61bc19d02351a5610081fd0d2930d61168118986705fc0854c31930e1aaa617c98705c930b61868641145d30ae161832705c208ac1674c29852606841964c2789ae13444724bb9899e2ee2612c69b184720c41684c2194ee0b3a60fc17705d930761a78a6e983702e41cd4c198af207a41194c1789b618fc2e5865e982b0c3c18888e4981f15bc6074c138b9e171c4724c118ada303e2e68600981b15b41b4838c9817158c31e85cb13a12a4e2b18a9293a718fc2e589d298130cb4301819b0811301e26a84d712f130161a485369807087c1794c01880214225ffc30506512ff627f860097f72a0c311854697f317dc55786490cc12fde195861b125a06340d085cf0b8e192c4728ad1155e0f442814beb8c922faa5fac42908a52fce4a482e097e30c3c148832a95f316ac57c4bef817e03da5f6c5cb1506186c3248ac297d7192c4724be990620b4a5f3c03d0516093a5f2c6290a8d2f8e325865e955f101c5574be181da2764316845495bf07a456f4bdf86d2151a2c2c4010b0a18025eec19f0655037e3128bb681b3036400480de97b70ae419c4bd996560c1a2bac3690ae92afe14a8abe97732ee43344bd7831a0ca25eac61f085210b42a5869117a71bc41b54bcd850a2f325e8c1ed05a52f3e0a3825d0ed92f1e3208bc6979b077413242a9857a0aa25e3c2c3061a0b8a537c1e914de2f1a5e5c36b17931bcc37e4bc783d214ea466c5490a8e080c4664bc58b5a16ac45548cd919a0daa5e1c6270cc125ae17b82eb05da08844b54bc181d6039c34a498785920b2c34845758aea261c31581f6930f19144c34bbf89d611725dec5e70cd52eee18686410cc52ee62e18546976f18fc26a865e976b1104575834b11c92ece29b862908712ec62ce862e91cf180c2fe840707fa239a5d7c83f06e221c25d6c2b3117517762ee86149757059c0b78506975309ec13b8232974f14c43174ba58a5614da5d1c5d10a8d2e86314854a973f176c3344b9d84662e6e0fc82ea97331bf42968692972f1e2c4724b95851a0c3c1934b938b12087c2ab4b9186aa07ac4d64b8f885610e25c6c2931717066c1964b89851617f25c3c5c70cc12e161f583ef0a052e0e1a0833d08712e06381840896ff0fac1f885fa83c714b40f14b7d8b8a151a5bdc6d1053d2de61708a9f05c52dde0cd869a96eb010c0f5823896e701d40194b718472073c11b4b6f8326) (ReplayFast.packedGroup 6 0x160c40a83e90c62212c0f48aed14de277c16a8b9106a60b4c41886d90dfa127418343b189aa252a108c1930a0d023e42f89e10fce08441d8808f0642044418e82290606359a1d8c0250fce023c6b78863052a20541f48b8d1af60cb2135c3f507f207742af408f84d61dcc2aa83b907760ec43e6808f060a2a92047c751012e023c26081b9028e35843fc45559ade218c13584f9004a0a542c183f507f20cb42aa80a3015608dc30081f90b9629322aac3b906220c3c40a83e9012e2b8435786c3034a05440a780bd075f343c16a421190be27843f3826b09f2009414a8583102a0fa41dc83bb07e60fdc1d883f90ce2218c31a85550ee62a9c0c081890336064455284c10a3e18c44258b81109e11bc41c804d046e2dc410886610bfa180430d86490c960f2c1d74211804a0fa42e585cf18e608425c0c429086a217c4f087e70aaa1dcc0128aa70322160c0cd818907f20fdc33888630c6a0a5440a83e9196e16b40f4843b192e2e043138d4c996f27843f380250b062e4431a885f04d613e414a881507d217f40f185cf17821c3c4a5455587f20fdc338886304d6009411485f107ea2a9c65b847108f6213c41c85970ac6155265bc18107e60fdc65b851f109e125c25c8d7c996f0fd41fb8a5e84d7009414a858304d6214c40a83e907ee0fe4338886317ee32dc427426b9ade218c0128853052a20541f4826b065a06846bdcae11afe308e0f38c2284d735bc4318311061e0c7401285f10d12160c4298295102a0fa419086311096123c56885a90ca6125c65b826a9adf0fdc1fc86709ac301d406781629abf18945794d5989aa23820ebc52d03ad238e0708458804b009442f45558aaa215a42dc0fd05dd00960128d5910b60fcc1fc861305160fd43e682b10f6218c42aa884b10ae15f40f4890d04720d241a7803d11c5335e3118548916b080c11b40259abe217c0128d5910b619fc1dc83bb076218c442588b1154a22d424b8ab5860a27f245acd59156a216a458c4c10ca509ae46d884e804b216c6af885f0f9a09ac3f388b5004a22c245ac3f707f20c3443186730cdd22c63b982c310b6358441089d91add009642f86310049183618288b4804b357c3e6826b0fce216c6ac83f307f2009430a82b113c21ec2012c3b107720eec4298d5f10b6217c6b0884b18fe2a943e6826b0fce0b0c18e8d590c1a19cc431830d178e03840a3825d0e3e01d4067826f03e200943d882fd03ee22c409d88570b1211f2135c85f04d632de4298d6d01c204144d8877284d7335c429884f1af6216c65b886309aa077c6b085610ea20ee404c8097011e0eec1d884970c62212c63f842916b62a9422980e1028e097417982ed04d61fe40fc8247044a00b43d8858902c608d441c818106fe14226c0c4d512920b4a6bfc32105a935ee0ef863113be212a66bc85b10a6356466b884f1af618343298631092e35f64e1884a9af735641dc8097011e0ec41378d7b00f600240a74d7b9ab209741378075028e1c7a66bcd590ea20fd41dc8097011e0eec1fb83b119ae35f41828aa51afe35ec1374d7f9ab2216c30682b10c62194c3d8884b092e29a26bec3f707ea335c6ac87510772025c04787f9029e01d4137828b065a067c6b681050ee535ee03a87f89af30144352869a9aef20c461d86929aeb06843594d73840a0b7a68fc1f11a3d35c60f8802704dd357e3ff8d5910b60fcc1fc8d5f10bd35be070884f1adb0fd41fb8466889f113c2a54d6b87ea0fdc6b4c46d08b922c61fa83f71161359e5ab81169acb09cc11a4d5f8d02357a6b1c2f7134d357e6af86149ac318d465b88629abf0ad43e64d5d83d208d26adc2f5066132de3398cb69ab30ee41dd8abb10bd355e16580e505c935560768467109d354e26484b5002d354612e87cc9a9f19dc337493d802224f2173c57d0f750b7e173862105bd35363318b010912304c6a5cb131035352610f8c03023e0baa6a3c57d0f653516315861d05c1350e34686a095d32ba41954b81966e2bb431a85fd1a02198457485ad0c46192c29d833d069e1a3c5c04d41915e1fca69fc9e10fe534f631887bc888f111c0b14d3b83d21ef269cc1e90f7534de26283e69a6b22bc3f74d338f6e0a5443e4d318656067c3bf4d2f8b7a16d400b4d2d809627c2695c00700221c8264bcbd1192e0b4a694c297051e2b0a693c61707ae1842689cd130f8233f43f94d258af6348e1a78c989a4316c43294d1f80ea09ba68ec66304fa197a68dc0870e65344e3f986810982132468984b515ae346c0ef81e90f4a1f0415d8bad0b4e1854308858f0845346e24b87f3098e277c3f44d1985760ce2689c3e11a25345e24b89de9a2b06ec03581629a2712d42d88ad69a231abc35c80fa9a1f079c0f086929a1b13542298c4906da0144685c6a70ded1af635e81a49a1319842e38b469a0f25240fb4d058586191410282e49a0716ec2d98b629a0315dc3004bf987d62fe267fc047186d2d1e5898b4697ab0d045ea45bf86be16fa482c00f1209339619f8ce496070d045814ceb87ea0fe42ac4bf789aa2fda656c3eb19592ed65c18bb4939b2cdc4e6470f87de1c3a473cb3711cd2d1e1f78b4697ab18a45ea4b4387e22d0a63acb2918e92cbe18289c68af315e459745bf805616fa667c33d199d333631f8ccc980f0fbc6034c1387e2304a557c3eb155d))) (q (q (ReplayFast.packedGroup 6 0x19dc4ff87d49b2318dc31c88729b1f18ec6c38cd908b62e0610d8b8088b7116c6c6c631101525d60c9878888b725d40888cd918aa18ec31b8d6f1b0e361410d858b0bbe1564179845b0ce135be31c86371add362e2bb857b1085360e2c6855a92eb25d46bfc63110fd25d662a8d7f1b06067c4ba8d898c6222224bac6310d1625d44224d878c621fca6c1c19f1b06361a1acc3590c622d8a04bc435012e07426c3c6371b0b18c44424d8388d6260c4884d7f8c7218dc66c81111adf28c4439821b1add35f610b809a9adf04341794c5599b222e44cf821b170218d44068881033e31546b7886e9af703844d84d6f99b218d44cf88b904361d7c30f86210fb60b4418287a105a604744f587e703be00f442382af0b1a094a66cc7510c6a1efc66c86390f6a18dc3dc861f0c421ef433b8a410cda13c457b86310f6610ec16989d50b7a32226b6c67d126135ae03881629acf003400a80170e7d354e00a800d002e1f1a689cd130fe133ce00a8017001a1cea66cc75119e6336431c87b512661ef26a8c6311089353631888689897177c6254d2f8cea19e44444bbf88de2efa684c5df0b12183a679ccf30ea21eda679ccf30ea21e9a679c63b02220c0c0cf87511ace1e92676c7510f7933ae1ae844899c3005c3904cdf8b6e10443074cd98c6a1d443df4c7393da21ba62ac63513d930ce01b803b08c5305e336866b09e630262f1809a85070a0c3354bcb828613d25e2c57f10d92e2e43384c10f292dc644084c10f412d260b6811a949f09d46124a4d83f20ba2507c4f50cd927560f487a292eb2a84600496b8b322aba4b2cc3308b9256e285848909c9255614a832c804b00946a94947804a336249ec025127923fe01288fe927f00946974909804a25d20bdc02502f524160128ce091ab009460b48c9804a3152462c02512d50aa601282a8801b00940064015804a0052451c0251191218e012890490bf00944ea4857804a256a00bc025002d214e0128954909f009448442a5804a0a92425c025141d20e60128964902b00944a347ff804a23523fcc02511891f9e012893e8137009404d47cd804a228a3d8c94d08c11e4e651879e8ee716ac472475183d2188416943f786ce0e2a1fac6890ca50fa612f87d88793141c1e4850883a321b43cf84c509662d8a04bc4c70962130c55240258ff2217c3188024811f0da467940259096025c3ff87b107ea0fdc047884f03a235bc431830d061e0c443f3899d0ee600941908a4f022d0096012881507d20fe616882d50c5a10f40108c2507770a645c541d1877600942bb83f907ee19c443180970ffe0c9c16881d10c4e18ac33085f50a6d0eee4258025102a0fa42bb83bb087a18b4314842b085a0b4c5e8853703ca2f121ddc84b011e00942bb884f102a0fa41fb83f9069e0d4c1aa883907760b3429881e50ea218bc3c988570ce2218c324864b1796302a3c9c7b107f215740fc821b145e1f9a3a8c839109e1ec4012881507d20fdc1fc8b7d10ae157449c81f90436038416f87e68777212c1aa8353004a15dc40a83e907ee0fe41698aed0c4e20c433886fd10c62c1c331408f9096023c1dd471f85320caa1ddc429012e1ffc1fb83f9087a0744182834f0ea210a4591843b004a0eec331892d1a110eee012881507d21924325870d0d321bc438a84a712be0db466641d1812e1ffc012881507d20fdc1fc82d105aa0c9c194862703a20b1c0108299052219c4349869b1602218a047c84b0852112c04b87ff004a20541f483f707f210ec591843d07761f3412e808f06aa1c7c0a38793060a127416882d50c4e18ac41885350ce21bf443183f38b8e1682047c429087a0d3c41c80250aee214c1a48b230f62023c1fa83e907e60fdc1fc801b00be0e741cd858d08f6215c3b98a4d06420c7c08e811702da19c4431830f0b9623440538600949b214c41c83f307ea0d243d8805f073611ec3b9801b004a20541f483f707f20b4416a88310a6a19c4383886318120a6457043bb909613e463f87930f9a051c1a4884b0f620fd41f9825d0e3e01d40f8834f1072017c1cd8033019e11fa1dcc1a105e30a64196426b880e2d22132c6df060d02660fc82f0812f2dc43f38c731ade218c5268097004a217c3d88099077635b442783b919d61634135883904ca24dc487818119be214a1dcc0990776215c67680250b96217c3d88815126e243c0c081b710a61e4c4af84d5176e325418a83130a12192455740978f620ee404c80970776031c0a781b7126e33b66a88264949b2dc446e8c7307ea0fe45268b711ade218c6a687e70ee600942b585cb119e082c6b6884f19da2dc43f38d6f10c6023c1f48821062a22bc08c81170146355600e88d09a9b1dcc3f383f507ee355265bc69d0ded31ce5b88c730f62217c1dd8bcd126e06dc3c9890f10a61f9c16181f907ea0fdc51782e501c232dc6b5845f109611cc4d78838996f213c42f83f907ee353c43187e706260c54012831d0f62023c40a83e907762f3449b890f030206dc42985770f26135464a8509080e2abc4528ae698e707e43f3877318e6213c07689f498e70fd41fb88dd08cd2dc60128d6f10c61ec417a8b7110ae172c63981f9196931ce3d88b8185ea0baa5b8c9c90f63023c3d847f987ee0fe431a87518ce2218a361c49713f9155617b81b7065d023e012808f10be) (ReplayFast.packedGroup 6 0x11cc6f68def1b9b11cc2f484d516b6141c070849705e60bb401c8dcc8bd3052412f8df51ace17c42f44df78b7a0fd26fac25d10ea232c6f9c7e7001e001c39f4def864237c46f783ed199a21326f8c33f199a207a6f7c32103420634534849f09fa198c30d8beb0afa07a45d44bc989aa24b466689b70a061924325836d078e2f226f6c7d10f8a1f2c26a842916b6114c1b686f10dee1bcc35d8c030b3b141c1e484990e1a19245db892d0b3a0c445f7862e980710a4190892d15d62c8c32486fc825b04b460187bd1bca1e7a6f5cc7f0f3d37a663f8784980704b46014de78d362b84146832a9807300c31887b30f2a37960f489189bc70c143188794980731fc3c7857f0f05110e3ec83211b8a377a096c12d1806110a6f0c27912f1110e43684430fb2377e068875d1095377603a87529bab0fa40e8412d980604b46ea81051bb718c423e4dd5994e37546ebc0d1151d375611081431ba904b60a1812f025a08846eac6311b9f23b43e78a0d1b9312d426488189b731efc6cec57f108d300e21a847d020a300c6ce812f194e2f6a6cecd9d180710d423e81050c3a050c601812f0192033c6538a5b068e0ef427b846698070414601810500d7051c03587210afe1cc2035c435000e27fc03588b902c607cc6d9c4b50992097c0064d9f84ba1f626cec43508fa04143ec88450eba27fc4dc8a0c80ef132403b81629ab306342834ced8f6a1ecc6ac878297b70324067876c97030324067873e951f03240678752917306d445c49ff8442363a45cc05500d61d460b1803309920d82110c22105e5187609882ec88b7041c3d84425884a364431b863b0fde116c3bd810513361872310c1e50d21187631b84250ea21ee2212c63b08b622e43a8861d170228c43b387a509d611c44ff8c4b0c420bec33e81c5151e14941ea8bdb0849188631d8b810fba187431087f31b920b425c0cced04362e046ce810505f20bba6cec45b0efe18745c08933117133b630e8751117218e422d87631b3a1ed230ec63b19da18743f94ced99da2e046dc861d08b61dfa676c61d19d932061c58667009d2e0622d863919021dda54ecdb30cd9187630e863b117228c43a887a508b61d9c4ff87e30c7618c43f4834f1b3d27fe239837100ce16344f48a9d07420f4c56b84f108b9187645c89ff1b9e27fc6ea81050ea222e431c863708b618745c08c6b18061e9c3dd87b70aee25843d6840106a2375c1dc8d0b069e376631887b29baf0c143c187a304be051c532873102921f9c0678dcb15ed37564ff8c818c721d443da821b05f22e0437f80fd0e7e366c4da87d093ff22e43a8845b0ec632043b4867705ea27fc3b24c8188b61d443b1862119020b426e9c401071d342e1c3838f06de342c0274c81860a1d843b2825d04be051c5328c810e7937462de826e932b265411b4dcf85ee0a0e52d82829ad713246b54da9801a005c6d44dcd825e212a6e5c4c91419372645c8305126619d431c87970fa2130467788b11952371e2de8d669b7b033c6de4dc5892e141a6e1c63110cd3706264800c940f125c5034dbf819e01546dec1b5026d36ee0f887da9b7304145c04db78fb636d646587e6917318d422d87810c7221e445c81050ea22e043df4a2d883e28b26d9c4f3013536c615f86189b5f13c43384dad87b6132a6d5c1c1035e026a620c58b188136a600a873c9b4f04e409f810300c2026a6d2c80f106e317434d4da386120a441934da1836a026a6cfc61f0879366e17c8d9a9b3b041423884eb08c1232e15b81b511951a7e34f81a49b37296c4274d99819e35be02a813e9adb018c6604cd980c6026a660c1b5027d161614a858497030be46604a4583f20d9c52245e98b7a13241fa445b88b617a46b7867d170224c46c84b8199b217a46b7845b1ada2e045184d6f8bd2336445c8b81133d28662af88110aad17a650c85e9133e364422d8637126622122f4c5e91ade18ec3f94d6f8bd222e422d8cd9022219d431d8d6f0fba13ac18286690f0e1f042f288b11b2f16f447cc14915ad17a622d8cd90c6a044447c888d1ade29943c984eb0ce217942f487cd0fb21e4c5e787e700ea015c15781490176315620b8b6291f3116c66c8635022223e433a89311add23e63af880d060a1e843ed825d0fce06f4157806f0292051c39b882d04be105c678445b99b2315431b863b11f2116c3f782f50dfe321444282838cee0a0a642c00f000e1cea22dc8f90c76336422d8b810fd9116e47c863b19b22e043f9845b0c76336462a88f917021fa433b8c850c761d14518861f0cda13cc47f809b066a06ec4e2878691f318ec66c862111f20b443f68805060a1e6443f87d3028e097412f8a6519021f1a47cca190c7618dc66c88f9100e1fbc44283050f361f5412e825f1b27051c532873b19031f9c0a481f1055e272c00648f98c76336447c87f3043618ec3f98c81101523e631d845b19b2044430f88f905fe1f743a287e9060a1e1c3e0825d028e1eac6c989eb0fc5365625a84c915ad23e60888cd91ade116c10d8d9511f2187c6cb89eb0ff5365e66c821b1903067c6404d9590020c143ca87cf04ba051c532875302921f9c0f88819055e16f445d4aad81c22ab26c9c1f10b1a017c665825904aa0a046c7c1430135116e6c7863708b618ec3f78c551b2622120bdc2f514b605ea6c9ccd905ea)) (q (ReplayFast.packedGroup 6 0x38163c98e04982b32747188e41006e03f408080bf08e6038471e8127182939160a4826104c6359c03b873e9c7b381c4394c15982a13541f7806706f20be4512809b013a391443a85cb0ad638f457082eb0de607e41b5854c9c7b172c26a82f915062ba471e828b0fa207e4127825d03e21cfa60ac2f9182a391e512809a982b02741a08b5b109a391443a85cb15e62c9430d86490c963052722c0670b1e0aa441a891f04b200a439f4e4384ba1f42720c99b193938fe52d8d7d9afa0ba2718c4351c623272536c62514da119a71ec6230cae152271ccc7f0f3538c64ce847c9b670bac67bc28519ed32766d98c9d101538a6506809a9bd702ac0d14c9d9b66327443f4d2d813a1f9a64ecdb3017e34b43c9888d0f7a37ac436847911a611b41a08e2b1c520fc464e88549c532f5c26a879f1c522112701c3210a0d34b66d98d2d0f7937be35b8dfa9a5b36cc44680bf1b6637bc701886d08f2234c69683f110aa213464ecc9d106d34b605f8e0310da11e469688849c27312411c4d2d868221dc42284d506d232746668a1108a634b42e885d306221874472832107910d0619f8341103e13542294e0390ee1d743ec89c304ba125c5ed884a9bdf36cc236886d1b6611cc2bf88449bd32fac3174db39b6602fc6f488031bfa201440684d516b6038471187c29bd31e9c23684731197232c4004db39c2600dc07e81211bd2220442888230f6e38e43e987e704ba28346d987c69bd3384c08280e1017e38f46f4883310c21efc44388790f420c1463f8db7138e21bc149828d08f2211c1d783690d36135c22c4de99c7a384c08280e1017e37a43dc87b519da135423c8c390f5937a616b80bf1c26041471e8de9020200dc0708e3104b6026c04e8e2709aa11645ad833f07da1e541828bd71bdd37a66f484791c0538f67098127024203f471e87db04ba33ec12f87371b8312d46e04e3d9c260484082803701c238f4318847d0fce283424b84b5099217a412f89c3102d38f63188e3b8f9e381c3e84e398f3238de1828db7075e37365ca8dcc9c6b028c35e4e33899233c2704ce111c1138c621a84791c5613547188311022238cc0cc83051b6e271c594829315c237bc35b833f01ee1162719c4d50f361e3c1b48de30c3a114a718c4d51be224b4666861b0c92192c1f68e1b1c4a0664717c79b1c5b0da43c74e2b9bca1e5a701ce0306221f4426a87c50f0a1f243e583051c53334c6f74e2384ba38224afc3ed067e10a426a895f125a186c324864b0ba6388c7124e278f2e31fc4324e2587da0cac1e48add051a0da437d4e23831a0684710cb2317d5387e00780070e61387614282e895bb0cac1e4850905262b7266cc03519b1386e14a858317ed386639380771551385e24b843a9c2b09743d14e139c2202fc7044de99bd21f3a708c1dd05e5383e3ca857f0f1d380e7018e0d860a1e12705c375129a119a704c2f3050a0892703c4d516b50ec643b83b110d9381619481990f3d380e19481990f09380626a88769bff12844e140bf98de02fa6fec631100137be6db83af0e2e347434d4cd3832e334a38bc62705a1187631682d0825b128453440bf825a02fc6c68800862f1c5c39a84a9075a175205fc12d100a20343d387f70ffa14fc16b80bf1bde0de4239880309aa37e45ad836d0de21bdc30e86e50c9224b468e816d062d37be09688cb0f4d02fe402880d0a7e0b5c08888cb06f211cc40184d51bf22d6c1b681670dee1aec07b80bf1451232e2bf87fa825b04b44658d7f10cd37366e2832d06520a4c5704dc5830a065434d4db7858e0b42699c1e90471232e3db88cb1905273e04e87e70fa5232e3db83050f321f4c12e825b139e36dc3f388cb10fa34cc60c81f91956097c2f64db7860a1e643e9825d139e21fc21a847d020a27fc12f82ed029204bc6e58d52939f003c00387c68c3b141c1e484990e1904b6096847908e60de429f82d70222187460189cf0f4231fc43749cf97ae33b45ca891310ca21243ca84d503320cb44aa83c90a120a4c4e7491397ae31fc489879698070c143ca87a10f061e2c3c8879709aa37e41b686f10de6300c28383c909321c343248825176e15f4295896b8b3614e230ec12d08f211cc1bc853f05ae04444b5861d111a2f5c436891310ed187629f888d10da1f6412e882f10ba21dc5ed84d51bf2051c5ad836d0eda038437980750c3a058c6018dc492d704b46f7896b0ebe1efc6e689551b6e222a6e6c18d03421f6c3af886105ae1f9c465857d111607a4634853b193e15e44bc496b88f211cc1bc853f17ae3734432881b0f6613545ca81430f9e097412d8a8f11da283404e88cb092e12d42648acf10d6140c40b8a1112d537365eb847306f214fc16b81111b9a1ed4489c4d51bf22d6c1b689131bf52f5e1888bd69bf703dc05f82d09b9b2e5423983790a7e37ec196832905260c445678dcd1bf21f426fdcb9506f206340d08acf1bf217a43e84df989aa2fd2567c3ed159d37be096847908e637bc3af87bf10f221bc3ed87e704b6232c2be8689111607a414a823303f232ac2f68cef1beb125c4e14def88f211cc1bc853f1bde1ebc3d487b30f6a1e8c26a842908a60db43798c031b9937be23c84731bde2194424881b0f9e135412e814304b62a3c47688cb141a21ac24b82950b06141c1908bf69bdf044416b853f06f2) (ReplayFast.packedGroup 6 0x38dc3cc87d304ba30e4715406b80d6363405741f382da1152057c06b015e200205fcc49046d02be03587a7193a01ac3a380bf100e027c71d880309aa2d6c07089ff1b7e02bc0648d490f1902be0da8b5b01c204dc03180af0ff6058c24b891280d707cc05f87b900d6110c3d980d301963524398444383e6305403541f380d607cc6f2879f1b3e2f6a0f9c63103e601ac05f81110bd2110c0e887948887110c71349fb9c7221a22f4cc2313f60444221c42903d215f42bf8b911b020b54686831f047107ce318806b03e6110c6e541f3817e17a471c844303e517a6082806b013e033c06484631c220d1a035c06b0f7a18c403585e90f6a13543d487af017e1ee404f82d702221ecc6768df90852252c0708143044226ac3d6836d19b21bc437b81370d7606042ce491388520dec4db45e9813e38ea035cde500d5110e63f863103a3212440d8e3680d702fc08881d100d61e7c22582d70c621e54707844306f2244a221ce0f06f2300a035c1d1017e027c035888509aa17a40708b5b08aa189430e892d088621b22f4c1470bd101ae05f8c85017e112c3188c690286135404f825b00d603845ad8dce80d7096c0a18dcf14c609743f381b5026e018c0354c858c62135416b81110f9e37e44a583ed190a2f5c5ca8dfb0d7230a43574c85889615fc6f64c69813e21a471e80e10faa097464287e71b7e116e0a3873a83a302fc0e8879b0f2e1e7c31881f392c2383a0e8c0bf013e116c0f98143134e296c6f980fd0fa2269c3f381d11981116e43b809f020a116c2f48dee917331a429d45e984421f6412e875d0eda36fc6c741f39c7621cc31887d104ba392c01b80fd024a1f9c39f85e903e622e2725c25d1c96051c39f4e4b8012001c4ff81d11b7938ee08287b0817f02fc4028e3b0f6e208c4288e370f32392c61c4e3b8f6e208c4288e370f321f4c43f8e2b8eae1f9c5068e21896a132470ac25f1aa50ebe6db83ae91270f2444988e4817f02fc6d9c53f1b65250618289409b97372c3ca4df3827604e470e80b5013507463f3825d00aa1cfa05fc1d1017e202a6f7c1051c1102fe0e880bf1bf9378e1e786e89283066426a832d17ae0ca428483c9112625020e8c0bf03a234f43d94a53815a14220e8ca5303a1372e0688c23951e09743e741d1817e08740708037020a07446e5879318461e5c26a8ddf8c3a11526e5c0e11c56135422a8de30c3907460e881490c621f3c40c8dcb0fcd308e0cc8329065a0a4c42e882f1232308c5704dbb8c621f3a0e8c7d904be054443681d11bbd32760968788982b31fc3c180cf0192385439840bf817e294e08f821c93f7390c5c049f78c4e275416940bf817e087407081051c0e200a05fc0bf09aa10a450f821c839737e41f684d516b6112c1a0842912be0c4418789c30396127c24c89f71892388460a88e493ef15cc699421d8a7e38220e5c31105260c7c6f78ae0817f10d405f87b50ae621dc0e580e1043a389c2f48e3a83e705240ed873f0052058c264800d04be07ca0e5c4351c4e072c0da87d104ba37ca0e5c7b5013e072c09b421d8afe20f20e5c03d05e607e46ae412b8dee0daa090c4d3168102fe082853f017e08740958105013e118c1b3845b18fe294c3cf81210f3a27dc09b81cb016e02c44fd878493ef14fc082809f08c627dc1ba412b8a7e041404f846306ea116c4fb8137030204ac529cc7f0ae61e0a095c3670256076c1a3412b8036077c090812a817f02fc29f8105043b02541798e11044902fe04f853f017e294c02e845b020a0872529c09f020a04dc0d481b508c600ec04d828505e527de02e8105013e08762318cd9068e0874179412b8a5225742a3890d1652174419e83530b5e1ca439288310d1e192c52941218b9627dc2a640bf86ea26ca04fc09f017e32744ce88790242266c443886f08f2211c1b485710ebe0be407080fd020204ac22b86290a9607e472a8dbb1ca539563af824f04aa0aa42c849078c560b42090c09f101a220464e899d05f210d463f847d0f42241c09080cf0192240c39b4e538e6e1f6c728c1ef049e393e1508b73855e026a483c067120e03f45b98d7d8e6e09743ed4b738202019c3af82f916e61f6c66581f10136085c12a4b73872a1f6c0f88b72920f1d7c17c8d7c906b033c064873a872f0c143cb4155842e093a04fc835100a208c42880bf10f632744cd80e1020a03f4093812b10e2393c23c886716b6137c1cb8799060a36dc16882d5120e189c1628021198e1a4c54b8dc5065a027c0aa43978eae0be43e9825d0fce01bc15787c701760e5c6654e4f9afe11f2726c6930d221bf436385d1041a15942a44c39819e30e2725c25d0fa539267188dda9c831a44363820c987303243e34835817e20d461c84cf09aa200c082847306ea119a61cc835017e201c72080e1020a200c724880108f230e43fd4e4996b6200a526c4530c5229342a54e0180b6033c71881351bb706a404d4c158ba22eda41acc15017e20d47248e4101c204147008dda909f02744274ddb910a21dc6ed84589c9311e44364ddb86d2211241acc15193a0be405f8e4101c200dc08280fd0202049c0958ddb08f2219443484d508aa1894579886b0b1e0aa412c891f0ea6213c01488348dab1b5414e4941861e02b45f5894111c938c603081b5026935f609a81a9036a35f26d0c1a91b41)))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c0a380e118d21eb43d1825d0e62033c09d46bb85be0b8c0fc8627148d04ee02e813a8b3b27842bac0630f0e018c3a2809f05fa1f0412e8575028e1eac02e80cf18ee35b435d457598461e9204fc59d013e1edc3cc8d491009027e04f8d8d013e11e4236859d00c615d468387af0f521e943da87ad09aa0c340cc8bbb0c4e0b8444c832b19a60f241398bea9a0f018c2ce809f08da11e42ba8d071aea343443b4d758c62027a683c7df0fca38da2bac7870f061e443c587970f1e0c3426a85751c362264666892d1292186c324864b1a0e0b8204fc09f100a1edc2ce87991a93208c4288e3685270a4c0ca832a813f167404f8d489abf277c21d842d1a1d352640087890942352423989c3100535263fd8801135e1e2204fc59d013e1e0c63f87b299f306346ba4ced9706206a615c30d18560c14707459d8b3a33b443f459d8b3a33b4405459d8b3a018c67687bd0fe633e42368d0d861a13545dd86250c92192c6f8889f10ba30b444c84530c36386c683c20113de06847124cf988da21da676c6310b390d8e01583628b3b1674660c7b700c627843f648f5921a14b22cec0630b3a1e9c66087a5061a1ecc1bc84730f6a23d44ff4cc18f661eb4634c7a304ba31a464ec0cf01921cc2634c25d028e1cc4003807513722b765068163119706a435dc25b0135167604f822180c627843ee41cb8a0e37ac281409f813e018c18687e90fca1f7c1878311022208841bc84730fd6135421481cb0b3908861868c22813f018c04f87fd0fee1f744008a3511960de423988031bf20db437886f30e5e1aea04fc063013e14fc110837908e631a43f4881b1092219426a8bbb1c3619243258a2f11322b7410081a113dd31a62398c68990b32dc1b64c6986f214fc03189ff13c21faa110c063044230564f087e88443018c4f08c148253192456e409f80c6027c1bc84730252234c110886891a708844ff4129825221ca04fc063022211f42258c2311a631a404f886898d3234c0318c2308fa112c088809f0afe2102611c7e9182b15fc3f14c0386a626dc5e4c3d10a792ace30d866109b6189c311864905c614ec0798355115928ee05586bc913f08142b98d071ae6351451d406b861a08140fb8d071ae6227c16482cb02de174c07c86b50d7201ac3484a858b6a0054006872094a702a452946bb89aa24b44a4861b0c92192c170870d04022c942ea452d869e14f44d4853b07a21264311852b0a5a351437e866104f61b24107459d929637e41b68acf0de21bdc0d086bb0b39293617082e301e61a524ffc44b1be237e449683ed06da19243258bc90de2127c386475180ea1d424f7cbbb0c3619241f88ab293670d5429d498b972201424b0c07502c600cc2498dac92bf0d3c3e449038c5e19642a448f589aa1e943d9830d1776189c1708df911c7151430d422189aa33344a481f712be1fa2094c111025211cc3f587b50ae60c3404f41298fc61eb418688d3013f08140fb8d73113e35142a582cb12920fc42e9833f09b203e435a86b9130e01ae35782931689018e03589ed00d621bc0318c6f00d622040318887133a21e4214809f007a019c423857106d2114c1c684fb0875027e035809f00c620344408c7f0f420be44718129019e35f2094c2f9027e06d4481406380d6203444087bf013e04a447a82211b3a018c035880d110231fc3d0890393de1f6a110c8791b3a31fc3d0875f0fb615f40f4825d1206088467c490386f210a429f875f10c220cc0708b5b08ae13441b686f115f636d44454221819e04dc1108dbd1bb523d64b08db8825301ac3df8881110e15cc04f8129134e23d401e81e9173608d2094c06b1102027c6f788f50252388c3ed48f58f7e221c2bf884706ee20343ed8c7f0f421d7c0f4890d06920e7c6da8592876315243118af280d701ac63783b110fe0ec447a879910f62014411885100d608a416b89031b8525066af845492070c146db89fd05a20b54252849d0c4e18ac31682c5198e10f40108e4c91eb18c404f806b133a0ec4438887b05f223d43ab87d304ba1f9c61c8d6c91eb027c03583b110ce10a441f857106d2115c0708a8505f204ec4818c38876301ac63788f500d625041d8887709aa1e4c4cd80e11bbd0ec647a894100d60be404f8a5b0762266c080898b00c2391a4c5c99b0202034417c813f036a391a1d8c87709aa0be444285e9108a019c4c580e10761262e17c890317b604ea4a0c99d00d523d603582f912822724035809f100e26741bb880313161e2417c84d50bd21fec3a38dff100223d407080fd020211544ff862515e6202247ac06705f2240c09d88f501a61e324c5c2f909aa17a43fd8067131603845ad8dfc93170be447189030276033c3c6494180d631bc318806b05f2027c526894113f61594294810513660bbc1b3898a949b01ac04f899d180613541bb863105f2293403382ed01c204045ad84550c4a2894476886915e602bc4354a4d89aa18c4526886913562102526c2f90c622d5c5264c0385f2296c512814301361f4403081b504ba2e0409f49ff80ce163c154896913fd298e01a813a949b2d6c22c8369107502be2c780ae93ff247c48549419c4e13544fd856508860d041f689410f2a244e5ab8b5a91c703f4064813a8bd315c41b4844391c62932057c41f074101ae035887f00d620143db882310a2) (ReplayFast.packedGroup 6 0x2a2a031c063013e1efc4f087f4813f04cc04f887e9197061429647b18b962fea04fc63102661ec403187ed0586201404f8c670f31027e099809f0fa6019c0a3825d18721f1c0f8807504be00cc1ad889f8292354a3d8c06302661fb41618805013e0b4418287990fa6051c12e8c390f8e016c0f8807500660d841ee84c918ae0fd2099c133113e202a219c69d086504ce44f8063119604cc031889f12c21fcc5e380e10f61258623688cb8fe622cc43b84d5061a37c4616893d1a0e2264666861b03420c942a2827b13de2b3c2c08bf6913f18c4099452d8d36072e63182d4826704cc04f80631016072c3f987d9061a38145e3875d179e038402d80cf03e236fc46589608397072c3f9880b061a18320e5c79f0fb22f3c003805b019e227c3cf87d9179e07c44b04133813e2b7409981cb10020c345e3860d01c21e540a387cf04ba1d4c547800700b636fc4658136839727fc04f81cb1bfe14b43e141cb93fe2b740e5831305861fdc3fe809f045204443e1852d09422ae445788f315d610ec01086250c5207941a9853512861a7434882e50e021b1c10788e38ba21682296c25d0e8e1e240a3878d019e14b424b884a8a5b07c402d8789019e01d4019825f13e207c402d80cf00ea00cc3fd8a4506c2060462b89c110110fde2b289d083971fdc3fe809f045204445178821177613546ff8df9125a03d430d88e307ee1514324827b0ff615840e58ad30d9e14b45f9c1cf041d2eee4108a2f0fee1ff40888bbb17e6128455c88af11e600844a14bf385861fdc3fe8bd1128610b455c8b65115e0b44298862f0c920c1c36f8ad297770b0c0e782d295df201c48887fa8df7126430d827b0df528561958a150a151ade18684d50d6e2fca545cc571bed29b626c8d58948b016c0f887508aeb0cac28582770ae928561398574840f250c07c8207151527fe56e830d0266027c5e38c2d01c227fc6f886b70fa2389c12e814717021cfc02d81f1026e097c0c081490656003414589ca8d6f0c3449e84d51a0e1adc44c8df90c3606841b4827b184627ba4ffcadd178e038409987b08df7186c49e8ad30df61b5c67c85cb0656294c14e46fb893e186c49e8ad30df633e4577493583420cac056850a8d6f0c3426a89ff1bf2186c4a4854505c104ce56e809f02661adc400830d178e1834070879504ba051c547875300b607c403a803304be24d41ad89818292205a49ac1f100b601d40198007126a1d4235bc13315ba027c35b898108fa200c0338dff0f1209740a3878d03e2033c03a803304be27c60a4835b156d26063fb87fd0586027c1148111089611cc3fd82d303be15ec1a789af03ca07b43c48b65000a1a444a186cd10420b941898b53041e100c333825d028e159c1c785450f1a16a405280750c0223dc13749438d3a1a5c34886b901f2020c03e8bab197a192456946b7813e1adc23e837915ba0c3416181331be224f445781ed1302389c4a1825d1701260668389ff1132068448e494380ce389c12e81470e7e07c403a803304be0d6c0a48d66926b04c472483610542272a35bc47308962b74099809f18fe2f1c61680e103f222bc0f686b70f1e24d412e8147019e1c8235bcc2d178e08a40888b130d6e10b44f546b7861a24f42bd86b6927b0fc41f7861a926b1e3c12e81471a561c8402d81f10ea204c44a18e4891eb016c0f882528deb0cf41a1853a8d6f0c3435b808300fa13640c68bab177630041958649053a1b5c56946b781f21ad435c86b70d221bd4103820906de1a6c4a889f0826704cc3e748e389aa28bc30d83f70a8a24d21fbc4d5145e186c5228545100d04ce56e809f045204443e187c50f960c3461681f911c6112c23981330f92257c2bd88f503be07b449e87d507ee162c3eb840113020a6468543f784aa156c01e83f6927b2f1c070830d0a7e0dd4536843c91c711f43e8837909aa37e447189fe82671f0c63f878515ba1f2c3e2812f026204cc61681f9178e0c3404f82290222112c23981470f92257c2bd88f503be07b468687d5127a1f5c2008d0b12a20e3a49ec149142a162c1298c59057a24f470c4d0d81c214fc70548f58af623d2660c1f103de1eaa56ec0630fd2018c3ee874518fe1e1c3e0825d028e1eac067807504be365456e489f824e04c412d8e48813f027c660406b861a15cc44f806a992313546484d0789aa0c345dd86270c4a192432582e11132114c30d850904f615141ffcaaf0baa1bec39a83ff0d652ac617182e105260cac07a8201010e0a545584a77845629da37cc3cb0df1027e031809f199f34fc3de409f8c62027a1d8c5cb076131a66098beb0cc130ae30d86630c96304a611c61b0cc6173c5928bea95df2bbc1954bf9885210b407c4bc38b62205a522ca2f1bf2291430d42218b622aea0abc74504be096c0a18d951c5102862508d5f0d36065c28580a102ad027e04f82210f4d04ee1028a90813f018c04f819902761ebc3d487a50f660c34250832b11c2325428584d90aea234e13982770dab2f0c1704575815a021c5fc86d48277027c63f81d0813f027c2ba813b0f061e541868063146a2f1c3cd80e118560de448888d30f2d26ce47e8031073d07ae0f589b294ef189c31582c9059629dc330853b0b36333a523c237168a014235dc37108ca038435d459d84f60b8209dc57500c60bf404f859d0f66)) (q (ReplayFast.packedGroup 6 0xb4c3168add08791a9e04f880115161adc3538809100a12843c481df0e8e1f0c2dc8a448d4f018c3b4880513fa110455c802103d20e140c98b050f110e16220850b023a029c59a83850816014c3538708960b0084574c7f702a22ba2581c0750f192ba60f28bd893ef1b6418348ad83ca22b24f8c4c9096a2ada35bc09f100a018c54588010ed21fdc57589f7093e2ba416888b30c4e252435b84fd1582045c4f8811c95d3027c402880100c61da454589f7092e17c434486530b520b3440284a1093e2bac3fb87fd0aee0c1c64c86db0a6210dc649869893ef2bac3fb87fd0876270c31288030cc6198454184cf09b2173c2e3880707fe142c0ce8bb513ee1fec08c80e112712a2e04f880100c61da4545880495bb1fdc18386d9151f0d5441846b78cc21adc3314a8b8fee277c16988af0c4e18b416282c7129224b421e84d909fa047408b801f12b129b6624811a948b1f9c15b88ba942b07e44fdc03d04a527de00e843b0882189421586610b9e304c0f4834b11a127be5e68ae2939f0d4c2204935893e0ff428546b789b2304a090caeb1155027e04f886d013e018c090887f0efe20bc35b4121813e018c3bf887f105e21740cf89b1023a273c166801d02420c341708d3112a224d2090c19f023a20bc42e89cf15d626c40908311061e27bc24f81e913ed27be00e843b0882142c5818385014e0784468412195d6067c08e885d105e34c41188121093e27da090caeb033e10ec53686250241273e575819f023a26c445789df05a6127c31389f10266011c021883115c227ba2bac62d058a0b1c4f582078d221a8c02941218aea198204fc063013e1de4428882310ce048416882d513fa18b4591843d004220c41038ad906520cb408e80a515c1081e389875710a2054425384891292273c5704121860a1e643e9812113f6081a4ffc11d17ce0caa4fdc1e90f6e077c3ab87e7055e097c45d889f8b7a227a103c7990eae208c42882d30c4e18b43f38b23087a02741aa88310e262b8425384890cc5048655c89df0876270c2208625085600843e983050f321d5c411885100c61de43f3809d03ca1a4c38d8ae10cc62c24270409f80c6352c04f8bd70242081c3ba8849033e22f41968725861e0b5408e80a5003a3092103c06318fe1adc10387608d6f067c08e88bd05a20b544d8832d061a08c44f84207892e018c16a8a570e4a1d92090c063013e04844fe87750f2a067c0ac412180c6027c0908775033e0cb4285828b07f605244ff87ce824327f404fc0631a960c1404f82070ec21e543c8819f023a26c409086b7093e27dc18682c3185a22bc195895117a224d60e7827313c51ade3ca89b101c2067c08e879114da277c21d850b0a0e270c220801d0c4a029c1c284cf1c4e1e3c4688939198e27ea103c09f1a96081c35b87b30f9e096c0a188ed055e09740a381490ea620640f889ca8d6f24d41868c2d178e24f435b819f023a0cac4a888af04e6250e00e86fb839e278a35bcbc701c230b40fc830d127a018c16b82ff0d6e0b0c3b287630eee09745e888af03be07944a180bd085a2d9439e8531069e18bc3b7864900be1bec12a84cf19d124d624c849f126a27de0cf8b29136204744f88bd105a6079450a8311160610f44fb85311892196c3174a1585a607945e8819f165226c408e895113ee189465d8b0293ef27ac21e80530a621a8c31786490e1927c631682c5058e27ac21e83550d221a8c35a805300fa2c146244935892e018c3b287630e4b097412f814702921cf46d481f11515081e04f80631a9629b44f88725061a30b45e3893513ee067c3ba8ab90d6e081a4fbca6d170a2852103c2c3170a2f44103472580c629b44fb87670e4a1fa24fbc063013e352c0a189f70eea1ecc3e7819f04b6142c47683fb055e05244ffc14304b623b412e825f028e205c3a985bd04ce22ea4fbca6d0e4a018c55c89f1170a1d8c4ef81ed03ca26a421d84410d3a1a4c3b78629085214cc1a986f70eee1bf41b58ce717461dea392c19f023a26c44ef843b003a04a60f28b02813f0c140318d4b04520c0c04f87610f2a1e440cf811d0242011c0218129093e20942be89e114e20b4c3928627106227444f7c6610b361bf2094c19f14da2ae4094409f80c6352c04f89e10e4b1d9c3f2819f023a011c02181e90e4a0b4a094c9df1a1e379a04fc2d70252027a392c8311bce2b8426c89488253018c6a5822906061c940f4857d13a224f4094864b09a6198a392c7cb13ed04a609481e90afa27bc18284a90e4a1c5418884d90d32192433149ef879a2f22392c57d03d227ba094c57d03d2125c24f84990afe04cc2d4872507ea0c4426c818d0be204a433149f780c608a43b287cf0f8a275424f849913ee0b4c2be8c9b158204cc1628b910d3a20c43808ae10b36198204fc9f1170a33b404f49f18c96134c7018662813f018c04f81e90afa27c4522853b0a7a18a41e5843913fd29161a983c713ff1dd40cf850a93e315f40f48a6d00c608a418189ef82661c9652d87e7013a1c94324859b0cc2274618f8b9c8e4b1a3c4728725051a0c3c5d48ae90b5d04ce2be8b50813f1d943e789df03ce07844d8843b14da2c0a031c09f00c62232025c04b0d29018e04f89f300c6027c406888118fe04cc3d0496180ce0d6c01941338fb609740a3873703e2097c0a48cf10992) (ReplayFast.packedGroup 6 0x55a26dcd610f55055e3c381470ece1f0412e8157019e1eaa04cc4db191e329c2bb8b2109f22c7c18f8d9d181e0be44ce8a5b139236040a381430132215c6d64099981e0be44e48d590faa2b9c2148099168e2bca6c0c2f91392296c4ce87850f361e5c6058e2f08f61ffa58fc22906220c3c5908c0f05f2267452d89c91b020a2c6ce8d9f028e2c7c6d6c1b904ba1f9c0308a0d00de02ec0678b81083a1cec2b18720963f1f443ea87c5163d367e3c5879b163e1e5a6c0c4f9181e0be452d8b37065a213c35e4c0f8ec2051c0a481430eca096c12e825f0e7a36a400381f10b7a026c4e8c2af1311136e6478ca71642303c6ce84db0ec6357c3c144db8aee0c7c18e8d8109b6027418f81e913f2306405381f90c0219744e882f301c200dc082810101fa049408f8b5b013639141cb44db9642367418f8b3706220c3c26d86aa9b3b130425e84ad0f0a097c55244db863e2cdc0f48c1903f2367426d89d105e600dc08f884a89b707e459b87c515f60bcc07081050fa2136c5ad4d9d8f162bec24382f3020203f40a74d81860634ae17581f91831303e5908ca7191e15dc188830f09f2303c27c8d2b0f0613046afc1470f4609743988007019e212a695c295166e0cb471a89f8981f0c743b887610ec60c0c52d82eb02860a1404d809d181d323e647830517f60c1418687df0fca0c44187852c991f34ac1828d81133a2fec69582f913920c14168862715fa0b14114830f061a2b84364820d191e15ac6af88731a0e23ea647c2d10c56367468388fb191e21ca6cec33f0a96357a6c0c30505a2189c57e8bfb1ae935f62c182369aeb0c1416a8311061e07a43d4852c9a570c145fd830506220c3c3b8876b0a59342e2fe860107961022084c0370212026a5fdc299032a0cb23ffc06705f2096c3ff8bfb18f603140a7809b12fa12545354d0785aa2e341684ca7964213e4685882f10ba22242028ca70e3e2ffc67ccd0d0cc62c246954bff83222ffa653c85d105e0c3418783110fe62f1c3cf82f101c20fe43ec831f04be308c17682f30436090c11e88851312172c2b585a90bf90bc608b811906420bc25e3c191060a0474178c2d105aa007417847178e3e2c8427c81910e2e2fc407680e90d5e1c7458a8663185612944f247178322045a202c8891a162c8418e877f080a1c5c3ec8793037209745ed8ca70fe62f1c43b81470eda016c0f880750066058c1a48d06978f2f6c0dc8471028e1db402d8bc701c204da653c2f9194e27244424ca78ad633e4238847b10ee21141b487b08e2f1c5c4dec8b30fe51c5e42e84050e2e22143bf882f164213e417c821b064e0ca414c8291030226f443b88cb0d7a05ac0b3894a937b11c408289bd194e30743b647178b96196e38b866088a32a0c30d87b10c4e192c171845109c110163bf885d105e08a4590831d061a0c3c18887f3133a0be443b89c9110a2c7c3ec8793063e33e4202847b108902662e586230cb6152404c8940963f15ac2e5830f061a2c7a6b6c2d10c5a0b5429a843c9abf1dac63788269ab31d944ce87d0963f10a416882d50c560b141638549041a2c7c21e471f83361c7a6a4c0e11435342e59084f90f7a20bc42e8889052a38dc5a5832b1a1606240cd8d0d1a57198433185cf0e1d342e3de885d105e38dc59084f91a163436324864b15b907ee71a81a503f61a4c3604add8c4a2b72685cb2116961f6414a832b10ba20bc71b879f0eba13e43308b010b9e34b435e4b4b90ba20bc71b8d0b16962cfe59f832115c22cc44188a289a171e7c3bf899783721f6412e825f17b6265a649c25d1926033c0648018932f308c25f89969a0f125c4db4c9384ba324a62ac7e7055e096c3e68815179e097c0a48c5510590bc64188c2516ee0bc267cc25d17b606e409f805b028e1db2465c32706520a6414888ca99db1b2410647118e22083a670c4ad15ed2a1600a800d19c124fe3e4893f150933a625e85bd0ca533362de8ad6997b015405d4b7783122dda657c41d0fcd10fe298843e9927058c0a380750031318e19e83430a6d308e0a48b62971b00844184b4b971a0b445a582d4981f0a545ca8c9f065a0c4435e4bef8b1e0aa4565821704a12b2e2c782a9195e026a477c37711dd1b2e030813e8caf14a41b4842905ae18bc5f78acb198e0b1435c86cb0419110e311865708852fbe21482d7088618bc50d84df17dd2fee23d87ff027204fc0808cd897ef16a44ae4be7894a0d4c21c4bd9815a02941c646578cae151a477c58f11dd2f5e19f83430a8d2f262148c46880b0da42e5856d181e18042fe85470796101429788e497772f341e0814e976b09dc4534ba38642045a590c655063a10d404f4b0580421102581c35b07cd2ba62c585ee8b0f01342c382388e231c443664add964227924bac273114d1ade25088f3023a007c1c246a78b6e194a04fc09f1016027c402880100c61a9c40486b703be1da456e87a712ea12843c481470f8623dc2dc825d160609ba4bac80513fa110455c8021070a2ba44ba4add83d21ada384c2790a911a9e04f86b70d4e20040f485f1100a1c2424b84a10f120fd42d287c302922a2e2de8ab68e13018c3b488050ffa27f42208ab9138600844018ae90f12064c08b811d0a16270428380e102da101c3fd84cf0cba24e4468880704f232d235bc09f100220144ef84a105aa))) (q (q (ReplayFast.packedGroup 6 0x1fcc31a840508a3136c5a587bc80970c7402587d90efe1e4c0dc825d17b6058c0a38b6c80970c343f9863500961dd441d8a3b19061ecc17c899d13922194434852908a1012e3bf8a3b108a2d2c3de82f9133a272443b804b110922e60f488b8967f26746f74a3b8aca15f42bd884118de1eb2228c36908a217a2477c2e105c6082c10489e2881714241e4840a906b13545f047518faa097422d47039506331c453440d8d521c0c20647178a5e151a387c425013d1b160fc8a928d7f03540b146bd8b761862358c29116ed1a7e2c78c648caf034c675456d8b9615b42a3459780620d1226dc47b05f2019c4ce89c911dd114632e8546888716e44584389809e07946a1404b86d210942218656808b0114025434381a635ba178c2cf0692317a0fdc25f03ab05246d44157819a035439e400383aa07ec31a8003164207540ab8435061a0c441878d4b05e20d0c18f8321022e047407083890f821e1c0a3825d0f5601d412f84c10e8a052412d814315ae1f3404d85bd02c60abc6b8438989f217c41c8845104ba097c4488b371a1a0e246c9879a88a31f2c3ea8d0d0ad60e221c8c21b05e50e262e58af30c02029c3874343800618d421a8d4b07110bc60018111086a352c1878311061a0c7418182f10fca1e9459f83f885e310d46a5857705da0384178811706462cda0eac00303220d0c114863517e2047408b8b1307221c7c195893d0e2e15dc0ea8b090cc6186c31286490c9617d4591843d0d1e007c3508d2300a5075658981d5127a20d455c8d108723000c31a8b1303222fc4188830507130fe4168862715f90d0e0018bff00060644188830f16260d0c3d78bc686870c144aa433b867a0d0c2bb853a83f72c4c00186350e3e24f459084f919f10756075883513850696237837482af17c407cc635194d000e31a8002813333641cd40038aee17c465381d51642130407c81b909b602640fd84f9086a24f40ab829905220b0c4108c2d01c207e40d28389028e0974228833b000605bc07a86630c361cfc31185c30b9617d429b873b069e1574390438983f220841c4816f01ea198c30d87d10c46170c2e585f50faa15744af853687131f1441082c3127a000a0d2c7a3028e09746b0873082af17c404c8b2109f2055c26d81d5127a0cac56e838900fe173c0d286610bfa180435f86c50c92192c1e586b10e02129c5c143898be2026459084f902ae329c35e81fb0d3e136c56e893d01f206e421a831d147638d430085c3104230b407081f907220e240a3825d08a20d1c2af873a88a306e402d80cf03e224bc3a843898faa28642af855d06ce1f244af838887231e8c3dc82fd028e09742ab855f0e62165c1c88c1c83ab15dc26d8b210be202640ab81fb185a208416184f903aa0a6414881f90f061e2c3c8800302de03d4331861b0f2e188c2e185cb0bea1e6c29b855d069e1e3a0eac4db164217c404c815703f61e0c61681f90f161e4427c832b15ba2b9c5b584f90d3e1e6c56e8791147638d430085c30abe28641b38371071a1e3a07cc1fb0ec6136c59085f1013213e42bb82c3104230b40fc8b4705320a4407c816f01ea198c30d87770c46170c2e585f50ef614dc2ae834f0edd03e62bb876b0ee2000e04386b30d5e1b3439186b908a22fe41078003039e075407c8c031bd12d1e26d8b210be202640ab81fb0ec630b40fc85770ed61dc427c832b15ce2b7434f877b168e2dae03f85cf034a19842fe86bf0c962daa5a3c771147638d430085c30aae157c2c68367071a1dba26dcb210be2329c35e81570f0e1d9c0dc84c10f82051c12e84da95bb059c580862705c507ee2f881570132160c0fd4a7d860a22ca36ac5cf04021b5241ac49d094a31a237ac3530b5a2eca228c5cb08a11af659085f1194e026435e81570dea0be42bb8a7d15ba097412d8b470982050c41a4b4798de1e6a56ec2f913921f5253ec93d09f2172c5eb8c0e906b27243ac809b106a283234fc93d0b962a0c30085fd17ae186c324864b079602ac0b5869e8deb17c42bb86f482af17c40ab46bd8aee17c40ab8b210ed61dc427c8099168e1af414c8291181e1dec10d8a7d0c92192c3b5877115b929f627c86610cc6170c2fa8d230ede15743bb84df0e1d187e214861e91970c144654267876a099a322c57b14f904ee322813a93d316344f44b7d87aa0f5c329461f8c3e2df2449cb29112531a649e8c68949b191c52642678116099a35dc6410d75341e19e8d0687ff0fc41ff4a3b87d628ea37cc3eb0df10ec631e83b08f6318f43d84b9986862e6267dc25d19f515a60038e00827715a409d4d038c7e37e264ec0111ca127a623989e8991f10944fa4bc98c862f22057c065015d275e32189d6904310944104a2f884a28ba1efc5b91a050d8e1ef83628d7b1d843b28b210ee21dac27c832b191e1dec10d8d0d0cc22c042e185cf0abe1af401d8d2c991f13e4607cd0d15051bd60ab8ca701322c845a38c0f03f61e0c260825d1c3e1f9c64e8a0c83f707a437a81fa981f02640ab87a30f8a07ee14a832b127a2c8427c81e9183227e44a882d30c4e18ac1638b0103d607ea5a3cb2109f21dc43b182950656295c4fc82d312a2189c3308b010b9e1af20abc57702ad2c7e2c1876282af0c1404c893d064e0b4431386610bea055a42bc061049d055e63188ca8133329c1868c8f0132) (ReplayFast.packedGroup 6 0x19ac2778c0888872ccc428440d8c722fd2202c49511d10e2e3e6800700761cfc27589310a36117a1c1c67112a623a216fc5a717990a7603f827d0bfe17f41c1840883c71e843cc879d0f36312c3cb41598c6a056442e82df164213e4001829d064e0ca40548191031220bc0f1828d1a1a103214ec311061e078e0ac885d05be20bc16a82d10cca00840e88c2516ee0cb4052811c83a32e3416a415982b2078c31a8b2100062ecc00187d682b3056411481d083c7056411482df0c6a2c8427c8003086a07446a5838b05aa0b444fe8665004220c41e68713094e121c59e840483a30b7c001819106520cb408e830f014a0a740e886d282b30b7c0ac89d505a9056616f86351642000c0ac8c8303c5056616f863516420644194832d023a0294221867f0b72194c24b81588887000c42c8d74881b18d4330866316122ed216fc30505be18d4590800312c6078c5d9879d0fae10140a48b3c880b1e741d5c25d0286051c00c83a5800e393c68f438b8cfe2d2a16fc2290c6a2c8427c8003086a258c6a5838b05be19fc2be8d39172229bc4ef82d314e20d4c41887130e52129c1d685ae871716a409942df9162194c4128d16852709743e0422b84ba1cea0e8cd070cc9012e5a380050eea012c3ca81b903a213043e7825d1bae08860b181471bb90746002886c8097001402581d1060a212440d88cb0c6a0c9c1948195030a229c13b865a83a30744002c003168e1034149800514b619fc11084c11a42194c0a48aba84432d1c14980050006103452d867f16d5078e3dd867f0f46110c3c14005860a078c0258221000a000c115429383c6012c1108005081a18d45a3840505261ef43cf87d905620e2c42282df110a162c616825d03f2051c47a876c87171f643cf8067104209740708bdb125d0b7e2b38ad50b52077c1378075179d0a4e0018305045724f431a8327065206540c288d3114d078e110840d00062d1c3f881e30f0e1fcc4938b8b0fc5078e40787f280d719fc2214005968e10340f1800513c2000c3f887870cfe23e2002cb47081a078c31a857d127a000c27c8293101e01ac00286610c36189c31186490c960b8c17081eb02de080435780870e3a1cac2708a4d074a16bc63140058c6a13e40028663060a0b7a002c6350afa0a4c49e80030c4e188c32482e305c207ac10081fd0baa1cd439986b3030a03bc195800504560cf429d42df8afa0a4c49e8003172a0ca40c286af010e1aac38e87330baa0eac1d6852b09c207ac22841e383c6265a035c63500d60cfc56641e38c6a101449e882f0fe601ac1c582df108a11ec20d86350afa221416f8845105e24f40f186270c4a192417182e1162e03840fe832b122208ac43b8ab11565078e31a857d110a0b7c4228589105e0a4c49e80030cc2198c2e189e710ee10a426f8b171bce0cac379828b051a0db43098087143616a439980f303c617543498355129d0b7e31a857d0526000c1a78925051a0b7c313862315ea0b8216fc6350afa24f43308663129e175439a86b302de13741718a7705bd0e2e31a893d105e1fcc03588850526101400184f9172a0ca41c58181030a2114043847b08361ccc26d84cf0cc6186c32485d489b71aec28f8df510ed11464c38a4c871718d4193893d105e1fcc035838a881b000c5a3877d08a21dfa110ca3b09b6012c5a3870316da08845c5840d0836249c3c1869f0f092e2e33f89bf869e34942d489bf0ca508860018635060a24641688327065236dc62281ed0c4e06540c282210cc209dc6d24b6d8cfe07a448c857f081a249c5b5c785169716e46ce8652881b19fc3c784430f910e2e146834f052615f400183291b9a061437989ab06de0e1c1c5840d04620f2c3224925864e0cac0a984408443106c23d867f064e0ca41458181124a149425684cf0c36170c11086148e07012c5a3800309b628ec49e8b4b14b6000c3dd893d060a0c9c19482d1032a061463786270e06220a5a5c82b1c6e296a51dc4db00062d2a228c67f08a22dac5a3445188a21d8226dc4db0efe2d1c4cbc9970f3d136e3bf8b470c6a10141828c45108a21744178e3709b61ef23ffc00f000e1cf2025cb4709f2012c3ff877514762e2c3ca87cf0286096c12e88ed1bae283251dc7ff061a1fa43ba881b10920c3c1888b4716da21ac51d84db03a21eca51dc305103621243ba8a3b1076320c3d982f9133a14b44e48865032a21a4196836917b12db61828bfb0a591ffe025830d168e000c3ff87f10cfe203c3c388f9898222c469085b711f1203e00187f1060a31143f1841b0fbe1f9471b87a50b1e31943e047ff968e012c5b68003101e1ffc5d98bc6924f19fc4934bc78006296e3ce84c1178d1ffe00183050ffe136c16a867f03d227542dc825f19d2338432947ff82a211ec41588591c6e1eec17c87d714b61ffa407c003168e203c6ce8bc70cfe213a5e3c79d0fae06e46494bb38cfe3674427cd210ca616e455d81490f09203e182830f0622311416a8837101e1d340f4852d109e1eb25b6c00300962d2e5a3877d16961d845b5c0030efa0c14622876f08361dc43b58e370ec6163c6328764969719fc228c8b1029216dc6d484c11a41012e436830d0fe618d4202877f168e11443bf8b470096125c4228b4b069e1ef44db899d10ed2d1e31a8655063a018c59087748097012c3bf886d061a)) (q (ReplayFast.packedGroup 6 0x1a243fa87cd082e0bb41798a79017507461c58d6d02b200fc419888d10c20b444fe88b30cca07442a78931079a1c1c5bb8b3b06460a721c5c03f02b221e4446875f063a0e2c25383050f421f6c12f8149028e0974678873719d216f4264865b07e9129e01f8159111a0b5c43085ff0ca21a7c25387a08d3f056401f854f11021a7c0c08c45108e11bc49485a50da51a7e0ac803f10c224c22a7c159007e21842a745ff807e056444685798d86194a2a7c19f1261129e0c88930871700fc0ac88330ebe21843fa892f05860e2c4408c7f0f421f6c5e889888717056401f888d11660c143d087db04be22c40a4831b8b7a33c201fc1590716109421a831d022200fc22584290a9e15e40c8819f064217fc16b82d113fa352c3328b2303a21b84389831b094e09c42448b5b01c20bb417983030436067c18e81110d3e19d4339838115b11a7e33582430e4517fe2bc83230642067c0cd8191007e1094214854f0716056416882c30fca1f7c3c387ed12f219d4458866516461a7c2d481d10e0e0a722bcc03f084a0e2c18e88f5060a047408b89c311f600f407080ed092e0d242bc844b086a04442ff82f3048e0ddc0fc86e507021e743cd89ab196a1e3c2e1839d073e19c4335851308fd1b962f88673109d15e621288fb003e270c24b84351a960c1418f84290a9e05641c587e50f0e1f044b187f1111e265c33a87ed0dca01fc13e85790aea325c2fe49978ca633bc6cb49638ce62b1a47ac397007d1d5e2ff82ed05e60c0c10b87238b4e17aa16fc429084a19b4267845501c20c7408882438cda299424a82ed06060bcc12182470cd6176c16f89630e462df46a94723952a114216fc5b905bd1a7e3f6838b0fe231ac3f787450fca1094214854f02b219ac22885c3013a15942948de10a910e5e459893107da0fbc206424785da0bcc123830287030bb418182f3042e050c0a48a4d01f70b7c338866b0cea13d201fc38b022200fc19080fb0cea24cc45987eb195219ac2d3810d1ace0bcc6748bcc81f70e2c0ac803f06460c840cf819b03121094411885105a218ac31682c3058a0b1c21e8b2312f20b5401081d104fa09e434b869d0e0e1ae437b80fb02320e0443d8c6b0e4621f201fc38b063a044401f869f072e1f4412e81470e7e045c07087570fd6097c4cb81491b8d1d5e0a3825d0e7e006c003881f109a262234fc03f109a22cc498403f82b20e2c21a831d0d3e1d5c18f830511ea04746a58aeb1496045c070851b022200fc3c3879d0f0a17fc17682f31c12299412f825b0bd61e6c11e82430ce236bc2b588e709e62a942d4809b00e609ba01fca4b0292044408b80e10756051c2128143007e09c413e82791476097c5268c1913a1293612f81430bfe0bb41798e0914ca17ac11e8243013619ac32688ba93a32b5c3a287a50b7a026c66089d094771f042ff8cb50fa900fe594851b12f22b0401f8a3a87571fc43eb85ff07563822525c5f10ce619b433584cf09e2176c2838abb1911265e2ff82ed05e638241218d1e91eb1a7c3ab8305063e05641c5893306120c2c22188af023a2bac0f4801d132e23d41858309147523d647a879c9477052451d88f591ea23442038577124928ee3eb87bb07572cf41d549978be219cc1c2866d0cd6125c27885db1576194a4c4c2c30612050c12d809b013a278c47cc1e505a51d5e34f88b3165224c234fc159071624cc212831d022221443ab88f905ae262418287990fa61f9c12f809d0292146c08b8d5312f2038434f827d04f217fc43e8cb510f5262616b838b12662144498496385da0bcc181824704861862498c15912c523e61c589330fda0c24185892f01ca22cc18287990fa622bc3ab825f04b609740a48143028e354c04d83b3013a006c54c48f59802012447a465b8286096c04d814907be0a9420c865a87170c741c582d713121e4c3cf88f9084a10a42a7819110ba056446c8275126126261c5815902a2262447c84250852153c16b882f02b20c7408882d113fa18ac16a8665164607443708713063609f413c8275065a067c253848916b603842ff88850a6615224c4c2d710ba1d74212831d02220c843ec8bcf04be1f9c611809d0a36045c4bc80e104fa09e417685ff060622140f88c57196a222247cc2d710ba056447c887f033e258e19682750a3624c663e811c91f321dc417885d09f224c469782d10c5a10f459182d50a3607441fc870704ea1c8e29a829c87170c743f982c307161e4c168438b8fe624bc076830b061221743ae8159071621fc0cf87d9179e097c12d88af0286006c611809b03be07a404e87bd0d66315c39188f9111124be5d188b287171fcc3ae81110fb2051c12e8bcf115e097c12d814311ba0e2c03a81e91846026c3de8417055e20b2493c4070a1524963008a4b0a111b9619089790636101c4ab86e50a1616ac56948f9823a2bac46884e5180123d654684e491d30c0c489480f8b4e0a1c2f54735885610ea395c79f097e21fa394c6af0e3a2bac08e8b1309ca142460088d1003e10f4312862919591c0e1a788d08da7052467846bd82fa125427a46bb88320adc35e469f8832097415b85bb028e262413387c68cb7099c45d461387de136a2ffc39109c1153e0b881f28a3705a45a644e186060bb226ec14900190e062a7854907020daa26dc3ed17ea2132228c6790cda) (q (ReplayFast.packedGroup 6 0x6260ac807101c6223418287db0f7e1e843af87e7055e1e8412e8149028e1cdc68f825f063504360f68c5c81c712fc038818901c62b640f18e0c81c706240cf818101c6299425f831d0222051c0a4819b0be2043449987d304ba097c3f387c71aa601bc26485bd05be058c37284131319066e07181490312067c53284bf167208c4381825f0336194a0c4c4bf01c601c4532803f063a04440c48e0d04b6097c0d286fb154e078c18287990f060cac4d8828b01c20bb41798391047a17ac338838302fa026c4a988a300e637420f1c67519d232a433688a30809069612d86730cda12540be84050136228c06382470d75062607184bf063a04440c485f1034a096c4c18a4c834b00fc071818902220c740ac84bf0be204342258933154e0b5c3e987cb084a0cac38f89b10522038439482f302de07e428485f71475043608683808313038c0a484bf14ca0b5c18e811107f2062412f819b12c6260c1d5419b892e13245ae89df03be29120c4c14902a21f5c339884f0cd613242ed8aa881c70564038803f01c606940c881890336067c192878b0f221e1c2538c3d145e0b0c10586e103c506960718071034a1c14182803f06560a4438f84430f0d1c160d2807101c6383425f86fb0ce616e43298497060a1e2c3c887870f3218ec1618bd10e0a0e1237dc3050f3906960718071007e0694195871f05220c14253c78b0f221e1c41082c3145e22bc5e886fa834b01c4071803f060a1e1c3ce81a51041038e038803f01c606240cd819f064a129c3f6882310a20b0c39188af0fa61edc0ef81491c2a315c43e86e1992e1b82253c07101c600fc25f81890336067c1928675116216a40a487030f9a129c45e47cd80e20c940cf819b031200fc3e084a78aee318c2534703967a08c2370c577094d08c63eb87cd0fa5038e18e811105fe12fc01f8159065608c42f88aa70e3e0a4437087030fbe1f94447811d022e22f43f6892f01c605bc60085090bf23264538801f040f0794103492f95d61aa435587290d422bec4d5801d00a522f633a84c1029233a46778ad68e07097401f8aa7097e110c33a84c1116233a467785a90292005400686e7104204744578d2501d23552221c03f086a110c410811d145e22bc6a589428dc300fc3e086e10f4508c601f832b04621fc44158859125d08c625f88bd007e0cac339806b158e125c08e844112a21c0c4ef801f0fda08c41c24703888204745c1803f0886208451788af0e4603a4139801d0e0524be410811d145e1c8c074895112e922f625f87d70f9a1f0445e892993c21e8a45ec443045200fc1958117023a03a44a888a704e628ba3e6c673116217fe0a483f8897f01c418e84bf0f25069607080ed0f2e312c0d244a78c0618ec6928c99166a129a25fc31d0222217441785ff0f7a0c0c25f887f0e461fcc3abcd7b05d912fe18e81110bfe0c0c3de875d0fb21d5c12d825f0fce0bb40a48bcf0f9a0034070810d097e13ac45e898510891d5e2ff87bd105e21743f987238586109438281e7115d1c1601f8b0b16f117fe3ae831d0fb200fc08885ff10fe067c69889b105160384382825b04be0e440a48bcf001a347c32d85a30d1619aa382c03f063a04443f982ff0dc328bc45781f903be27fa2ffc75d18aa1f622bac03b08ce1d520d2c4eb0349129e4e6835508120b844c3870488a30a1c33842a985520ac4007800700221c9a1fccb3d157616c43eb42df84ba051c1d9825b02862dcc68f4243992e326202bc05703e200ca038c159048620cc430803f19061efc03883f9111501c60ac824308a201c44408c4505bd11460ac824311190b7e423841b0b1e31943ed424380e20b7c39185ff084a090c16f84a70cea19b433584cf08520c740888a1f0ead0b7e21a86330ce6090c03882df0bfd090e497803f109a207c12183f910e9090e497887700e221c43aa85ff08a2027433c881f063a044416882d5190607b42ba8adb048517fe497803f132e30f43ef87e50dc20fe42ff46e1925e28c403886e1007e265c61e89290e8a1fcc18e811105fe19ac63584510b861fbc4d585650a521f8c2a48c8303f2284c3d24997925e0c8a370c071007e1b824c4c273064d24be497807113121c8e391887c931324bc49984a7807e217441784a6925f01c4497887f0ce627f424b8ac70fa524c665f809a925f13ac33c866c8dc31b843f649298fe619d43f648f5883e263a230c5b90fa5069623381a508c122f62378a6a8e4700fc411885107f11c4e45987ec8dcb20fc2bf87b68dc330f4438469f893e273a2ffc7f1187a21d22a7c8b30fe1129e44483f9864e0a44194818907f1105e032839c87eb133c5e443978eb21f9c3ea438b94921522191c8b30fd5074604e805280e322f401fc159022200fc446875f00e2112c214838b03a21fd418287a10fb60c8c0a4881504be1f9c21d843d13d633c424b8349108e104c1f3438b80e2056401f888d0ebe07442a78881071617fc3278397188a06040c888470fb61e8412e825f0292051c67d8caf0e6e2634678438b80e20e2c0c883968717056401f888d03a21fd4038844b02221e84191c1490b4a043467882f30b7a2f320e8c07101da24ba038c159007e20cc3af8861063a04441c581d106420c1408e81170f421f6c01e80e10292051c0a1825d04be096c67883b3013601c400d865b1312) (ReplayFast.packedGroup 6 0x64c19989751122141c267863110d2330c0c385eb1a9e221a394c8850967027c26484b519e616642638869092e038c4418855104e277c166812081b301846cd409f932e038c44880d90e521dcc3cd8885086a109427c8655013e077c3ea81e90f720ab44e588410b6a12ca420c7730f3610d421284f90caa027c3ac8bad0fcd1ca6071888315d626b41a989d081b31ca43bd87730f3603643ac884b0fa91ca644387730f3613e44428729110e00fc40386770ca61f5467785bd19e613c4336477381c622444428d8510d231fc4038187110e199633b85c08bdf1a6c50188e4830f128421280e3110623cc1aa89af1082270c43986f515d6279455c8855104e17bc3bd84730cca061c0cb8947182613fc30086610bf609d43b94665884a038c4418855104e142c2838407099e136460986610c42289c3f745ef8942109421d862d13ca2ae40c989df0242043457385c718ea198215fc401190e324426a84a30a12334c0c38c1307021802093cdab024e2802131c66504b3008416a40d981c6220c2bb80d883c7019c17d825881b31f546c281e3110e03643cd88690eb208ac3bd803f100e17bc15f40d984c6078c4438d8510d21f54499879b01b231fc40382ad05f617bc1984729807e1ca4403493383c6221c6c288690faa08ac3bd803f100e0ab40ad83350bdf19dc44241e39b0a21a421280e311062bac3ea84f910aa209c32a809f0bde260c49a81e30a1612843cd89d103d224cc3f782c3142608ac3bd4a13823a325c30185fb014a304a4e8c855104e2bb44d686fd06aa2fa20f1cd85084a13e432a809f01c6220c43485ef130624d40f184d510e62c845758827080e13ec60989e508822ae421d86610c5a2742501c10d15d927464348855104e0d5431087ef1ac627441684621915e18845a949d190d2209c06c89df02a2116a4c1cd8510d210940f184fd087618b44c182d113be064c55c84f91642209c22d49838ef63614434842503c613f421d862d030213e432a809f0faa28a449b87b883c717bc6c2842510d2038c4418aeb0faa21544138b2503c6251c0ce877b0456065c3cd49479826197c1c089e50a03140430041e381c6220c6c28869084a2c942f784f90caa027c5758855104e141c28484a1080e1e6c6158c130cbe19245f586fd06261fbc0f1893382f61ee22f7cd85084a21a4071888315d61f5442a882709b22c941dd879b04561dec0c58b4f16d2198c4a4864905a616ce08686fc87771284499439798260e042fe42bf81b2056c0a1885f066908ae06480cf04550a1e182819301c6220c42a8827065a2ffc18882d107760a445a782c312f1038e4c188071406260c40380e3050e0e5c0714287857e06ec19a40e38f36038c131c7b903d222143188c4d10d1038e4c1880709f21d6415d85b304c621042c780e3110a1f543188cfd0b72330c47a861104b61bac2f740e38eb2260c40385b30576098c420894701c60cd2131c98313a2209c131879b050e21a41a782df16ca116e08689f6850f116c3ea4263935e265a071c983100e0bec2c784f901c625d44c188070b660aec0a48263050e349c67940e38eb2260c40385b3057622143ea85b911ea038a4e8c9d111661fba35dccfd0fa916ee17d83308b67260c501880688b7201c3ac89cf08b512ce0a48cf288b7097422d85f10d761afc2dd85b3096633ca501c681110927fe33d897b1b3527464c1880705ea0aec44286810661273e12d88c8930713e44c18425110a0c143cd87d50c6221a4590888712c626c625a84c904be33ca4c1c31d09f210944c186551b0a027a4c1c855104e221c4c1898d0ef5260e45987ef09f226c444286730cda052459f898293631e6c63f89979b0a21a24c6c2d5033e045c08e8329065a05b4052801d149d1d4603a8750930f0f4428546d586261b524c1c17d09e925d60468095039125b624a866c92a316d43ea416b81d2045c28d816b112d08061b68acf0de20804617494381d2060c08b4941855a1f52499c1870a0d001601f8004925f07a43dc485785f2084c42b8d9a8d7f01d435f48cf85ea1bfa45ec4030a051c961938233047205a413c8e34862306445ff832d06221c92358cae106521ac419348b1833a011c28580ad0471223e2c485d90c21213e033858d04a904862bb89df03da07941218353157204823e6c42508ba25b427880628eaf04bc08f84628e77032406789e10e6103fe07f84628e5319dc0a48bcb0cd91c1638287c28e4708b45f9471f8c7e25022a6c5cd0406153238bc049186d1c162da8a8a8e07077c47b82588df7378c29d46eb926205f433646e5840a35cc09d82e504fa30c2370c70f10191aee47b8d1e8baf1bac38345c1901e19aa0abc15704ba1d922dfc4d508b112fe2e2871687830ed41e085c0894f10a45ad845301e63212221c45508a603d456743ab8b9615bc10288ce8703197c30d827517d50c6e1098c9c85bf0d3c2bd89ac848f162c501423d806e298a118c5650e75078e2be81e917222fa20d2c16f1041066e31c83690ae2152a0c4c169169105661f88d1b0bad038e0ba809a80e301d40198a3d0b7d01ae07084cf08b100fe0ac80e31066218418e8111031208a418187230fea1d5c01f815901c601c444683050f421f6c0c48b0b10662184440806b111607a42bf857717222a9c14a82d310621c1c5bb8ba91a15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c0ce81810e4a18ec06e8039006a22bc0ef8201090a05ac51783190e82113439287490e9e163404f8bd111dd05ae39280110ffe22bc07282d70e9e001c00782dd02d60d9434d83130e6e15dc3ad867b066a0ccc15d830086cb1d24086416b8236111c0b58364888f1c9416b8741060226520b5c16b088e0cd21b2c037129a15d2100c11b0eaa00ec01b846702361d5406e846b0e9a1c9431d80110ffe08c445781df02260394003800f0f8e064c39c819f0e8e062c0ce8181007200d41008a2f06321d041b2844d84a6111e156874286cb1c9451781cf0e921d3c2b08bd111de1a743ac86f70b160dbc4bf875a86331c943a4874f03ce2a7a100c0dd02361d543928011000e003c10083130e6e13c4393825f0786131403c8446840308044a64231800e003c00887c70ffe064c0cf818b033a1c9431d874f05c60b9413c86af0db60c1c45942018e9e195418c411b8022001c00787250c761f1c3ff80dd0896120c3a280ed089a1154100811b033a135c39280ed0c7608c4222836505c911161618724846330f4392420180221c943ff8c3d0022001c00787c70e4a18ec3ff80ed01ba112c241844d08aa135c44e83790e9208c43ac84450e8233fc0218200888b00ec01c8d8284630044003800f0f8e1c9431d87ff01da0374225848308fe113422a84d7099e22743a287370e921d3c11886e50a521dec4fa874106f21d3c13c854511a2029405386010eb6163c222803b006a0e7433686090ce108c629f8011000e003c118444d8e4a18ec0088007001e1f1c3a2873701da18b44ec82e50a82133c26b844d0d9e067408d80a5014e1d5c04f823114922f923abc0dd0eae170c2ef8d010eb51b3e08b83658e9e09e41b245418e4a18ec31689d901da0b9413c842f086218a40088007001e1f1c3a2873708b21b3c2a082090ee6146c52e81190ef7007400f853a8ee7067453646cf84f20de406e8011000e003c3e387490e9e1d641b686f70de61b3c3ab85df0eb61dcc10781cf0aee2be429c47738de61bdc13c87250e921d3c67f81fd0d361a7402181888eaf00e4655474586f21c9407684d5106a16fc22a8313062a18b431282e5176e15142e18759159e287467f858d0e810d960cf831881bb0374619875481bb0224049809101ba0d920b5c6770eb903764e1801101ba1ffc003800f0f8e30cc0b5875486cb1ca4476416b8e4a18ec3a780ed02d6046408b80a309fa115444b862d08620b9413c869b0e4a1d2408688ae847b03a40c5811681bb0044003800f0f8e1c9431d8035006e1ca43a9823d026e04f406e8aeb0e8a125c3ae873b05f60d94031473b8e4a004439d4745800e1ca40078035006e08f409b813d00221d4c01d89c30eae1d5211ec011001e001c39487530f8e00ec01a8037030208f4283850b099e0fec22f8755136e0d241cd834f0e9908f63a2823d0e4a004400780070e521d4c3e3863b05ae125c25084990e721d740db806305fa0d963928011001e001c3948753011200ec01a88af03be1c9c4b1875b0ea21d3447e824d13960d94213839a8ea31d243a7834f1a4a2d940868af88e8b003c003872902b60372394c6310eb91c9653287448dab0044003800f050f00143a9422b860a0c4203dc089000e1a0c674865304de130403d409f910a027c43d822b100e1a0c36a87b9050e1d640f487d501c634d236ac2870456201c17d809f10f607144a083388d770bec19946658e4a0cb22bcc66b0cda285c009840484572214115879b060a15e2115c7d5050e027c43d81b9098208ac3a881628af318c443487d5050e044404f887b0096221c33a8665110616e42bc46658c620a1c088804b110e17c404f887b0cea1702143c287132d18ce15d8334850f2214319877b007e201c33286bb013e21ec3bd803f100e1a0c143842510aa209c44188910ca616a45388c9903d207b40f283530a621ee43ea82f519d21fbc67982c3090e32a444386c3098627941f946c3886e18bc3248abd11551996319809f10f61dec01f88070d0625443294633813e21ec42a8827092e12f42568cf30b32130e4ef84410e6a2ae40f688ac850f361443482870f7207a42618633096715f44ef8c8b14e10a1e44286310ef6027c43d8869007e201c259828710d1130e3bd803f100e027c43d84b38d062212258c531086e18ba143c77b007e201c4a0877b007e0cc440341878cee19b20b2c2f7065e0a2c42f8101026a276c17440e390a6096c6d5409f81c6027c24b8841110a027c25884c30965038e44281870ef6027c24b80e31106109442a88270eb20a1c36184c909860f8c1f0879b10d21f544ef866503be221c6ff826f10e60ab442f8d630f7205943f786d501411b0e04f86c302a21ca42498cf28e53027c27c863119851b0e04f879b096a12ce679825f0fa90a1e04f8807060a1f544d8879a830f061c04f864f1109061e14386c3110a027c39484970c6221a44ef81df030e0f8c3ea826f055a24ba0c3c09f092e18c443489df059a038c4418855104e22440908599096633cc3cd8491030e221a394c8070ee62212361c8850ca2027a143c8850d860a1c16882c30fde0bd449782d4850f027c403803f10d2131c143879a8d8722146a687290d86027a420c9fd10d11ca6442809f0e52201c3b9c03f060a21a4263879a8e532214088809f092e038c27c87290f36) (ReplayFast.packedGroup 6 0x160c212885113be08cc16982d502a60a3c3138b0115fd0d9643f85e1100a2c7447587b706ca1fb440282f507b30bac362859486cb1edc42a8779084a219c43f85e1100a2c7447582c3116622bc1b2803d0232047407480ed01ca0f642228313084a22cc1ec88af10a21c4432f8b150e3a1abc0c786208e2322bc459882310a2171c310815309851886411845a888b2a0c330866305c2173c58a81cf0e210f6641188510c4a2c5c68643658f6e215416b887f0bc2217c0fa88550ef20b0c212886703f20b94076887101ca0384170887f0bc2201458e88eb104621441b28869115e077c1618b1d0d02208c428883f088a15dc5e882430c420d243e9809d073a331421383d913410d9611283651375217e43388af03be0b0c3db8805163a23ac411885110a6094c42f8225107e21a664b8d2490bf219c3bc82c31046214464b85cb0ac20b0c212882310a217f42fd80ad0a522f4444d88ef062a229242ac5e1100a214c40282fb065e1e6c12d87d290a70ab43e9484f81c61f4a425c2fb10831d7441cc10105d1209e19786bd82861d722f0c8670d7a178240ec2f90b29178643f803f0ef2193c2f08799103a1f4a2f0c03f0ef20c1448c88b3188a077c0f487ed107e1edc17c821b0bc11af643f8867084a2c844408673007e1de432787d3103a1e641828919116607a43f687b704b60be412f89a702ba1af4338481d84ba30e43dc45698ad22056080809a85030ccc1408177016e026a407c205058610941728a3502da237c6ae8275014a35e20b2c09b02ea0cba003c00702c9038e00380e2824f001c0934807800e363a3ffc00715391fe600389ce8dd7001c37547ef800e36822cbc0070b2d196e003865a8fcf001c49847d5800e2b2a3e3c00717dd1ee6003884a8f37001c6d5477b800e369a3afc007182d1d7600388fe8eb7001c4844759800e24123abc00711a91d5600388c8888f001c2234751800e20723a7c00710bd0d160038344877b001c1de474d800e242a1dfc007077d0ece00383b28e97001c42942a5800e0a923a4c00710711d1e00388148e8b001c4bb4743800e1fe23a0c0070fcd026e003809a8e770a0411143e1800e0f541f080750286217c137825b04ce026a394c35f1a6d1c963ee8d130f0d1b9626c8b010a0d0a1e31882868dab00fc3a986310ed9105e2c7841f082d0dde11383768d9f2594231466f8bc619ba29fc53f101d027e447809e8c13245404f4247848e027a2f5c53f19ed170629f85c08bcb338c04f45e1909e027a2d1c53f0b45177e63c809e8bb325bc04f43918722027a2cac9c9013d164e29f8d908b232efc04f458d945a027a2c5cc41013d162629f899e8aeb290404f455f9a12027a2aec9e9013d156e50c809e88cb119404f455999ce027a2abc939013d154e2ae809e8aa3279c04f454196be027a241cc59013d1136635809e888f231404f4445975e027a1e1cb93013d0dde46b809e86eb244404f42198432027a1b8c553013d0d962a8809e842b085404f421f843e027a18cc371013d0c062f0809e8583179404f42318bb2027a10dc21b013d089e2c5809e844b163404f42078a7e1652100c589013d07d629f874a82bf14fc112415d8a7e17aa098c53f044d04be2af809e8237156404f40dd8aae027a049c55b013d024629f889080f7177c04f40398a7e0dda01bc53f0b2500d629f8590802314fc1ba400f9142027a003c035006e00e403d8011000e003c3ae8727012219d4674814907850246048875e80f700d403d875f0eba024631886d480f700e401b8011000e003c3ae84c10cea33bc39340398022001c00787390e4a29f401ac7250c760b0c01b8039006a1d243a78011000e003c3a388af0eba1c9c0ef868319d207b44f081e504be1d041e1811b055a094c24384ad0ffe01ec2b08cfd0b5218c43ad87531a4632643a683530a62163404f8ca90c3e1d7c361843a81130cd419982ad060100ee01f8435009500de008800f000e1ca43a987c7007600dc06e8dff0eaa11cc4d7874c80771d74003800f00221ce401b80dd0402022409780910e76004400780070f1a1f1c39280370c76018c45781df0e4e00ec0c681a105861ca43a98aeb01ba00e43a4874f04621d6c5e887510e9a11cc4278755123a027a01dc039006a0cac01d828b049e1d02048c00f0022001c3c680370e4a18ec3e388b30e4e22bc0ef87290ea62bac06e812f00c6024401c874906160c8418f83190eb61cec2bb87510e9a11cc4278755013e23ec29a88e6811308040088007001e1ce43a1803701120374103813103021c9431d8011000e003c3e380630e521d4c0488039006a0c643ad814902be057412f8577078616f404981df13960954575828b0ea224943a683fb072a0f9a049c8af0e49022601b820703021c9431d8011000e003c3e3806301260244044831905820044003814903ea097c4e583c28633258c3398a4b096a283a01dc725007600e451a8aa70eb21d6c2ef855e840f1d0c18c816300f205241034319896a1324103423192c6315c25a820784be0f0a100c725146e1d0c3928037023627843a0416b8466029411a411b807200d44784037888a046c00887ff01ba001c00787c702d61ca424283790e4a0474457801d022e03943a48037099e31244f08206806f00dc2ba416b80221ffc1188113000e003c3e3819f0e8e)) (q (ReplayFast.packedGroup 6 0x1a04593868310b22e142508583092e1e443008397051616a43e5814704ba1d0437388bb005a34521f6c63d10b20fb467e87ca8e27026c3a483010c2d1b8623d81c50a4d0fb61008497170a12f420d84ad0c260fb231ec3110f5e1e4c1f883eb0b0617ec2d481a6872f2dfc1cb44a78c8e129a2f4c63d0bd1110e3238442853b09d414e46c582d22b72345c2fb0e25179e17b85e68c7f190c623454d8ade15322dfc63f0b7d15b631e856c86bf163c1af41c185f607022f0c4730bc11a1e17a83328cdf19ec337465788f2195a031c68100c513e627c868688fb13e423e448589f2121223fc4f908fd072627c81c8899b13e426644cb89f2132a344c4f90d11149627c868a884713e4211442789f2109a27bc4f909ed13d627c84f480871494021451f8a3e010a291c5230085148629080428a3b147402145278a4e010a0e1c1c30085071e0e38042835b06b402141b18362010a0d9c1b30085139e2738042895f12bc02144ad895a010a255c4ab008507160e2804288d311a4021447188e2010a237c46f008511ee23d80428a2b145402145178a2e010a210c4210085146628c8042883b1074021441b8836010a287c50f008513b627680428a27144c02144ef89de010a274c4e9008513ae2758042882b105402144b7896e010a25ec4bd0085103e20780428cf319e402144bb8976010a0dcc1b9008506f60de804289831304021450d8a1a010a288c51100851a16342804288ef11dc02144b98972010a33fc67f008519d633a80428cfb19f402141bf837e010a341c683008511d623a80428c2708c44b840638ce619fc03144db852a34021f6c017002a003437343118622010c21286e1106e136c309877116661ff43e582ad07d9184e23c84730c25136e3708837084a0c4402186c50ffa2ccc3b8806704da018c1f883eb0e86113442c85770bf61f2c2d4822507de2ca40cc87910c62347c42488fd0632136a3a1c3f107d60a2c6808729889a2162362c6e1106e09b41f883eb0d8a1dc41f6828b0576340442c43ed8622010c1f6831100860fbc1f883eb0aee140c59485fb092e06040c985a90f221f2c12d88071a3e097403786e7018a058a362c2250b2221642bb8b3705161b143e582190f3624da2c8c681057616ea1f6c72910b10c4613686e1106e08941f783ed084a16443a187fd06222bf43f286250436114c3db884c8e871a0c26187990e861a0c04487ca8e871d0c12d87ca8fa718c402547b78632024a2c8c6e1106e18c4424886104da0fbc212859109b51e6648787ca8e1f0fb41f5857b0e1d1e4e31888488e532174594868114551c3e1c386310e1d1b8639486e110911ca61f683eb0af629fa387c34f10911b86318885c8c27184c424426d8a5210942b2826c86bf0aec3624311861a24f2136c3ed07e2151a031c063101618c437041cd9b6e10945b7819305a2047416a88b30c4e0b1400e81cd12b213544968c491a3a1b8a0e6c51b1975018e0218799033e2ca403181cd0f4220cc182898c839b018c0218799033e2ca438786310f3e20bc3c9831080c71edc21280630f3200fc43681510fb209740a386d500ea03540a487d3012e2d8c35f835f02ea073405a80b9006609b439447d387d21ede3cc803f13e618c43874799884a018c3bf87810c622d1a3bcc5c302751d6e15782a101351c4e3cd8217132228022c6c8f517ee1632365c2f90baf03f417644098b1e32c21e3c3c706ae175c20441c183821b2a223c1c1088d1c4662d809a8d8b0bec504466382861d3a2f3c331035e1d222f0c31901fd168e1488309065513ce235837489870bd4230c33106660a9c3ad4365844e1a0415d85b104621842177c79b027908d618985cf141628ba0e8c11d0232063c4f140439afe109443f886700860744402803f16421de444085e10f6e0bbc11a84610e260be41758a250cd6168c10d423590fe010c0e885e10f6e0bbc40283050f3208d43e942ef90ce20143298497138621c417783050f3238843e942ef90ce201401f877905a20b0c4ce87ec846b21fc2da889e83a307443db8867008621fc11a887d0b060d940e881e90f6d090e2d48b50846b1edc11a886683a3219c021887f03a20aec1218d5b0fd905de10d800f05de00f456d410b821605dc19a42438576208c42888af0fa633f42dc8497098611044f2852b069e14d4521883e83a3198c021886710fe21f436287ed03a21fb4440882310a2090c21d862913ca0b0c64b83f30985090e45782c3084a208c42884970ca615dc5e881e504861f4c1a985310b6a16f436184871aa507460e887e110e1074645781df04520444335866d09e613c43ae81d1066a179c4ba8d5313961f4a0e8c2c31046214419a8181192e22bc5e8811d022e34940f280ed01ca21c434887ff0d460742362c04310a6356a360c27f0eb5198e02187790bc21edc42985ba8bc3010c2f0887e8c430bdc19945e184522a6c433844583d20d960d385a914e108d60f489df0fa608b624b8cfc834f07a40b5cd170ca5010e2f08365100a010c3bc81e9115e213c3f6404386ca278443385e1100a21fc4758365163a1fb4212882302d607e417980e1022e0464023822d0086277c16982d51062054c31386c11602069a0b5c44503d2160c212823305a605ac11a828f0c4e0b141638043152e146c0b78662888b07a408c8047022e) (ReplayFast.packedGroup 6 0x11418688af0c76135422583410ac20ffc0fe829f045a0afc2bb857b14e61c0a15fc4d500020c34457811b008a07f414f85910aee0afc1bc8d8a857f077c2b0884311ee078a14fc7a7047215dc3dd42398d02275415a825b046f1e6c19a422d85f615ec0f681e5094e37f20fec7690ec6079c2bb877c83cf1a0415d833503021d94116850683a7232428340bf8dbe0c1c16740458afa18ec225834102360ffc0008313062a0c3426a804501be02fc14b840705ba1804281860316b611542cd83d1085e1a6438a823681bf1354225834103a62b3c2218a1101be068e2e38c13155e0f2428184a30345074e26a844b06820afc0d18c00808b011426a863b08960d0408d83ff00020c4c0e980bf18920b740fe8b5b08aa11643128431176e079c378872d06da175466988bd19a20e9c18b80210d39079e0f38690846f140c28481970951074e26a82d908960d041898315061a1fb435486d104720b9422a845301e60b7414f8b45046e1a441bf81d30a06142431781a309462162172c69b0862343a11cc31506261aa436886a1061a2b3c2df82dd053e291a022c00106260c5418682390d521b4458c800106260c5426a863b0472112c1a083ff05ba115422c8431008a2b3a11cc4d50ff2384a022c00106260c54186804504721fe43548b7a82370ffc0008313062a135431d80ed08b21dcc567898509aa03b431d845906ce000416c82e503f20ffc22a8625176e170c08d856106260c543b980870e661b34567842f0c52112c1a0830d041e073c2278c9118260f444268804889f15844b585d487ff000426a863b07fe03b416c845508b20b943128545176d0ffe00084d50c760ffc102c2050ae6150c22782d98c5a0b6422a444f889e0b922a1c4d50c52150c229444f889e240a1ffc3ff0852000426a863b16b6340c16c82dd0a861594481471f85f606dc41345438c46150c5db43ff80020c3426a83ff0e3e15ac16e83b087ff376431887751002164443543cd80ce11e409f4001906a1354225863b0682225c496861b129203d407986250c9619242e182e108a607e413d83670a8a046c1ff85610a061cbc35480870886216435086cd079a0e3c022804f0002083a397c4d50c7624b4325844b0682186c324889701ea2524170827b0c4a114c2a283ff0a0614240fc85c306ce046c2b0872f1892065c1c783cd0d321c541a784a8919302ac281472f80fa13542258341125a186c3fc86250c96192422983ff06da140c37886f30e1a1cbc1e886030ba902fe26a80bf0ff3135452941b385ea1a0c34381b30eba0cc2369c2f505761a14198468f8d1e1a821f0c29118210f5e17a859480471f6c01187a08027097c0098009111a096c3a8814b018e026c678874f05da01cc2de82f5194a09ba011c25f0cc60f840ad86d304ba01e40a381430e6e00b4011826f04b60f5c05d809a87c30f843fc8cfa87c30524678825d028e0f8439b489f80c6227a45bc68f116d227e44f825f0fb5231620d88ad837211ec293489f913e22ae25a8e32914f018c34446678b8622722f9ca250eb105661b48529069e2f2450d89d70a8e159c333838702de09ec4a785f302b1050607e80c91c62050404d48a599f61f6a450c0cf01921cda44fcac70fb50f4e1d083d3073d1de643787e90ef219aa29ec7cf1b921e521e3c53d078e180a020c297008208e244ec57117bd22460de809a87db11bc1f644ed895a12f440b43ef836613b402143ed883613ac1f6866f07de010a447c4d50bd1221e277866c910b0ac44c7451d88de1472441c2a50c29071e0d981c7013522062db8bc28753163c1d4487f89d619b2032c06504a5088612e822090fb12b425e862090f7125427b47138d0a071c0d9871286b30c64629820106b121ce445803f16221f6c2dc81a6839b16d46664081810207322d9c0810b65074604081d0901f0204407422b810208aa358c0810d610afe04082be8d87020436145ef810217ba332c0810cc921c6040898c90d3020457c4121810204821c0c0810701219e04088aa90c3020446540458102011242fc0811a1914b6040852c90bb0204453485981022faa42ac0811c6d214e0408b988dc7020437141a38102068a050c081014121460408dc48c3f020430f484f8102325a426c08111491ab604086ac90930204569483f81022fb234ac0810d2920de0408bc090470204466481381022d9a402c08115a11ffe0408afe8ffb020457047ed81022d4a3f2c08111c91f2e0408afa8d1f0204347469981021a62386c0810e191c0604087008d67020435946af81021aba355c0810d55021e04080868d53020435446fd81021bf234dc0810d351ebe04089e28f3302044bc4793810224723c8c08111a11dc641889f68e871054293426d8d0609b2394c6830ca5188655b8015002e003414340d782a2035a2f3c5e70c410b6e31582db0a951c3e23d86e7883a0e6a31ec765007e1f0a26dc4eb08e211721f8c36b097d0fbe0d9809a87db10740e3804286b3106c23a84e7063215041ac83988103020442e43eb89d62e7a136c4bd0ca5020613680808753106c30c408181021c3c41b43118c6a197a040c0810ffa1e4c21a803f009602043fe83110f5e21841f883eb09b61ca21d1c4eb14bd02161d0839f07a60032040c31d10260ea41d1808501020fbc1f883eb084a0c443c987af07da))) (q (q (ReplayFast.packedGroup 6 0x9261ba824908b90af62b78a3e849305fc27b424193aa203a11dc685038e0cda0edc47906ba306c1a141d9856210220e1c4e9095a148a078c373025d036604d8cd903861b9c09e83671a91034e26b80f116b5015e5918b070e1a138a017c41700621f52013c061038604f2007c99d1c860be42eb87d1004e0be406c8597068a003c12788390eb5003e3e880d9001e009c01782f902aa086c02b87970fde08fc09f8ccb072a00d202bc7d104760364007821b02a200ae20281d8801f009c015834905f20ac400785650a5228e429b402785f209240698875044e163c3e881db004e09040f8885b0e7d009e0ed823b0052200c17c86cb004e036439f879702aa2e0403a8057047d076e0f781da81a71f4440e85f1049200d4033802910060be415e8d9b01160c6c06986cb0e7e01b402b40d381a62e0471342bd8be2092401a8067102211ec1cd841d1b35092617c8d9b011601843e8831b19961b2c39f42458072086a11fc2f90ad108ee014880310f204443e98876804f0be44d38026824f11c41d140278d96049c2b282f918ce009c11d82ec804f036440f863705f218ac4188d9b05d61bfc0fc873f0a920be42e186710cd6009c0cc88510cf2173400c4027899e0c14196828b047e070c2888513027e009c416423f980221dc031801884770c14070823b05f2006c37f873e847718dc1b4861d08ad049e365812682ab0a840aa41d98a7e19c2093c12705f231b410987211b3600d466587c8824f049c0ec872083b7215c15e8d9a83b309743e44127824e00a43fd811103b2211c3e9884483b30be402d87c90562093c31b8565133a20f40fc85290a92170c0ec8d51107507664cd80e11502252a093c54309521c82091c05b199100a6122802904920be411f8123065d00a617c81d91186076417c88390eba00a4122812705de038407e823b03b60b9401683bd0e7e381c39b876d0cee16fa172c12705f2076c014823b05de03f407081d907ae09140ef837f06be27fc21781f105ca1f421bfc12703820be409f81b7048a0bbc07e81db0b2e08ec1eb803903b220e43ae8257006a0e6c21383b5029d076e0ed824485cb2b5470388468477049c01481d905f220e43ae8245038a04fc17780fd086a155451141d9848a085c3cd823a80530be42ea89010f3607641bf80290ea603f41748245047708ec17240298baa0dfc480879b048a0f5c17c8031005a00a422c844f020204143ae809b007220b44bd851908fa105c2cd437f83b209141eb82f9133a18cc2a2802d03e2116407081010eba095c0fc87d106fe1f220ecc24505f20764420891e8a8b09142a2823b1095151631982f904ae07e42a283d7133a1cfc39082f916ae0dfa319c3d7133a00e42a289010f360be423c896918f61d343ae891e8bab09141208c6c85df0be4177459b807200c401681f10f9e11e432b859b03820e6c1ea84268b7f0be4336833709ea07122cdc1c508ee04fa2a2c0fd019611622a1c1ef0f9112a60f887c885df2804177445985f228043cd8134847f091417c823f05d1034e06580d30e7d114e033847b02790dfe1b485710c6e2e82122c12706fe085c3cd82f908a604f4122832e88a70dfc10b879b05f204043ae832e889f1e6c17c81c1102a04e21bfc2f910960dfa093c1270572366a093c12705c910c62188a9310e910c626a83b110d637fc3ce442f8e7e1c84447873687ff21b4069876c87a326bc421437f8d160cba172c2f9065d006600c82e48363070c0d8809a8033222401f877d06fe00ec59d8c7f0f3a1f5c0a3874104ba097c0da801902922d740678076874f125c63a437f80760dfc63f879d0fae05241fc86530992097c5ae437f86fe125c2608ab50f390dfe445865307f20df6274866c86f7107404d4341897a12b45ae4317807e0b966c4886a842b08543db42d988ea106c29342bf84ca1c02153c6850c650a7e16180ed0c7610a421e8a1b115e046408b8021186a0df40518790845b071417d8d18840b07140fec6830d75068e4918794832f1e7433187d681bf10c407984548003065c0228001061a202c0fe81110c7620bc189831509aa06040db879b0a0e0f24284879f093622bc0ef81a311120aac10280df0a861ef417d8409108a0da40cd82dd0b7d081644481df1a760aac17d8227043209420d1c4d5080e068c42c8bb6832f0114000830d101607f432a88af032e17c427c833305f634ea0cbc8891a760bec0cb415782ae1d820fec63b008a13543bf80ed191e115422c81f90c4a0d9c5db85c30a8a04ba0f3c6f30df9065e15d832e82370a9c3cd40df8002135431d8204808b000418684d50236011406f819703ce1e9c3dd8239115d079e000830d07fe037c32a81e71012089c45388090f8616e412f89170c62194c5be849313e213320f3c4d500020c341ff811b008a18ec06f8197062613542c881fd03ce074c214843906f6110a0fec5910e3e1e7425081e78c6221aa0cbc7690ec6079c3be40df8c7607f408d83ff00020c4c18a830d09aa112c32a85f101be02743fc81d3080e125c30085090c06170c0c081970b520a7c15f822d0ec2201c142855a857f000418684d50c7607f418a831307fe046c06f81d3080e1fe430183d10c02196416c80450c621ecc2148b5b09322f4431780f310a50a7e3448652845b0bec19789370d7a1e120fec0010236) (ReplayFast.packedGroup 6 0x18ec3e282e1075a14ac09585fd094e167c2e4827f0bdd04ae6dd81730aee09042d482e1174a0d5457687c908a2255c01287c1063a18f431d87c5052a0a443d182c303ca11643488db7063e0b8c07980ef09521acc09584be88b305cc14a87a305220b843e4824108860f7422885a90aee255c6dd831d0c7a00943e0863b0de21aac44c87d106d612fc2ae42e18f92090422183dd078a11442d481730aee255c6dd80250f820c7431e863b0f8a140414a82910f460b0c5e884590d562264185842f0fa20b8417188490aba03bc104869c8a03110c1e28451048216a40b9857712ae36ec01287c10c761f142fe82c3094e138c22c86aa89c70c242ce44a7831a0c2c195445995d61c32221c1730be209041e0845915510b26214857712ae18ec1a983550886168c18482910bfa180c13d84ff05c20b242534443984e110a22cc5a5048111466dd824102e6000c3ed85f10cea0f042288a511551114612080250f8236ec0b980030fb619d42d4831d0c7a12f45be8a7d0f0a22b469287c8848336ec0b980030fb6090433a80250f8229f432984c10f09090601287c1058609040b9831d1b7618f431d87c50aee2f442288899031a0c2c21787d1126a28bc410849908e60384077837508c608241b384bf10cd11460b98dbb00061f6c01287c10c7615dc23e82c317a209041bc87c508b2114435586b30dee138c104869108ae10b442484bf018203cc1b544e38a52323c2a5836b096303cc0b6445982e636ec00187db004a1f042bb847d05862f441208379063a18f401f87c508b2323c51783090d521a840288d5d0f4605b4254c0250f822d9407983490aba1f4222cc1731b76000c3ed80250f8215dc23e8241063a18f40fc845916ca278445787a303be14d403385e5044a094c2e18b8888fb0a640d08407124911666dd847d0932127c01287c105862f440b9857704821f1422c85ef0b86168c148850088fb07e401287c1058636ec5e8824102e61f1455c82470d2a1e8c11287b713861f4222cc0250f821f140fc86950bca1e8a22bcab90d222c1445744519136082c1848d44885f2eac1afc30b05c505b61618c8f145e05b4355869b0d2204340eb42478342249a120c7c91b7634940b985ad0b5636ec1a780250f82000c3ed87c505862f445b289b90ca619d416f81e50d3a219c4248b8e82e736ec01f8435004a1f043e287d700961f6c33982c302e61f244af857b14fa2f445b287850afe0b7c3d181e50d221a8c6408367048216a432986eb092e12d4264809d08722aa4027842b0b320d7c2d942418ace091a0b9c7d71b7610d401f804b0fb619cc18e863d004a1f040b9842f1c1a22ca0b9c379004a1f0416187d71b7610d401f804b0fb619cc63f878517a205cc32986eb096a132420f8aa90abe25cc2b2858f04821e8a0b9cdbb18fe17fc3c240e981d213640b9401f86ae007c08e444f860a21845fd8da3061614b2217c4c10372194c1fc84e90386181c334440989ee11721e5c0250f82313c49443bd84520b2a1d1c17d10f50e560db80250f820bec033813d08e61f4400089210fb50e2e42986ac86ff01243d743738e461b2434d415382a6045a187c7af022d09662fe82590bf50b962588c988597009449487c084ff0b2c54440258fb2009413f82f50f460b9434087d70b062d44012827f05ea1e8c17286810fae160c187868315d61f145c888691062213a172c30f04fe009421a82e505ea1e8c0f4857d14e216a432987d8850b16a40b542818d061f6206cc42908f6023446080d884ff09fc3ec802505061f6c1878a7505d60bb43e880e10502381c341428185020cc213fc02504fe0a1419886c106650a161878785004a1f643418dff06e61f4213fc7d9004a09fc142832f0d7a1e8c14580631a561f5a142c755050a0baa13fc331066609fc3aa437385d6299c5dd435f879e0f2c1c74259815a2132092c67b0cde071c29140ab8cf62962012c0ab0f860b5c3e281e90afa00945aa8d331832049445c8955059e327c12c8169014620c413c87fd0f31049605587c3004a2d5460c81f90fb20d7c3b28e0d028618c43e7804b0fb60bac179814901c2041408f81250fa22d6c267867108a2169c04d8d6b15510096187835f01561f0c0f484351232012c3c287db0fae1f640a4806307f219ac32985db004a285a1afc7c3007e0c3a1a1c1f91522086a055c0ab0c7a0c3e12a87ce841b151c2a5827b0419095631887d881f736dc72082c5187d02ae3d1881d01f61e8c1af87c900ce003c22582f902221f0c16b856500720d0c3ed804b086a11e41b982550b1e1f5c54985cb05e2077c0f2824f05160cb41938d0101560c3c67687fc85e30b3c6308c21058a0b1c12c8de284ab09541cf81df05e10dce03382f9191a003c225803903f2084c54987270fae163c4b443438f46003c22580390a5215941af87c900ce0be421285d705d6366c17686ff03f2038439381db0f9e2d6c267838a81f71e8c007844b05f21f0c3ec8e0d02860d0c175814901f50d0e3e187d902220d0a1afc7a3001e0be440e8b9b13ad0d0e3e987da866f089410a42e58f9e1f6424b82e50f0a12d426484c1066e2aa205fc6fd0e0220c405f4337957216643e289df05df2bac34f85b285cb1f3c18e849702a20b944e187d1092624ac2668765076e27bc5b742e58fb2125c0d989d513bd)) (q (ReplayFast.packedGroup 6 0x92254c5b70c6233743b08775135e061c304842509d61ddc29486670cd5129e25e8da8893708042a844898d220af2235c7d30efd117e2de802488b719fc21c445392c600921fbc63707ed10e65638024886316e40124427910600921d8c56f0b96100420383fd0716109c1d8861b0cbe080c31186250c9221642a3870d03e62f4a213c56f0b96100420383fd09aa1364411852f158633942a64409856a1862201cb0f00021a0a1f5c4af07810f9620d86e08797005c0068015068d0f0e3bb803f10c90f061e084bd0e550f065b184c11549010e2778042870318dc66b41f389ae07ca0b4c5ad0b56160c31a8401009a0e3c29a85870bea34a414b8c010c3605a41c043bd84be00921dacd1d03a61aaa1d5c64306d22ee45e442b5856a0092141c529069e0d4c30f417b855a00920b2c02509861a0417a82eb03f20a0c1eb809103660ed410b817b119e0ab419781650302307c1d5863108610ed617a82eb042e130c0bd88cf0eb2299c15c8a75065e053c5dd80b10ea207c4326826e875708a404e82f500520bac0fc83d70b121a043c08b0f10661e840098737029e006c6658487006a32d408e889506f217143478052872b10d4002815885970b2c285438b89a62f8a171ccd508060b2e2448508857b06340d086aa853f126421c421f887210b42158866835b09f4384412b835a2242081cc51009d03c610f83c301e100963ec8dbb0fb2040c3e4812b0f8600943eb8681137d009601287c10586040c3e487c504ab213c692424995d6219a0a2c9b90ca5048638d8193058618ec44a84a71802126c1c584e482071f6408187d10c621f3c6fa80250f82040c3e886310f9e0514090800102561f0c34186530b5209243eb823504aa1d9461e8315053d095623d81c50a4e0fec5ac86028493040c3e880250f820484000812b0f861a0c20d82490dc21d92124c0250f820b0c09587c301da0b4c25482a713a9051608187d1004a1f04090800102561f0c34185610aee15f42b287d70f46106c15d87130669048608187d10c621f3c6fa8145024204ac3e187db0cee18c43e780250f82040c3e887e10eca11ec0e2852706f6103c5de8aa8828b048409587c30fb619dc25684e90ca60f0420d8124824304ac3e187db0cee18c43e781030fa200943e083eb1bfe1e143f087650242194c124814507821d241e542498b5204ac3e181b70cee0fe433585c316b217f2090c6310f9e040c6fa87d08207040c23587cf0fb211cc3b2846f02561f0c01287c10f8a04843c282150fb619dc2bc42158326128416189df01d227845e881e511e62bac55c83850a16204c3498533080e08d434d4121820611ac3e787d908e61d94237812b0f86048433b86810fb61f5c3e280250f8204ac27a815115d603a416189e1049215dc427869f06260c1c12c86db0b8e1a62090c151020611ac3e787d908e61d942378121042a15942bb87d70a82052455483f919b9085601287c1058613d409587c505a61a7c57582151572116a10ac0250f8218ec16182d303ca07b43ec87c5092e194c2d48c990a6210dc31782810c9219b43ed4121804a1f043ec89e105861f142678215076a0f1466e85a907f215dc11e82d303da07945758c99024210dc12a8281957a219a12ac7a302561f0c01287c10c7605cc12c86bd04e21d5419a41218aee32642988aeb03ca07b40908ab913ca074c5a185a0842b1f640a880250f820b0c3e28215092e12d4554859917a20b4c0f2873515721a7c43342158fb2194c24a80250f820b0c3ec84f502561f1455483f90b320484132884882071f6412a87cf042a0a0432984970882040c29a816a850316a4081c2550f9e0854081878505021d9415e85290aca00943e0863b0a72077c29b835506a60ef43d187c50586079416589c5087621fc24e86c30fb50b2e01287c106f204ac3e28bd50c3e07e410587d711ee07442c789fa857b0a0401288dd06e90a0610a812b0f8600943e088af13aa046e2dd811b0d75040e0a481030eca09543e780250f820b0c095815109ea1f1418386d905a62af40864249858618ec17182d3023f039422d410382561f0c0db810305960bec1ca8452820704ac3e180250f820854070810304920bec08f87a307ca2aa42d286530982341418c85750811092609587c3036e0ce43ae82ca842b04ac3e182150fb619dc3ec421582561f0c10a87d70d021f6210ac2bd08be195414085f10756085418c814d049108561408215063200943674215842a0c6409587c30aba178403382fb0e4e165c1e983a119b6109a1d5c0250f820eac1d1c56b07450eae140822908960de409580250f821f1418a83130ad6172c1d58c0a88bf0a042258379025600943e087c50ac20af411482250b9614a444d83a318160c541d5c36b04b21bcc2d585ad10d233943258af28747172c31d8a830c4e1ec41718aad0c350af63d18655050200943e0850107460eac22f836705790eae01287c101c20eaa280c28106320e8c22e428182560a043e142bd8c760af227ac02511661f02074c18b062a03a2254c181022d129e0c989c088b31254228c17d09e90dee0e385210a4e13bc1bd44438be223dc2c7861087d715942bb844d0fad04ae09587d885c319e41f542418ad6239a0b9c59f176104ae6dd82410b52349422183c508a209042d481730aee255c01287c11b76) (ReplayFast.packedGroup 6 0x834446889f0f420c144068245892612ba106c88d041a20cc12288711019091612287bf11660d660b287f4848b17c41ac8c72841b17c4106886f048a1efc1acc87311190916106886f007e20344598244841b08344068685056a1632106c20d108e0cb419485f104ea268c08e851b00922172122c6d30fe9083621a8425106604441bc841b0742091422583590aca14a46db82f103be07a40f281ed0f7e1a4415886f10d8e0dac2a3854b041a170c0fc82d70c2e094434282fe8743163c64187be848b11d420d88b30fea0b5408e81df03d200f43df82b107420914129458d91660b543fa81e906620bd43df458b863a0b0c392458982ce1ffa1afc0f506bd106620c84ca8af31dfc01f886c8aeb1dbc01f883a8adf02443dd4123802e048a2b5c7dd0fd200fc3b3456986aa0a0a2afc3551359048e00a800d0daa1cf2012c123004905560aa802483b3076401241cd839a0092110c2210049155e44280248027004c01245558eb60092071c0e3004915462c580248a9f1afc0124007800e00922a6c9cb00490c6e18d80248a8b196c012407180e200922a1cd1f004914ce3dc80248a4735c401243df87be009228cccef0049099e13380248a2726d4012451199960092280c819004913d64518024898724dc01244038e9e00921fcc8bb00490f465068024870b1d1c0124341922e009216dc741004901b60368024856f0adc012426984d20092151c2a300490a86150802480eb01d4012425d84ba009203cc079004901ce039802484df09bc01241ef83de0092157c2af00490ac6158802485670acc01241f783ee35cc0708aab05b50b9e0e282ad8e96009212fc2e7012322241e8877d01220ab43ce8229080620241eb87f104be064c457811d003a18c443584a10709097e20188090d06130c43a83d10efa0244318886b09ea045c070802504be0d0432985a907f234942738557108513d60c083d10122100c40483d70d060226044802489870f443be8091080620241eb87f10c6221ac156879d01da10a408b8b170a9d100e26183d19112006440480290fe20244156879d0c62046c4358683080621d447983490aba0f42048c8890c6221ac00c888909ea1df4404811b01221a0c0b287f1055a1e7425088af11e610ec01083d103be006447b84f50efa202417d837900ce093c0fc81e517a913d644484f5111618c4435803f1622170227ac111055a1e74415863110d6001440481650fe20854341825b804a096c0e38088891f11c4290431786aa219a156c48f0efa0c5c44481650fe20b0c169802503be222415689cb04be05245ae406f80de009226cc6250c9210f4591802105010c5e18b880889870c5c3be449180322022247c0190e3e20220d7c2fb012a06bc3bd446b84b60092228c24f04a2019c01a427b84f609f451741a582e206921d2cc9d004907c60f8802486cb003c6b187b485531f7400787a6854b19245c3429b8b8a2aba09ec8c70049030e09e80c3027d0a261528024830f256c284415f8a7e02fe4a984510ce102ae29485cb0c82302c44d838b06d61bdc37986d710d217ec2fe840705350286175866b051207740af406580ca1da40b28a5700ca1da4318877501421e0433b866b030e169c24a8da9004a16f40b540a1804a019431880ab0efa2c7c3ba8763172206cc58f87630ed615fc24787cb15da02fc0fd807f013a02843a0876083f71a8c02886ab1aca27e205fc4d9164a0eec05f40ab8c6201940558a570ec615f412187690d02194c24b89df0ee902ae03281650ed10196032877d0c6206cc012825d0eea31fc3b08143028e07ec39e85bd074a15dc18e87630606295c14a8b9c80cb11ac3c0867308d61e0433585c30cda182418e842501561594294876f0a9207e417982eb02fe0c0c15487e70b1e16340ef8064836706cc33a86830f020756235876883671dac318877503661d9c16183650f0212440ea8777098610a421282d310be2e9c47d44c38eea10a41618bd1084a1dac4e182d311f62c8c24e81e50a6218bc3248867095303cc0604491877a12420eac4a90ede11bc0ea8769004a194c2de85b504b636a40e384e70a4112a631889bf0ee90d9633684e909d61ddc01286310eea270c24b865304be16f46d441d586ca1df43b5844f0ec200942608cef0ca616f40ea41b386ca1df42bb86310eea06cc3b4846b0f0219b443f84a9099e23a43bb44a9884a19b4335887f099e170c3bb8b5b06862b8a0d9c3650efa15dc0d98a5705a60094315825f0a721244562445b8b6a00921b2c2e10f0211ac3b48365095d0fbe20d82010e250d9622d84b90eea1244170878108d61da433f83ef0c260d942b0820114ae2b243b743ef89721dd424b84a913861ddc22d84910b620b843c0846b0ed219fc52b8ad50ede11bc1f787490b4e1852254c4b9092216c43ba849705c21e0423587690cfe0aec1d489a90edd116e20d876f097226e43ba42e18cfe0b8422d849112e6143c5cf44a78cfe194a170c67f05c2348433f82e1094e19a43028652894f19fc17084e90d4e36a2170c49709721dd424882e113861dda248c4ad094d02ae3bf84910c1202ac3b480250b7219b433584cf0b860fdc1b487770ebe0adc25486310ec223843ba44a98c6201bc137877503be2b52248c6090cd621fc2e1877706d20fda055c0ab095236a424884af99fa)))) (q (q (q (ReplayFast.packedGroup 6 0xcdc2f0874c805f1e7c01780450f0e015c3c483d70f0603d43ce8681104a12ca07ac0450f0e00bc02b878907ae1e0c2c1878b104a02fe5c882d301471dc416a4057808a1e1c017878b007e1d8401d87a1089a1e7440e88250f0615dc14a8c1908d609740fc82f301c2041408080fd0f2e026c202814f0e720e0c5ad809d0cda121c00d85c30cea1f2c2c284d703f501164f08045005e10d400287a1089a011421a80050f420ef41618bd10f161e742bb80570f2e03d433a847d014607e408f40a3808a0b0c5e88435000a1e841de879d00ae03d433a80bf008a00fc3c18761005e0ef43ce857705862f44051878f00ce089402b8797085209742e1815f0e72052c2aa812682bf019c0f8825305160b4c596843c823f28bc6478309096103d6022803f0ec21e0c31d82c317a2028c3c78067005e089421a80050f420ef43ce80570f2e15dc3c580f508fa047c4b68aa4824f2664129411f8c760b0c1af8577078a2df422f8653092e0f6c55c839d06ce103450885ef09c603de1488bfd0b4503d623d866d099e13a45fa8aa506ce0f4a051c3bd0f3a015c4d5879680af00bc21a80050f4200fc3c18761063a1e2c02b878f069e2d94051867510fd028e1a78577007e11f420082df07120e3a02bc22500ce11cc18c87cd07a62a92022c78900ae0112047c3490ab9015e3c18051898611ac3cd40458f061e24161878b0ec20b4416980450f3a1a0415d83350302047c08b404585861d8416982d10f162f4412a83070db21a9408680e5140a045c0518052805f01143c4803f0f3e1f4c3d0808f005e11ac29f809b02fa19c2017c057008a1e2401f8761055e018404e802f0f0e023c3ce82c317a21e2c07b88af0a521594022878911360b0c5e880510c6e1e2c0f2812706a614d4141862f0876122c0af816d1042078407a80ef0d22219c37883f083c318dc3c5869b172e1e4c37983f082db0c7c18582411399057e44d8549145e171418587e4824f14a42b28c99087a16b430f40f78a52159444d837915aa0d3c01a81df16ca094c0fc816c811f1e7c0228789007e1f4c3d0805700c610c415886530dd6125c47a89a90f1d00be3cf8565008a1e2401f87d30f421d8402b8637133a0be4007846b04ba1b2c6cd803902b21ce4045802b005e1e3a02bc0450f121e7c01f876100ae1e1c04787d30f42018c21886eb043a194c04580fd12f9023e02b8787008a1e2401f87610f3e1e7400187a10b82087433a810502bd015e3c18a350276170c02287890ae601443cf878b061a0c7c184830b06421e8402b879d0cd619d4047829b1249023e3cf80450f120c343d080510276170c335867500ae1e74190803f0ec21264047850713821e5c267878f08e607da047c4d11681015e339866a80a322cc0228789086a00143d087870f3e00fc3b0878b1b6e015c131808f06f201443c1800f03c21a5c34886b9024e01f41dc80f70f3a2d6c3398aa083c30b1461d4127808a1e2401f87610f0e1e2c6db805704c6023c1bc80510f06003c21486370d6a049c0c680f716b613f44fe4127865a0ca413a81f30d55014601f857318520784349868d0d221c1c3508051024e0a3415e86ab065205c4205428d851a22d2093c29512aa35f410182bc811f01143c4805704c636dc3c3879f0f161e3c09380630f3a0ee4200808f03c225544e98488811f1e3c2008571008a1e2401f87610c6e1e2c3c1800f1c5a023c6068a11097e0d2c347804e824f1e3c3c380450f1200fc3b081270afe003c3c141e183c20b1416741278f1e15c40228789086a00141d587a080af01143c48435000a1e843c3879f007e1d8433a80570f0615cc1c5878f0022049c3cb83ab920e0eaa1c5c0450f121e7c21a80050f4219d4443803f0ec211ec43f8797007210a41c583b10136336420e86e7140e149a1d8c79f0cea2ef433684e907822a942078526871706040d88955197e1e7202bc0450f1210d40028787007e1d8431b82f9001e015c23d8067144a06c40b7cc7b01b2026a02bc0450f1200fc3b08787001e10a43cf87a10cea18dc3c5878f1c5a159431f83ab143605bc297805683ef04ec2e185730c6e07dc18686710f410116022879e850b1a141f24045808a1e74340828502ca162c16981e507610a16022879d0d022094117c28512b9011611786830cee1e842e5878b008a04ec0c4878701c61d82022c22f0cee1e842b28683152607e42f8831d0f161e0c0b28787008a02ac1bc834f15aa100401a81df071e05ec4fd422f8c6e08bc3c181650f0e0e2c65a82090b2e14a42b2878b0a7625742af82830b52385c32945978f0605943c38637071632d410483b182f605943c3811b0ec20c743c58335030222cc0f68117060e0394595438b8b86172c33587a085470bdc199879b05460cc2117c229104a0a1456f41898aca18dc2e58a9307620e2c1018d0112760a5c11785ab0b5a20fc0c487e48b1b11ac0e3444788d6026a1dbc44705590836106888c854f0aec17a8176841b17c4318886f10e61efc106889f0f420644406819303020a9a011c02310190e860738116841b17c4106888d00c6227c3d08305101a0ad421884af0c6211ac43788730f7e0edc1d084ad077a33c21d0c20d111a018c44f87a1060a203415a8431095e11ac2f8863110de21cc3df83b7074213321dbc3b716fa295457486188743) (ReplayFast.packedGroup 6 0x41e025886d1036067c115850b005e125c06ec5190ca6117c4c040db808e1ecc436831d01b6012c2bd85770aca20ec2488043033e0cac284830d09aa1fa42ac886481b7036c436831d0096067c195850b0a12125c32e86010922018c21c40db808e1ecc436831d0086124430186010b52170c2e5804b022209741de887d08d6036c18687e907b2086c1c8855b025e03740848107068e092c126806d04dd036e02387b310362184195802f030208840a18147056e036a023c65500960444114886d10360c7418181e910aa00bc02388a704660a542488439096a132428042338afa08cc5ee81f905c1011e2be8c9b03d2010c00c8295157e27e45ba8047078e16b4169862b058a1ba429d42e1861a0bac3f442cf8cf2004a164c4eb00250ade2aa854280e70aec34280728557051c017428d82c600ba141c681056a10c411a846b013605d419a4235883e36c2116c4b5005d01e603c802e843f010c422420785ea17ca0e1c4e7091d069e273851c82b3052401740af8722138204cc0051a4a1fea021c67f008612b421c4043877a010c00980990cfe188443e86a68133026433f85b10ca60ad4057412593861faa057c335038e145c2ee4099813210c433f84af034e028625c84ec8133026425e84ae81332bdc218867f05760ea45428653092e12e44d484ec80e707144544043886202bc04c8043038a18c411a867f038601cc24b84bd09da005c0068015068e136c05040738cfe026410f8043024a0f9427787490136185430c807b12f6081a021c67f0ca602bc33f8099043e071c0e18043046a12f457b82bb00e502be04c84210cfe02ba021c0990cfe010c21080af8cda13bc38840438086026431882350cfe087c0e381c3015e12f4276857f150902be092852709d61202021c0990c6208d402184ed095d010e20d867f01320fb402180af0a1a12ba057c099046a02bc09240438cfe026420d821f02b2010a10fc2ab14c1010e04d81c70085056604c867f07da08d4046837b015f125c050c9c30459026633f82c9086218c404c84bd082a1d0c146821f197e05e43a284eb0b8601ec0d8809b0c3200e41708159015e0c0c14180a1007e0ada050c65501421de2141c7a7007e1eca0acc561050614a42c98655059e20040ac8802859f22741e1409988620264253429b869e318204cc431051a13bc33f850f053608d416782c9156e048c00a8017001a0d141a3828d09de143c33f8cbf01322a14318881709d60fd46b342cf8cfe0df2164c4310cfe0a342868652856f20040b581e90aae1e9a14dc07b084d0a3633f866c850715d43fd42358bb6087a116c4ad097a359a10fc67f0cd5083621a8005002619e448c802f118a296410641a38dd60adc1fc414b86aa0d3c0a581a2821f11cc087420d82a20faa0fbc7a90ade1eb402787b280071f743f480030fe107861b48ba0810b15743f5404588e6019c2c78541063201143e68084837310940d286c51801046e0dc802e817b0344017407181aa01c2009c01305ae02f43c0811b111a31cc01f880d11d6096a090c943023e07446288790823702f43c0820d111615dc08d401d85860b4c0c9811d003a2dbc0728cf5047a07940df810d0d221a5c38d81210d46061c20380528237004c05e8781041a222c08d883318e606fe11e82c305a62f4412a884f03ca047c0af87af02df1e4408c415f833a314408e40bd817a1efc08dc1e9115e004a05ec88d017a08a408d856f1676057c116880c82bf046c114856f113e00bc53e8012823702f4009883302360974227802f16e206e445088a4823702f440688eb023505062398044817b22340af802f02de229c05e85a90ca60ef445540bd802608a40a0856f0aee27b443782c317a2057c017816f101a20cc12e88a10222013c423806702fa02f4576834912ba0b242ae8878817b0d24009883303be14d44ab811f034602f439b80750065068e0f282c3084a043434e86910d361bdc363830b085e2264517884906d612fc107417d85862f442bb8b65135a079434e8c990b5616b4424821e809f15dc1a782df1ba62d940f2810d0d221a8c02781a105c621a44ab416f82be05b638f802e82bf27b44378013058608a40a0856f17a215dc41984a11bfe23cc65088af087621e41a481e5050615720a0c9ed10de2234031889f005e31fc0a0414b8a6a047a0a0c11b1019004e009888c80471d5c017401382be004c01187808027004c3df814b0fea00a4406863110de31fc01782f904ba050c51282db114215540a083d10e6e19442a1415f80260d643df414d97fe236428d82750f31052e639888d0fea11ac00987bf02ca2034212803f0f020be400781b11356211c09cc47b00ce05ba011c80d007e27ca00fc4bb005d006e0d8813f0272018440a40138036004c3c0803f18e5004e00d8013063a00bc0f4888d04ba0b6c4508149036a35ac1e88cf10982131c22d886f114e05aa00dc02300271fd4446801311160834031878103d2179c48c880c80271fd44468c83060a203407180130f020ef412e87370036160c41981e919360b4c31582c5106214e429d869d0b5221a42d686ef090e33c41368aeb134a064c00f4127837e00be01781a2823f09ec2fe827304ea28ba080c235109a180a07ac685038e04f2039c67d0669015e235814d0296026c27a855500e609ba022c22500ce)) (q (ReplayFast.packedGroup 6 0x641d98345068e19d443f85770ca62e042d48429087a0d3c5a8893f0e62019c38740718cea004a02dc30500ab0b6c017404f8fa6004a019c305005e013c1de825d17b6051c3b6807505b614cc02a8c2307aa099c1ed8032809f0c142bc84351baa0c14017825d0af2051c3b6854f05b602d405c80b704ba051c3b68149077a2d8c027826700e1013e2a283bd09b900ee03e8077005600c402d8c7f063a020c01d808b0a0e063455c81d3009e28bc184810d0d35013e0c6804f039e115c15e83091311013e01f8321087628bc4108bf9039e115c35a403b80b600c403b807d010600ac63f803b084a00fc18e84970932127c229849101160b0c0f281e903da15dc027817d116614d4298843712ae047c0a580df01a628bc41080ef0d66021c3f286f70d9a05cc1b58547041d034e18f830b0bfa05cc3f24083962600aa03ec077005600c463f831d115e022a03bc02b0062016c03e8d17005631fc017803b007e01945898077063a114c248857705be034c0418d5e81b72bac16989ad151e1bf2069c03f052a34cc6248b9103f62bac3e5407d806200ac63f802f00b600fc03280d300fa016c01880d3005631fc01783bd096a13240f48af681a700ac01f806501070be4489800e80ef00ac01f803b00ca0b5c2128c7f005e0c74041818d0a0e0f2428484970932114c2488c0100ee2c4c03e81e503d207b4007842917ea034c0f986911c82214c19586f10bee32cc1b6407d83d2357a03bc18d0056109418e803b18fe00bc283849708a61244600849900fa00fc032833b0aee1f2c37886a300ee003c6af8295131634ca03bc18d180214242148bf503e60db419585f9197100c6018802b007e1dfc02d8c7f005e0c7424880f90a4a004c12e81470cda11ac5ed876d0fde01d40a181630292116404d84970996015428183d507b61004422847312cd016e015831d099e016c01880f90a4a01b63368012806300ac01f877f18fe00bc12e8bdb028e11ac3b687ef00ea00c40b1405b899e00ac18e803b00da016c248406d80da01dc01589dd005600ec0368c7f005e01dc06d83fd09fe0fec2bb84251572091c58985f1099e2f4408380dd05220cac13e82790cda19c42fe8cb5183216a4160802b007e019412e82db0292051c037881d15ee193c0fb8b030e61041e2f8802b007e01b403284cf09ae05c40078aa703ee1ed40828473043a119206ec4250bde0eb406e40db9572091c58984cf0a16063406d8a491a01037635587e50d2210ac246882881b70a44192869b04c635da03bc02b18fe00bc01d803f00ca133c24b84fd09f615dc2f8853304ba19c40a380cf124a14fc14a881d0e6101b60158c7f063a01b403b849101162c4c015803b0caa0b0c0d2857702fa2f4406d80dd12ae03de29a88ae81bb0b0c34d86ab0d5e1a4c22b871d085a126425484e481b709ec07b408b805e15ac14981470f5611ac0678149100e1fbc0a181cd009601543d282fd0afe04d46cc810f0fc501de015803b099e31fc03b8063005e114c33485db1b2901de45781df00c600ec63f802f0862068a01dc03b002501b616288f880b7018c336404b8116155403681f104dd00c63f780750286026c1448149083232f2015c0db005600bc4368775028e09743a98dd7029211ac3f780770a0100ae01587b3063a012c24882950062206c0f4830518860cb40ca818510c21e6413c8c18809700ac3d9804b005e00c4009881b060a21b41d780430ce610c44e381990c1a0e9c329404b8062004c436814704ba114c3a983bd1b8100ae06d8775063a012c2b28529020e00ac24882b102121fa406e825d0ea6375c02d81f100ea150c602803282130ac429482f9001e05343a9805b03e2093c0ec81f9033620ea015c0db0eea012c08385f102121fa40a6812f0be200c40158012829b0be437f412f85f21d4c6eb805b03e201d40aa8033047e1fbc1578511105a0e4c01a4109820e14a42b2881b089e00bc12e87531bae016c0f88075028600cc60282b6820f041c36587e8820f051c06eca7d005d012e06d8775063a041c3f4804b02120372025c31d01ba036c3ba81070fd2012c40d844f04ba00bc3a98dd700ea016c0f8814300660adc1ee836081bb037424840258562089c01241099036113c155410785f2086c6cd885b01160184289831b0ea5012e033822500961fa417c821b1b360abc12b404b863a0374248881b089e00bc12e8dd7028e1d4c03a81f112c2012a06ec0310026113443640db8062004c43680db008619cc218819f0ca6125c550850681b721b418e849101b600c400980dd005e0c1453e8bfb0299037633a84c101b9036e436831d0922067c40d80db10c22a9c195802f0f660a2c12e81470ea607c40e540db8062004c2bb847d033e097428d80db052209e413e8b2f183217f401781430f6616a40a382b70ea5036e018881b0f320b0c5e880db03ca0c3a06dc8af0f31012e0a48500808f0ef43104031809621b402380db029209741fd87b3028e050c2808753070a155422f84c90a9a00c41f3404b809600bc40d822a81b7041c06d804b10da195440d831d114e251414c8109005e0c14097410990da011c3d981090516072e1de854d130104be0e586b08213077c0f781f1050e2464155410790da0c740838109077a21f2084c04b10da206c329845b08be205c0a4822b005d) (ReplayFast.packedGroup 6 0x77617a81c3144a071a057c2ed05d603840fc80ae83a706440cd8446839f06540cb8446838705ec17a832e8167007c23b80bd016505760ae881c838306040ca8197022e038471f41ab88be06aa0dec46b038e0cd20d2c1a5077506ee25681c5038505d623581c704d20cd20b9c17b03a5058615a816104dd01e60b980790519056e0a1809a82630ccc0cb8403066103fe0ca809a81af01bc04d40cb8742219a046c12f00d9004e00980330efd004e2b286370a5206b41bc801101061ef404689d706d207e41fb85c3002602ee3f9806b803222ca009c2f905d201ac009408d90ee1ef400787f306160064018846d1ad203fc26780bb0302066412e876d00ea0ef404640bb865a3004529885c812b01bc15983bd04ba0aac0ac876d16c601644228bc5011b035404b828c80b3016420980ba805b00a417a877f16ae2dba005c17b10da0cbc0dd800b01960ffc130879a80170cbc198815b032a02540ca800b005a336c543808d0efe060408b80e101ae0bb43f940d78ac208a441782d70262035a0adc32f011a05d404d40d7844e22240a6801c812b031406b408d811a02540a8815a8377163419741af80523502049c08301260b54405882f03da07940bd82d105860b1c3f9869d00520bd41758331042e1bdc3bf832f038e02040d141a980ea0974155876c834705ec0ef8845084a05342c782510346065c19741a383f221143ea87c704321fcc294854b00020daa049c0831016024c16882c307ae1fca049c093137903ee23681c1035e111a049c52906a208a4041880b105e0b5c0498877015300a43bf82f5040e0bb451283d905720384444823b16de027e0ca832e812714a44eb808b0ba603ea041c00501260064019877f010622cc3f981230f7a003c17c844b0152027c294803900ee17a432e808a80ef0be421a884505e211e403381df191a055412e83ff0eda31dc03b809a815300cc3bf8019010622cc3f9843502461ef417c800f0c6a0ca419381810152218c40e852918e2068c42283cd037a0ffa0d1c5630bd2137c42e41238032320a085c62b06a1020e019877f0afa15943de8083013f0c3440e87f2810715f43de8565063a15dc24880330efe15ec422804510ee019c00c863506520c9c14580a90bbe1fcc1618083013d02ce0dd81a8813f02d442e40938c620012034c49307bd009e0918ab6802f009c71f4015938621da006c0090d0201ec0a340098862002434081e0801302cc1008681002e0034004809f0bb2005420885b719be08d432981cf06020f6c1ce80690bce088c049409f81660804340810b06e2337c1e585b1056a027a085c017001a02cc10086810906068c00a401781661a0410081dd0906068c00b400d8c6202cc3408201021607cc006848303dd0036100868103ea104400682310b620ad430841f58402010c3408613001a16dc1ad81cf0c32183c39d83710bce11fc1cc41f381661a04100854103df00340d1c4110b6e1022085c63101661a0410083bf068e0d141d981ef09361edc18081a30446105c15d81410136042c23381790669068e180820100861a042f38377086208d432980690136068c1ce81970c160cd20f7c6310166080402186811ace000456b85e706ee11fc1cc839f083e01a2059c631048a02ca0f0c4930ca5076e2be844483a70bec0c2833881670ef405941cf844e264a059c0b3150a20ec34085b7095e0ad41f181ce81671a0402180b3102e22040e582b516fa186423582270f66269411b8774839f09bc0ef816a8167010c34081cf0afe2bdc11382bb05be077c218834104de02cc21141cf80861a042db89af0397058c32941c99012010c40541bd8426019c41c83a483770d8c14641b78c62016a0d4c0bd003e11220a5c46302fe052a09fc1630351017602e80cf027d06d60c8809a805f050c155855504ba1e3402f807508d6026c017841d017506ae03c826e835308b455b40c9819e03243c64107820e051a0a8c1510391068e0a884cc829f05440a7402f837a00ba0cfc4c1005d066e0d4802e832f06ac017406f80de00ba03ac075005d033e067802e81ab0354017415b82b600ba0cac1bb005d06460da802e830b06dc017417d898e00ba064c0c9005d0336066802e82e713140174163899200ba0b0c161005d050e0a1802e829b195427c414b8caa13da0a4c6550bd9004e3388012828f19ac009412f89de004a095c67d0025043e1608012821313c400941078bc6004a07cc5db002501ee03d801281bf19ec00940dd8cee004a069c6e507690346314861e81730b5c0fa40b78c860e5205ac31311a502060198080815f190c0f040a58b2208e2045c6431139021e2c08dd28107191c1af401b85f2006a03ec42b053d01de02c81da80570ad40cb4005800a00aa02dc02b1001013e2748012806700cc017803f0056016c25d804f04ba051c3b6854f08d604aa02dc04f003220bc438403383220064019832c809f00fc318802a806706440888019063a2ffc16882750c560b0c16a811d0a36045c0f481ed014a14b407087910f32217419f87df0ada02ba00cc033003218c4015803f007606ca00cc033060a00bc12e8019028e18c41df80cf00b614ca00cc0330222013c182802f0032025c068853280330c1401780330032016e01d84c0803300ac182802f0066016c0a3814904ba14cc22980cf0076))) (q (q (ReplayFast.packedGroup 6 0x5ec19882f50fe600e42b78089032e0654083809a806f05cc3de804f1a7d006e00780dd006e00fc036801b092a076c40b845f039500fe00b80370452003c06e804503d225742d48653092e17ac01f87e900da0bcc267817f0a0e100c5154045801e03740ed403f8276170c0a34037801e037400b803f006e003402e804500da006c047822d02c62bda047c0dd0ca6125405d404581ba0114047822d02c6006c40b408f81ba194c045c45f08b6056440b404582ca011424b822d02c62e0c0458ad71572277c2cc82ee8117059402284971706058c116800d0ade00e406e801b1b51011606e865308be116c022806b82b22b5a022c0dd0ca616a4631800d0ade00e406e865308b6117c04f8da8806f005c01f800f01ba14a42b2808b0f521ecc3b1822f03da079457580450ade00dc40985670a6e051c03687ad069201ac2e184cf023a14241fb803d1465011615a8044811703740b2808b011e133c05384970121029e06e808f0ca6117c22d8495102d0236116881681170594045856501ba02343ef8033045e1a7c57581e51026159c068843b1912073404fc49500d902360b280dd011a125c04784cf0123141c0c08088811f0374036408d81ba159404586530b52117c22d8c6300da00e424a8da8811705ec022856e807f003c06e803f01160234116816300362bda046c03f01ba07ba045c00f01ba022c29f81468117003c0c280dd027901ee07080ed09e621da03bc2f5144a050c0ad875d013d01ae0c0818b066a0a2c120405389422ae4124404581be041c19a806d02f203fa01fc18505f60374199403b8d461c6402984e5014e1412013c23d02dd006602287fa801f003c318803b001e00fc00b801901222c4421880c7084a159403b876900d61f740138b6f028e03842e1834305e501ae00b803f001e006403b87691622024421880c711ee0b5c17f806b03260474457803d03be02e4127407781222c441148077055201ec6ff81b680f710c432980d7027d01de58880910862031c47b806b036e23cc0b5834f03be1fec033858f0172094a035c4311622194c1de813e8033003c00c81b6803b15dc00e4019802e003c01f80190fee08a401c806b00e312846ff8b6f11e6277c55c8bab06aa07944ac406b8222009e12e8159077a0154382808d004d00e62bb81be8033005c007803f04521da400c82a91bfe02ca019c35503da2432018c1910336026a00cc5770fee006401884a10876110403888ae80631da4018825d019100c63b482290fee0b0c5e880130ff60974155878d00ea07c44b083bd02b22ada00cc2290fee1da41618bd100261fec05b84a11bfe11040478802802715dc1a782df16ca01f404381e5021a1a3443486a10205003e019880b007e08a400b877f006210d401c809100d61fcc17c800f003201dc2b28013108a0bc40ef81d8802714a4009808b06520c9c13b81a1031a217203bc00f08960be403d80f10436009442d876c80731dfc2bb806b0fe6003c22580af060a207401c80f900ed02be3f9800f05f215dc21a80bd00322074057884505e211e403383cd03be31dc0aa81b4815f02bc3f940f988020f840cc8019105e21841dc8c070a110236155804b076501160228802807f0234318803f00761e9a05dc45f03f500fe05d808d01f200fc4048b11086207a40b581b681f302ec04680f9007f00fc0db40f9811a18c400b87f700b603662be81e913be2bb424f80da817702340db8435007602ea06bc0f9028d02ee05d808d002e07a462681b6819f04fc32940bb811a02de3b480b384ba0ef4064813f03a6035a019c033101502363de8123101501c60f28568807700ec00b4031802e00c4405406195e20a3202ec57704bd006e0878146802f005c095846b038e006a027c2f70261006e19a808d0805005e00b8631026e00cc3bf80b3009e005c23b84350fe60be437f8a2505da006c07e83fe809f01ac09b40178166005c021813700b600fc0d98071009e0be40078429003236dc131805d13862f9c48c849d162607944338599144a05740a3405d801e18e417c80710236067c0468d9b01b20184037831b051a03140678c450e41013e00b8071029e04dc02d801700e2017403589c3092e01b4329804f0399017600c8322802f02cc09b805b007e005c167809103ea02ec007863905f202dc422806700ba030c48c81df02a902de2bb80b70b29005e02d803f03ea016c00b80ba818706c400782f90271005e007863908520be44d58845002e01b202ec11b05f211ec033805d18f6030c18d876c802f003c23d84cf025e11540708016826f202c318880b00e204dc02d40d985f203646cd4137826e200c0a7c2c900d904de40580711386125c3298705009e01b2063c07b0aa102ce0f987a703ee07cc3d380b30f7a06dc0388019188a1eb4235847b00da06c4097804f029e031c66c80c5026d07ee22d8af683e707cc6f280b283e7202c0db807103b502ce0f987a7016607de019876283e7048c0f941f583661dfa0f9c57d101601c40cf82430ca502ce05987bd00e2067c0f7c65303c3116c22f815915ed02ce0f0857d022200640f481ef0922010c059886d03e6083442241f383d215f414d41ef852a19920f0c11b101601c40cf86530c6216a4382805b009e07a4290864508f61fea059c01f02360b3c16c80b281af0a34235814301ad) (ReplayFast.packedGroup 6 0x640038c9b03d215f431a831d086a0b4c313862b058a29ec29d85ad0dd201045ba828f0bea198432f81710dc5013600c81e903ea009416b8051063a18c44228587009a0a3c14b811d0b120462028c01903d20cec64d82d316c218ac1628d5103d215f42c3898513460d44147883702ce2562012c01913c2361a00cc0191a79007e05d865280330064003805100c90066003806503ba07d400c8577000e0c7401284750c621fcc00f85290b96302c44d836700ee0c5412c85a9146e18c40bd847504ba096c03e80570eda017c1ae839b0a2a112203ec523018a1db203bcc3d074621da00fc007004a18c4417863502f6089403d825d10420c541898077003e049c016803480ef323c0fc82c317a222bc0ef81e504a6007401e818f022900960128073800e01960418d8c804b0094028c1c50985009600380831b1a07d4012801f024e18c401a825d005900d60d4828c805b033406a876c804b009425c84ab096e0ef45b14025800e18d400c857703ba05ec318882f108a1fcc16188af12862f440f28025005a00d403f85cf016a047c1898d010b5a30f461583fb10ee133c234851e806b250c0e88049003900b60c081c7023a045c138837e804b20bc00385770be200d454981f90a5221143f983510416082445781d103be27ea00cc56f0086001c04181c90f7a01cc34280178da6096a008c46b01e900262b78007002e21b402d87b3095e1a0400484970b2200940088485005a2194000801911b500b6510814b08b90096016805a8033060434387e8802f15bc003800500321ef43d38025000e15bc0048681095e10c43b18017045e077c0b040258f4e1a0415187a5014a22ba00cc56f000e001447b8019004a0de42bd834f135e01f45b28051090a352c032872505ea04c4031877f188a23ec0bb8ac90d3e01b443b80110b66174422e84cf06210196405843100c60512028c9af069e15bc69285a900a200a4392405190160aa40318c89136d009600c8007000a23dc2b7863500ca009402880170e4a0bd41538d4b0d3e2bac01981310a521594031809300da1dc4169862f03ca068c2168cb680db001c32482be804b15bc003880b0ff607542188063002e0092032c06505f600a43f9868108c10196003880b0ff61f74154843100c6019c2c782f909aa110c2ef82570b8615940fc83810621006600380050ade0b0c5e88019069e26bc16f8b6503ca352c34986d9060e311200cc2c3000e2f4400286350032352c0328051042a0b44457869f15d60794183828109b21b64295827f02190196003880b03aa0ef42188063042a033a028c77f0ede00b62c78282804b110c32985a7027d00660038001000a00b400c82fb001a009443b8141108900b60038001000a23dc01682fb11ee0144033858f0e060cc403181ae80a31644422402d8aca14a40038635000a202c3fd88030862018c033858f08e6110c2e183f70a920d9c0fc89b304a5009e0b1808c803b1aac34d86910d92083c6ab401b810a1e9200bc1930d6d003e3fb808103a9001e0078017003610d43188007003a15f40f4809104521dfc4f087f305ee36cc1db401d803618c43de8007105e003c00b802700a2077c03280df11120074016406582221ef40bd882f06620cd417a87f3003a33d42b7887700da05e4084815107be02c41374051915e00b2013c01b0c62009c3bf404f844a078a013c01b0c62013c0074007803618c4007800700aa065404a4007803618c400787bd000e01dc3f94007803618c400b80070efe014400780df00ba222441782c317a20194013840105862f44457823d0136046464788210e2e09e41b9409b83ca03b4072810d0d221c6c378818706de044c1c64027908a01ec647882104f2045c0ce802680cb006c31880070efe005c02882c317a2003c06f805d11121ef40bd882f086a0c74294889b00ca0de401a88af03be079401d819d0f5e046450a8c8e80cb14a444d82c317a201940f2803b033a1ebc013406585862f44621895d121a16b418383570dda1b72028c00f003618c43de800702f60cc417a81cf011100ee08b80e50f5e1a4c0af8407059621a2003c00f003618c40c280bd02da1ef42be803b000e1fca01dc01b0c62003c0b6803793c21ef200dc00f002e006c01b886d00a21dfc0968017001e1ef401d802d805a1fca01dc82f09420b0c5e889c3032623cc169834f03ca115c08e894315d600ea028c12d009f01443de40378036005c01b80650afa013c3ba81e90123064c047cc9b16a20b4c59889a50c560b1437d404f803600dc0274065802e003c02787b30eea206c0bd81650fd200742b78431095e22bc0ef826f09260f8c280404f802e003c06e84a1009e019403684cf0421013e00b84a1001e0374044806d03022a8a01bc01b006e003c06e82a3002e07a462688af0fd100de007803701ba0a8c00b87a90f661e94250804f001a01742b788f306a6246c29a8aeb157209ac08f81a50bdd00de17d8036809f12842b288f3067a277c21d81e50ad202942b7403781ba118200dc00f002e006c417886d006e037c444804f0efe03643de80390fe60bd40e081c2809f005c007801b006e21b406f805d111220bc0b687bd03d22bb402783b712ba24341e780da809f003c00d803f82da333a01bc86d105e0c7401b803f008b15f40f480be807f1dfc436882f0f7a)) (q (ReplayFast.packedGroup 6 0x5941de814302b2100c0d58af68047000c00d85f10022001c0a680230f79000e00d8013000e00442f88435000a00a43fb8039000500a6589801b0026004401c80710036004c00880390f4a05ec0038577005210d4002801714e2077c01740298022006c00980390fe5006e01080288027001c31a80110aee004c250826b17062ae421a800515d637fc34f843b13ca18a4372802100360b5c60985ef0cc206b401582a903a900ae1b283d70ec5006e2bb8013004200440038635094227943728441069210ec314869f1bfe26bc575826b17062ae460985ef0cc206b4189876700361f8a010c12d0021004e00982d7000e004421a8005005200843d381d5055226ac70387fb01c2019c17c825d1c3a03240188134804300a400980210efe05943b140218026007e0c282ac8027007c00380110aee17c421a8005005200843fb87a703aa000c00082c317a2200c00987fb0156019c112847306321f341e98046804300a400f802103be00ac019c7a502f600be1de81ab00d500ae0f68011000e18d42bb8aeb0d3e2c4c21a8005116601f40368b650a6209fa014c1e900430044003857706762bac5768435000a26b41a9870104ca0b5200fc77f0fe617c40088007029a10d4002880b02e600da00cc14308050056146807505561d4a008c015003221b40088019002a016c0cf808b0e5100560088015000e007c00c80050fee011200fc011002a001c00c8005003e20bc022401f8d06076a00ac015000e0064002801103921e9c3fb8017005e026200bc84f0c5a10f41aa8535014500560088127002a15bc342802a802b004400a87bd033e0784394401583ba004400a80210fe6067c00f40158aee004400c8497003e352c00a8016803f1fcc39481590399005e00880070c6a29c4161885f05c90056161884e80230054008801910da00cc0f4857d05a618ac29c83bd0b52028439440158022006443680330032004401487b28023005453480150afa00cc24b801716a216a43948010802f00545898056802b00cc00b801f008215bc021868508361ef42ab806907be069c00a4041803e001c2bb8ab908762c4c4f287350dea18a44ef810d00ca0fcc37e402188820d542bb86f50e6a2c4c0038ab90aee18d403e89de803f005c010856f00861ef401986850836155c2d48043105e007c0fa86d30fe601042b283ef0111010616184a5093a001c31a8a7103da079464c84370a622af4317864910cd0086020801f03ea2c4c2bb801706f200cc3de806514e2077464c802103ca04843f94041892e00cc34181750e51005e00f8033008215bc0218685002e1ef2020cb13008227ac3168254808300cc3d68845005305ec34181bc803f007c2be8029006607140f489e105a60ab4092862b0fe614e434185a9037609b41de8ad68053007c252849d0afa00cc0e281e913c20b4c156862b058a0b1c3f987df03d614e443380430b561fc200fc029006607144e184c30f7a1ed434181bb003e12f41de8af6805300cc24b802900ee01342bb857b00ba0a140204029838a00a417b87bd0d060cca026c0070c6a129424e84970066017c16188af085226ac5e88b13009a0a142b784a900f901de0e287a503fa1fca02fc49700be1ed4102887680bf0714261801f8f7a1a0c0dd801e809f05ec027404d8f5a081442240338066001c00c80050fee016c31a804d039215dc02f82c3115e2f4403b86f501022ae403e4081800e18d4325842b087e18ba03bc0070032001402d8033009a07242bb805f05862f4445787f70c6a1274252807700fa10b406080e101e6200c23880811a4a2bba040c53516c901f60f28007021a1a4443388690b8e0a9457385fb015a1fb203bc2c3000e006400287f700b618d429485cb152601dc216827f0182192407782dd01e61c34586861a80ef14a40f28007021a219c434864911c5017e0038019000a1e9c3fb805b0c6a1f7415482f9135623ec3fd835500ce030c150821702aa095c0ef822505a6017c549404d8066001c00c80050fee016c2be81e9159207243fd847b115e1f74169862b058a0b1c0f585390d261a7443486f7093a270c401836b020a302c1ba4033800e006400287f700b618d40ea81c90be215dc02b87a700ca349404c8a71193207b40f2853106a604843ee846b0066086c03f849d086e013403b807d059a2c5c237862f10061924065407f8fee2ae44e1873510ce200c2cc81490aa501f60038019000a016c3fb81d50392015c2bb806514e207b40f28033013232641a985310c6a127421b8077059a054c31780e10c92219c1ba80e7100501de00c805b06a6001c2bb80050fee18d41688db71062219c38385c7054a0a7412c40338032016c00380050fee07540e480570aee01946928a7103da07940908c990132172c54980330ad217ec2fe805f08de10ec056827305a2200c41b815280cb16b42d5884f0c5a0b14163843b087a127418b4033800e015c2bb85cb1526302c019836700be0b44169884f03ca32642fd856906920fec58b8ae50735017e31382c5058e2a0c13c8e4080af15dc5c88b5103d2326c2d685ab109e277c162849d10cd014600385290b96226c12c404d8c6a060c012c51b16d20a94433401980e6009400c81e905ce18c46a0402b80560cd2012c0250c62004600888888083087c421402583ea013401282d706f2) (q (ReplayFast.packedGroup 5 0x5c004400f800a00440038015001e18c4008800500061dfc0c980190f7a15f400dc1e9011d0066002800700221dfc31a8b6f03260bd405483d703860bac43b8565183e05441a184d501d602742e885d3112500560028011000e0054007c00f0c62328a009c0110802001c00085fb0026040200ac6310efe00440038635000a064c3f989e105861ef41698117192a2f440bd80e5002a005e2bb889500f9005600280110326001c08b80e505862f4416981e50d2e1a440018c9519ea10cc34981df023a27843de86351112005c29485650c5e1ab43248014802f00f4113807b04a621140fc80490fda28ba00ac01509462c6c29b4015802200140c98007192a22dc37c89868027171c00b40058006001402d8631000a001c041880a800b000c00280231035001600a8005063a000c00880070c6a008c009857d0032062443584af092e009c0f48adf1162166448683cf003e006a00cc0190266004a00cc00300460054006886b002600140888011000e05a441d846b02b20ef40e7815b0a02009c00c806f00b20182009c0030046004c00a81650f65005e62880168027000c00980231829004e0038635000a004400a80210aee000c01187e90f66004c08f831d01d201441618bd114e200940f2819d0039004e2d48015000614f40e7800502220154009804b15e100960028015004215dc53881df006607b40f280110aee047c01d40238c620052010c011001215bc0be84ae803f192c26985af0e16034a00dcadf0a52326c0088007003e1b9445b85d10a922edc10181ff10461a6c00d8692803f189c03688be8037042c5e84015802a006c1f480968037097401681cf00690056001886c8027000c12e8014800b000c00980050ee9004e00f80030036004c31887748027006c00181850c62004a00dc03f0efd00160ab83bd039e0012009c01309861eca00bc01108020e34043836f069a079a009c0031829001603c81591b51000e0038435000a004c405800309220044004806303b5004e0018013105e20ac5c18497095d004e0088435000600240108007002210d40018009000a0112001c0110026000c16b8017094227144798b6f13be0d545d58128802f001c31a80110aee004c21a801b0006352c01180050f4e1a7c57585f1002e057c5388099193207940f68531004a11ac60983970bf609641a185fd09f631c403f402380060b5c00980070c6a00442bb8435000a2bac01184a103262714479826b13ca225431683550dca304c33086e304f209d457385fd00a614d40eb4023804615dc0038003003610d4002801714e2077c0144025800e18d4008869f15d6004c0c580248053) (ReplayFast.packedGroup 3 0xa0004001881b0c6220ba002c083000d0006001800f001600043f4800301c6016a000c0030016016c0078011000e00044f080090f662a4c2f8817b05f607e451b84508003278400880030016016c007886d001a21ac003800110ca1ecc00a883b0802017400281b9190e004c43486f306de03dc1c340158006016c2398067009e0c6411289b2801701cc00580e3001d002e6c68d8713c2003c31887f30f7a001c008800110ee0bec001800b01f5003e00280030022003c02d8775032621b400a87e902ca1ecc6a3801a802b00440028193000e32545b786350586278445780e517a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h22 h26 h28 h44 h50 h58 h60 h62 h64 h93 h94 h95 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4070,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,Z2028,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R Z2273 u124 124),Z3305⟩,⟨Z525,(R (R Z1444 u90 90) u124 124),Z2450,Z3670⟩,⟨Z758,Z1828,(R u60 Z2664 60),Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,Z2057,(R u57 Z2922 57)⟩,⟨(R u7 Z338 7),Z1209,Z2342,Z3351⟩,⟨Z576,Z1609,Z2484,Z3756⟩,⟨Z778,Z1869,(R (R Z2722 u21 21) u181 181),Z3979⟩⟩,⟨⟨⟨Z153,Z4109,Z153,Z153⟩,Z1000,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨(R (R (R Z410 u10 10) u13 13) u137 137),Z1233,Z2371,Z3471⟩,⟨(R u77 Z626 77),(R u37 (R u1 Z1677 1) 37),Z2604,Z3900⟩,⟨Z801,(R u101 Z1901 101),(R Z2802 u114 114),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,(R u93 (R u85 Z1060 85) 93),(R (R Z2219 u105 105) u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨Z493,(R (R Z1363 u28 28) u155 155),Z2404,Z3609⟩,⟨(R u77 Z687 77),(R Z1759 u114 114),Z2647,Z3939⟩,⟨(R u26 Z866 26),(R u101 Z1939 101),Z2839,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4075,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,Z2033,Z2893⟩,⟨⟨(R u71 Z319 71),(R Z4163 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R u37 Z2278 37),(R Z3315 u124 124)⟩,⟨Z538,Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨Z764,(R Z1841 u164 164),Z2679,Z3965⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨(R u7 Z342 7),Z1215,(R Z2354 u62 62),Z3382⟩,⟨Z580,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 (R u50 Z2490 50) 57),Z3813⟩,⟨Z785,(R u37 Z1879 37),Z2753,Z3985⟩⟩,⟨⟨⟨Z159,Z4114,Z159,Z159⟩,Z1008,(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨Z467,(R u57 Z1250 57),Z2375,Z3501⟩,⟨(R u93 (R u77 Z635 77) 93),Z1712,(R Z2616 u179 179),Z3913⟩,⟨Z806,(R u37 Z1907 37),Z2810,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z188,Z4135,Z188,Z188⟩,(R u85 Z1106 85),Z2250,(R (R Z3258 u123 123) u125 125)⟩,⟨Z499,(R (R Z1388 u89 89) u95 95),Z2411,Z3632⟩,⟨(R u7 Z713 7),Z1773,(R u50 Z2651 50),Z3945⟩,⟨(R u50 (R u26 Z879 26) 50),Z1958,Z2850,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z943 u3 3),Z2049,Z2907⟩,⟨(R u71 Z327 71),Z1191,(R u101 Z2304 101),Z3319⟩,⟨Z546,Z1563,Z2467,Z3743⟩,⟨Z770,Z1852,(R (R Z2694 u114 114) u124 124),Z3969⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4100 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u57 Z2080 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z362 71),Z1221,Z2361,Z3388⟩,⟨Z591,(R (R Z1654 u94 94) u95 95),(R u50 Z2551 50),Z3823⟩,⟨Z791,(R u101 Z1889 101),Z2781,Z3989⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4118,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1018,Z2188,(R u122 Z3201 122)⟩,⟨Z479,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2383,Z3545⟩,⟨Z652,(R u50 Z1728 50),Z2630,Z3920⟩,⟨(R u1 Z819 1),(R u37 Z1913 37),Z2817,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,Z1129,Z2256,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z506,(R (R Z1392 u95 95) u123 123),Z2420,Z3644⟩,⟨(R u7 Z725 7),Z1799,(R u60 Z2655 60),Z3949⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),Z2859,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,Z2053,Z2911⟩,⟨(R u71 Z332 71),Z1202,Z2330,Z3324⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R Z1577 u29 29),Z2478,Z3752⟩,⟨Z774,Z1865,Z2700,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z369 71),Z1225,Z2367,Z3427⟩,⟨Z595,(R Z1658 u94 94),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3866⟩,⟨Z797,(R u101 Z1895 101),Z2794,Z3994⟩⟩,⟨⟨⟨Z180,Z4124,Z180,Z180⟩,Z1022,(R (R Z2195 u44 44) u171 171),Z3226⟩,⟨(R Z489 u90 90),Z1353,Z2392,Z3601⟩,⟨(R (R (R Z675 u10 10) u13 13) u142 142),Z1749,(R Z2643 u113 113),Z3930⟩,⟨(R u65 Z840 65),(R u101 Z1935 101),Z2833,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨⟨Z293,Z4146,Z293,Z293⟩,(R u7 Z1146 7),Z2264,Z3298⟩,⟨(R Z515 u3 3),Z1428,Z2435,Z3661⟩,⟨(R u71 Z740 71),Z1818,(R u50 Z2660 50),Z3953⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z2875,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,Z2029,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z4158,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R Z2274 u124 124),Z3306⟩,⟨Z526,(R (R Z1446 u90 90) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨Z759,Z1830,(R u60 Z2665 60),Z3960⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,Z2059,(R u57 Z2923 57)⟩,⟨(R u7 Z339 7),Z1210,Z2344,Z3352⟩,⟨Z577,Z1614,Z2485,Z3757⟩,⟨Z779,(R u37 Z1873 37),(R u101 Z2729 101),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z155,Z4110,Z155,Z155⟩,Z1001,(R u122 Z2155 122),(R u57 Z3013 57)⟩,⟨(R u65 Z415 65),(R u57 (R u26 Z1239 26) 57),Z2372,Z3472⟩,⟨(R u93 (R u77 Z628 77) 93),(R u37 (R u1 Z1678 1) 37),Z2606,(R Z3902 u22 22)⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),Z2806,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,(R u93 (R u85 Z1064 85) 93),(R (R Z2220 u105 105) u123 123),(R (R Z3234 u64 64) u191 191)⟩,⟨Z494,(R (R Z1364 u28 28) u155 155),Z2406,Z3610⟩,⟨(R Z704 u94 94),(R Z1761 u114 114),(R u50 Z2648 50),Z3940⟩,⟨(R u50 Z868 50),(R u101 Z1940 101),Z2841,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z2034,Z2895⟩,⟨⟨(R u71 Z320 71),Z4164,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R u37 Z2284 37),(R Z3316 u124 124)⟩,⟨Z540,Z1559,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703⟩,⟨Z765,(R (R Z1842 u44 44) u164 164),Z2680,Z3966⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨(R u7 Z343 7),Z1217,Z2356,Z3384⟩,⟨Z581,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 (R u50 Z2493 50) 57),Z3816⟩,⟨Z787,(R u37 Z1883 37),(R u50 Z2754 50),Z3986⟩⟩,⟨⟨⟨Z160,Z4115,Z160,Z160⟩,Z1011,Z2170,(R u57 Z3117 57)⟩,⟨Z470,(R u57 Z1251 57),Z2376,Z3503⟩,⟨(R u93 (R u77 Z637 77) 93),Z1723,(R Z2618 u179 179),Z3914⟩,⟨Z808,(R u37 Z1908 37),Z2811,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z284,Z4136,Z284,Z284⟩,(R u85 Z1108 85),Z2251,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z500,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2414,Z3635⟩,⟨(R u7 Z714 7),(R Z1787 u3 3),(R u60 Z2652 60),Z3946⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1962 7) 37),Z2855,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,Z2050,Z2908⟩,⟨(R u71 Z328 71),Z1199,(R u101 (R u77 Z2311 77) 101),Z3321⟩,⟨Z551,Z1571,Z2469,Z3745⟩,⟨Z771,Z1856,(R (R Z2695 u114 114) u124 124),Z3970⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R (R Z992 u28 28) u148 148),Z2086,(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124)⟩,⟨(R u71 Z364 71),Z1222,Z2362,Z3390⟩,⟨Z592,(R (R Z1655 u94 94) u95 95),(R u50 Z2557 50),Z3824⟩,⟨Z794,(R u101 Z1890 101),Z2783,Z3990⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4119,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1019,(R (R Z2191 u44 44) u171 171),(R (R Z3208 u94 94) u125 125)⟩,⟨Z481,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2385,Z3547⟩,⟨Z668,(R u50 Z1729 50),Z2639,Z3922⟩,⟨(R u1 Z821 1),(R u101 Z1932 101),Z2824,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z289,Z4142,Z289,Z289⟩,(R u7 Z1135 7),Z2258,Z3292⟩,⟨Z509,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2427,Z3645⟩,⟨(R (R Z728 u13 13) u143 143),Z1813,(R u60 Z2656 60),Z3950⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 (R u71 Z1988 71) 101),Z2862,(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,Z952,Z2054,(R u57 Z2919 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1203 u22 22),Z2333,Z3325⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1579 u29 29),Z2480,Z3753⟩,⟨Z775,Z1866,(R u37 Z2703 37),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4105,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z386,Z1226,Z2368,Z3430⟩,⟨Z596,Z1659,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3868⟩,⟨Z798,(R u101 Z1896 101),Z2795,Z3995⟩⟩,⟨⟨⟨Z181,Z4125,Z181,Z181⟩,(R u93 (R u85 Z1051 85) 93),Z2214,Z3227⟩,⟨(R Z490 u90 90),Z1355,Z2394,Z3602⟩,⟨(R u77 Z679 77),Z1751,(R (R Z2644 u113 113) u123 123),Z3932⟩,⟨(R u85 (R u65 Z843 65) 85),(R u101 Z1936 101),Z2834,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2267,Z3299⟩,⟨(R Z519 u3 3),Z1437,Z2437,Z3663⟩,⟨(R u77 (R u71 Z742 71) 77),Z1819,(R u60 (R u50 Z2661 50) 60),Z3955⟩,⟨Z918,Z2011,(R (R Z2880 u64 64) u184 184),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4072,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z926,Z2030,Z2886⟩,⟨⟨(R u7 Z315 7),(R Z4160 u62 62),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u85 (R u71 Z1167 71) 85),(R Z2275 u124 124),Z3310⟩,⟨Z529,(R u26 Z1512 26),(R (R Z2457 u44 44) u176 176),Z3690⟩,⟨Z761,Z1831,Z2666,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,Z2060,(R u57 Z2924 57)⟩,⟨(R u7 Z340 7),Z1212,Z2347,Z3353⟩,⟨Z578,Z1620,Z2486,Z3810⟩,⟨Z780,(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101),Z3982⟩⟩,⟨⟨⟨Z157,(R Z4112 u62 62),Z157,Z157⟩,Z1002,(R u122 Z2157 122),(R u57 Z3014 57)⟩,⟨(R u77 (R u65 Z418 65) 77),(R u57 (R u26 Z1244 26) 57),Z2373,Z3475⟩,⟨(R u77 Z629 77),(R u101 (R u65 Z1692 65) 101),Z2613,Z3906⟩,⟨Z803,Z1905,Z2807,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,(R u85 (R Z1072 u69 69) 85),(R Z2221 u123 123),(R (R Z3235 u64 64) u191 191)⟩,⟨Z496,(R (R Z1365 u28 28) u155 155),Z2408,Z3612⟩,⟨Z705,(R Z1763 u114 114),(R u60 (R u50 Z2649 50) 60),(R Z3941 u22 22)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1941 101),Z2843,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z938 u3 3),Z2035,Z2903⟩,⟨⟨(R u71 Z321 71),(R Z4167 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,(R u37 Z2290 37),Z3317⟩,⟨Z541,Z1560,Z2462,Z3706⟩,⟨Z768,(R (R Z1843 u44 44) u164 164),Z2683,Z3967⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨(R u7 Z344 7),Z1219,Z2358,Z3385⟩,⟨Z582,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 (R u50 Z2497 50) 57),Z3820⟩,⟨Z788,(R u37 Z1885 37),(R u50 Z2765 50),Z3987⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,Z1014,Z2181,(R u122 Z3195 122)⟩,⟨Z473,(R u26 Z1293 26),Z2377,Z3505⟩,⟨(R u93 (R u77 Z644 77) 93),(R u50 Z1724 50),(R Z2619 u179 179),Z3916⟩,⟨Z809,(R u37 Z1910 37),Z2813,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z285,(R Z4138 u62 62),Z285,Z285⟩,(R u85 Z1109 85),Z2253,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z503,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2415,Z3639⟩,⟨(R u7 Z722 7),(R Z1788 u3 3),Z2653,Z3947⟩,⟨(R u50 (R u26 Z884 26) 50),(R u37 (R u7 Z1971 7) 37),Z2856,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z2051,Z2909⟩,⟨(R u71 Z330 71),Z1200,(R u101 (R u77 Z2317 77) 101),Z3322⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1572,Z2475,Z3746⟩,⟨Z772,Z1858,(R (R Z2697 u114 114) u124 124),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z365 71),Z1223,Z2365,Z3424⟩,⟨Z593,(R (R Z1656 u94 94) u95 95),(R u50 Z2560 50),Z3825⟩,⟨Z795,(R u101 Z1891 101),Z2788,Z3991⟩⟩,⟨⟨⟨Z178,Z4122,Z178,Z178⟩,Z1020,(R (R Z2193 u44 44) u171 171),Z3211⟩,⟨Z484,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2388,Z3550⟩,⟨(R (R (R Z673 u10 10) u13 13) u142 142),(R u50 Z1732 50),(R (R Z2641 u113 113) u123 123),Z3924⟩,⟨(R u1 Z827 1),(R u101 Z1933 101),Z2829,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z290,Z4143,Z290,Z290⟩,(R u7 Z1137 7),Z2260,Z3293⟩,⟨Z512,Z1425,Z2430,Z3647⟩,⟨(R u77 (R u71 Z733 71) 77),Z1814,Z2657,Z3951⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R u71 Z1997 71) 101),Z2863,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z2055,(R u57 Z2920 57)⟩,⟨Z334,(R Z1205 u22 22),Z2336,Z3327⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1606,Z2482,Z3754⟩,⟨Z776,Z1867,(R u37 Z2712 37),Z3976⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,Z998,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨Z387,Z1227,Z2369,Z3469⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3896⟩,⟨Z799,(R u101 Z1898 101),Z2799,(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z182,(R Z4128 u62 62),Z182,Z182⟩,(R u93 (R u85 Z1054 85) 93),(R (R Z2217 u105 105) u123 123),Z3231⟩,⟨(R Z491 u90 90),Z1358,Z2398,Z3603⟩,⟨(R u77 Z680 77),Z1753,(R Z2645 u123 123),(R Z3936 u62 62)⟩,⟨(R u85 (R u65 Z849 65) 85),(R u101 Z1937 101),Z2836,Z4035⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4149,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R Z2270 u124 124),Z3300⟩,⟨Z522,(R (R Z1442 u90 90) u124 124),Z2439,Z3665⟩,⟨(R u77 (R u71 Z746 71) 77),Z1822,(R u60 (R u50 Z2662 50) 60),Z3956⟩,⟨Z919,Z2025,(R (R Z2881 u64 64) u184 184),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,Z2031,Z2888⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4161,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u85 (R u71 Z1171 71) 85),Z2276,(R Z3311 u124 124)⟩,⟨Z535,(R (R (R Z1524 u22 22) u29 29) u62 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3691⟩,⟨Z762,(R (R Z1839 u44 44) u164 164),(R u60 Z2667 60),Z3963⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z2061,(R u57 Z2925 57)⟩,⟨(R u7 Z341 7),Z1213,(R Z2353 u62 62),Z3359⟩,⟨Z579,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2487,Z3811⟩,⟨Z782,(R u37 Z1876 37),(R u101 (R u85 Z2742 85) 101),Z3984⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1005,(R u122 Z2159 122),(R u57 Z3015 57)⟩,⟨(R u77 (R u65 Z424 65) 77),(R u57 (R u26 Z1245 26) 57),Z2374,Z3500⟩,⟨(R u93 (R u77 Z631 77) 93),(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3910⟩,⟨Z804,(R u37 Z1906 37),Z2808,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z187,Z4133,Z187,Z187⟩,(R u85 Z1103 85),(R (R Z2222 u105 105) u123 123),(R (R Z3236 u64 64) u191 191)⟩,⟨Z497,(R (R Z1366 u28 28) u155 155),Z2409,Z3613⟩,⟨(R u7 Z710 7),Z1765,(R u50 Z2650 50),Z3943⟩,⟨(R u26 Z878 26),Z1957,Z2847,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u3 3),Z2048,Z2906⟩,⟨(R u71 Z322 71),Z1189,(R (R Z2299 u13 13) u173 173),Z3318⟩,⟨Z545,Z1562,Z2463,Z3742⟩,⟨Z769,(R (R Z1844 u44 44) u164 164),Z2692,Z3968⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4099 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z361 71),Z1220,Z2359,Z3386⟩,⟨Z588,(R (R Z1653 u94 94) u95 95),(R u57 Z2499 57),Z3821⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R (R Z2777 u22 22) u62 62),Z3988⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4117,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1017,Z2185,(R u122 Z3196 122)⟩,⟨Z477,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2382,Z3506⟩,⟨(R u77 (R Z647 u69 69) 77),(R u50 Z1726 50),(R Z2620 u179 179),Z3919⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2815,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R Z1128 u94 94),Z2254,(R (R Z3262 u95 95) u123 123)⟩,⟨Z505,(R (R Z1391 u89 89) u123 123),Z2418,Z3641⟩,⟨(R u7 Z723 7),(R Z1791 u3 3),Z2654,Z3948⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),Z2858,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,Z2052,Z2910⟩,⟨(R u71 Z331 71),Z1201,Z2329,Z3323⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R Z1574 u29 29),Z2476,Z3749⟩,⟨Z773,Z1861,(R (R Z2699 u114 114) u124 124),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z368 71),Z1224,Z2366,Z3425⟩,⟨Z594,(R Z1657 u95 95),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3854⟩,⟨Z796,(R u101 Z1892 101),Z2793,Z3992⟩⟩,⟨⟨⟨Z179,Z4123,Z179,Z179⟩,Z1021,(R (R Z2194 u44 44) u171 171),Z3225⟩,⟨(R Z487 u90 90),Z1341,Z2389,Z3551⟩,⟨(R (R (R Z674 u10 10) u13 13) u142 142),Z1734,(R (R Z2642 u113 113) u123 123),Z3926⟩,⟨(R (R Z833 u21 21) u145 145),(R u101 Z1934 101),Z2830,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z291,(R Z4145 u62 62),Z291,Z291⟩,(R u7 Z1139 7),Z2262,Z3294⟩,⟨(R Z514 u3 3),Z1426,Z2432,Z3651⟩,⟨(R u71 Z736 71),Z1817,(R u60 (R u50 Z2658 50) 60),Z3952⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 (R u71 Z1999 71) 101),Z2869,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,Z2056,(R u57 Z2921 57)⟩,⟨(R u7 Z337 7),(R Z1206 u22 22),Z2340,Z3328⟩,⟨Z575,Z1608,Z2483,Z3755⟩,⟨Z777,Z1868,(R u37 Z2714 37),(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z152,Z4107,Z152,Z152⟩,Z999,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R u1 Z401 1),Z1228,Z2370,Z3470⟩,⟨Z598,(R u37 (R u1 Z1672 1) 37),Z2594,Z3898⟩,⟨Z800,(R u101 Z1899 101),(R Z2800 u114 114),Z3998⟩⟩,⟨⟨⟨Z183,(R Z4129 u62 62),Z183,Z183⟩,(R u93 (R u85 Z1058 85) 93),(R Z2218 u105 105),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z492 u90 90),(R (R Z1362 u28 28) u155 155),Z2401,Z3604⟩,⟨(R u77 Z682 77),Z1756,(R (R Z2646 u113 113) u123 123),Z3938⟩,⟨Z864,(R u101 Z1938 101),Z2837,Z4036⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4151 u62 62),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u85 (R u71 Z1158 71) 85),(R Z2272 u124 124),Z3304⟩,⟨Z523,(R (R Z1443 u90 90) u124 124),Z2444,Z3666⟩,⟨(R u71 Z749 71),Z1825,(R u50 Z2663 50),(R Z3958 u62 62)⟩,⟨Z921,Z2026,(R (R Z2883 u64 64) u184 184),Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
